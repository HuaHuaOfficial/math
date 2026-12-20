import ReciprocalSums.PrincipalSeries.Steady
import ReciprocalSums.PrincipalSeries.Signal

/-! The full CM image is measured modulo the old strict rows at the
*same* place. Both families are normalized at the same square, and in
the same twofold ultraproduct. No assumption on good reduction of a
lens or on multiplicity-one of a distinguished polynomial is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R D:Type} [Fintype J] [Fintype D] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+Geom m} {N:Set (I→cutGroup χ)} {f:World χ I R→V O}

def translates (hf:f ∈ envelope U u lam0 N) : R →ₗ[O] (World χ I R→V O) where
  toFun c v := f (v.1,c*v.2)
  map_add' x y := by ext v i; simp only [add_mul,hf.1,Pi.add_apply]
  map_smul' x y := by
    funext v
    simp only [smul_mul_assoc,row_scale hf,RingHom.id_apply,Pi.smul_apply]

theorem translates_inside (hf:f ∈ envelope U u lam0 N) (c:R) :
    translates hf c ∈ envelope U u lam0 N := by
  refine ⟨fun x v w => ?_,fun x y t => ?_,fun x hx t => hf.2.2 x hx _⟩
  · change f (x,c*(v+w))=_
    rw [mul_add,hf.1]
    rfl
  · change f (x*y,c*t) = f (x,c*t) + _ *ᵥ f (y,c*(lam0 x*t))
    rw [hf.2.1,mul_left_comm c]

theorem translates_staged (hf:f ∈ envelope U u lam0 N) (hs:f ∈ staged χ R u) (c:R) :
    translates hf c ∈ staged χ R u := fun t => hs (c*t)

theorem saturated (B:Module.Basis J O R) {z:R}
    (hf:f ∈ envelope U u lam0 N) (hs:f ∈ staged χ R u)
    (Y:Submodule O (World χ I R→V O))
    (hprice : ∀c:R,translates hf c ∈ Y → c*z=0)
    (d:D→World χ I R→V O)
    (hi:LinearIndependent K (fun i=>rational (d i)))
    (hy:∀i,d i∈Y) (hen:∀i,d i∈envelope U u lam0 N) (hD:∀i,d i∈ReciprocalSums.DescentCohomology.Shore.staged χ R u) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I R→V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u lam0 N) ∧ (∀i,q i∈ReciprocalSums.DescentCohomology.Shore.staged χ R u) ∧
      (∀i,q (.inl i) = d i) ∧ (∀j,∃c:R,q (.inr j)=translates hf c) := by
  letI : Module.Free O R := Module.Free.of_basis B
  letI : Module.Finite O R := Module.Finite.of_basis B
  let A : R →ₗ[O] R := Algebra.lmul O R z
  let β : Module.Basis (Fin (imageRank z)) O (LinearMap.range A) := Module.finBasis O _
  have ha : ∀j,∃ c:R, A c = (β j).val := fun j => (β j).property
  choose c hc using ha
  have hli : LinearIndependent O (fun j => A (c j)) := by
    simp_rw [hc]
    exact β.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.range A).subtype_injective)
  let q:D ⊕ Fin (imageRank z) → World χ I R→V O := Sum.elim d (fun j => translates hf (c j))
  refine ⟨q,rational_free _ ?_,?_,?_,fun _=>rfl,fun j=>⟨c j,rfl⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro a h
    rw [Fintype.sum_sum_type] at h
    change (∑i:D,a (.inl i) • d i) + ∑j:Fin (imageRank z),a (.inr j) • translates hf (c j) = 0 at h
    let v := ∑j:Fin (imageRank z),a (.inr j) • c j
    have he : translates hf v = -(∑i:D,a (.inl i) • d i) := by
      simp only [v,map_sum,map_smul]
      exact eq_neg_of_add_eq_zero_right h
    have hv : translates hf v ∈ Y := by
      rw [he]
      exact Y.neg_mem (Y.sum_mem fun i _ => Y.smul_mem _ (hy i))
    have hz : A v = 0 := by
      change z*v=0
      rw [mul_comm,hprice v hv]
    have h0 : ∀j:Fin (imageRank z),a (.inr j) = 0 := by
      apply Fintype.linearIndependent_iff.mp hli (fun j => a (.inr j))
      simpa only [v,map_sum,map_smul] using hz
    simp only [h0,zero_smul,Finset.sum_const_zero,add_zero] at h
    rintro (i|j)
    · exact Fintype.linearIndependent_iff.mp (integer_independent hi) (fun i => a (.inl i)) h i
    · exact h0 j
  · rintro (i|j)
    · exact hen i
    · exact translates_inside hf (c j)
  · rintro (i|j)
    · exact hD i
    · exact translates_staged hf hs (c j)

variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {A:Anchor χ ρ} {F:cutField χ→+*ℚ_[2]}

theorem Tracks.full (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:G₂→cutGroup χ)
    (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {n:ℕ} {z:R} (hp:∀ᶠ i in (u:Filter I),PricedAt n (a i) z loc (L i) (g i))
    (hm:m≠0) (h₁:m≠1)
    (h:I→cutGroup χ) (hy:h*h∈strictSet A u F) (hh:lam0 (h*h) = -1)
    (d:D→World χ I R→V O) (hi:LinearIndependent K (fun i=>rational (d i)))
    (hd:∀i,d i∈envelope U u lam0 (strictSet A u F)) (hD:∀i,d i∈ReciprocalSums.DescentCohomology.Shore.staged χ R u) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I R→V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u lam0 {h*h}) ∧ (∀i,q i∈ReciprocalSums.DescentCohomology.Shore.staged χ R u) := by
  have hf := orientAt_inside (tr.inside (U:=U) ha hl) (h*h) hh
  have hs := orientAt_staged (U:=U) (tr.staged (U:=U)) (h*h)
  have he (i:D) : d i∈envelope U u lam0 {h*h} := by
    refine ⟨(hd i).1,(hd i).2.1,?_⟩
    exact fun x hx => (hd i).2.2 x ((Set.singleton_subset_iff.mpr hy) hx)
  have ht (c:R) (hc:translates hf c ∈ envelope U u lam0 (strictSet A u F)) : c*z=0 :=
    tr.balance (U:=U) ha hl B loc hloc hp hm h₁ h hh c hc.2.2
  obtain ⟨q,hq,hq',hs',_⟩:=saturated B hf hs _ ht d hi hd he hD
  exact ⟨q,hq,hq',hs'⟩


theorem total_cost {n k:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
    (hπ:Prime π) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:PowerSeries (Store n))
    (hn:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P≠0)
    (hw:2^n*(Q.test.natDegree*multiplicity π
      (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P)) < Fintype.card D) :
    Fintype.card (Q.Index k) < Fintype.card (D ⊕ Fin (imageRank (φ P))) := by
  let v := multiplicity π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P)
  have hsig := Q.signal_rank hπ φ hφ h0 P hn 0
  rw [pow_zero,one_mul] at hsig
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hbound := Nat.mul_le_mul_left (2^n) (Nat.mul_le_mul_left Q.test.natDegree
    (show k ≤ v + (k-v) by omega))
  rw [Nat.mul_add,Nat.mul_add] at hbound
  exact lt_of_le_of_lt hbound (Nat.add_lt_add_of_lt_of_le hw hsig)

section
variable {W:Type} [CommRing W] [Algebra O W]

theorem Near.hom (P:R→+*W) {v:I→R} {x:R} (h:Near u v x) :
    Near u (fun i=>P (v i)) (P x) := by
  intro e
  filter_upwards [h e] with i hi
  simpa only [map_pow,map_sub,map_ofNat] using map_dvd P hi

def inflateRow (P:R→+*W) (f:World χ I W→V O) : World χ I R→V O :=
  fun v => f (v.1,P v.2)

theorem inflate (P:R→+*W) (hs:Function.Surjective P)
    {lambdaB:(I→cutGroup χ)→W} (hP:∀x,P (lam0 x)=lambdaB x)
    (f:D→World χ I W→V O) (hi:LinearIndependent K (fun i=>rational (f i)))
    (hd:∀i,f i∈envelope U u lambdaB N) (hD:∀i,f i∈ReciprocalSums.DescentCohomology.Shore.staged χ W u) :
    LinearIndependent K (fun i=>rational (inflateRow P (f i))) ∧
      (∀i,inflateRow P (f i)∈envelope U u lam0 N) ∧
      (∀i,inflateRow P (f i)∈ReciprocalSums.DescentCohomology.Shore.staged χ R u) := by
  refine ⟨?_,fun i=>⟨?_,?_,?_⟩,fun i v=>hD i (P v)⟩
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    intro b hb
    apply hi b
    funext ⟨x,w⟩
    obtain ⟨v,rfl⟩:=hs w
    have hv:=congrFun hb (x,v)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at hv ⊢
    exact hv
  · intro x v w
    simp only [inflateRow,map_add,(hd i).1]
  · intro x y v
    simp only [inflateRow,map_mul,hP,(hd i).2.1 x y]
  · exact fun x hx v=>(hd i).2.2 x hx (P v)

end

end ReciprocalSums.DescentCohomology.Shore
end


/-! A detected pair raises the dimension at the *same* inert square.
We retain the actual integral rows; no lifting of a nonzero coordinate
from another fibre is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {χ:Quad ℚ} {I J R k:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f g:World χ I R→V O} [Field k] [Algebra O k]
    {q:R →ₐ[O] k} {z y:(I→cutGroup χ)→V k}

theorem encode (M:Dial J R) (l:R→+O) :
    ∃ c:R,∀ t:R,l t=M.coeff (t*c):=by
  refine ⟨∑j,l (M.b j) • M.c j,?_⟩
  intro t
  conv_lhs => rw [←M.b.sum_repr t,map_sum]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,M.coefficient,dyadic_linear]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def PrincipalClock (q:R →ₐ[O] k) (w:R) (d:ℕ):Prop :=
  w^d=0 ∧ ∀a:R,q a=0 → w∣a

theorem PrincipalClock.compare {w:R} {d:ℕ} (hw:PrincipalClock q w d) (x y:R) :
    ∃a b:R,(q a≠0 ∨ q b≠0) ∧ a*x=b*y:=by
  suffices h:∀ j:ℕ,∀ c:R,w^j*c=0 → ∀x y:R,
      ∃a b:R,(q a≠0 ∨ q b≠0) ∧ a*(c*x)=b*(c*y) by
    simpa using h d 1 (by rw [hw.1,mul_one]) x y
  intro j
  induction j with
  | zero =>
    intro c hc a b
    simp only [pow_zero,one_mul] at hc
    exact ⟨1,1,Or.inl (by simp),by rw [hc,zero_mul,zero_mul]⟩
  | succ j ih =>
    intro c hc a b
    by_cases ha:q a=0
    · by_cases hb:q b=0
      · obtain ⟨a',rfl⟩:= hw.2 _ ha
        obtain ⟨b',rfl⟩:= hw.2 _ hb
        rw [pow_succ,mul_assoc,mul_comm w c] at hc
        simpa only [mul_assoc] using ih (c*w) hc a' b'
      · exact ⟨b,a,Or.inl hb,by ring⟩
    exact ⟨b,a,Or.inr ha,by ring⟩

theorem primitive_line {w:R} {d:ℕ} (hw:PrincipalClock q w d)
    (M:Dial J R) (hf:f ∈ envelope U u lam0 N) (x:I→cutGroup χ) :
    ∃a b:R,(q a≠0 ∨ q b≠0) ∧ ∀t:R,f (x,a*t) 0=f (x,b*t) 1:=by
  let l : Fin 2 → R →+ O := fun i => AddMonoidHom.mk' (fun t=>f (x,t) i)
    (fun t v => congrFun (hf.1 x t v) i)
  obtain ⟨x₀,h₀⟩:=encode M (l 0)
  obtain ⟨x₁,h₁⟩:=encode M (l 1)
  obtain ⟨a,b,hq,he⟩:=hw.compare x₀ x₁
  refine ⟨a,b,hq,fun t=>?_⟩
  change l 0 (a*t)=l 1 (b*t)
  rw [h₀,h₁,mul_comm a t,mul_comm b t,mul_assoc,mul_assoc,he]

theorem enough_units {a b: k} {v w:V k} (h:a≠0 ∨ b≠0)
    (hv:a*v 0=b*v 1) (hw:a*w 0=b*w 1) : wedge v w = 0:=by
  rcases h with ha | hb
  · apply (mul_eq_zero.mp (show a*wedge v w=0 from ?_)).resolve_left ha
    rw [wedge,mul_sub,←mul_assoc,hv,mul_left_comm a,hw];ring
  · apply (mul_eq_zero.mp (show b*wedge v w=0 from ?_)).resolve_left hb
    rw [wedge,mul_sub,mul_left_comm b,←hw,←mul_assoc b,←hv];ring

theorem off_axis {w:R} {d:ℕ} (hw:PrincipalClock q w d)
    (M:Dial J R) (hf:f ∈ envelope U u lam0 N)
    (hz:ReadsAt q f z) (hy:ReadsAt q g y) (x:I→cutGroup χ)
    (hne:wedge (z x) (y x)≠0)
    (c:O) (hc:c≠0) (v:R) :
    ¬∀t:R,c • g (x,t)=f (x,v*t):=by
  intro he
  obtain ⟨a,b,hqq,hab⟩:=primitive_line hw M hf x
  apply hne
  refine enough_units hqq (hz x 0 1 a b hab) (hy x 0 1 a b ?_)
  intro t
  apply mul_left_cancel₀ hc
  change (c • g (x,a*t)) 0 = (c • g (x,b*t)) 1
  rw [he,he,mul_left_comm v a,mul_left_comm v b,hab]


theorem actual_clock {n d:ℕ} {p:ArithmeticFiber n} (L:Lens p) (hp:Prime p)
    (hi:Function.Injective (algebraMap O k)) (q:L.space d →ₐ[O] k) :
    PrincipalClock q (AdjoinRoot.mk (L.raised d) L.test) d:=by
  let W := AdjoinRoot.mk (L.raised d)
  let ι : Polynomial (Store n) →+* ArithmeticFiber n :=
    (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)).comp Polynomial.coeToPowerSeries.ringHom
  have hι (f : Polynomial (Store n)) :
      p^d ∣ ι f ↔ W f = 0 := (L.reflect f d).trans AdjoinRoot.mk_eq_zero.symm
  constructor
  · rw [←map_pow,AdjoinRoot.mk_eq_zero]
    exact dvd_refl _
  obtain ⟨b⟩:=L.register d
  letI : Module.Finite O (L.space d) := Module.Finite.of_basis b
  obtain ⟨hdomain,_,_⟩ := fiber_arithmetic two_adic_irreducible n
  intro a ha
  obtain ⟨g,rfl⟩:=AdjoinRoot.mk_surjective a
  by_cases hg:p ∣ ι g
  · have ht : L.test ∣ g := by
      have hd := (L.reflect g 1).mp (by rw [pow_one]; exact hg)
      simpa [Lens.raised] using hd
    exact map_dvd W ht
  have hreg:∀ x:L.space d, x * W g = 0 → x = 0 := by
    intro x
    obtain ⟨f,rfl⟩:=AdjoinRoot.mk_surjective x
    intro he
    change W f * W g = 0 at he
    rw [←map_mul,←hι,map_mul] at he
    exact (hι f).mp (hp.pow_dvd_of_dvd_mul_right d hg he)
  obtain ⟨a,c,hc,he⟩:=Lens.finite_multiple _ hreg
  have heq:=congrArg q he
  rw [map_mul,AlgHom.commutes,show q (W g)=0 from ha,zero_mul] at heq
  exact (hc (hi (heq.symm.trans (map_zero _).symm))).elim

theorem depth_exists {w:R} {d:ℕ} (hw:PrincipalClock q w d)
    (hf:f ∈ envelope U u lam0 N) (h₀:f≠0) :
    ∃j:ℕ,j<d ∧ translates hf (w^j)≠0 ∧ translates hf (w^(j+1))=0:=by
  have h (r:ℕ) (hr:translates hf (w^r)=0) :
      ∃j:ℕ,j<r ∧ translates hf (w^j)≠0 ∧ translates hf (w^(j+1))=0:=by
    induction r with
    | zero =>
      apply (h₀ ?_).elim
      funext x
      rcases x with ⟨x,t⟩
      have h := congrFun hr (x,t)
      change f (x,w^0*t)=0 at h
      simpa using h
    | succ r ih =>
      by_cases he:translates hf (w^r)=0
      · obtain ⟨j,hj,h⟩:=ih he
        exact ⟨j,hj.trans r.lt_succ_self,h⟩
      exact ⟨r,lt_add_one _,he,hr⟩
  exact h d (by rw [hw.1,map_zero])

theorem representation_depth {w:R} {d:ℕ} (hw:PrincipalClock q w d)
    (a:R) : a=0 ∨ ∃j:ℕ,∃ b:R,q b≠0 ∧ a=w^j*b:=by
  suffices h:∀n:ℕ,∀c:R,w^n*c=0 → ∀a:R,c*a=0 ∨ ∃j:ℕ,∃ b:R,q b≠0 ∧ c*a=c*(w^j*b) by
    simpa using h d 1 (by rw [hw.1,mul_one]) a
  intro n
  induction n with
  | zero =>
    intro c hc v
    rw [pow_zero,one_mul] at hc
    exact .inl (by rw [hc,zero_mul])
  | succ n ih =>
    intro c hc v
    by_cases hv:q v=0
    · obtain ⟨b,rfl⟩:=hw.2 _ hv
      rw [pow_succ,mul_assoc,mul_comm w c] at hc
      rcases ih (c*w) hc b with hb|⟨j,x,hx,hb⟩
      · exact .inl (by rw [←mul_assoc,hb])
      exact .inr ⟨j+1,x,hx,by rw [←mul_assoc,hb,pow_succ];ring⟩
    exact .inr ⟨0,v,hv,by rw [pow_zero,one_mul]⟩

theorem ReadsAt.translate (hf:f ∈ envelope U u lam0 N) (c:R)
    (hh:ReadsAt q (translates hf c) z) : ReadsAt q f z:=by
  intro x i j a b he
  apply hh x i j a b
  intro t
  change f (x,c*(a*t)) i=f (x,c*(b*t)) j
  rw [mul_left_comm c a,mul_left_comm c b,he]

theorem assessed {w:R} {d j:ℕ} (hw:PrincipalClock q w d)
    (hQ:SoleFibre q) (hf:f ∈ envelope U u lam0 N)
    (hl:translates hf (w^(j+1))=0)
    (x:I→cutGroup χ) (hx:∃t:R,f (x,w^j*t) ≠0)
    (a:R) (he:∀t:R,f (x,a*t)=0) : translates hf a = 0 := by
  rcases representation_depth hw a with rfl | ⟨i,b,hb,rfl⟩
  · exact map_zero _
  by_cases hi:j < i
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hi
    funext y
    rcases y with ⟨y,t⟩
    change f (y,(w^(j+1+l)*b)*t)=0
    rw [pow_add,mul_assoc,mul_assoc]
    exact congrFun hl (y,w^l*(b*t))
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (not_lt.mp hi)
  obtain ⟨t,ht⟩:=hx
  obtain ⟨v,c,hc,hv⟩:=hQ b hb
  apply (ht ?_).elim
  have h₁:=he (v*(w^l*t))
  rw [show w^i*b*(v*(w^l*t))=b*v*(w^(i+l)*t) by rw [pow_add];ring,
    hv,←Algebra.smul_def,row_scale hf] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left hc

def readAt (x:I→cutGroup χ) : (World χ I R→V O) →ₗ[O] (R→V O) where
  toFun f t:=f (x,t)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem strict_growth {w:R} {d j:ℕ} (hw:PrincipalClock q w d)
    (hQ:SoleFibre q) (M:Dial J R) (hf:f ∈ envelope U u lam0 N)
    (hl:translates hf (w^(j+1))=0)
    (hz:ReadsAt q (translates hf (w^j)) z) (hy:ReadsAt q g y)
    (x:I→cutGroup χ) (hne:wedge (z x) (y x)≠0) :
    ∃D:Option (Fin (Module.finrank O (LinearMap.range (translates hf)))) → World χ I R → V O,
      D none = g ∧ (∀i,∃c:R,D (some i)=translates hf c) ∧
      LinearIndependent K (fun i=>rational (readAt x (D i))) := by
  letI : Module.Finite O R := Module.Finite.of_basis M.b
  let L:=translates hf
  letI : Module.Finite O (LinearMap.range L) :=
    Module.Finite.of_surjective L.rangeRestrict L.surjective_rangeRestrict
  let H:=Fin (Module.finrank O (LinearMap.range L))
  let B:Module.Basis H O (LinearMap.range L):=Module.finBasis O _
  have ha : ∀i:H,∃a:R,L a=(B i).val:=fun i=>(B i).property
  choose c hc using ha
  have hi : LinearIndependent O (fun i:H=>L (c i)) := by
    simp_rw [hc]
    exact B.linearIndependent.map' (LinearMap.range L).subtype (LinearMap.ker_eq_bot.mpr (LinearMap.range L).subtype_injective)
  let D : Option H → World χ I R → V O := fun i=>i.elim g (fun i=>L (c i))
  refine ⟨D,rfl,fun i=>⟨c i,rfl⟩,rational_free _ ?_⟩
  have hx : ∃t:R,f (x,w^j*t)≠0 := by
    by_contra! h
    apply hne
    have hv (i:Fin 2) : z x i=0 := by
      have hh:=hz x i i 1 0 (fun t=>by
        change f (x,w^j*(1*t)) i=f (x,w^j*(0*t)) i
        rw [h,h])
      simpa using hh
    rw [wedge,hv,hv,zero_mul,zero_mul,sub_self]
  rw [Fintype.linearIndependent_iff]
  intro a h
  rw [Fintype.sum_option] at h
  change a none • readAt x g + ∑i:H,a (some i) • readAt x (L (c i)) = 0 at h
  let v:=∑i:H,a (some i) • c i
  have hu : a none • readAt x g + readAt x (L v)=0 := by
    simpa only [v,map_sum,map_smul] using h
  have hn : a none=0 := by
    by_contra hn
    apply off_axis hw M hf (hz.translate hf _) hy x hne (a none) hn (-v)
    intro t
    have hh:a none • readAt x g=readAt x (L (-v)) := by
      rw [map_neg,map_neg]
      exact eq_neg_of_add_eq_zero_left hu
    exact congrFun hh t
  rw [hn,zero_smul,zero_add] at hu
  have h₀ : L v=0 := assessed hw hQ hf hl x hx v (fun t=>congrFun hu t)
  have he : ∀i:H,a (some i)=0 := Fintype.linearIndependent_iff.mp hi (fun i=>a (some i))
    (by simpa only [v,map_sum,map_smul] using h₀)
  rintro (_|i)
  · exact hn
  · exact he i


variable {C E D:Type} [CommRing C] [IsLocalRing C] [Fintype D]
    [CommMonoid E] [TopologicalSpace E] [T1Space E] {n p : ℕ} {τ : Γ ℚ}

theorem growth_at (M:Dial J R) (f : D → World χ I R → V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u)
    {w₀ : World χ I R → V O} (hw₀ : w₀ ∈ envelope U u lam0 N)
    (hws : w₀ ∈ staged χ R u) (hwn : w₀ ≠ 0)
    (d : RealBase m U χ τ) (hm : m ≠ 0) (hl : m ≠ 1)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    (q : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q)
    (hψ : ∀ x, q (lam0 x) = weight θ φ x)
    {t:R} {a:ℕ} (hw:letI := (coeffTo π).toAlgebra; PrincipalClock q t a)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
    ∃ (l : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      ∃ W:Option (Fin (Module.finrank O (LinearMap.range (translates hw₀)))) → World χ I R → V O,
        W none ∈ Submodule.span O (Set.range f) ∧
        (∀i,∃c:R,W (some i)=translates hw₀ c) ∧
        LinearIndependent K (fun i=>rational (readAt (atSquare χ γ) (W i))) := by
  letI := (coeffTo π).toAlgebra
  obtain ⟨j,_,hj,hj₀⟩:=depth_exists hw hw₀ hwn
  obtain ⟨z,y,_,_,_,_,_,_,⟨hr₁,g,hg,hr₂⟩,_,h⟩ := detect_excess_on M.b f hd hli hen hs
    (translates_inside hw₀ _) (translates_staged hw₀ hws _) hj
    d hm hl hp hχ π φ hc ha hr hζ q hQ hψ hz
  intro ν hν b
  obtain ⟨l,γ,h₁,h₂,hne⟩:=h ν hν b
  obtain ⟨W,e,hc,hi⟩:=strict_growth hw hQ M hw₀ hj₀ hr₁ hr₂ _ hne
  exact ⟨l,γ,h₁,h₂,W,e.symm ▸ hg,hc,hi⟩

end ReciprocalSums.DescentCohomology.Shore
end
