import ReciprocalSums.Cohomology.CrossMSteady
import ReciprocalSums.Cohomology.CrossMSignal
import ReciprocalSums.PrincipalSeries.Rise
open ReciprocalSums.DescentCohomology.Shore (SoleFibre PrincipalClock dyadic_linear readAt representation_depth enough_units)


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R D:Type} [Fintype J] [Fintype D] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+Geom m₀ m₁} {N:Set (I→cutGroup χ)} {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}

def translates (hf:f ∈ envelope U u lam0 N) : R →ₗ[O] (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) where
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
    (Y:Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O))
    (hprice : ∀c:R,translates hf c ∈ Y → c*z=0)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hi:LinearIndependent K (fun i=>rational (d i)))
    (hy:∀i,d i∈Y) (hen:∀i,d i∈envelope U u lam0 N) (hD:∀i,d i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u lam0 N) ∧ (∀i,q i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) ∧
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
  let q:D ⊕ Fin (imageRank z) → World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O := Sum.elim d (fun j => translates hf (c j))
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
    {A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ} {F:cutField χ→+*ℚ_[2]}

theorem Tracks.full (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:G₂→cutGroup χ)
    (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {n:ℕ} {z:R} (hp:∀ᶠ i in (u:Filter I),Triad.Braid.PricedAt (m₀:=m₀) (m₁:=m₁) n (a i) z loc (L i) (g i))
    (hα:m₀≠0) (hm:m₁≠0) (h₁:m₀≠m₁)
    (h:I→cutGroup χ) (hy:h*h∈strictSet A u F) (hh:lam0 (h*h) = -1)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (hi:LinearIndependent K (fun i=>rational (d i)))
    (hd:∀i,d i∈envelope U u lam0 (strictSet A u F)) (hD:∀i,d i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u lam0 {h*h}) ∧ (∀i,q i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) := by
  have hf := orientAt_inside (tr.inside (U:=U) ha hl) (h*h) hh
  have hs := orientAt_staged (U:=U) (tr.staged (U:=U)) (h*h)
  have he (i:D) : d i∈envelope U u lam0 {h*h} := by
    refine ⟨(hd i).1,(hd i).2.1,?_⟩
    exact fun x hx => (hd i).2.2 x ((Set.singleton_subset_iff.mpr hy) hx)
  have ht (c:R) (hc:translates hf c ∈ envelope U u lam0 (strictSet A u F)) : c*z=0 :=
    tr.balance (U:=U) ha hl B loc hloc hp hα hm h₁ h hh c hc.2.2
  obtain ⟨q,hq,hq',hs',_⟩:=saturated B hf hs _ ht d hi hd he hD
  exact ⟨q,hq,hq',hs'⟩


section
variable {W:Type} [CommRing W] [Algebra O W]

theorem Near.hom (P:R→+*W) {v:I→R} {x:R} (h:Near u v x) :
    Near u (fun i=>P (v i)) (P x) := by
  intro e
  filter_upwards [h e] with i hi
  simpa only [map_pow,map_sub,map_ofNat] using map_dvd P hi

def inflateRow (P:R→+*W) (f:World χ I W→ReciprocalSums.EllipticCurves.Evaluation.V O) : World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O :=
  fun v => f (v.1,P v.2)

theorem inflate (P:R→+*W) (hs:Function.Surjective P)
    {lambdaB:(I→cutGroup χ)→W} (hP:∀x,P (lam0 x)=lambdaB x)
    (f:D→World χ I W→ReciprocalSums.EllipticCurves.Evaluation.V O) (hi:LinearIndependent K (fun i=>rational (f i)))
    (hd:∀i,f i∈envelope U u lambdaB N) (hD:∀i,f i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ W u) :
    LinearIndependent K (fun i=>rational (inflateRow P (f i))) ∧
      (∀i,inflateRow P (f i)∈envelope U u lam0 N) ∧
      (∀i,inflateRow P (f i)∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) := by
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


end ReciprocalSums.CrossPrime.Triad.Shore
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {χ:Quad ℚ} {I J R k:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f g:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} [Field k] [Algebra O k]
    {q:R →ₐ[O] k} {z y:(I→cutGroup χ)→ReciprocalSums.EllipticCurves.Evaluation.V k}

theorem primitive_line {w:R} {d:ℕ} (hw:PrincipalClock q w d)
    (M:Dial J R) (hf:f ∈ envelope U u lam0 N) (x:I→cutGroup χ) :
    ∃a b:R,(q a≠0 ∨ q b≠0) ∧ ∀t:R,f (x,a*t) 0=f (x,b*t) 1:=by
  let l : Fin 2 → R →+ O := fun i => AddMonoidHom.mk' (fun t=>f (x,t) i)
    (fun t v => congrFun (hf.1 x t v) i)
  obtain ⟨x₀,h₀⟩:=ReciprocalSums.DescentCohomology.Shore.encode M (l 0)
  obtain ⟨x₁,h₁⟩:=ReciprocalSums.DescentCohomology.Shore.encode M (l 1)
  obtain ⟨a,b,hq,he⟩:=hw.compare x₀ x₁
  refine ⟨a,b,hq,fun t=>?_⟩
  change l 0 (a*t)=l 1 (b*t)
  rw [h₀,h₁,mul_comm a t,mul_comm b t,mul_assoc,mul_assoc,he]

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

theorem strict_growth {w:R} {d j:ℕ} (hw:PrincipalClock q w d)
    (hQ:SoleFibre q) (M:Dial J R) (hf:f ∈ envelope U u lam0 N)
    (hl:translates hf (w^(j+1))=0)
    (hz:ReadsAt q (translates hf (w^j)) z) (hy:ReadsAt q g y)
    (x:I→cutGroup χ) (hne:wedge (z x) (y x)≠0) :
    ∃D:Option (Fin (Module.finrank O (LinearMap.range (translates hf)))) → World χ I R → ReciprocalSums.EllipticCurves.Evaluation.V O,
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
  let D : Option H → World χ I R → ReciprocalSums.EllipticCurves.Evaluation.V O := fun i=>i.elim g (fun i=>L (c i))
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

theorem growth_at (M:Dial J R) (f : D → World χ I R → ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u)
    {w₀ : World χ I R → ReciprocalSums.EllipticCurves.Evaluation.V O} (hw₀ : w₀ ∈ envelope U u lam0 N)
    (hws : w₀ ∈ staged χ R u) (hwn : w₀ ≠ 0)
    (d : RealBase m₀ m₁ U χ τ) (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, ReciprocalSums.EllipticCurves.TateImage.weight θ φ x = ζAt π ^ (2^r))
    (q : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q)
    (hψ : ∀ x, q (lam0 x) = ReciprocalSums.EllipticCurves.TateImage.weight θ φ x)
    {t:R} {a:ℕ} (hw:letI := (coeffTo π).toAlgebra; PrincipalClock q t a)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
    ∃ (l : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
      (∀ i, ∀ x : Geom m₀ m₁, (2^(ν i):ℕ) • x=0 → G5.CTSk.act (stable m₀ m₁) (γ i ^ 2) x=x) ∧
      ∃ W:Option (Fin (Module.finrank O (LinearMap.range (translates hw₀)))) → World χ I R → ReciprocalSums.EllipticCurves.Evaluation.V O,
        W none ∈ Submodule.span O (Set.range f) ∧
        (∀i,∃c:R,W (some i)=translates hw₀ c) ∧
        LinearIndependent K (fun i=>rational (readAt (atSquare χ γ) (W i))) := by
  letI := (coeffTo π).toAlgebra
  obtain ⟨j,_,hj,hj₀⟩:=depth_exists hw hw₀ hwn
  obtain ⟨z,y,_,_,_,_,_,_,⟨hr₁,g,hg,hr₂⟩,_,h⟩ := detect_excess_on M.b f hd hli hen hs
    (translates_inside hw₀ _) (translates_staged hw₀ hws _) hj
    d hα hm hl hp hχ π φ hc ha hr hζ q hQ hψ hz
  intro ν hν b
  obtain ⟨l,γ,h₁,h₂,hne⟩:=h ν hν b
  obtain ⟨W,e,hc,hi⟩:=strict_growth hw hQ M hw₀ hj₀ hr₁ hr₂ _ hne
  exact ⟨l,γ,h₁,h₂,W,e.symm ▸ hg,hc,hi⟩


end ReciprocalSums.CrossPrime.Triad.Shore
end
