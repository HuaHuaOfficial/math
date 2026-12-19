import ReciprocalSums.Modularity.CrossB
import Mathlib.GroupTheory.PGroup

/-! Cost of lowering a strict row to its true torsion precision.
A high-order inertia primitive is not a priori of low order. Its low
multiple is inertia-fixed and the Galois action on the inertia-fixed
part of the high torsion is a finite 2-group, uniformly in the level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open scoped Classical Topology Pointwise
section Representation
variable {G V:Type} [Group G] [AddCommGroup V]

def fixedPart (π:G→*AddMonoid.End V) (S:G→Prop):AddSubgroup V where
  carrier:={x|∀g,S g→π g x=x}
  zero_mem':=fun g _=>map_zero _
  add_mem':=fun {x y} hx hy g hg=>by rw [map_add,hx g hg,hy g hg]
  neg_mem':=fun {x} hx g hg=>by rw [map_neg,hx g hg]

theorem fixed_quotient [Finite V] (π:G→*AddMonoid.End V) (S:G→Prop)
    (hn:∀g h,S h→S (g⁻¹*h*g))
    (h2:∀g:G,∀x:V,(2:ℕ) • x=0→π g x=x)
    {E:ℕ} (hE:∀x:V,(2:ℕ)^E • x=0) :
    ∃(B:Type) (_:Group B) (_:Finite B) (k:ℕ) (w:G→*B),Nat.card B=2^k ∧
      (∀g:G,S g→w g=1) ∧ (∀g:G,w g=1→∀x:V,(∀h,S h→π h x=x)→π g x=x) := by
  let T:=fixedPart π S
  have hin (g:G) (x:T):π g x.val ∈ T := by
    intro h hh
    have he := congrArg (π g) (x.property _ (hn g h hh))
    rw [←OddBound.mul_run,←mul_assoc,mul_inv_cancel_left,OddBound.mul_run] at he
    exact he
  let φ:G→*AddMonoid.End T:=
    { toFun:=fun g=>AddMonoidHom.mk' (fun x:T=>⟨π g x.val,hin g x⟩)
        (fun x y=>Subtype.ext (map_add (π g) x.val y.val))
      map_one':=by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        change π 1 x.val=x.val
        rw [map_one]
        rfl
      map_mul':=by
        intro g h
        exact AddMonoidHom.ext (fun x=>Subtype.ext (OddBound.mul_run π g h x.val)) }
  have hlaw:OddBound.Law φ (fun _:G=>0):=by intro g h;rw [map_zero,zero_add]
  have hgp:IsPGroup 2 (OddBound.affine hlaw).range:=
    OddBound.affine_two hlaw (fun g x hx=>Subtype.ext (h2 g x.val (congrArg Subtype.val hx)))
      (e:=E) (fun x=>Subtype.ext (hE x.val))
  obtain ⟨k,hk⟩:=IsPGroup.iff_card.mp hgp
  refine ⟨_,inferInstance,inferInstance,k,(OddBound.affine hlaw).rangeRestrict,hk,?_,?_⟩
  · intro g hg
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change 0 + φ g x=x
    rw [zero_add]
    exact Subtype.ext (x.property g hg)
  intro g hg x hx
  have he:=OddBound.affine_cut hlaw (show (OddBound.affine hlaw).rangeRestrict g =
    (OddBound.affine hlaw).rangeRestrict 1 by rw [map_one,hg])
  have ht:=DFunLike.congr_fun he.2 (⟨x,hx⟩:T)
  rw [map_one] at ht
  exact congrArg Subtype.val ht
end Representation

variable {q:ℕ} [Fact q.Prime] {m:ℚ_[q]} {e E:ℕ}

theorem inertia_trim (ho:q≠2) (hm:m≠0) (hl:m≠1) :
    ∃k:ℕ,∀(d:GI)(Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) q]
      (i:AA→+*(PadicAlgCl q)),Branch q d Q i→
      ∀{e E:ℕ} (w:Geom m),(2:ℕ)^E • w=0→
      (∀g:Γ ℚ_[q],InQ Q (atVertex q d g)→(2:ℕ)^e • (act m g w-w)=0)→
      ∃t:Geom m,(2:ℕ)^e • t=0 ∧ ∀g:Γ ℚ_[q],InQ Q (atVertex q d g)→
        act m g t-t=(2:ℕ)^k • (act m g w-w):=by
  obtain ⟨k,hk⟩:=ReciprocalSums.EllipticCurves.Tower.Binary.Odd.inertia_cost ho hm hl
  refine ⟨k,?_⟩
  intro d Q hQ hq i hi e E w hw hlow
  let S:=fun g:Γ ℚ_[q]=>InQ Q (atVertex q d g)
  have hn : ∀g h,S h→S (g⁻¹*h*g) := by
    intro g h hh
    have h₀:=InQ.conj (show InQ Q (atVertex q d h) from hh) (atVertex q d g⁻¹)
    rw [MulAction.mem_stabilizer_iff.mp (hi.stable g⁻¹),map_inv,inv_inv] at h₀
    unfold S
    rw [map_mul,map_mul,map_inv]
    exact h₀
  letI:=finite_vectors hm hl E
  obtain ⟨B,hB,hB',j,r,hr,hr₀,hr₁⟩:=fixed_quotient (vectors m E) S hn
    (vectors_mod_two hm hl) (E:=E) (stop (e:=E))
  apply hk d Q i hi r hr hr₀ e
  intro g hg
  let y:Vect m E:=⟨(2:ℕ)^e • w,by
    change (2:ℕ)^E • ((2:ℕ)^e • w)=0
    rw [smul_comm,hw,smul_zero]⟩
  refine congrArg (fun y:Vect m E=>y.val) (hr₁ g hg y ?_)
  intro h hh
  apply Subtype.ext
  change actHom m h ((2:ℕ)^e • w)=(2:ℕ)^e • w
  rw [map_nsmul]
  exact sub_eq_zero.mp (by rw [←smul_sub]; exact hlow h hh)

end ReciprocalSums.DescentCohomology.Weave
end


/-! A strict difference can be known at a much higher torsion precision than
its actual value.  The lowering premium is fixed at each original odd place;
it uses neither e = E - b nor a choice of compatible high primitives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction
open scoped Classical Topology Pointwise
local notation "O" => ℤ_[2]
section
variable {χ:Quad ℚ} {m:ℚ} {e E k B C:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V R J:Type} [AddCommGroup I] [CommRing V]
    [CommRing R] [Algebra O V] [Fintype J] {a:I→V} {a':I→R} {b:GI→I}
    {X:GI→V→+Geom m} {X₀ X₁:GI→R→+Geom m}

theorem at_source (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    (hv:∀g,atVertex q d g∈H)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (ha:a' 0=1) (c:R)
    (hc:Braid.cleared H b E (fun g j=>X₀ g (c*a' j)) 0 q d):
    ∃u:Geom (m:ℚ_[q]),(2:ℕ)^E • u=0 ∧
      ∀g,InQ P (atVertex q d g)→
      twistedPoint (vertex q) d m (X₀ (atVertex q d g) c)=act (m:ℚ_[q]) g u-u:=by
  have hp:Braid.paid (Braid.subPlace H q d) (b ∘ atVertex q d) E
      (Braid.restrictAt (vertex q) d (fun g j=>X₀ g (c*a' j))) {g|InQ P (atVertex q d g)}:=by
    rcases hc with ⟨u,hu,he⟩|⟨P',hP',hq',hs,⟨u,hu,he⟩,_⟩
    · exact ⟨u,hu,fun g hg _=>he g hg trivial⟩
    exact ⟨u,hu,fun g hg hL=>he g hg (InQ_transfer (p:=q) (hs g) hL)⟩
  obtain ⟨u,hu,he⟩:=hp
  refine ⟨u 0,hu 0,fun g hg=>?_⟩
  have h':=(congrFun (he g (hv g) hg) 0).trans
    (slip_zero (b:=b ∘ atVertex q d) u g (h0 g hg))
  have h'' : twistedPoint (vertex q) d m (X₀ (atVertex q d g) (c*a' 0)) =
      twistedPoint (vertex q) d m (X₀ (atVertex q d g) c) := by rw [ha,mul_one]
  exact h''.symm.trans h'

def trim_fee (ho:q≠2) (hm:m≠0) (hl:m≠1) :=
  inertia_trim (m:=(m:ℚ_[q])) ho (place_ne_zero (vertex q) hm) (place_ne_one (vertex q) hl)

private theorem trim_payment (ho:q≠2) (hm:m≠0) (hl:m≠1)
    (hC:(trim_fee ho hm hl).choose ≤ C)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {i:AA→+*(PadicAlgCl q)} (hd:Branch q d P i)
    (φ:Geom m→+Geom (m:ℚ_[q])) (D:Γ ℚ_[q]→Geom m)
    (u:Geom (m:ℚ_[q])) (hu:(2:ℕ)^E • u=0)
    (hδ:∀g:Γ ℚ_[q],InQ P (atVertex q d g)→φ (D g)=act (m:ℚ_[q]) g u-u)
    (hD:∀g,(2:ℕ)^e • D g=0) :
    ∃t:Geom (m:ℚ_[q]),(2:ℕ)^e • t=0 ∧ ∀g:Γ ℚ_[q],InQ P (atVertex q d g)→
      φ ((2:ℕ)^C • D g)=act (m:ℚ_[q]) g t-t:=by
  have hlow (g:Γ ℚ_[q]) (hg:InQ P (atVertex q d g)):
      (2:ℕ)^e • (act (m:ℚ_[q]) g u-u)=0:=by
    rw [←hδ g hg,←map_nsmul,hD g,map_zero]
  obtain ⟨z,hz,hz'⟩:=(trim_fee ho hm hl).choose_spec d P i hd u hu hlow
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hC
  refine ⟨(2:ℕ)^j • z,by rw [smul_comm,hz,smul_zero],?_⟩
  intro g hg
  change _=actHom (m:ℚ_[q]) g ((2:ℕ)^j • z)-(2:ℕ)^j • z
  rw [map_nsmul φ,hδ g hg,map_nsmul,←smul_sub]
  change _=(2:ℕ)^j • (act (m:ℚ_[q]) g z-z)
  rw [hz' g hg,hj,add_comm _ j,pow_add,mul_smul]

theorem charge_difference (M:Dial J V) (ho:q≠2) (hm:m≠0) (hl:m≠1)
    (hC:(trim_fee ho hm hl).choose ≤ C)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (ha':a' 0=1) (hx:Thread H a b e X)
    (hxc:Thread H a b e ((2:ℕ)^C • X)) (T:V→+*R)
    (he:∀g∈H,∀v,X g v=(2:ℕ)^B • (X₁ g (T v)-X₀ g (T v)))
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {i:AA→+*(PadicAlgCl q)} (hd:Branch q d P i)
    (hv:∀g,atVertex q d g∈H)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (hc:∀c:R,Braid.cleared H b E (fun g j=>X₀ g (c*a' j)) 0 q d)
    (hf:∀c:R,Braid.cleared H b E (fun g j=>X₁ g (c*a' j)) 0 q d):
    paid (Braid.subPlace H q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d ((2:ℕ)^C • X)) {g|InQ P (atVertex q d g)}:=by
  refine basis_paid M ha (hxc.at_place (vertex q) d) (L:={g|InQ P (atVertex q d g)})
    (fun g _ hg=>h0 g hg) ?_
  intro v
  obtain ⟨u₀,hu₀,he₀⟩:=at_source (X₀:=X₀) d P hv h0 ha' (T v) (hc _)
  obtain ⟨u₁,hu₁,he₁⟩:=at_source (X₀:=X₁) d P hv h0 ha' (T v) (hf _)
  let u:Geom (m:ℚ_[q]):=(2:ℕ)^B • (u₁-u₀)
  have hu:(2:ℕ)^E • u=0:=by
    unfold u
    rw [smul_comm,smul_sub,hu₁,hu₀,sub_self,smul_zero]
  have hδ (g:Γ ℚ_[q]) (hg:InQ P (atVertex q d g)):
      twistedPoint (vertex q) d m (X (atVertex q d g) v)=act (m:ℚ_[q]) g u-u:=by
    rw [he _ (hv g),map_nsmul,map_sub,he₁ g hg,he₀ g hg]
    change _ = actHom (m:ℚ_[q]) g ((2:ℕ)^B • (u₁-u₀)) - (2:ℕ)^B • (u₁-u₀)
    rw [map_nsmul,map_sub,←smul_sub]
    congr 1
    change (actHom _ g u₁-u₁)-(actHom _ g u₀-u₀)=_
    abel
  obtain ⟨z,hz,hz'⟩:=trim_payment ho hm hl hC d P hd (twistedPoint (vertex q) d m)
    (fun g=>X (atVertex q d g) v) u hu hδ (fun g=>hx.apt _ (hv g) v)
  refine ⟨z,hz,fun g _ hg=>?_⟩
  have hh : ((2:ℕ)^C • X) (atVertex q d g) v=(2:ℕ)^C • X (atVertex q d g) v:=by
    rw [Pi.smul_apply,AddMonoidHom.nsmul_apply]
  exact (congrArg (twistedPoint (vertex q) d m) hh).trans (hz' _ hg)

def discount (m:ℚ) (hm:m≠0) (hl:m≠1) {S:Finset ℕ} (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S,(trim_fee (ne_of_gt (Braid.old_gt hS j)) hm hl).choose

theorem discount_pass (hm:m≠0) (hl:m≠1) {S:Finset ℕ} (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hq:q∈S) (ho:q≠2) :
    (trim_fee ho hm hl).choose ≤ discount m hm hl hS:=by
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  exact Finset.single_le_sum (f:=fun j:S=>(trim_fee (ne_of_gt (Braid.old_gt hS j)) hm hl).choose)
    (fun _ _=>Nat.zero_le _) (mem_univ (⟨q,hq⟩:S))

end
section Transfer
variable {χ:Quad ℚ} {m:ℚ} {e E B C n:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V R J:Type} [AddCommGroup I] [CommRing V]
    [CommRing R] [Algebra O V] [Fintype J] {a:I→V} {a':I→R} {b:GI→I}
    {X:GI→R→+Geom m} {Y:GI→V→+Geom m}

def reduceRow {K:Type} [Field K] [CharZero K] {m:K}
    (T:V→+*R) (X:Γ K→R→+Geom m) (g:Γ K):V→+Geom m :=
  (X g).comp T.toAddMonoidHom

theorem reduce_at (T:V→+*R) (X:GI→R→+Geom m) (g:GI) (x:V):
    reduceRow T X g x=X g (T x) := rfl

theorem Thread.reduce [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    (hx:Thread H a' b e X) : Thread H a b e (reduceRow T X) := by
  refine ⟨fun g hg x=>hx.apt g hg (T x),fun x=>hx.near (T x),?_⟩
  intro g hg f hf
  apply AddMonoidHom.ext
  intro v
  rw [reduce_at,hx.law _ hg _ hf,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
    step_at,step_at,reduce_at,reduce_at,map_mul T,ht]

theorem Thread.rescale (B:ℕ)
    (hx:Thread H a b e Y) : Thread H a b e (B • Y) := by
  refine ⟨fun g hg x=>?_,fun x g=>?_,?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,smul_comm,hx.apt _ hg,smul_zero]
  · filter_upwards [hx.near x g] with f hf
    rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,Pi.smul_apply,AddMonoidHom.nsmul_apply]
    exact congrArg (fun w=>B • w) hf
  intro g hg f hf
  apply AddMonoidHom.ext
  intro v
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hx.law _ hg _ hf,AddMonoidHom.add_apply,
    step_at,smul_add]
  exact congrArg (fun x=>B • Y g v+x) (map_nsmul (actHom m g) B _).symm

private lemma paid_reduce_all [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    {K:Type} [Field K] [CharZero K] {μ:K} {H:Subgroup (Γ K)} {b:Γ K→I}
    {L:Set (Γ K)} {X:Γ K→R→+Geom μ}
    (hx:paid H a' b e X L) :
    paid H a b e (reduceRow T X) L := by
  obtain ⟨x,hc,he⟩:=hx
  refine ⟨x.comp T.toAddMonoidHom,fun v=>hc (T v),?_⟩
  intro g hg hL
  apply AddMonoidHom.ext
  intro v
  change X g (T v)=_
  rw [he g hg hL]
  change act μ g (x (a' (b g)*T v))-x (T v)=act μ g (x (T (a (b g)*v)))-x (T v)
  rw [map_mul T,ht]

theorem paid_reduce [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    {d:GI} {L:Set (Γ ℚ_[q])}
    (hx:paid (Braid.subPlace H q d) a' (b ∘ atVertex q d) e (restrictAt (vertex q) d X) L):
    paid (Braid.subPlace H q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d (reduceRow T X)) L := by
  exact paid_reduce_all T ht hx

open ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo
open scoped ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
variable {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:Polynomial (Store n)} (T:V→+*AdjoinRoot p)
    {α:I→AdjoinRoot p} {F₂:cutField χ→+*k₂} {s v:Γ (cutField χ)→ℕ}
    {Z Z₀ Z₁:Tape (m:cutField χ) p} {S:Finset ℕ} {r:ℕ}

theorem old_strict (M:Dial J V) (hm:m≠0) (hl:m≠1) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:discount m hm hl hS ≤ C) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (ht:∀j,T (a j)=α j)
    (hph:∀g∈cutGroup χ,α (b g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))
    (hq:q∈S) (ho:q≠2)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {j:AA→+*(PadicAlgCl q)} (hd:Branch q d P j)
    (hv:∀g,atVertex q d g∈cutGroup χ)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (hc:∀c,Braid.cleared (cutGroup χ) b E (Braid.strand A i m α Z₀ c) 0 q d)
    (hf:∀c,Braid.cleared (cutGroup χ) b E (Braid.strand A i m α Z₁ c) 0 q d):
    paid (Braid.subPlace (cutGroup χ) q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d ((2:ℕ)^C • reduceRow T (weft A i m Z)))
      {g|InQ P (atVertex q d g)}:=by
  have ha₀:α 0=1:=by rw [←ht,ha.origin,map_one]
  have hw:=Thread.reduce T ht (weft_thread A he hx hph)
  refine charge_difference (X₀:=weft A i m Z₀) (X₁:=weft A i m Z₁)
    (B:=B) (E:=E) M ho hm hl ((discount_pass hm hl hS hq ho).trans hC)
    ha ha₀ hw (hw.rescale _) T ?_ d P hd hv h0 hc hf
  intro g _ x
  rw [reduce_at,weft_at,hxZ,Pi.smul_apply,AddMonoidHom.nsmul_apply,Pi.sub_apply,
    AddMonoidHom.sub_apply,map_nsmul,map_sub,weft_at,weft_at]

end Transfer

end ReciprocalSums.DescentCohomology.Weave
end

/-! The moving-place bound works for an arbitrary capped and locally
constant plus-row on the same quotient.  No Selmer restriction is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m:ℚ} {e n k r N C:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {u:Oˣ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem moving_thread (hn:3≤n) (hk:0<k) (e:ℕ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{X:GI→Q.space k→+Geom m}, Weave.Thread (cutGroup χ) a b e X→
    ∀d:GI, 1≤C→Weave.paid (subPlace (cutGroup χ) r d) a (b ∘ atVertex r d) e
       (Weave.restrictAt (vertex r) d ((2:ℕ)^C • X)) Set.univ:=by
  obtain ⟨w,hw⟩:=eventually_atTop.1 (Q.beam_price u hn hk e)
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb X hx d hc
  obtain ⟨hbeam,hpay⟩:=hw (height r) hh
  have hvtx:=moving_vertex hχ ho hd hg d
  have hlive:Hand (b ∘ atVertex r d):=hb.rotor_at hvtx
  have h₂:r≠2:=fun h=>ho (dvd_of_eq h)
  have hm':(m:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hm
  have hl':(m:ℚ_[r])≠1:=(map_ne_one_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hl
  have h₁ (y:Γ ℚ_[r]) (hy:atVertex r d y∈cutGroup χ):
      ((b ∘ atVertex r d) y).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n (atVertex r d y):=
    roll_first u n _ hy
  have h₀ (y:Γ ℚ_[r]) (z:cutGroup χ) (hy:atVertex r d y=z.val) (h:ψ z=1):
      ((b ∘ atVertex r d) y).2=0:=by
    change (roll θ r ψ u n (atVertex r d y)).2=0
    rw [roll_second u n _ z hy,h]
    rfl
  obtain ⟨bas⟩:=Q.register k
  let localX:Γ ℚ_[r]→Tangent (Q.space k) (m:ℚ_[r]) e:=fun f=>
    AddMonoidHom.mk' (fun x:Q.space k=>(⟨twistedPoint (vertex r) d m
      (X (atVertex r d f) x),by
      change (2:ℕ)^e • twistedPoint (vertex r) d m _=0
      rw [←map_nsmul,hx.apt _ (hvtx f),map_zero]⟩:Vect (m:ℚ_[r]) e))
      (fun x y=>Subtype.ext (by
        change twistedPoint (vertex r) d m (X _ (x+y))=
          twistedPoint (vertex r) d m _+twistedPoint (vertex r) d m _
        rw [map_add,map_add]))
  have hread (f:Γ ℚ_[r]) (x:Q.space k):(localX f x).val=
      twistedPoint (vertex r) d m (X (atVertex r d f) x):=rfl
  have hloc:Loc localX:=by
    intro g
    have hn (j):∀ᶠ f in 𝓝 g,
        X (atVertex r d f) (bas j)=X (atVertex r d g) (bas j):=
      (hx.near (bas j)).pre (atVertex r d).continuous g
    filter_upwards [eventually_all.mpr hn] with f hf
    apply ReciprocalSums.WeilPairing.FixedOdd.unique bas
    intro j
    apply Subtype.ext
    rw [hread,hread,hf]
  have hlaw:ReciprocalSums.DescentCohomology.OddBound.Law (rotary (m:ℚ_[r]) hbeam hlive) localX:=by
    intro g f
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change (localX (g*f) x).val=(localX g x).val+
      act (m:ℚ_[r]) g (localX f (a (b (atVertex r d g))*x)).val
    exact DFunLike.congr_fun ((hx.at_place (vertex r) d).law g (hvtx g) f (hvtx f)) x
  have hcost:=hpay hm' hl' h₂ (height_congr hr.out) d hθ hg hv ht hs hlive u
    (fun y hy=>Or.inl (h₁ y hy)) h₀ localX hlaw hloc
  obtain ⟨y,hy⟩:=hcost
  let z:Q.space k→+Geom (m:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(y v).val) (by
    intro v w
    rw [map_add]; rfl)
  obtain ⟨l,hlc⟩:=Nat.exists_eq_add_of_le hc
  let z':Q.space k→+Geom (m:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(2:ℕ)^l • z v)
    (fun v w=>by rw [map_add,smul_add])
  refine ⟨z',?_,?_⟩
  · intro v
    change (2:ℕ)^e • ((2:ℕ)^l • z v)=0
    rw [smul_comm,show (2:ℕ)^e • z v=0 from (y v).property,smul_zero]
  intro g hg _
  apply AddMonoidHom.ext
  intro v
  let φ : Geom m→+Geom (m:ℚ_[r]) := twistedPoint (vertex r) d m
  have hgy:(2:ℕ) • φ
      (X (atVertex r d g) v) =
      act (m:ℚ_[r]) g (z (a (b (atVertex r d g))*v))-z v:=by
    have ht':=congrArg (fun f:Tangent (Q.space k) (m:ℚ_[r]) e=>(f v).val) (hy g).symm
    simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,rotary_at] at ht'
    exact ht'
  change φ
      (((2:ℕ)^C • X) (atVertex r d g) v)=
    act (m:ℚ_[r]) g ((2:ℕ)^l • z (a (b (atVertex r d g))*v)) -
      ((2:ℕ)^l • z v)
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,hlc,add_comm 1 l,
    pow_add,pow_one,mul_smul,hgy,smul_sub]
  exact congrArg (fun t=>t-((2:ℕ)^l • z v))
    (map_nsmul (actHom (m:ℚ_[r]) g) ((2:ℕ)^l) _).symm


open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo

theorem moving_split (hn:3≤n) (hk:0<k) (e:ℕ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{X:GI→Q.space k→+Geom m}, Weave.Thread (cutGroup χ) a b e X→
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a→
    ∀{J:Type} [Fintype J] (M:Dial J (Q.space k))
      {Y:GI→Q.space k→+Geom m}, Weave.Thread (cutGroup χ) a (-b) e Y→
    ∀d:GI, 1≤C→ReciprocalSums.WeilPairing.Descent.Split (subPlace (cutGroup χ) r d) (2^e)
      (ReciprocalSums.EllipticCurves.Tower.Binary.Compass.localValue (vertex r) d
        (Weave.cup M hm hl e a b ((2:ℕ)^C • X) Y)):=by
  obtain ⟨w,hw⟩:=moving_thread Q (C:=C) hn hk e hχ hθ hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb X hx ha J hf M Y hy d hc
  rw [Weave.cup_at M hm hl (vertex r) d (place_ne_zero _ hm) (place_ne_one _ hl)]
  exact Weave.left_total M _ _ ha (hy.at_place (vertex r) d)
    (hw hh ho hd hg hv ht hs hb hx d hc)

end ReciprocalSums.DescentCohomology.Braid
end
