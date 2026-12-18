import DotsCrossMFeed
import DotsCrossMTable
import DotsCrossPShift
import DotsPulseQuays

/-! Read the same coordinate table on the rational moving curve.
Use the witnessed permutation to reindex the finite sum before
evaluating the Galois action; no change in the choice of conductor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace DotsLift.CrossPrime.Triad.Pulse
open AstraSelmer (Γ ι Quad emb_zero)
open G5.AstraFrob (AA)
open DotsCurve.Center (cutField cutGroup)
open DotsCurve.Center.Receiver.CM (WithEis Fibre)
open DotsCurve.Center.Receiver.CM.Return.Landing (Model)
open DotsCurve.Center.Receiver.CM.AxisPair.Integral (pile)
open DotsCurve.Center.Receiver.CM.AxisPair.Angle (coord₂ both)
open G5.AstraOnePlace (Digit)
open AstraRay AstraQuadraticOrder NumberField
open DotsCT.Pass.Lens (Address)
open DotsCT.Braid (roll roll_value)
open scoped Classical nonZeroDivisors DotsCurve.Center.System

variable {N r q q₀ n a B₀:ℕ} [NeZero N] [Fact r.Prime] [Fact q₀.Prime] [Fact q.Prime]
  {α β:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
  {X:WithEis W r N q₀} {M:Model} {π₀:(𝓞 W)→+*ZMod N}
  {χ:Quad ℚ} {ιc:AA→+*ℂ} {z:ClassGroup (𝓞 W)→ℤ_[2]} {S:Finset ℕ}
  {D:∀n,Fibre X.S.e X.o n} {b₀ b₂ τ:Γ ℚ}
  {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic} {u:ℤ_[2]ˣ} {d:ℤ}
  {ψ:cutGroup χ→*Digit (AstraRay.height q)}
  {E:(((cutField χ).fixingSubgroup)→*Digit (AstraRay.height q))→Prop}
  {Y:ZMod (2^AstraRay.height q)→Geom (α:ℚ_[2]) (β:ℚ_[2])}
  {B:Address n (AstraRay.height q)→Geom (α:ℚ_[2]) (β:ℚ_[2])}
  {sm:RadicalFrame α β} {hs:DotsCT.LocalTwo.Splits χ}

private theorem rational_pile (sm:RadicalFrame α β) (e:ℕ) (P:Geom α β) :
    ∃Q:Geom α β,(2:ℕ)^e • Q=P := by
  induction e with
  | zero=> exact ⟨P,by rw [pow_zero,one_smul]⟩
  | succ e ih=>
    obtain ⟨Q,hQ⟩:=ih
    obtain ⟨R,hR⟩:=halve (emb_zero (sm.pos.trans sm.lt).ne') (emb_zero sm.pos.ne')
      ((ι ℚ).injective.ne sm.lt.ne') Q
    exact ⟨R,by rw [pow_succ,mul_smul,two_smul,hR,hQ]⟩

theorem Fed.actual
    (h:Fed sm hs b₀ q n X M ιc π₀ z D ((G5.AstraOnePlace.scale u.val).comp θ) E ψ Y B)
    (e:ℕ):
    ∃(x:(cutField χ).fixingSubgroup)
      (φ:(cutField χ).fixingSubgroup→*Digit (AstraRay.height q)),
    ExactTame (cutField χ).fixingSubgroup q x ∧ Signed q x φ ∧ E φ ∧
    (∀(g:(cutField χ).fixingSubgroup)(g':cutGroup χ),g.val=g'.val→φ g=ψ g') ∧
    ∃P Z:Address n (AstraRay.height q)→Geom α β,
      (∀j,(2:ℕ)^e • Z j=P j) ∧
      (∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+roll θ q ψ u n g)) ∧
      B=branchAt α β b₀ ∘ P:=by
  obtain ⟨x,φ,hx,hφ,hE,hf,P,R,L,a,_,T,_,_,hB⟩:=h
  let Y₀:=Angle.groupRow X.o X.πN ιc M R P L a z α β (D (n+1))
  choose Z hZ using fun j=>rational_pile sm e (Y₀ j)
  refine ⟨x,φ,hx,hφ,hE,hf,Y₀,Z,hZ,?_,hB⟩
  intro g hg j
  let g':cutGroup χ:=⟨g,hg⟩
  obtain ⟨σ,hσ⟩:=T.coord (n+1) (D (n+1)) g'
  rw [roll_value u n g hg]
  change move α β g' (Y₀ j)=_
  unfold Y₀ Angle.groupRow pile
  rw [map_sum]
  let b:=(G5.AstraOnePlace.scale u.val).comp θ
  conv_rhs => rw [←Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _=>?_
  have hi : coord₂ L a z (σ i) = coord₂ L a z i +
      Multiplicative.toAdd (both (n+1) b ψ g') := (hσ i).1
  rw [hi,add_left_inj]
  split_ifs
  · simp only [Angle.raised,one_smul]
    exact move_value M α β (hσ i).2
  exact map_zero _

#print axioms Fed.actual
end DotsLift.CrossPrime.Triad.Pulse
end
