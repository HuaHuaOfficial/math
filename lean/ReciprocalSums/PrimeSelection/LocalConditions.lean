import ReciprocalSums.PrimeSelection.CrossPJoint
import ReciprocalSums.RayClassGroups.Saturated
import ReciprocalSums.Descent.Tame

/-! The same chosen cut supports the residual control on the whole
integral cover and every smaller set of odd Euler places.  The visible
character need not be changed on passing to a smaller set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.Frobenius (Tested)
open ReciprocalSums.OnePlace (Visible Reversed)
open ReciprocalSums.RayClassGroups (Saturated saturated_of_visible)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame)
open scoped Classical

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T : ℕ} [hp : Fact p.Prime] {s S : Finset ℕ}

theorem JointBase.tested (c : JointBase V τ T p χ S) :
    ∀q∈S, Tested p q := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := c.selected
  intro q hq
  obtain ⟨h,h₂,hl,-⟩ := hs q hq
  exact ⟨h,h₂,hl.ne⟩

theorem JointBase.sees_same (c : JointBase V τ T p χ S) (hs : s ⊆ S)
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} (hc : Reversed ψ) (ht : Function.Surjective ψ) :
    Visible (cutGroup χ) s ψ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := c.visible hc ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun q hq => h₆ q (hs hq)⟩

theorem JointBase.saturated (c : JointBase V τ T p χ S) :
    Saturated c.cut.cuts S :=
  saturated_of_visible c.cut.cuts hp.out c.cut.clean.residue c.above
    (fun q hq => ⟨(c.tested q hq).1,(c.tested q hq).2.1⟩) c.sees

theorem tame_raise (N : ℕ) {n : ℕ} (hn : n ≠ 0) : tame (N^n) = tame N := by
  unfold tame
  have h : (N^n).primeFactors = N.primeFactors := by
    ext q
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨hq,e,h⟩ => ⟨hq,hq.dvd_of_dvd_pow e,fun a =>
      h (by rw [a,zero_pow hn])⟩,fun ⟨hq,e,h⟩ => ⟨hq,dvd_pow e hn,pow_ne_zero n h⟩⟩
  rw [h]

end ReciprocalSums.CrossPrime.Triad
