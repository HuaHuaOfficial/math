import ReciprocalSums.Frobenius.InertiaSigns
import ReciprocalSums.Frobenius.InertiaStabilizer
import ReciprocalSums.TateModule.TateArbitrary

/-! Combine the actual independent inertia and quartic switches
    with the actual J-matrix constraint. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction ReciprocalSums.EllipticCurves ReciprocalSums.TateModule
open scoped Classical Pointwise commutatorElement Topology
variable {d K : ℕ} {m ε : ℚ} {Δ w t : ZI} {σ : GI} {S : Finset ℕ}

theorem Signs.odd (h : Signs Δ w t S σ) (j : ℕ) : Signs Δ w t S (σ^(2*j+1)) :=
  ⟨(dyadicKernel _).pow_mem h.kernel _,odd_flip h.tame j,odd_flip h.ramified j,
   fun q hq x hx => odd_flip (h.flips q hq x hx) j⟩

theorem signs_avoiding (s : Sample K ε m) (h : Signs Δ w t S σ) :
    ∃ τ : GI, Signs Δ w t S τ ∧ (J_matrix s τ-1).det≠0 := by
  let H := base Δ ⊓ base t ⊓ base w
  have hd := finite_base Δ
  have ht := finite_base t
  have hw := finite_base w
  have : H.FiniteIndex := by unfold H;infer_instance
  obtain ⟨v,hv,_,he⟩ := move_at s H σ 0
  have hb : v.val ∈ ⁅base Δ,base Δ⁆ :=
    project_comm (show H ≤ base Δ from fun _ e => e.1.1) hv
  have hwt : v.val • t=t := v.property.1.2
  have hww : v.val • w=w := v.property.2
  refine ⟨σ*v.val,⟨(dyadicKernel _).mul_mem h.kernel (comm_le_kernel hb),
    by rw [mul_smul,hwt,h.tame],by rw [mul_smul,hww,h.ramified],?_⟩,he⟩
  intro q hq x hx
  have hh : v.val • x=x := comm_fix_root (x:=x) (L:=base Δ)
    (by rw [hx];exact fun a _ => i_nat a q) hb
  rw [mul_smul,hh,h.flips q hq x hx]

end ReciprocalSums.Frobenius
