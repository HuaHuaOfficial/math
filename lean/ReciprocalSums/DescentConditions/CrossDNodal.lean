import ReciprocalSums.DescentConditions.CrossDActual
import ReciprocalSums.DescentConditions.CrossDMark

/-! Exact same-sample end of the nodal calculation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer ReciprocalSums.CrossDyad ReciprocalSums.CrossDyad.Node
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])

namespace ReciprocalSums.CrossDyad
theorem Stiff.node {m:ℚ} (hm:Stiff (m:k)) {j:ℕ}
    (he:(1-(m:k)).valuation=(j:ℤ)+4) : Depth (m:C) j := by
  constructor
  · have hj : ‖1-(m:C)‖=‖1-(m:k)‖ := by
      rw [← PadicComplex.norm_extends' 2 (1-(m:k))]
      change ‖1-(m:C)‖=‖j₂ (1-(m:k))‖
      simp only [map_sub,map_one,map_ratCast]
    rw [U,norm_div,hj,Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hm.right.symm),he,
      show (16:C)=4^2 by norm_num,norm_pow,nfour]
    rw [show (j:ℤ)+4=((j+4:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,←inv_pow,pow_add]
    norm_num
    <;> ring
  intro i h
  exact hm.parity ((i:ℤ)+1) (by omega)
end ReciprocalSums.CrossDyad

namespace ReciprocalSums.CrossPrime.Triad.Packet
variable {α β:ℚ} (M:Packet α β)
include M

theorem node_depth : Depth ((β/α:ℚ):C) (M.e-8) := by
  have h := M.at_two
  apply Stiff.node (by push_cast; exact h.1)
  push_cast
  rw [h.2]
  have he:=M.data.elarge
  omega

theorem nodal {g:G} (hg:cyclo 2 g) {P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k)}
    (hp:∀σ∈inertia,ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P=P) :
    thin (β/α) (strike (M.e-8) g P) :=
  M.node_depth.small_strike hg hp

end ReciprocalSums.CrossPrime.Triad.Packet
