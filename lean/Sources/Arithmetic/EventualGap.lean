import AstraLogScale
import AstraPhysicalGap

/-! A single threshold works simultaneously on all physical shells in the gap. -/
noncomputable section
namespace AstraMean.Lattice
open GP Filter

variable {R : Type} [CommRing R] (e : ZBasis R)

theorem eventual_gap (D : ℕ) {m q k : ℕ} (hm : 2 ≤ m) (hq : 0 < q) (hk : 4*q ≤ 2^k) :
    ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, (Real.log X)^m ≤ j → (j^2)^q*X ≤ X^q →
      0 < j ∧ j ≤ X ∧ Gap (directionRange e D j) (boxLength e j X) (parameter m X) k := by
  have hc : 0 < comparison e D := Nat.mul_pos (directionBound_pos e D) (Nat.succ_pos _)
  filter_upwards [log_eventually 1,parameter_log (show 0 < 4*(comparison e D:ℝ) by positivity) hm,
    parameter_pow_small m (4*q),eventually_ge_atTop ((directionBound e D ^2)^(2*q)),
    eventually_ge_atTop 1] with X h1 hl hs hA hx
  intro j hj hg
  have hz := parameter_pos h1 m
  have hj' : parameter m X ≤ j := Nat.ceil_le.mpr hj
  have hj0 := hz.trans_le hj'
  have hj2 : j ≤ j^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hj0 (by decide : 1 ≤ 2)
  have hX : j ≤ X := by
    apply (Nat.pow_le_pow_iff_left hq.ne').mp
    exact ((Nat.pow_le_pow_left hj2 q).trans (Nat.le_mul_of_pos_right _ hx)).trans hg
  exact ⟨hj0,hX,physical_gap e hq hk hz hj' hX hA hg hs hl⟩

end AstraMean.Lattice
#check AstraMean.Lattice.eventual_gap
#print axioms AstraMean.Lattice.eventual_gap
