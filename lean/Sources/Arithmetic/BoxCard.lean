import AstraIdealFibre
import AstraLatticeBox

/-! A coarse polynomial cardinality bound for polylogarithmic ideal boxes.
The phase identity converts a sum of absolute values into one bilinear sum. -/
open Finset AstraBuchstab
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice

theorem box_card {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (M : ℕ) : (box (𝓞 K) M).card ≤ M^2 := by
  let U := box (𝓞 K) M
  have hm : ∀ a ∈ U, Ideal.absNorm a ∈ Icc 1 M := fun _ ha =>
    mem_Icc.mpr ⟨norm_pos (mem_box.mp ha).1,(mem_box.mp ha).2⟩
  have he : U.card = ∑ n ∈ Icc 1 M, (U.filter (fun a => Ideal.absNorm a = n)).card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))).symm
  rw [show (box (𝓞 K) M).card = U.card from rfl,he]
  calc
    _ ≤ ∑ _n ∈ Icc 1 M, M := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have hd : n.divisors ⊆ Icc 1 M := by
        intro d h
        have hd := (Nat.mem_divisors.mp h).1
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd h1,(Nat.le_of_dvd h1 hd).trans h2⟩
      refine (Fibre.quadratic_norm_fibre hK U (show n ≠ 0 by omega)).trans ?_
      exact (card_le_card hd).trans_eq (by simp)
    _ = _ := by simp [sq]

def rowPhase (z : ℂ) := (‖z‖:ℂ)/z

theorem rowPhase_mul (z : ℂ) : rowPhase z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · exact div_mul_cancel₀ _ hz

theorem rowPhase_bound (z : ℂ) : ‖rowPhase z‖ ≤ 1 := by
  rw [rowPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases hz : z = 0
  · simp [hz]
  · rw [div_self (norm_ne_zero_iff.mpr hz)]

theorem rowPhase_sum {ι : Type*} (U : Finset ι) (F : ι → ℂ) :
    ∑ i ∈ U, ‖F i‖ = ‖∑ i ∈ U, rowPhase (F i) * F i‖ := by
  simp only [rowPhase_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun i _ => norm_nonneg (F i))]

end AstraMean.Lattice
#check AstraMean.Lattice.box_card
#print axioms AstraMean.Lattice.box_card
#print axioms AstraMean.Lattice.rowPhase_bound
#print axioms AstraMean.Lattice.rowPhase_sum
