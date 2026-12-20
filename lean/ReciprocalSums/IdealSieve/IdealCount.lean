import Mathlib

/-! Finite harmonic sums of ideals. We need linear growth in a geometric index,
    which follows directly from the ideal counting theorem. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField Filter
open scoped nonZeroDivisors Topology Classical
variable (K : Type*) [Field K] [NumberField K]

def ball (X : ℝ) : Finset (Ideal (𝓞 K)) :=
  (show {I : Ideal (𝓞 K) | I ≠ 0 ∧ (absNorm I : ℝ) ≤ X}.Finite by
    apply Set.Finite.subset (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊)
    exact fun I h ↦ Nat.le_floor h.2).toFinset

@[simp] theorem mem_ball {X : ℝ} {I : Ideal (𝓞 K)} :
    I ∈ ball K X ↔ I ≠ 0 ∧ (absNorm I : ℝ) ≤ X := Set.Finite.mem_toFinset _

theorem ball_mono {X Y : ℝ} (h : X ≤ Y) : ball K X ⊆ ball K Y :=
  fun _ hi ↦ (mem_ball K).mpr ⟨((mem_ball K).mp hi).1, ((mem_ball K).mp hi).2.trans h⟩

theorem ball_card (X : ℝ) :
    (ball K X).card = Nat.card {I : (Ideal (𝓞 K))⁰ //
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} := by
  let e : (ball K X) ≃ {I : (Ideal (𝓞 K))⁰ //
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} :=
    { toFun := fun I ↦ ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
        ((mem_ball K).mp I.2).1⟩, ((mem_ball K).mp I.2).2⟩
      invFun := fun I ↦ ⟨I.1.1, (mem_ball K).mpr
        ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.1.2, I.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e

theorem ball_limit :
    Tendsto (fun X : ℝ ↦ ((ball K X).card : ℝ) / X) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  simp_rw [ball_card]
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

def weight {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) : ℝ :=
  (absNorm I : ℝ)⁻¹

def mass (X : ℝ) : ℝ := ∑ I ∈ ball K X, weight I

variable {K}
theorem weight_nonneg (I : Ideal (𝓞 K)) : 0 ≤ weight I := by
  unfold weight
  positivity

theorem norm_pos {I : Ideal (𝓞 K)} (hI : I ≠ 0) : 0 < (absNorm I : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h))

theorem norm_le_of_dvd {I J : Ideal (𝓞 K)} (h : I ∣ J) (hJ : J ≠ 0) :
    (absNorm I : ℝ) ≤ (absNorm J : ℝ) :=
  Nat.cast_le.mpr (Nat.le_of_dvd (Nat.cast_pos.mp (norm_pos hJ))
    (map_dvd absNorm h))

theorem weight_mul (I J : Ideal (𝓞 K)) :
    weight (I * J) = weight I * weight J := by
  simp [weight, map_mul, mul_comm]

theorem weight_prime_le {P : Ideal (𝓞 K)} (hP : Prime P) :
    weight P ≤ 1 / 2 := by
  have hn : 0 < absNorm P := Nat.cast_pos.mp (norm_pos hP.ne_zero)
  have h1 : absNorm P ≠ 1 := fun h ↦ (Ideal.isPrime_of_prime hP).ne_top (absNorm_eq_one_iff.mp h)
  have h2 : (2 : ℝ) ≤ absNorm P := by exact_mod_cast (show 2 ≤ absNorm P by omega)
  rw [weight, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

end ReciprocalSums.Frobenius
