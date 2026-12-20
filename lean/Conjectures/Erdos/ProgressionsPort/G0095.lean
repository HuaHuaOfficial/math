import Conjectures.Erdos.ProgressionsPort.G0090
import Conjectures.Erdos.ProgressionsPort.G0091

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.NativeRoundedGraphEnergy
noncomputable section
namespace OAI

section

namespace Erdos3

theorem floor_four_difference_bound (c x₀ x₁ x₂ x₃ : ℝ) (z : ℤ)
    (h : |c + (x₁ + x₂ - x₀ - x₃) - z| ≤ 1) :
    |⌊c⌋ + (⌊x₁⌋ + ⌊x₂⌋ - ⌊x₀⌋ - ⌊x₃⌋) - z| ≤ 6 := by
  have hc := Int.floor_le c
  have hc' := Int.sub_one_lt_floor c
  have h₀ := Int.floor_le x₀
  have h₀' := Int.sub_one_lt_floor x₀
  have h₁ := Int.floor_le x₁
  have h₁' := Int.sub_one_lt_floor x₁
  have h₂ := Int.floor_le x₂
  have h₂' := Int.sub_one_lt_floor x₂
  have h₃ := Int.floor_le x₃
  have h₃' := Int.sub_one_lt_floor x₃
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hh : |((⌊c⌋ + (⌊x₁⌋ + ⌊x₂⌋ - ⌊x₀⌋ - ⌊x₃⌋) - z : ℤ) : ℝ)| ≤ 6 := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  exact_mod_cast hh

noncomputable def roundedCoefficient {I : Type*} (M l : ℕ) (a : I → ℝ) : I → ZMod M :=
  fun i => ((⌊(M : ℝ) * l * a i⌋ : ℤ) : ZMod M)

noncomputable def coefficientRoundingErrors {I : Type*} [Fintype I]
    (M l : ℕ) (c : I → ℝ) : Finset (I → ZMod M) := by
  classical
  exact (Fintype.piFinset (fun _ : I => Finset.Icc (-6 : ℤ) 6)).image
    (fun b i => (b i : ZMod M) - ((⌊(M : ℝ) * l * c i⌋ : ℤ) : ZMod M))

theorem coefficientRoundingErrors_card_le {I : Type*} [Fintype I]
    (M l : ℕ) (c : I → ℝ) :
    (coefficientRoundingErrors M l c).card ≤ 13 ^ Fintype.card I := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : I => Finset.Icc (-6 : ℤ) 6)).card := Finset.card_image_le
    _ = _ := by simp

theorem roundedCoefficient_four_mem {I : Type*} [Fintype I]
    (M l : ℕ) (c : I → ℝ) (a : Fin 4 → I → ℝ) (q : I → ℝ) {ε : ℝ}
    (hgrid : q ∈ realDenominatorGrid l)
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (herror : ‖c + (a 1 + a 2 - a 0 - a 3) - q‖ ≤ ε) :
    roundedCoefficient M l (a 1) + roundedCoefficient M l (a 2) -
      roundedCoefficient M l (a 0) - roundedCoefficient M l (a 3) ∈
        coefficientRoundingErrors M l c := by
  classical
  obtain ⟨z, hz⟩ := hgrid
  let k : ℝ := (M : ℝ) * l
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let b : I → ℤ := fun i => ⌊k * c i⌋ +
    (⌊k * a 1 i⌋ + ⌊k * a 2 i⌋ - ⌊k * a 0 i⌋ - ⌊k * a 3 i⌋) - (M : ℤ) * z i
  have hb (i : I) : b i ∈ Finset.Icc (-6 : ℤ) 6 := by
    have hi := (norm_le_pi_norm (c + (a 1 + a 2 - a 0 - a 3) - q) i).trans herror
    change ‖c i + (a 1 i + a 2 i - a 0 i - a 3 i) - q i‖ ≤ ε at hi
    rw [Real.norm_eq_abs] at hi
    have hz' : (z i : ℝ) = (l : ℝ) * q i := congrFun hz i
    have heq : k * (c i + (a 1 i + a 2 i - a 0 i - a 3 i) - q i) =
        k * c i + (k * a 1 i + k * a 2 i - k * a 0 i - k * a 3 i) -
          (M : ℝ) * z i := by
      rw [hz']
      dsimp only [k]
      ring
    have hh : |k * c i + (k * a 1 i + k * a 2 i - k * a 0 i - k * a 3 i) -
        (M : ℝ) * z i| ≤ 1 := by
      rw [← heq, abs_mul, abs_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left hi hk).trans hsmall
    have hf := floor_four_difference_bound (k * c i) (k * a 0 i) (k * a 1 i)
      (k * a 2 i) (k * a 3 i) ((M : ℤ) * z i)
      (by simpa only [Int.cast_mul, Int.cast_natCast] using hh)
    exact Finset.mem_Icc.mpr (abs_le.mp hf)
  apply Finset.mem_image.mpr
  refine ⟨b, Fintype.mem_piFinset.mpr hb, ?_⟩
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, roundedCoefficient, b, k, Int.cast_sub,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  ring

end Erdos3

end

section

namespace Erdos3

theorem exists_unrounded_scalar (M l : ℕ) [NeZero M] (hl : 0 < l)
    (a : ℝ) (u : ℤ) (h : ((⌊(M : ℝ) * l * a⌋ : ℤ) : ZMod M) = (u : ZMod M)) :
    ∃ k : ℤ, 0 ≤ a - (u : ℝ) / ((M : ℝ) * l) - (k : ℝ) / l ∧
      a - (u : ℝ) / ((M : ℝ) * l) - (k : ℝ) / l < 1 / ((M : ℝ) * l) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u ⌊(M : ℝ) * l * a⌋ M).mp h.symm
  have hkR : (⌊(M : ℝ) * l * a⌋ : ℝ) = (u : ℝ) + (M : ℝ) * k := by
    have he : (⌊(M : ℝ) * l * a⌋ : ℝ) - (u : ℝ) = (M : ℝ) * k := by exact_mod_cast hk
    linarith
  have heq : a - (u : ℝ) / ((M : ℝ) * l) - (k : ℝ) / l =
      ((M : ℝ) * l * a - ⌊(M : ℝ) * l * a⌋) / ((M : ℝ) * l) := by
    rw [hkR]
    field_simp
    ring
  refine ⟨k, ?_, ?_⟩
  · rw [heq]
    exact div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (by positivity)
  · rw [heq]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [Int.lt_floor_add_one ((M : ℝ) * l * a)]

theorem exists_unrounded_vector {I : Type*} [Fintype I]
    (M l : ℕ) [NeZero M] (hl : 0 < l) (a : I → ℝ) (u : I → ℤ)
    (h : roundedCoefficient M l a = fun i => (u i : ZMod M)) :
    ∃ q ∈ realDenominatorGrid l,
      ‖a - (fun i => (u i : ℝ) / ((M : ℝ) * l)) - q‖ ≤ 1 / ((M : ℝ) * l) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hi (i : I) := exists_unrounded_scalar M l hl (a i) (u i) (congrFun h i)
  choose k hk0 hk1 using hi
  let q : I → ℝ := fun i => (k i : ℝ) / l
  refine ⟨q, ?_, ?_⟩
  · refine ⟨k, ?_⟩
    funext i
    change (k i : ℝ) = (l : ℝ) * ((k i : ℝ) / l)
    field_simp
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / ((M : ℝ) * l))).mpr
    intro i
    change ‖a i - (u i : ℝ) / ((M : ℝ) * l) - (k i : ℝ) / l‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 i)]
    exact (hk1 i).le

end Erdos3

end

section

namespace Erdos3

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

theorem rounded_graph_energy (H : Finset G) (S : Finset (G × G × G))
    (a : G → I → ℝ) (c : I → ℝ) (M l : ℕ) [NeZero M] {ε : ℝ}
    (hH : ∀ t ∈ S, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H)
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (hnear : ∀ t ∈ S, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (t.2.1 - t.1) + a t.2.2 - a t.2.1 - a (t.2.2 - t.1)) - q‖ ≤ ε) :
    S.card ≤ 13 ^ Fintype.card I *
      Finset.addEnergy (additiveGraph H (fun h => roundedCoefficient M l (a h)))
        (additiveGraph H (fun h => roundedCoefficient M l (a h))) := by
  classical
  have h := graph_energy_of_few_quadruple_differences H S
    (fun h => roundedCoefficient M l (a h)) (coefficientRoundingErrors M l c) hH (by
      intro t ht
      obtain ⟨q, hq, herr⟩ := hnear t ht
      exact roundedCoefficient_four_mem M l c
        ![a t.2.1, a (t.2.1 - t.1), a t.2.2, a (t.2.2 - t.1)] q hq hsmall herr)
  exact h.trans (Nat.mul_le_mul_right _ (coefficientRoundingErrors_card_le M l c))

theorem rounded_graph_energy_density (H : Finset G) (S : Finset (G × G × G))
    (a : G → I → ℝ) (c : I → ℝ) (M l : ℕ) [NeZero M] {ε p : ℝ}
    (hH : ∀ t ∈ S, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H)
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (hnear : ∀ t ∈ S, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (t.2.1 - t.1) + a t.2.2 - a t.2.1 - a (t.2.2 - t.1)) - q‖ ≤ ε)
    (hdensity : Real.exp (-p) * (H.card : ℝ) ^ 3 ≤ S.card) :
    Real.exp (-(p + 13 * Fintype.card I)) * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H (fun h => roundedCoefficient M l (a h)))
        (additiveGraph H (fun h => roundedCoefficient M l (a h))) : ℝ) := by
  classical
  let E := Finset.addEnergy (additiveGraph H (fun h => roundedCoefficient M l (a h)))
    (additiveGraph H (fun h => roundedCoefficient M l (a h)))
  have hcard := rounded_graph_energy H S a c M l hH hsmall hnear
  have hcount : (13 : ℝ) ^ Fintype.card I ≤ Real.exp (13 * Fintype.card I) := by
    calc
      _ ≤ (Real.exp 13) ^ Fintype.card I :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (13 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlarge : Real.exp (-p) * (H.card : ℝ) ^ 3 ≤
      Real.exp (13 * Fintype.card I) * E := by
    apply hdensity.trans
    have hc := (Nat.cast_le (α := ℝ)).mpr hcard
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg E))
  calc
    _ = Real.exp (-(13 * Fintype.card I)) * (Real.exp (-p) * (H.card : ℝ) ^ 3) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(13 * Fintype.card I)) * (Real.exp (13 * Fintype.card I) * E) :=
      mul_le_mul_of_nonneg_left hlarge (Real.exp_nonneg _)
    _ = E := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Erdos3

end

section

namespace Erdos3

def coordinateDenominatorGrid {I : Type*} (l : I → ℕ) : Set (I → ℝ) :=
  {q | ∃ z : I → ℤ, ∀ i, (z i : ℝ) = (l i : ℝ) * q i}

noncomputable def variableRoundedCoefficient {I : Type*} (M l : I → ℕ)
    (a : I → ℝ) : ∀ i, ZMod (M i) :=
  fun i => ((⌊(M i : ℝ) * l i * a i⌋ : ℤ) : ZMod (M i))

noncomputable def variableRoundingErrors {I : Type*} [Fintype I]
    (M l : I → ℕ) (c : I → ℝ) : Finset (∀ i, ZMod (M i)) := by
  classical
  exact (Fintype.piFinset (fun _ : I => Finset.Icc (-6 : ℤ) 6)).image
    (fun b i => (b i : ZMod (M i)) - ((⌊(M i : ℝ) * l i * c i⌋ : ℤ) : ZMod (M i)))

theorem variableRoundingErrors_card_le {I : Type*} [Fintype I]
    (M l : I → ℕ) (c : I → ℝ) :
    (variableRoundingErrors M l c).card ≤ 13 ^ Fintype.card I := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : I => Finset.Icc (-6 : ℤ) 6)).card := Finset.card_image_le
    _ = _ := by simp

theorem variableRoundedCoefficient_four_mem {I : Type*} [Fintype I]
    (M l : I → ℕ) (c : I → ℝ) (a : Fin 4 → I → ℝ) (q ε : I → ℝ)
    (hgrid : q ∈ coordinateDenominatorGrid l)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (herror : ∀ i, |c i + (a 1 i + a 2 i - a 0 i - a 3 i) - q i| ≤ ε i) :
    variableRoundedCoefficient M l (a 1) + variableRoundedCoefficient M l (a 2) -
      variableRoundedCoefficient M l (a 0) - variableRoundedCoefficient M l (a 3) ∈
        variableRoundingErrors M l c := by
  classical
  obtain ⟨z, hz⟩ := hgrid
  let k : I → ℝ := fun i => (M i : ℝ) * l i
  let b : I → ℤ := fun i => ⌊k i * c i⌋ +
    (⌊k i * a 1 i⌋ + ⌊k i * a 2 i⌋ - ⌊k i * a 0 i⌋ - ⌊k i * a 3 i⌋) - (M i : ℤ) * z i
  have hb (i : I) : b i ∈ Finset.Icc (-6 : ℤ) 6 := by
    have hk : 0 ≤ k i := by dsimp [k]; positivity
    have heq : k i * (c i + (a 1 i + a 2 i - a 0 i - a 3 i) - q i) =
        k i * c i + (k i * a 1 i + k i * a 2 i - k i * a 0 i - k i * a 3 i) -
          (M i : ℝ) * z i := by
      rw [hz i]
      dsimp [k]
      ring
    have hh : |k i * c i + (k i * a 1 i + k i * a 2 i - k i * a 0 i - k i * a 3 i) -
        (M i : ℝ) * z i| ≤ 1 := by
      rw [← heq, abs_mul, abs_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left (herror i) hk).trans (hsmall i)
    have hf := floor_four_difference_bound (k i * c i) (k i * a 0 i) (k i * a 1 i)
      (k i * a 2 i) (k i * a 3 i) ((M i : ℤ) * z i)
      (by simpa only [Int.cast_mul, Int.cast_natCast] using hh)
    exact Finset.mem_Icc.mpr (abs_le.mp hf)
  apply Finset.mem_image.mpr
  refine ⟨b, Fintype.mem_piFinset.mpr hb, ?_⟩
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, variableRoundedCoefficient, b, k, Int.cast_sub,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem map_integer_coordinates {r : ℕ} {G : Type*} [AddCommGroup G]
    (Φ : (Fin r → ℤ) →+ G) (x : Fin r → ℤ) :
    Φ x = ∑ j, x j • Φ (Pi.single j 1) := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin r → ℤ) := by
    funext i
    simp [Pi.single_apply]
  calc
    Φ x = Φ (∑ j, x j • (Pi.single j 1 : Fin r → ℤ)) := congrArg Φ hx
    _ = _ := by simp only [map_sum, map_zsmul]

noncomputable def finiteCoefficientLift {I : Type*} {M : ℕ}
    (l : ℕ) (b : I → ZMod M) : I → ℝ :=
  fun i => ((b i).val : ℝ) / ((M : ℝ) * l)

theorem finiteCoefficientLift_mem_Ico {I : Type*} {M : ℕ} [NeZero M]
    (l : ℕ) (hl : 0 < l) (b : I → ZMod M) (i : I) :
    finiteCoefficientLift l b i ∈ Set.Ico (0 : ℝ) (1 / l) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · change ((b i).val : ℝ) / ((M : ℝ) * l) < 1 / l
    apply (div_lt_iff₀ (mul_pos hM hlR)).mpr
    have hv : ((b i).val : ℝ) < M := by exact_mod_cast (b i).val_lt
    have heq : (1 / (l : ℝ)) * ((M : ℝ) * l) = M := by field_simp
    rwa [heq]

theorem exists_unrounded_affine {I : Type*} [Fintype I] {M r : ℕ} [NeZero M]
    (l : ℕ) (hl : 0 < l) (b : I → ZMod M)
    (Φ : (Fin r → ℤ) →+ (I → ZMod M)) (x : Fin r → ℤ) (a : I → ℝ)
    (h : roundedCoefficient M l a = b + Φ x) :
    ∃ q ∈ realDenominatorGrid l,
      ‖a - (finiteCoefficientLift l b +
        ∑ j, (x j : ℝ) • finiteCoefficientLift l (Φ (Pi.single j 1))) - q‖ ≤
          1 / ((M : ℝ) * l) := by
  let u : I → ℤ := fun i => ((b i).val : ℤ) +
    ∑ j, x j * ((Φ (Pi.single j 1) i).val : ℤ)
  have hu : roundedCoefficient M l a = fun i => (u i : ZMod M) := by
    rw [h, map_integer_coordinates Φ x]
    funext i
    simp only [u, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have heq : (fun i => (u i : ℝ) / ((M : ℝ) * l)) =
      finiteCoefficientLift l b +
        ∑ j, (x j : ℝ) • finiteCoefficientLift l (Φ (Pi.single j 1)) := by
    funext i
    simp only [u, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      finiteCoefficientLift, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_div, Finset.sum_div, mul_div_assoc]
  obtain ⟨q, hq, herr⟩ := exists_unrounded_vector M l hl a u hu
  exact ⟨q, hq, heq ▸ herr⟩

end Erdos3

end

section

namespace Erdos3

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

theorem variable_graph_energy (H : Finset G) (S : Finset (G × G × G))
    (a : G → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hH : ∀ t ∈ S, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ S, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (t.2.1 - t.1) i + a t.2.2 i - a t.2.1 i - a (t.2.2 - t.1) i) - q i| ≤ ε i) :
    S.card ≤ 13 ^ Fintype.card I *
      Finset.addEnergy (additiveGraph H (fun h => variableRoundedCoefficient M l (a h)))
        (additiveGraph H (fun h => variableRoundedCoefficient M l (a h))) := by
  classical
  have h := graph_energy_of_few_quadruple_differences H S
    (fun h => variableRoundedCoefficient M l (a h)) (variableRoundingErrors M l c) hH (by
      intro t ht
      obtain ⟨q, hq, herr⟩ := hnear t ht
      exact variableRoundedCoefficient_four_mem M l c
        ![a t.2.1, a (t.2.1 - t.1), a t.2.2, a (t.2.2 - t.1)] q ε hq hsmall herr)
  exact h.trans (Nat.mul_le_mul_right _ (variableRoundingErrors_card_le M l c))

theorem variable_graph_energy_density (H : Finset G) (S : Finset (G × G × G))
    (a : G → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ) {p : ℝ}
    (hH : ∀ t ∈ S, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ S, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (t.2.1 - t.1) i + a t.2.2 i - a t.2.1 i - a (t.2.2 - t.1) i) - q i| ≤ ε i)
    (hdensity : Real.exp (-p) * (H.card : ℝ) ^ 3 ≤ S.card) :
    Real.exp (-(p + 13 * Fintype.card I)) * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H (fun h => variableRoundedCoefficient M l (a h)))
        (additiveGraph H (fun h => variableRoundedCoefficient M l (a h))) : ℝ) := by
  classical
  let E := Finset.addEnergy (additiveGraph H (fun h => variableRoundedCoefficient M l (a h)))
    (additiveGraph H (fun h => variableRoundedCoefficient M l (a h)))
  have hcard := variable_graph_energy H S a c M l ε hH hsmall hnear
  have hcount : (13 : ℝ) ^ Fintype.card I ≤ Real.exp (13 * Fintype.card I) := by
    calc
      _ ≤ (Real.exp 13) ^ Fintype.card I :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (13 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlarge : Real.exp (-p) * (H.card : ℝ) ^ 3 ≤
      Real.exp (13 * Fintype.card I) * E := by
    apply hdensity.trans
    have hc := (Nat.cast_le (α := ℝ)).mpr hcard
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg E))
  calc
    _ = Real.exp (-(13 * Fintype.card I)) * (Real.exp (-p) * (H.card : ℝ) ^ 3) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(13 * Fintype.card I)) * (Real.exp (13 * Fintype.card I) * E) :=
      mul_le_mul_of_nonneg_left hlarge (Real.exp_nonneg _)
    _ = E := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def variableCoefficientLift {I : Type*} {M : I → ℕ}
    (l : I → ℕ) (b : ∀ i, ZMod (M i)) : I → ℝ :=
  fun i => ((b i).val : ℝ) / ((M i : ℝ) * l i)

theorem variableCoefficientLift_mem_Ico {I : Type*} {M : I → ℕ} [∀ i, NeZero (M i)]
    (l : I → ℕ) (hl : ∀ i, 0 < l i) (b : ∀ i, ZMod (M i)) (i : I) :
    variableCoefficientLift l b i ∈ Set.Ico (0 : ℝ) (1 / l i) := by
  exact finiteCoefficientLift_mem_Ico (l i) (hl i) (fun _ : Unit => b i) ()

theorem exists_variable_unrounded_affine {I : Type*} {M : I → ℕ} {r : ℕ}
    [∀ i, NeZero (M i)] (l : I → ℕ) (hl : ∀ i, 0 < l i)
    (b : ∀ i, ZMod (M i)) (Φ : (Fin r → ℤ) →+ (∀ i, ZMod (M i)))
    (x : Fin r → ℤ) (a : I → ℝ) (h : variableRoundedCoefficient M l a = b + Φ x) :
    ∃ q ∈ coordinateDenominatorGrid l, ∀ i,
      |a i - (variableCoefficientLift l b +
        ∑ j, (x j : ℝ) • variableCoefficientLift l (Φ (Pi.single j 1))) i - q i| ≤
          1 / ((M i : ℝ) * l i) := by
  let u : I → ℤ := fun i => ((b i).val : ℤ) + ∑ j, x j * ((Φ (Pi.single j 1) i).val : ℤ)
  have hu : variableRoundedCoefficient M l a = fun i => (u i : ZMod (M i)) := by
    rw [h, map_integer_coordinates Φ x]
    funext i
    simp only [u, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have heq : (fun i => (u i : ℝ) / ((M i : ℝ) * l i)) = variableCoefficientLift l b +
      ∑ j, (x j : ℝ) • variableCoefficientLift l (Φ (Pi.single j 1)) := by
    funext i
    simp only [u, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      variableCoefficientLift, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_div, Finset.sum_div, mul_div_assoc]
  have hi (i : I) := exists_unrounded_scalar (M i) (l i) (hl i) (a i) (u i) (congrFun hu i)
  choose k hk0 hk1 using hi
  let q : I → ℝ := fun i => (k i : ℝ) / l i
  refine ⟨q, ⟨k, ?_⟩, ?_⟩
  · intro i
    have hlR : (0 : ℝ) < l i := by exact_mod_cast hl i
    dsimp [q]
    field_simp
  · intro i
    rw [← heq]
    change |a i - (u i : ℝ) / ((M i : ℝ) * l i) - (k i : ℝ) / l i| ≤ _
    rw [abs_of_nonneg (hk0 i)]
    exact (hk1 i).le

theorem exists_coordinate_rounding_moduli {I : Type*}
    (l : I → ℕ) (hl : ∀ i, 0 < l i) (ε : I → ℝ) (hε : ∀ i, 0 < ε i)
    (hsmall : ∀ i, 2 * (l i : ℝ) * ε i ≤ 1) :
    ∃ M : I → ℕ, (∀ i, 0 < M i) ∧ (∀ i, (M i : ℝ) * l i * ε i ≤ 1) ∧
      ∀ i, 1 / ((M i : ℝ) * l i) ≤ 2 * ε i := by
  have hi (i : I) := exists_rounding_modulus_with_recovery (l i) (hl i) (hε i) (hsmall i)
  choose M hM hscale herror using hi
  exact ⟨M, hM, hscale, herror⟩

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem rounded_coefficient_graph_energy {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : ℕ) [NeZero M] {ε : ℝ}
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
        a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤ ε) :
    Real.exp (-(P + 13 * Fintype.card I)) * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H (fun h => roundedCoefficient M l (a h)))
        (additiveGraph H (fun h => roundedCoefficient M l (a h))) : ℝ) := by
  apply rounded_graph_energy_density H D.quadruples a c M l _ hsmall _ _
  · intro t ht
    let J := R.interval ⟨t, D.subset ht⟩
    exact ⟨J.first_mem, J.second_mem, J.third_mem, J.fourth_mem⟩
  · intro t ht
    exact hnear t ht
  · have hcard : (H.card : ℝ) ≤ Fintype.card (ZMod N) := by
      exact_mod_cast Finset.card_le_univ H
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3)
      (Real.exp_nonneg _)).trans D.density

theorem exists_rounded_coefficient_graph_energy {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (l : ℕ) (hl : 0 < l) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 2 * (l : ℝ) * ε ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
        a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤ ε) :
    ∃ M : ℕ, 0 < M ∧ 1 / (2 * (l : ℝ) * ε) ≤ (M : ℝ) ∧
      Real.exp (-(P + 13 * Fintype.card I)) * (H.card : ℝ) ^ 3 ≤
        (Finset.addEnergy (additiveGraph H (fun h => roundedCoefficient M l (a h)))
          (additiveGraph H (fun h => roundedCoefficient M l (a h))) : ℝ) := by
  obtain ⟨M, hM, hlow, hscale⟩ := exists_rounding_modulus l hl hε hsmall
  let : NeZero M := ⟨hM.ne'⟩
  exact ⟨M, hM, hlow, D.rounded_coefficient_graph_energy a c M l hscale hnear⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeGraphSmallDifference
noncomputable section
namespace OAI

section

namespace Finset
open scoped _root_.Finset

variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

def addEnergy' (s t : Finset G) : ℚ≥0 :=
  #{x ∈ ((s ×ˢ s) ×ˢ t ×ˢ t) | x.1.1 + x.2.1 = x.1.2 + x.2.2} / Fintype.card G ^ 3

scoped[Combinatorics.Additive'] notation3:max "E[" s ", " t "]" => _root_.OAI.Finset.addEnergy' s t
scoped[Combinatorics.Additive'] notation3:max "E[" s "]" => _root_.OAI.Finset.addEnergy' s s

theorem addEnergy'_eq_div_energy (s t : Finset G) :
    addEnergy' s t = (_root_.Finset.addEnergy s t : ℚ≥0) / Fintype.card G ^ 3 := rfl

theorem cast_addEnergy' (s t : Finset G) :
    (addEnergy' s t : ℝ) = (_root_.Finset.addEnergy s t : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  rw [addEnergy'_eq_div_energy]
  simp

end Finset

end

section

namespace Erdos3.BSG

open _root_.Finset _root_.OAI.Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise translate Indicator
  Combinatorics.Additive'

local notation a " /ℚ " q => (q : ℚ≥0)⁻¹ • a

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Semifield K] [CharZero K] [StarRing K]

def dconv (f g : G → K) : G → K :=
  fun a => 𝔼 x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2

scoped[BSGConvolution] infixl:71 " ○ " => _root_.OAI.Erdos3.BSG.dconv

open scoped BSGConvolution

theorem dconv_eq_expect_add (f g : G → K) (a : G) :
    (f ○ g) a = 𝔼 t, f (a + t) * conj (g t) := by
  unfold dconv
  refine expect_nbij (fun x => x.2) (fun x _ => mem_univ _) ?_ ?_ fun b _ =>
    ⟨(a + b, b), mem_filter.mpr ⟨mem_univ _, add_sub_cancel_right _ _⟩, rfl⟩
  · intro x hx
    have heq : x.1 = a + x.2 := (sub_eq_iff_eq_add).mp (mem_filter.mp hx).2
    simp only [heq, Pi.conj_apply]
  · unfold Set.InjOn
    intro x hx y hy hxy
    apply Prod.ext
    · have hx' := (sub_eq_iff_eq_add).mp (mem_filter.mp hx).2
      have hy' := (sub_eq_iff_eq_add).mp (mem_filter.mp hy).2
      simp only [hx', hy', hxy]
    · exact hxy

theorem dconv_eq_expect_sub (f g : G → K) (a : G) :
    (f ○ g) a = 𝔼 t, f t * conj (g (t - a)) := by
  rw [dconv_eq_expect_add]
  symm
  refine Fintype.expect_equiv (Equiv.subRight a) _ _ fun t => ?_
  simp only [Equiv.subRight_apply]
  rw [add_comm a, sub_add_cancel]

theorem expect_dconv_mul (f g h : G → K) :
    𝔼 a, (f ○ g) a * h a = 𝔼 a, 𝔼 b, f a * conj (g b) * h (a - b) := by
  simp_rw [dconv_eq_expect_sub, expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => by simp

theorem expect_dconv (f g : G → K) :
    𝔼 a, (f ○ g) a = (𝔼 a, f a) * 𝔼 a, conj (g a) := by
  simpa only [Fintype.expect_mul_expect, Pi.one_apply, mul_one] using expect_dconv_mul f g 1

theorem dconv_indicator_one (f : G → K) (s : Finset G) :
    f ○ 𝟭_[s] = (∑ a ∈ s, τ (-a) f) /ℚ Fintype.card G := by
  ext
  simp [dconv_eq_expect_add, Set.indicator_apply, expect]

theorem indicator_one_dconv_indicator_one_eq_dens (s t : Finset G) (a : G) :
    (𝟭_[s, K] ○ 𝟭_[t]) a = (s ∩ (a +ᵥ t)).dens := by
  rw [← dens_vadd_finset (-a), inter_comm, vadd_finset_inter]
  simp [dconv_indicator_one, Set.indicator_apply, NNRat.smul_def, dens, div_eq_inv_mul,
    ← filter_mem_eq_inter, ← neg_vadd_mem_iff, sub_eq_add_neg]

theorem indicator_one_dconv_indicator_one_eq_addConvolution_div (s t : Finset G) (a : G) :
    (𝟭_[s, K] ○ 𝟭_[t]) a = s.addConvolution (-t) a / card G := by
  rw [indicator_one_dconv_indicator_one_eq_dens, dens, card_inter_vadd]
  simp

theorem expect_indicator_one_dconv_indicator_one (s t : Finset G) :
    𝔼 a, (𝟭_[(s : Set G), K] ○ 𝟭_[t]) a = s.dens * t.dens := by
  simp [expect_dconv, Set.conj_indicator_one_apply]
  simp [← Pi.one_def]

theorem expect_indicator_one_dconv_indicator_sq (s t : Finset G) :
    𝔼 x, (𝟭_[(s : Set G), K] ○ 𝟭_[t]) x ^ 2 = E[s, t] := by
  suffices
      ∑ x, #{yz ∈ s ×ˢ t | yz.1 - yz.2 = x} ^ 2 =
        #{x ∈ (s ×ˢ s) ×ˢ t ×ˢ t | x.1.1 + x.2.1 = x.1.2 + x.2.2} by
    simp only [expect, card_univ, indicator_one_dconv_indicator_one_eq_dens, dens, NNRat.cast_div,
      NNRat.cast_natCast, sq, div_mul_div_comm, ← sum_div, NNRat.smul_def, NNRat.cast_inv,
      addEnergy', NNRat.cast_pow, card_inter_vadd, ← card_sub_eq]
    field_simp
    norm_cast
  simp only [_root_.Finset.card_eq_sum_ones, sq, Finset.sum_mul_sum, sum_filter, sum_product, boole_mul,
    univ.sum_comm, Finset.sum_ite_eq, mem_univ, ite_true, sub_eq_sub_iff_add_eq_add]
  exact sum_comm

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open _root_.Finset _root_.OAI.Finset Function
open scoped ComplexConjugate BSGConvolution

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Semifield K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K] [StarOrderedRing K] {f g : G → K}

omit [IsStrictOrderedRing K] in
theorem dconv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f ○ g :=
  fun _ => expect_nonneg fun x _ => mul_nonneg (hf x.1) (star_nonneg_iff.mpr (hg x.2))

omit [IsStrictOrderedRing K] in
theorem dconv_apply_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) (a : G) : 0 ≤ (f ○ g) a :=
  dconv_nonneg hf hg a

theorem dconv_pos (hf : 0 < f) (hg : 0 < g) : 0 < f ○ g := by
  rw [Pi.lt_def] at hf hg ⊢
  obtain ⟨hf, a, ha⟩ := hf
  obtain ⟨hg, b, hb⟩ := hg
  change 0 < f a at ha
  change 0 < g b at hb
  refine ⟨dconv_nonneg hf hg, a - b, ?_⟩
  change 0 < (f ○ g) (a - b)
  rw [dconv_eq_expect_add]
  apply expect_pos' (fun x _ => mul_nonneg (hf (a - b + x)) (star_nonneg_iff.mpr (hg x)))
  refine ⟨b, mem_univ _, ?_⟩
  rw [sub_add_cancel]
  exact mul_pos ha (star_pos_iff.mpr hb)

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open _root_.Finset hiding card
open _root_.OAI.Finset
open Fintype
open scoped BigOperators Pointwise Combinatorics.Additive' Indicator BSGConvolution

section
variable {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (α × α)} {A B X : Finset α} {a b x : α}
  {K : ℝ}

omit [Fintype α] in
lemma oneOfPair_aux (hH : H ⊆ X ×ˢ X) : #{yz ∈ H | yz.1 = x} = #{c ∈ X | (x, c) ∈ H} := by
  refine card_nbij' Prod.snd (fun c ↦ (x, c)) ?_ (by simp [Set.MapsTo])
    (by grind [Set.LeftInvOn]) (by simp [Set.LeftInvOn])
  simpa +contextual [Set.MapsTo, eq_comm] using fun a b hab _ ↦ (mem_product.1 (hH hab)).2

noncomputable def oneOfPair (H : Finset (α × α)) (X : Finset α) : Finset α :=
  {x ∈ X | (3 / 4 : ℝ) * X.dens ≤ {c ∈ X | (x, c) ∈ H}.dens}

lemma oneOfPair_subset : oneOfPair H X ⊆ X := filter_subset ..

lemma mem_oneOfPair :
    x ∈ oneOfPair H X ↔ x ∈ X ∧ (3 / 4 : ℝ) * X.dens ≤ {c ∈ X | (x, c) ∈ H}.dens := mem_filter

lemma oneOfPair_bound_one :
    (∑ x ∈ X \ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α ≤ (3 / 4) * X.dens ^ 2 := calc
  _ ≤ (∑ _x ∈ X \ oneOfPair H X, 3 / 4 * X.dens : ℝ) / card α := by
    gcongr
    grind [oneOfPair]
  _ = (X \ oneOfPair H X).dens * (3 / 4 * X.dens) := by simp [dens]; ring
  _ ≤ X.dens * (3 / 4 * X.dens) := by grw [sdiff_subset]
  _ = _ := by ring

lemma oneOfPair_bound_two (hH : H ⊆ X ×ˢ X) (Hcard : (7 / 8 : ℝ) * X.dens ^ 2 ≤ H.dens) :
    (1 / 8 : ℝ) * X.dens ^ 2 ≤ X.dens * (oneOfPair H X).dens := calc
  _ ≤ H.dens - (3 / 4 : ℝ) * X.dens ^ 2 := by linarith
  _ ≤ H.dens - (∑ x ∈ X \ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    gcongr; exact oneOfPair_bound_one
  _ = H.dens - (∑ x ∈ X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α
    + (∑ x ∈ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    rw [sum_sdiff_eq_sub oneOfPair_subset, sub_add, sub_div]
  _ = (∑ x ∈ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    simp only [dens, Fintype.card_prod, Nat.cast_mul, NNRat.cast_div, NNRat.cast_natCast,
      NNRat.cast_mul, ← sum_div, div_div, add_eq_right, sub_eq_zero, ← oneOfPair_aux hH]
    norm_cast
    rw [← card_eq_sum_card_fiberwise fun x hx ↦ (mem_product.1 (hH hx)).1]
  _ ≤ (∑ _x ∈ oneOfPair H X, (X.dens : ℝ)) / card α := by gcongr with i; exact filter_subset ..
  _ = X.dens * (oneOfPair H X).dens := by simp [dens]; ring

lemma oneOfPair_bound (hH : H ⊆ X ×ˢ X) (hX : X.Nonempty)
    (Hcard : (7 / 8 : ℝ) * X.dens ^ 2 ≤ H.dens) (h : A.dens / (2 * K) ≤ X.dens) :
    A.dens / (2 ^ 4 * K : ℝ) ≤ (oneOfPair H X).dens := calc
    _ = (A.dens / (2 * K) : ℝ) / 8 := by ring
    _ ≤ (X.dens / 8 : ℝ) := by gcongr
    _ ≤ (oneOfPair H X).dens :=
      le_of_mul_le_mul_left ((oneOfPair_bound_two hH Hcard).trans_eq' (by ring)) <| by positivity

lemma quadruple_bound_c {a b : α} (ha : a ∈ oneOfPair H X) (hb : b ∈ oneOfPair H X) :
    (X.dens : ℝ) / 2 ≤ {c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.dens := by
  rw [mem_oneOfPair] at ha hb
  rw [filter_and, cast_dens_inter, ← filter_or]
  have : ({c ∈ X | (a, c) ∈ H ∨ (b, c) ∈ H}.dens : ℝ) ≤ X.dens := by grw [filter_subset]
  linarith [ha.2, hb.2, this]

end

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A B : Finset G} {x : G}

omit [Fintype G] in
lemma quadruple_bound_right {a b : G} (H : Finset (G × G)) (X : Finset G) (h : x = a - b) :
    (#({c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.sigma fun c ↦ ((B ×ˢ B) ×ˢ B ×ˢ B).filter
        fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) : ℝ)
      ≤ #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = a - b) := by
  rw [← h, Nat.cast_le]
  refine card_le_card_of_injOn Sigma.snd (by simp +contextual [Set.MapsTo, *]) ?_
  simp +contextual [Set.InjOn]
  aesop

variable {K : Type*} [Semifield K] [CharZero K] [StarRing K]

section lemma1

lemma claim_one : 𝔼 x : G, (𝟭_[A, K] ○ 𝟭_[B]) x * (A ∩ (x +ᵥ B)).dens = E[A, B] := by
  simp only [← expect_indicator_one_dconv_indicator_sq, ← indicator_one_dconv_indicator_one_eq_dens,
    sq]

lemma claim_two :
    (E[A, B]) ^ 2 / (A.dens * B.dens) ≤
      𝔼 x, (𝟭_[(A : Set G), ℝ] ○ 𝟭_[B]) x * (A ∩ (x +ᵥ B)).dens ^ 2 := by
  let f := fun x ↦ ((𝟭_[(A : Set G), ℝ] ○ 𝟭_[B]) x).sqrt
  have hf : ∀ x, f x ^ 2 = (𝟭_[A, ℝ] ○ 𝟭_[B]) x := by
    intro x
    rw [Real.sq_sqrt]
    exact dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg x
  have := expect_mul_sq_le_sq_mul_sq univ f (fun x ↦ f x * (A ∩ (x +ᵥ B)).dens)
  refine div_le_of_le_mul₀ (by positivity) ?_ ?_
  · refine expect_nonneg fun i _ ↦ ?_

    exact mul_nonneg (dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg _)
      (by positivity)
  simp only [← sq, ← mul_assoc, hf, expect_indicator_one_dconv_indicator_one, mul_pow, claim_one]
    at this
  grind

lemma claim_three {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ H).dens =
      (∑ ab ∈ H, 𝔼 x, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * (𝟭_[B] (ab.1 - x) * 𝟭_[B] (ab.2 - x)))
        / card G ^ 2 := by
  simp only [dens, Fintype.card_prod, Nat.cast_mul, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_mul, mul_div, Fintype.expect_eq_sum_div_card, ← sum_div]
  field_simp
  simp only [sum_comm (s := H), mul_sum, _root_.Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  congr! 1 with x
  rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  congr! 1 with ⟨a, b⟩ hab
  have : a ∈ A ∧ b ∈ A := by simpa using hH hab
  simp [this, Set.indicator_apply, ← neg_vadd_mem_iff, neg_add_eq_sub]
  grind

lemma claim_four (ab : G × G) :
    𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * (𝟭_[B] (ab.1 - x) * 𝟭_[B] (ab.2 - x)) ≤
      B.dens * (𝟭_[B] ○ 𝟭_[B]) (ab.1 - ab.2) := by
  obtain ⟨a, b⟩ := ab
  have (x : G) : (𝟭_[A, ℝ] ○ 𝟭_[B]) x ≤ B.dens := by
    simp only [dconv_eq_expect_add, Set.conj_indicator_one_apply, dens,
      Fintype.expect_eq_sum_div_card, NNRat.cast_div, NNRat.cast_natCast]
    gcongr
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    simp only [Set.indicator_apply, mul_boole, SetLike.mem_coe,
      ← sum_filter (· ∈ B), filter_mem_eq_inter, univ_inter]
    gcongr with i
    grind
  have : 𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * (𝟭_[B] ((a, b).1 - x) * 𝟭_[B] ((a, b).2 - x)) ≤
    B.dens * 𝔼 x : G, (𝟭_[B] ((a, b).1 - x) * 𝟭_[B] ((a, b).2 - x)) := by
    rw [mul_expect]
    gcongr with s hs
    · exact mul_nonneg Set.indicator_one_apply_nonneg Set.indicator_one_apply_nonneg
    · exact this _
  refine this.trans_eq ?_
  congr 1
  simp only [dconv_eq_expect_add]
  exact Fintype.expect_equiv (Equiv.subLeft b) _ _ <| by simp

lemma claim_five {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ H).dens ≤
      B.dens * (∑ ab ∈ H, (𝟭_[B] ○ 𝟭_[B]) (ab.1 - ab.2)) / card G ^ 2 := by
  rw [claim_three hH, mul_sum]; gcongr; exact claim_four _

noncomputable def choiceH (A B : Finset G) (c : ℝ) : Finset (G × G) :=
  {ab ∈ A ×ˢ A |
    (𝟭_[B, ℝ] ○ 𝟭_[B]) (ab.1 - ab.2) ≤ c / 2 * (E[A, B] ^ 2 / (A.dens ^ 3 * B.dens ^ 2))}

lemma choiceH_subset {c : ℝ} : choiceH A B c ⊆ A ×ˢ A := filter_subset ..

lemma claim_six (c : ℝ) (hc : 0 ≤ c) :
    𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens ≤
      c / 2 * (E[A, B] ^ 2 / (A.dens * B.dens)) := by
  have : ∑ ab ∈ choiceH A B c, (𝟭_[B] ○ 𝟭_[B]) (ab.1 - ab.2) ≤
      #(choiceH A B c) * (c / 2 * (E[A, B] ^ 2 / (A.dens ^ 3 * B.dens ^ 2))) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2
  replace : (∑ ab ∈ choiceH A B c, (𝟭_[B] ○ 𝟭_[B]) (ab.1 - ab.2)) / card G ^ 2 ≤
      (choiceH A B c).dens * (c / 2 * (E[A, B] ^ 2 / (A.dens ^ 3 * B.dens ^ 2))) := by
    grw [this, mul_div_right_comm]; simp [dens, sq]
  have hH : ((choiceH A B c).dens : ℝ) ≤ A.dens ^ 2 := by grw [choiceH_subset]; simp [sq]
  grw [claim_five choiceH_subset, ← mul_div, this, hH]
  field_simp
  rfl

lemma claim_seven {c : ℝ} (hc : 0 ≤ c) :
    𝔼 x : G,
      (𝟭_[A, ℝ] ○ 𝟭_[B]) x *
          ((c / 2) * (E[A, B] ^ 2 / (A.dens ^ 2 * B.dens ^ 2)) +
            ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens) ≤
      𝔼 x : G, (𝟭_[A, ℝ] ○ 𝟭_[B]) x * (c * (A ∩ (x +ᵥ B)).dens ^ 2) :=
  calc
    _ = (c / 2 * (E[A, B] ^ 2 / (A.dens * B.dens))) + 𝔼 x : G,
          (𝟭_[A, ℝ] ○ 𝟭_[B]) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens := by
        simp only [mul_add, expect_add_distrib, expect_indicator_one_dconv_indicator_one,
          ← expect_mul, ← mul_pow]
        field_simp
    _ ≤ _ := by
      grw [claim_six c hc, ← add_mul, add_halves]
      simp only [mul_left_comm _ c, ← mul_expect]
      gcongr
      exact claim_two

lemma claim_eight {c : ℝ} (hc : 0 ≤ c) (A B : Finset G) :
    ∃ x : G, ((c / 2) * (E[A, B] ^ 2 / (A.dens ^ 2 * B.dens ^ 2)) +
          ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens) ≤
      c * (A ∩ (x +ᵥ B)).dens ^ 2 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  by_contra!
  refine (claim_seven hc (A := A) (B := B)).not_gt <| expect_lt_expect (fun x _ ↦ ?_) ?_
  · grw [this x]
    exact dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg x
  have : 0 < 𝟭_[(A : Set G), ℝ] ○ 𝟭_[B] := by apply dconv_pos <;> simpa
  rw [Pi.lt_def] at this
  obtain ⟨-, i, hi : 0 < _⟩ := this
  exact ⟨i, by simp, mul_lt_mul_of_pos_left (this i) hi⟩

lemma lemma_one {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hE : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ E[A, B])
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x : G, ∃ X ⊆ A ∩ (x +ᵥ B), A.dens / (Real.sqrt 2 * K) ≤ X.dens ∧
      (1 - c) * X.dens ^ 2 ≤
      ((X ×ˢ X).filter fun ⟨a, b⟩ ↦ c / 2 * (K ^ 2)⁻¹ * A.dens ≤ (𝟭_[B] ○ 𝟭_[B]) (a - b)).dens := by
  obtain ⟨x, hx⟩ := claim_eight hc.le A B
  set X := A ∩ (x +ᵥ B)
  refine ⟨x, X, subset_rfl, ?_, ?_⟩
  · have : (2 : ℝ)⁻¹ * (E[A, B] / (A.dens * B.dens)) ^ 2 ≤ X.dens ^ 2 := by
      refine le_of_mul_le_mul_left (hx.trans' ?_) hc
      exact (le_add_of_nonneg_right <| NNRat.cast_nonneg _).trans_eq' (by ring)
    grw [← sq_le_sq₀ (by positivity) (by positivity), ← this, ← hE]

    field_simp
    norm_num
  rw [one_sub_mul, sub_le_comm]
  refine ((le_add_of_nonneg_left (by positivity)).trans hx).trans' ?_
  rw [sq, ← NNRat.cast_mul, ← dens_product, ← cast_dens_sdiff (filter_subset _ _), ← filter_not,
    ← filter_mem_eq_inter]
  gcongr ↑(dens ?_)
  rintro ⟨a, b⟩
  simp +contextual only [not_le, mem_product, mem_inter, and_imp, mem_filter, choiceH, and_self,
    true_and, X]
  rintro _ _ _ _ h
  grw [h, ← hE]
  apply le_of_eq
  field_simp [hA, hB, hK, le_div_iff₀, div_le_iff₀] at hE ⊢

lemma lemma_one' {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hE : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ E[A, B])
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x : G, ∃ X ⊆ A ∩ (x +ᵥ B), A.dens / (2 * K) ≤ X.dens ∧
      (1 - c) * X.dens ^ 2 ≤
      ((X ×ˢ X).filter fun ⟨a, b⟩ ↦ c / 2 * (K ^ 2)⁻¹ * A.dens ≤ (𝟭_[B] ○ 𝟭_[B]) (a - b)).dens := by
  obtain ⟨x, X, hX₁, hX₂, hX₃⟩ := lemma_one hc hK hE hA hB
  refine ⟨x, X, hX₁, hX₂.trans' ?_, hX₃⟩
  gcongr _ / (?_ * _)
  rw [Real.sqrt_le_iff]
  norm_num

end lemma1

section lemma2
variable {H : Finset (G × G)} {X : Finset G}

lemma quadruple_bound_other {a b c : G} {K : ℝ} {H : Finset (G × G)}
    (hac : (a, c) ∈ H) (hbc : (b, c) ∈ H)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ (𝟭_[B] ○ 𝟭_[B]) (x.1 - x.2)) :
    (A.dens / (2 ^ 4 * K ^ 2)) ^ 2 ≤ #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦
        a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 2 := by
  rw [filter_product (s := B ×ˢ B) (t := B ×ˢ B) (fun z ↦ z.1 - z.2 = a - c)
    (fun z ↦ z.1 - z.2 = b - c), card_product, sq, sq (card G : ℝ), Nat.cast_mul,
      mul_div_mul_comm]
  gcongr ?_ * ?_
  · grw [card_sub_eq, hH _ hac, indicator_one_dconv_indicator_one_eq_addConvolution_div]
  · grw [card_sub_eq, hH _ hbc, indicator_one_dconv_indicator_one_eq_addConvolution_div]

lemma quadruple_bound_left {a b : G} {K : ℝ} {H : Finset (G × G)}
    (ha : a ∈ oneOfPair H X) (hb : b ∈ oneOfPair H X)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ (𝟭_[B] ○ 𝟭_[B]) (x.1 - x.2)) :
    X.dens / 2 * (A.dens / (2 ^ 4 * K ^ 2)) ^ 2 ≤
      #({c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.sigma fun c ↦
      ((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦
        a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 3  :=
  calc
    _ ≤ (∑ c ∈ X with (a, c) ∈ H ∧ (b, c) ∈ H, ((A.dens / (2 ^ 4 * K ^ 2)) ^ 2 : ℝ))
      / card G := by
      grw [sum_const, quadruple_bound_c ha hb]
      apply le_of_eq
      simp [dens]
      ring
    _ ≤ (∑ c ∈ X with (a, c) ∈ H ∧ (b, c) ∈ H, #(((B ×ˢ B) ×ˢ B ×ˢ B).filter
        fun ((a₁, a₂), a₃, a₄) ↦ a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 2 : ℝ)
          / card G := by
      gcongr with i hi
      simp only [mem_filter] at hi
      convert quadruple_bound_other hi.2.1 hi.2.2 hH
    _ = _ := by rw [_root_.Finset.card_sigma, Nat.cast_sum, ← sum_div]; ring

lemma quadruple_bound {K : ℝ} {x : G} (hx : x ∈ oneOfPair H X - oneOfPair H X)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ (𝟭_[B] ○ 𝟭_[B]) (x.1 - x.2)) :
    (A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4) ≤
      #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
      card G ^ 3 := by
  rw [mem_sub] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  grw [← quadruple_bound_right H X rfl, ← quadruple_bound_left ha hb hH]
  apply le_of_eq
  ring

lemma big_quadruple_bound {K : ℝ}
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ (𝟭_[B] ○ 𝟭_[B]) (x.1 - x.2))
    (hX : A.dens / (2 * K) ≤ X.dens) :
    (oneOfPair H X - oneOfPair H X).dens * (A.dens ^ 3 / (2 ^ 10 * K ^ 5)) ≤ B.dens ^ 4 :=
  calc
    _ = (oneOfPair H X - oneOfPair H X).dens * ((A.dens ^ 2 * (A.dens / (2 * K)))
      / (2 ^ 9 * K ^ 4)) := by ring
    _ ≤ (oneOfPair H X - oneOfPair H X).dens * ((A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4)) := by
      gcongr
    _ = (∑ _x ∈ oneOfPair H X - oneOfPair H X, (A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4) : ℝ)
      / card G := by simp [dens]; ring
    _ ≤ (∑ x ∈ oneOfPair H X - oneOfPair H X,
          #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
            card G ^ 3 : ℝ)
      / card G := by gcongr (∑ _ ∈ _, ?_) / _ with x hx; exact quadruple_bound hx hH
    _ ≤ 𝔼 x, (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
          card G ^ 3 : ℝ) := by grw [Fintype.expect_eq_sum_div_card, ← subset_univ]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, ← sum_div]
      norm_cast
      rw [← card_eq_sum_card_fiberwise (by simp [Set.mapsTo_univ])]
      simp [dens]
      field_simp

lemma BSG_aux {K : ℝ} (hK : 0 < K) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ E[A, B]) :
    ∃ x : G, ∃ A' ⊆ A ∩ (x +ᵥ B), (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧
      (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * B.dens ^ 4 / A.dens ^ 3 := by
  obtain ⟨x, X, hX₁, hX₂, hX₃⟩ := lemma_one' (c := 1 / 8) (by norm_num) hK hAB hA hB
  set H : Finset (G × G) := (X ×ˢ X).filter
    fun ⟨a, b⟩ ↦ A.dens / (2 ^ 4 * K ^ 2) ≤ (𝟭_[B] ○ 𝟭_[B]) (a - b)
  have : (0 : ℝ) < X.dens := hX₂.trans_lt' (by positivity)
  refine ⟨x, oneOfPair H X, (filter_subset _ _).trans hX₁, ?_, ?_⟩
  · rw [← mul_inv, inv_mul_eq_div]
    refine oneOfPair_bound (filter_subset _ _) (by simpa using this) ?_ hX₂
    convert hX₃ using 2
    · norm_num
    · unfold H
      ring_nf
  have := big_quadruple_bound (H := H) (fun x hx ↦ (mem_filter.1 hx).2) hX₂
  rw [le_div_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at this
  grind

end lemma2

theorem balogSzemerediGowers {K : ℝ} (hK : 0 ≤ K) (hB : B.Nonempty)
    (hAB : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ E[A, B]) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧
      (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * B.dens ^ 4 / A.dens ^ 3 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hK := eq_or_lt_of_le hK
  · simp
  · grind [BSG_aux]

theorem BSG₂ {K : ℝ} (hK : 0 ≤ K) (hB : B.Nonempty)
    (hAB : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ E[A, B]) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧
      (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ B'.dens ∧
        (A' - B').dens ≤ 2 ^ 10 * K ^ 5 * B.dens ^ 4 / A.dens ^ 3 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact ⟨∅, by simp, ∅, by simp⟩
  obtain rfl | hK := eq_or_lt_of_le hK
  · exact ⟨∅, by simp, ∅, by simp⟩
  obtain ⟨x, A', hA, h⟩ := BSG_aux hK (by simpa [_root_.Finset.card_pos]) (by simpa [_root_.Finset.card_pos]) hAB
  refine ⟨A', hA.trans inter_subset_left, -x +ᵥ A', ?_, h.1, ?_, ?_⟩
  · grw [hA, inter_subset_right, neg_vadd_vadd]
  · simp_all
  · simpa [sub_eq_add_neg, add_vadd_comm] using h.2

theorem BSG_self {K : ℝ} (hK : 0 ≤ K) (hA : A.Nonempty) (hAK : K⁻¹ * A.dens ^ 3 ≤ E[A]) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧ (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * A.dens := by
  convert balogSzemerediGowers hK hA ?_ using 5 <;> grind

theorem BSG_self' {K : ℝ} (hK : 0 ≤ K) (hA : A.Nonempty) (hAK : K⁻¹ * A.dens ^ 3 ≤ E[A]) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧ (A' - A').dens ≤ 2 ^ 14 * K ^ 6 * A'.dens := by
  obtain ⟨A', hA', hAA', hAK'⟩ := BSG_self hK hA hAK
  refine ⟨A', hA', hAA', hAK'.trans ?_⟩
  calc
    _ = 2 ^ 14 * K ^ 6 * ((2 ^ 4)⁻¹ * K⁻¹ * A.dens) := ?_
    _ ≤ _ := by gcongr
  grind

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem density_mul_le_iff_card_mul_le (s t : Finset G) (c : ℝ) :
    c * (s.dens : ℝ) ≤ t.dens ↔ c * (s.card : ℝ) ≤ t.card := by
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := G))

omit [DecidableEq G] in
theorem density_le_mul_iff_card_le_mul (s t : Finset G) (c : ℝ) :
    (s.dens : ℝ) ≤ c * t.dens ↔ (s.card : ℝ) ≤ c * t.card := by
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := G))

theorem exists_large_subset_small_difference (A : Finset G) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 < K) (henergy : K⁻¹ * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * A.card ≤ (S.card : ℝ) ∧
      ((S - S).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * S.card := by
  have he : K⁻¹ * (A.dens : ℝ) ^ 3 ≤ (Finset.addEnergy' A A : ℝ) := by
    rw [Finset.cast_addEnergy']
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, div_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right henergy (by positivity)
  obtain ⟨S, hSA, hsize, hsmall⟩ := BSG_self' hK.le hA he
  have hsize' := (density_mul_le_iff_card_mul_le A S ((2 ^ 4 : ℝ)⁻¹ * K⁻¹)).mp
    (by simpa only [mul_assoc] using hsize)
  have hsmall' := (density_le_mul_iff_card_le_mul (S - S) S ((2 ^ 14 : ℝ) * K ^ 6)).mp
    (by simpa only [mul_assoc] using hsmall)
  have hpos : (0 : ℝ) < S.card :=
    (mul_pos (mul_pos (by positivity) (inv_pos.mpr hK))
      (by exact_mod_cast hA.card_pos)).trans_le hsize'
  exact ⟨S, hSA, Finset.card_pos.mp (by exact_mod_cast hpos), hsize', hsmall'⟩

end Erdos3.BSG

end

section

namespace Erdos3

open scoped Pointwise

variable {G V : Type*} [DecidableEq G] [DecidableEq V]

theorem mem_additiveGraph_iff (H : Finset G) (b : G → V) (x : G × V) :
    x ∈ additiveGraph H b ↔ x.1 ∈ H ∧ x.2 = b x.1 := by
  rw [additiveGraph, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨hh, rfl⟩
  · intro hx
    exact ⟨x.1, hx.1, Prod.ext rfl hx.2.symm⟩

theorem additiveGraph_image_fst (H : Finset G) (b : G → V) (S : Finset (G × V))
    (hS : S ⊆ additiveGraph H b) : additiveGraph (S.image Prod.fst) b = S := by
  ext x
  rw [mem_additiveGraph_iff]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    have hgy := (mem_additiveGraph_iff H b y).mp (hS hy)
    have hxy : x = y := Prod.ext hyx.symm (by rw [he, ← hyx, hgy.2])
    exact hxy.symm ▸ hy
  · intro hx
    exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, ((mem_additiveGraph_iff H b x).mp (hS hx)).2⟩

variable [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]

theorem exists_large_graph_subset_small_difference
    (H : Finset G) (hH : H.Nonempty) (b : G → V) {K : ℝ} (hK : 0 < K)
    (henergy : K⁻¹ * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H b) (additiveGraph H b) : ℝ)) :
    ∃ J ⊆ H, J.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card ≤ (J.card : ℝ) ∧
      ((additiveGraph J b - additiveGraph J b).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * J.card := by
  obtain ⟨S, hS, hSn, hsize, hdiff⟩ := BSG.exists_large_subset_small_difference
    (additiveGraph H b) (hH.image _) hK (by simpa only [additiveGraph_card] using henergy)
  let J := S.image Prod.fst
  have hgraph : additiveGraph J b = S := additiveGraph_image_fst H b S hS
  have hcard : S.card = J.card := by rw [← hgraph, additiveGraph_card]
  refine ⟨J, ?_, hSn.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ((mem_additiveGraph_iff H b y).mp (hS hy)).1
  · simpa only [additiveGraph_card, hcard] using hsize
  · rw [hgraph, ← hcard]
    exact hdiff

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem variable_coefficient_graph_energy {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    Real.exp (-(P + 13 * Fintype.card I)) * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H (fun h => variableRoundedCoefficient M l (a h)))
        (additiveGraph H (fun h => variableRoundedCoefficient M l (a h))) : ℝ) := by
  apply variable_graph_energy_density H D.quadruples a c M l ε _ hsmall _ _
  · intro t ht
    let J := R.interval ⟨t, D.subset ht⟩
    exact ⟨J.first_mem, J.second_mem, J.third_mem, J.fourth_mem⟩
  · intro t ht
    exact hnear t ht
  · have hcard : (H.card : ℝ) ≤ Fintype.card (ZMod N) := by
      exact_mod_cast Finset.card_le_univ H
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3)
      (Real.exp_nonneg _)).trans D.density

theorem variable_graph_small_difference {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    ∃ J ⊆ H, J.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card ≤ (J.card : ℝ) ∧
      ((additiveGraph J (fun h => variableRoundedCoefficient M l (a h)) -
        additiveGraph J (fun h => variableRoundedCoefficient M l (a h))).card : ℝ) ≤
          (2 ^ 14 : ℝ) * K ^ 6 * J.card := by
  intro K
  classical
  obtain ⟨t, ht⟩ := D.nonempty
  have hH : H.Nonempty := ⟨t.2.1, (R.interval ⟨t, D.subset ht⟩).first_mem⟩
  apply exists_large_graph_subset_small_difference H hH (fun h => variableRoundedCoefficient M l (a h))
    (Real.exp_pos _) _
  simpa only [Real.exp_neg] using D.variable_coefficient_graph_energy a c M l ε hsmall hnear

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem rounded_graph_small_difference {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : ℕ) [NeZero M] {ε : ℝ}
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
        a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤ ε) :
    let K := Real.exp (P + 13 * Fintype.card I)
    ∃ J ⊆ H, J.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card ≤ (J.card : ℝ) ∧
      ((additiveGraph J (fun h => roundedCoefficient M l (a h)) -
        additiveGraph J (fun h => roundedCoefficient M l (a h))).card : ℝ) ≤
          (2 ^ 14 : ℝ) * K ^ 6 * J.card := by
  intro K
  classical
  obtain ⟨t, ht⟩ := D.nonempty
  have hH : H.Nonempty := ⟨t.2.1, (R.interval ⟨t, D.subset ht⟩).first_mem⟩
  apply exists_large_graph_subset_small_difference H hH (fun h => roundedCoefficient M l (a h))
    (Real.exp_pos _) _
  simpa only [Real.exp_neg] using D.rounded_coefficient_graph_energy a c M l hsmall hnear

theorem exists_rounded_graph_small_difference {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (l : ℕ) (hl : 0 < l) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 2 * (l : ℝ) * ε ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
        a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤ ε) :
    let K := Real.exp (P + 13 * Fintype.card I)
    ∃ M : ℕ, 0 < M ∧ 1 / (2 * (l : ℝ) * ε) ≤ (M : ℝ) ∧
      ∃ J ⊆ H, J.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card ≤ (J.card : ℝ) ∧
        ((additiveGraph J (fun h => roundedCoefficient M l (a h)) -
          additiveGraph J (fun h => roundedCoefficient M l (a h))).card : ℝ) ≤
            (2 ^ 14 : ℝ) * K ^ 6 * J.card := by
  intro K
  obtain ⟨M, hM, hlow, hscale⟩ := exists_rounding_modulus l hl hε hsmall
  let : NeZero M := ⟨hM.ne'⟩
  exact ⟨M, hM, hlow, D.rounded_graph_small_difference a c M l hscale hnear⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedProbabilityGrid
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "grid" => allocatedGridAxis (I := I) U b S.value

noncomputable def allocatedGridAxisScale : {a // grid a} → ℝ≥0
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => basisAxisScale (b j) i

theorem allocatedGridAxisScale_bounds (a : {a // grid a}) :
    1 ≤ allocatedGridAxisScale B U b S a ∧
      allocatedGridAxisScale B U b S a ≤ (S.value : ℝ≥0) ^ (layerTailDegree m + 1) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · constructor
    · change (1 : ℝ≥0) ≤ (basisAxisScale (b j) i : ℝ≥0)
      exact_mod_cast Nat.succ_le_of_lt (basisAxisScale_pos (b j) i)
    · change (basisAxisScale (b j) i : ℝ≥0) ≤ _
      change basisAxisScale (b j) i ≤ S.value ^ (layerTailDegree m + 1) at ha
      exact_mod_cast ha

variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

noncomputable def allocatedGridNormalizedRows (z : AllocatedFrozenJetRows B U b S O) :
    ∀ a : {a // grid a}, O a.val.1 → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, ha⟩ => fun t => (z ⟨⟨j, .inr i⟩, ha⟩ t : ℝ) / basisAxisScale (b j) i

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

noncomputable def allocatedGridJetFactorInterpolation :
    ∀ a : {a // grid a}, (O a.val.1 → ℝ) → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => integerRowMassInterpolation (basisAxisScale (b j) i)
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v))
        (j.val + 1) (rows j)) (allocatedLayerIntegerPMFs B U b hR hσ S j i))

noncomputable def allocatedGridJetInterpolation (z : ∀ a : {a // grid a}, O a.val.1 → ℝ) : ℝ :=
  ∏ a, allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a (z a)

theorem allocatedGridJetFactorInterpolation_grid (z : AllocatedFrozenJetRows B U b S O)
    (a : {a // grid a}) :
    allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a
        (allocatedGridNormalizedRows B U b S z a) =
      (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1) *
        allocatedGridJetFactor B U b hR hσ S x u v rows a (z a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact integerRowMassInterpolation_grid (Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)) _ _

theorem allocatedGridJetInterpolation_grid (z : AllocatedFrozenJetRows B U b S O) :
    allocatedGridJetInterpolation B U b S hR hσ x u v rows (allocatedGridNormalizedRows B U b S z) =
      (∏ a : {a // grid a}, (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)) *
        allocatedGridJetDensity B U b hR hσ S x u v rows z := by
  simp only [allocatedGridJetInterpolation, allocatedGridJetFactorInterpolation_grid,
    Finset.prod_mul_distrib, allocatedGridJetDensity]

theorem allocatedGridJetFactorInterpolation_bounds (a : {a // grid a}) :
    (∀ z, 0 ≤ allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a z ∧
      allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a z ≤
        (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)) ∧
    LipschitzWith (Fintype.card (O a.val.1) * (2 * allocatedGridAxisScale B U b S a ^ 2) *
      allocatedGridAxisScale B U b S a ^ Fintype.card (O a.val.1))
      (allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact ⟨fun z => integerRowMassInterpolation_range (Nat.cast_nonneg _) _ z,
      integerRowMassInterpolation_lipschitz _
        (allocatedGridAxisScale_bounds B U b S ⟨⟨j, .inr i⟩, ha⟩).1 _⟩

theorem allocatedGridJetInterpolation_bounds (K : ℝ≥0) (D : ℕ) (hK : 1 ≤ K)
    (hscale : ∀ a : {a // grid a}, allocatedGridAxisScale B U b S a ≤ K)
    (hD : ∀ a : {a // grid a}, Fintype.card (O a.val.1) ≤ D) :
    (∀ z, 0 ≤ allocatedGridJetInterpolation B U b S hR hσ x u v rows z ∧
      allocatedGridJetInterpolation B U b S hR hσ x u v rows z ≤
        ((K : ℝ) ^ D) ^ Fintype.card {a // grid a}) ∧
    LipschitzWith (Fintype.card {a // grid a} * (D * (2 * K ^ 2) * K ^ D) *
      (K ^ D) ^ Fintype.card {a // grid a})
      (allocatedGridJetInterpolation B U b S hR hσ x u v rows) := by
  let f := fun a : {a // grid a} => allocatedGridJetFactorInterpolation B U b S hR hσ x u v rows a
  have hbounds := allocatedGridJetFactorInterpolation_bounds B U b S hR hσ x u v rows
  have hp (a : {a // grid a}) :
      allocatedGridAxisScale B U b S a ^ Fintype.card (O a.val.1) ≤ K ^ D := by
    exact (pow_le_pow_left' (hscale a) _).trans (pow_le_pow_right₀ hK (hD a))
  have hl (a : {a // grid a}) : LipschitzWith (D * (2 * K ^ 2) * K ^ D) (f a) := by
    apply (hbounds a).2.weaken
    apply mul_le_mul _ (hp a) (by positivity) (by positivity)
    exact mul_le_mul (Nat.cast_le.mpr (hD a))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hscale a) 2) (by positivity))
      (by positivity) (by positivity)
  have hcoord (a : {a // grid a}) :
      LipschitzWith (D * (2 * K ^ 2) * K ^ D)
        (fun z : ∀ a : {a // grid a}, O a.val.1 → ℝ => f a (z a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    exact ((hl a).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w a) (NNReal.coe_nonneg _))
  obtain ⟨hcap, hLip⟩ := bounded_lipschitz_real_prod _ (one_le_pow₀ hK) hcoord
    (fun a z => by
      rw [abs_of_nonneg ((hbounds a).1 (z a)).1]
      exact ((hbounds a).1 (z a)).2.trans (by exact_mod_cast hp a))
  refine ⟨fun z => ⟨Finset.prod_nonneg (fun a _ => ((hbounds a).1 (z a)).1), ?_⟩, hLip⟩
  exact (le_abs_self _).trans (by simpa only [NNReal.coe_pow, f, allocatedGridJetInterpolation] using hcap z)

theorem allocatedGridJetInterpolation_uniform_bounds :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    (∀ z, 0 ≤ allocatedGridJetInterpolation B U b S hR hσ x u v rows z ∧
      allocatedGridJetInterpolation B U b S hR hσ x u v rows z ≤
        ((K : ℝ) ^ D) ^ Fintype.card {a // grid a}) ∧
    LipschitzWith (Fintype.card {a // grid a} * (D * (2 * K ^ 2) * K ^ D) *
      (K ^ D) ^ Fintype.card {a // grid a})
      (allocatedGridJetInterpolation B U b S hR hσ x u v rows) := by
  apply allocatedGridJetInterpolation_bounds B U b S hR hσ x u v rows
  · exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt S.positive)
  · exact fun a => (allocatedGridAxisScale_bounds B U b S a).2
  · intro a
    apply Fintype.card_le_of_injective (fun t : O a.val.1 => (⟨a.val, t⟩ : Σ c : LayerSamplerAxis I n, O c.1))
    intro t w h
    exact eq_of_heq (Sigma.mk.inj h).2

theorem allocatedGridJetInterpolation_counting_mass :
    let scale := ∏ a : {a // grid a},
      (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)
    Integrable (fun z =>
      allocatedGridJetInterpolation B U b S hR hσ x u v rows (allocatedGridNormalizedRows B U b S z) / scale)
      (allocatedFrozenJetReference B U b S O) ∧
    (∫ z, allocatedGridJetInterpolation B U b S hR hσ x u v rows
      (allocatedGridNormalizedRows B U b S z) / scale ∂allocatedFrozenJetReference B U b S O) = 1 := by
  intro scale
  have hs : 0 < scale := Finset.prod_pos (fun a _ => pow_pos
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast (allocatedGridAxisScale_bounds B U b S a).1)) _)
  have he : (fun z => allocatedGridJetInterpolation B U b S hR hσ x u v rows
      (allocatedGridNormalizedRows B U b S z) / scale) =
      allocatedGridJetDensity B U b hR hσ S x u v rows := by
    funext z
    rw [allocatedGridJetInterpolation_grid]
    change scale * _ / scale = _
    field_simp [hs.ne']
  rw [he]
  exact allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

abbrev JetAmbientIndex {m : ℕ} (O J : Fin m → Type*) := Σ j, O j × J j

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def mixedJetAmbientPoint
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : JetAmbientIndex O J → ℝ :=
  fun a => normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
    (orthonormalMixedChart (o a.1) (mixedArrayRegroup _ _ _ (z a.1) a.2.1)) a.2.2

noncomputable def allocatedGridAmbientCoordinates (z : JetAmbientIndex O J → ℝ) :
    ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, O a.val.1 → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => fun t => (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, t, k⟩))).2 i

omit [∀ j, Fintype (O j)] in
theorem allocatedGridAmbientCoordinates_point
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    allocatedGridAmbientCoordinates B U b S o (mixedJetAmbientPoint U b o z) =
      allocatedGridNormalizedRows B U b S (fun a => coefficientJetAxisEquiv O I n z a.val) := by
  funext a t
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · change (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm ((EuclideanSpace.equiv (J j) ℝ)
        (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z j) t)))))).2 i = _
    rw [ContinuousLinearEquiv.symm_apply_apply, mixedRealCoordinates_integer]
    rfl

theorem allocatedGridAmbientCoordinates_lipschitz (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖) :
    LipschitzWith (∑ j, C j * Fintype.card (J j)) (allocatedGridAmbientCoordinates B U b S (O := O) o) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro a
  apply (dist_pi_le_iff (by positivity)).mpr
  intro t
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · have hrow := ((mixedRealCoordinates_lipschitz (euclideanSubspace (U j)) (b j) (o j) (hC j)).comp
        (euclideanFromCoordinates_lipschitz (D := J j))).dist_le_mul
          (fun k => z ⟨j, t, k⟩) (fun k => w ⟨j, t, k⟩)
    have hin : dist (fun k => z ⟨j, t, k⟩) (fun k => w ⟨j, t, k⟩) ≤ dist z w :=
      (dist_pi_le_iff dist_nonneg).mpr (fun k => dist_le_pi_dist z w ⟨j, t, k⟩)
    let pz := mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, t, k⟩))
    let pw := mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => w ⟨j, t, k⟩))
    have hout : dist (pz.2 i) (pw.2 i) ≤ dist pz pw :=
      (dist_le_pi_dist pz.2 pw.2 i).trans (le_max_right _ _)
    have hc : C j * Fintype.card (J j) ≤ ∑ j, C j * Fintype.card (J j) :=
      Finset.single_le_sum (f := fun k => C k * Fintype.card (J k))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    exact (hout.trans hrow).trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc) (dist_nonneg (x := z) (y := w))).trans'
        (mul_le_mul_of_nonneg_left hin (NNReal.coe_nonneg _)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value

noncomputable def allocatedNormalizedGridFactor :
    ∀ a : {a // grid a}, (O a.val.1 → ℝ) → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, ha⟩ => normalizedIntegerRowInterpolation (basisAxisScale (b j) i)
      (allocatedFrozenBlockPMF B U b hR hσ S u rows ⟨⟨j, .inr i⟩, ha⟩)

noncomputable def allocatedNormalizedGridInterpolation
    (z : ∀ a : {a // grid a}, O a.val.1 → ℝ) : ℝ :=
  ∏ a, allocatedNormalizedGridFactor B U b hR hσ S u rows a (z a)

theorem allocatedNormalizedGridFactor_bounds (a : {a // grid a}) :
    (∀ z, allocatedNormalizedGridFactor B U b hR hσ S u rows a z ∈ Set.Icc (0 : ℝ) 1) ∧
    LipschitzWith (Fintype.card (O a.val.1) * (2 * allocatedGridAxisScale B U b S a ^ 2))
      (allocatedNormalizedGridFactor B U b hR hσ S u rows a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact ⟨normalizedIntegerRowInterpolation_range (Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)) _,
      normalizedIntegerRowInterpolation_lipschitz _ (allocatedGridAxisScale_bounds B U b S ⟨⟨j, .inr i⟩, ha⟩).1 _⟩

theorem allocatedNormalizedGridInterpolation_bounds (K : ℝ≥0) (D : ℕ)
    (hscale : ∀ a : {a // grid a}, allocatedGridAxisScale B U b S a ≤ K)
    (hD : ∀ a : {a // grid a}, Fintype.card (O a.val.1) ≤ D) :
    (∀ z, allocatedNormalizedGridInterpolation B U b hR hσ S u rows z ∈ Set.Icc (0 : ℝ) 1) ∧
    LipschitzWith (Fintype.card {a // grid a} * (D * (2 * K ^ 2)))
      (allocatedNormalizedGridInterpolation B U b hR hσ S u rows) := by
  have hb := allocatedNormalizedGridFactor_bounds B U b hR hσ S u rows
  have hl (a : {a // grid a}) : LipschitzWith (D * (2 * K ^ 2))
      (allocatedNormalizedGridFactor B U b hR hσ S u rows a) := by
    apply (hb a).2.weaken
    exact mul_le_mul (Nat.cast_le.mpr (hD a))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hscale a) 2) (by positivity))
      (by positivity) (by positivity)
  have hc (a : {a // grid a}) : LipschitzWith (D * (2 * K ^ 2))
      (fun z : ∀ a : {a // grid a}, O a.val.1 → ℝ =>
        allocatedNormalizedGridFactor B U b hR hσ S u rows a (z a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    exact ((hl a).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w a) (NNReal.coe_nonneg _))
  obtain ⟨hbound, hLip⟩ := bounded_lipschitz_real_prod _ (B := 1) le_rfl hc
    (fun a z => by rw [abs_of_nonneg ((hb a).1 (z a)).1]; exact ((hb a).1 (z a)).2)
  refine ⟨fun z => ⟨Finset.prod_nonneg (fun a _ => ((hb a).1 (z a)).1), ?_⟩, ?_⟩
  · exact (le_abs_self _).trans (by
      simpa only [allocatedNormalizedGridInterpolation, NNReal.coe_one, one_pow] using hbound z)
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [allocatedNormalizedGridInterpolation, one_pow, mul_one] using hLip.dist_le_mul z w

theorem allocatedNormalizedGridInterpolation_grid
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (z : AllocatedFrozenJetRows B U b S O) :
    allocatedNormalizedGridInterpolation B U b hR hσ S u rows
        (allocatedGridNormalizedRows B U b S z) =
      allocatedGridJetDensity B U b hR hσ S x u v rows z := by
  rw [allocatedGridJetDensity_frozen_blocks B U b hR hσ S u rows x v z]
  unfold allocatedNormalizedGridInterpolation
  apply Finset.prod_congr rfl
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact normalizedIntegerRowInterpolation_grid (Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)) _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

noncomputable def allocatedProbabilityGridDensity (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, (p a (z a)).toReal

omit [∀ j, Fintype (O j)] in
theorem allocatedProbabilityGridDensity_nonneg (z : AllocatedFrozenJetRows B U b S O) :
    0 ≤ allocatedProbabilityGridDensity B U b S p z :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

private theorem independentGridRowMass {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, E i → ℝ)
    (h : ∀ i, Integrable (f i) (μ i) ∧ (∫ x, f i x ∂μ i) = 1) :
    Integrable (fun z => ∏ i, f i (z i)) (Measure.pi μ) ∧
    (∫ z, ∏ i, f i (z i) ∂Measure.pi μ) = 1 := by
  refine ⟨Integrable.fintype_prod_dep (fun i => (h i).1), ?_⟩
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun i _ => (h i).2)

theorem allocatedProbabilityGridDensity_mass :
    Integrable (allocatedProbabilityGridDensity B U b S p) (allocatedFrozenJetReference B U b S O) ∧
      (∫ z, allocatedProbabilityGridDensity B U b S p z ∂allocatedFrozenJetReference B U b S O) = 1 := by
  have hp (a : {a // grid a}) :
      Integrable (fun z => (p a z).toReal) (coefficientJetAxisReference O a.val) ∧
        (∫ z, (p a z).toReal ∂coefficientJetAxisReference O a.val) = 1 := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · let : Countable (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
        inferInstanceAs (Countable (O j → ℤ))
      let : MeasurableSingletonClass (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
        inferInstanceAs (MeasurableSingletonClass (O j → ℤ))
      exact ⟨pmf_real_integrable _, pmf_real_integral_count _⟩
  exact independentGridRowMass
    (E := fun a : {a // grid a} => CoefficientJetAxisRow O a.val)
    (fun a => coefficientJetAxisReference O a.val) (fun a x => (p a x).toReal) hp

noncomputable def allocatedProbabilityGridFactor :
    ∀ a : {a // grid a}, (O a.val.1 → ℝ) → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, ha⟩ => integerRowMassInterpolation (basisAxisScale (b j) i)
      (p ⟨⟨j, .inr i⟩, ha⟩)

noncomputable def allocatedProbabilityGridInterpolation (z : ∀ a : {a // grid a}, O a.val.1 → ℝ) : ℝ :=
  ∏ a, allocatedProbabilityGridFactor B U b S p a (z a)

theorem allocatedProbabilityGridFactor_grid (z : AllocatedFrozenJetRows B U b S O)
    (a : {a // grid a}) :
    allocatedProbabilityGridFactor B U b S p a
        (allocatedGridNormalizedRows B U b S z a) =
      (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1) *
        (p a (z a)).toReal := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact integerRowMassInterpolation_grid (Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)) _ _

theorem allocatedProbabilityGridInterpolation_grid (z : AllocatedFrozenJetRows B U b S O) :
    allocatedProbabilityGridInterpolation B U b S p (allocatedGridNormalizedRows B U b S z) =
      (∏ a : {a // grid a}, (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)) *
        allocatedProbabilityGridDensity B U b S p z := by
  simp only [allocatedProbabilityGridInterpolation, allocatedProbabilityGridFactor_grid,
    Finset.prod_mul_distrib, allocatedProbabilityGridDensity]

theorem allocatedProbabilityGridFactor_bounds (a : {a // grid a}) :
    (∀ z, 0 ≤ allocatedProbabilityGridFactor B U b S p a z ∧
      allocatedProbabilityGridFactor B U b S p a z ≤
        (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)) ∧
    LipschitzWith (Fintype.card (O a.val.1) * (2 * allocatedGridAxisScale B U b S a ^ 2) *
      allocatedGridAxisScale B U b S a ^ Fintype.card (O a.val.1))
      (allocatedProbabilityGridFactor B U b S p a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact ⟨fun z => integerRowMassInterpolation_range (Nat.cast_nonneg _) _ z,
      integerRowMassInterpolation_lipschitz _
        (allocatedGridAxisScale_bounds B U b S ⟨⟨j, .inr i⟩, ha⟩).1 _⟩

theorem allocatedProbabilityGridInterpolation_bounds (K : ℝ≥0) (D : ℕ) (hK : 1 ≤ K)
    (hscale : ∀ a : {a // grid a}, allocatedGridAxisScale B U b S a ≤ K)
    (hD : ∀ a : {a // grid a}, Fintype.card (O a.val.1) ≤ D) :
    (∀ z, 0 ≤ allocatedProbabilityGridInterpolation B U b S p z ∧
      allocatedProbabilityGridInterpolation B U b S p z ≤
        ((K : ℝ) ^ D) ^ Fintype.card {a // grid a}) ∧
    LipschitzWith (Fintype.card {a // grid a} * (D * (2 * K ^ 2) * K ^ D) *
      (K ^ D) ^ Fintype.card {a // grid a})
      (allocatedProbabilityGridInterpolation B U b S p) := by
  let f := fun a : {a // grid a} => allocatedProbabilityGridFactor B U b S p a
  have hbounds := allocatedProbabilityGridFactor_bounds B U b S p
  have hp (a : {a // grid a}) :
      allocatedGridAxisScale B U b S a ^ Fintype.card (O a.val.1) ≤ K ^ D := by
    exact (pow_le_pow_left' (hscale a) _).trans (pow_le_pow_right₀ hK (hD a))
  have hl (a : {a // grid a}) : LipschitzWith (D * (2 * K ^ 2) * K ^ D) (f a) := by
    apply (hbounds a).2.weaken
    apply mul_le_mul _ (hp a) (by positivity) (by positivity)
    exact mul_le_mul (Nat.cast_le.mpr (hD a))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hscale a) 2) (by positivity))
      (by positivity) (by positivity)
  have hcoord (a : {a // grid a}) :
      LipschitzWith (D * (2 * K ^ 2) * K ^ D)
        (fun z : ∀ a : {a // grid a}, O a.val.1 → ℝ => f a (z a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    exact ((hl a).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w a) (NNReal.coe_nonneg _))
  obtain ⟨hcap, hLip⟩ := bounded_lipschitz_real_prod _ (one_le_pow₀ hK) hcoord
    (fun a z => by
      rw [abs_of_nonneg ((hbounds a).1 (z a)).1]
      exact ((hbounds a).1 (z a)).2.trans (by exact_mod_cast hp a))
  refine ⟨fun z => ⟨Finset.prod_nonneg (fun a _ => ((hbounds a).1 (z a)).1), ?_⟩, hLip⟩
  exact (le_abs_self _).trans (by simpa only [NNReal.coe_pow, f, allocatedProbabilityGridInterpolation] using hcap z)

theorem allocatedProbabilityGridInterpolation_uniform_bounds :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    (∀ z, 0 ≤ allocatedProbabilityGridInterpolation B U b S p z ∧
      allocatedProbabilityGridInterpolation B U b S p z ≤
        ((K : ℝ) ^ D) ^ Fintype.card {a // grid a}) ∧
    LipschitzWith (Fintype.card {a // grid a} * (D * (2 * K ^ 2) * K ^ D) *
      (K ^ D) ^ Fintype.card {a // grid a})
      (allocatedProbabilityGridInterpolation B U b S p) := by
  apply allocatedProbabilityGridInterpolation_bounds B U b S p
  · exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt S.positive)
  · exact fun a => (allocatedGridAxisScale_bounds B U b S a).2
  · intro a
    apply Fintype.card_le_of_injective (fun t : O a.val.1 => (⟨a.val, t⟩ : Σ c : LayerSamplerAxis I n, O c.1))
    intro t w h
    exact eq_of_heq (Sigma.mk.inj h).2

theorem allocatedProbabilityGridInterpolation_counting_mass :
    let scale := ∏ a : {a // grid a},
      (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)
    Integrable (fun z =>
      allocatedProbabilityGridInterpolation B U b S p (allocatedGridNormalizedRows B U b S z) / scale)
      (allocatedFrozenJetReference B U b S O) ∧
    (∫ z, allocatedProbabilityGridInterpolation B U b S p
      (allocatedGridNormalizedRows B U b S z) / scale ∂allocatedFrozenJetReference B U b S O) = 1 := by
  intro scale
  have hs : 0 < scale := Finset.prod_pos (fun a _ => pow_pos
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast (allocatedGridAxisScale_bounds B U b S a).1)) _)
  have he : (fun z => allocatedProbabilityGridInterpolation B U b S p
      (allocatedGridNormalizedRows B U b S z) / scale) =
      allocatedProbabilityGridDensity B U b S p := by
    funext z
    rw [allocatedProbabilityGridInterpolation_grid]
    change scale * _ / scale = _
    field_simp [hs.ne']
  rw [he]
  exact allocatedProbabilityGridDensity_mass B U b S p

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.StandardJetFourier
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped Classical

theorem euclideanAmbientTorus_normalized {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) {n : ℕ}
    (b : Basis (Fin n) ℝ (euclideanSubspace U)ᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice (euclideanSubspace U))
    (x : euclideanSubspace U × (Fin n → ℤ)) (i : D) :
    subspaceAmbientTorus U (euclideanSubspaceTorusEquiv U
      (normalizedLatticeQuotient (euclideanSubspace U) b hb x)) i =
        (normalizedLatticePoint (euclideanSubspace U) b x i : UnitAddCircle) := by
  let u := normalizedLatticeRepresentative (euclideanSubspace U) b hb x
  have hu : QuotientAddGroup.mk' _ u = normalizedLatticeQuotient (euclideanSubspace U) b hb x :=
    normalizedLatticeRepresentative_mk (euclideanSubspace U) b hb x
  rw [← hu, euclideanSubspaceTorusEquiv_mk, subspaceAmbientTorus_mk, euclideanSubspaceArrayEquiv_apply]
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  obtain ⟨z, hz⟩ := (mem_standardEuclideanLattice D _).mp
    (normalizedLatticePoint_sub_mem_of_mk_eq (euclideanSubspace U) b hb u x hu) i
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨z, by simpa only [zsmul_eq_mul, mul_one, PiLp.sub_apply] using hz⟩

theorem normalizedCoveredChart_projection {D Q : Type*} [Fintype D] [Fintype Q]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) {n : ℕ} (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (bW : Basis Q ℤ (latticeSection (standardEuclideanLattice D) W))
    (d : ℕ) [NeZero d] (x : (W × (Fin n → ℤ)) × (Q → ZMod d)) :
    quotientIntegerCover (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d
      (normalizedCoveredChart W b hb bW d x) = normalizedLatticeQuotient W b hb x.1 := by
  let Γ := (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
  let e := coverKernelBasisEquiv Γ bW d (Nat.pos_of_ne_zero (NeZero.ne d))
  have hk : quotientIntegerCover Γ d (e x.2).val = 0 := (e x.2).property
  change quotientIntegerCover Γ d (normalizedCoverLift W b hb d x.1 + (e x.2).val) = _
  rw [map_add,
    normalizedCoverLift_projection W b hb d (Nat.pos_of_ne_zero (NeZero.ne d)), hk, add_zero]

namespace VectorPolynomial

variable {m : ℕ} {O J : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredJetAmbientTorus (d : ℕ) (y : EuclideanJetLayers U O) :
    JetAmbientIndex O J → UnitAddCircle := fun a =>
  subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
    (quotientIntegerCover (latticeSection (standardEuclideanLattice (J a.1))
      (euclideanSubspace (U a.1))).toAddSubgroup d (y a.1 a.2.1))) a.2.2

omit [∀ j, Fintype (O j)] in
theorem coveredJetAmbientTorus_continuous (d : ℕ) :
    Continuous (coveredJetAmbientTorus (O := O) U d) := by
  apply continuous_pi
  intro a
  exact (continuous_apply a.2.2).comp ((subspaceAmbientTorus_continuous (U a.1)).comp
    ((euclideanSubspaceTorusEquiv_continuous (U a.1)).comp
      ((quotientIntegerCover_continuous _ d).comp
        ((continuous_apply a.2.1).comp (continuous_apply a.1)))))

omit [∀ j, Fintype (O j)] in
theorem coveredJetAmbientTorus_chart
    {I Q : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (Q j)] {n : Fin m → ℕ}
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (z : MixedCoveredJetSource I O Q n d) :
    coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z) =
      fun a => (mixedJetAmbientPoint U b o z.1 a : UnitAddCircle) := by
  funext a
  change subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
    (quotientIntegerCover _ d (normalizedCoveredChart _ (b a.1) (hb a.1) (bW a.1) d
      (mixedCoveredJetCoordinates U o d z a.1 a.2.1)))) a.2.2 = _
  rw [normalizedCoveredChart_projection]
  exact euclideanAmbientTorus_normalized (U a.1) (b a.1) (hb a.1) _ a.2.2

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ}
variable {O J : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

omit [∀ j, Fintype (O j)] in
set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 620000 in
theorem coveredJetAmbientTorus_coefficient (d : ℕ) (x : CoefficientTorus (K := K) U)
    (j : Fin m) (o : O j) (i : J j) :
    coveredJetAmbientTorus U d (euclideanCoefficientJetMap U root D rows x) ⟨j, o, i⟩ =
      ∑ e : BoundedCoefficientExponent K (j.val + 1),
        ((d : ℤ) * boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e) •
          coefficientAmbientTorus U x ⟨⟨j, e⟩, i⟩ := by
  change subspaceAmbientTorus (U j) (euclideanSubspaceTorusEquiv (U j)
    (d • euclideanCoefficientJetMap U root D rows x j o)) i = _
  rw [euclideanCoefficientJetMap_apply, map_nsmul, map_sum, map_nsmul, map_sum]
  simp only [map_zsmul, euclideanCoefficientEquiv_apply, AddEquiv.apply_symm_apply,
    Pi.smul_apply, Finset.sum_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change d • (boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e •
    coefficientAmbientTorus U x ⟨⟨j, e⟩, i⟩) = _
  rw [← natCast_zsmul, ← mul_smul]

noncomputable def jetAmbientCoefficientFrequency (d : ℕ)
    (frequency : JetAmbientIndex O J → ℤ) : ∀ j, (K →₀ ℕ) → J j → ℤ :=
  coefficientSlotFrequency (fun s i => ∑ o : O s.1,
    frequency ⟨s.1, o, i⟩ * ((d : ℤ) *
      boundedCoefficientJetMatrix root D (s.1.val + 1) (rows s.1) o s.2))

theorem jetAmbientCoefficientFrequency_character (d : ℕ)
    (frequency : JetAmbientIndex O J → ℤ) (x : CoefficientTorus (K := K) U) :
    (∏ a, CircleFourier.character
      (frequency a • coveredJetAmbientTorus U d (euclideanCoefficientJetMap U root D rows x) a)) =
      coefficientTorusCharacter U (jetAmbientCoefficientFrequency root D rows d frequency) x := by
  let f : CoefficientAmbientIndex K J → ℤ := fun a => ∑ o : O a.1.1,
    frequency ⟨a.1.1, o, a.2⟩ * ((d : ℤ) *
      boundedCoefficientJetMatrix root D (a.1.1.val + 1) (rows a.1.1) o a.1.2)
  change _ = coefficientTorusCharacter U (coefficientSlotFrequency (fun s i => f ⟨s, i⟩)) x
  rw [← coefficientAmbientTorus_character U f x]
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_prod_type]
  simp only [f, coveredJetAmbientTorus_coefficient, Finset.smul_sum, ← mul_smul,
    CircleFourier.character_fintype_sum, Finset.sum_smul]
  let t := fun (o : O j) (i : J j) (e : BoundedCoefficientExponent K (j.val + 1)) =>
    CircleFourier.character ((frequency ⟨j, o, i⟩ *
      ((d : ℤ) * boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e)) •
        coefficientAmbientTorus U x ⟨⟨j, e⟩, i⟩)
  change (∏ o, ∏ i, ∏ e, t o i e) = ∏ e, ∏ i, ∏ o, t o i e
  calc
    _ = ∏ o, ∏ e, ∏ i, t o i e :=
      Finset.prod_congr rfl (fun _ _ => Finset.prod_comm)
    _ = ∏ e, ∏ o, ∏ i, t o i e := Finset.prod_comm
    _ = _ := Finset.prod_congr rfl (fun _ _ => Finset.prod_comm)

omit [Fintype α] [∀ j, Fintype (J j)] in
theorem jetAmbientCoefficientFrequency_bound (d : ℕ)
    (frequency : JetAmbientIndex O J → ℤ) {C M : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a, |(frequency a : ℝ)| ≤ C)
    (hD : ∀ j o e, |(boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e : ℝ)| ≤ M)
    (j : Fin m) (e : K →₀ ℕ) (he : e.degree ≤ j.val + 1) (i : J j) :
    |(jetAmbientCoefficientFrequency root D rows d frequency j e i : ℝ)| ≤
      Fintype.card (O j) * (C * ((d : ℝ) * M)) := by
  change |(coefficientSlotFrequency _ j e i : ℝ)| ≤ _
  rw [coefficientSlotFrequency, dite_eq_left he, Int.cast_sum]
  calc
    _ ≤ ∑ o : O j, |((frequency ⟨j, o, i⟩ * ((d : ℤ) *
      boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o ⟨e, he⟩) : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _o : O j, C * ((d : ℝ) * M) := by
      apply Finset.sum_le_sum
      intro o _
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      exact mul_le_mul (hf _) (mul_le_mul_of_nonneg_left (hD j o _) (Nat.cast_nonneg d))
        (mul_nonneg (Nat.cast_nonneg d) (abs_nonneg _)) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)

noncomputable def rowSiteAmbientTorus (s : Finset α) (z : JetAmbientIndex rowTypes J → UnitAddCircle) :
    JetAmbientIndex single J → UnitAddCircle :=
  fun a => ∑ t : rowTypes a.1, rowRestrictedSiteMatrix (rowSets a.1) s t • z ⟨a.1, t, a.2.2⟩

omit [Fintype α] in
theorem rowSiteAmbientTorus_lipschitz (s : Finset α) :
    LipschitzWith (∑ j, ((rowSets j).card : ℝ≥0)) (rowSiteAmbientTorus (J := J) rowSets s) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, t, k⟩
  have hterm (u : rowTypes j) :
      dist (rowRestrictedSiteMatrix (rowSets j) s u • z ⟨j, u, k⟩)
        (rowRestrictedSiteMatrix (rowSets j) s u • w ⟨j, u, k⟩) ≤ dist z w := by
    simp only [rowRestrictedSiteMatrix, booleanReconstructionMatrix]
    split_ifs
    · simpa only [one_zsmul] using dist_le_pi_dist z w ⟨j, u, k⟩
    · simp only [zero_zsmul, dist_self]
      exact dist_nonneg
  have hc : ((rowSets j).card : ℝ≥0) ≤ ∑ j, ((rowSets j).card : ℝ≥0) :=
    Finset.single_le_sum (f := fun j => ((rowSets j).card : ℝ≥0)) (fun _ _ => zero_le) (Finset.mem_univ j)
  calc
    dist (rowSiteAmbientTorus rowSets s z ⟨j, t, k⟩) (rowSiteAmbientTorus rowSets s w ⟨j, t, k⟩) ≤
        ∑ _u : rowTypes j, dist z w := (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum (fun u _ => hterm u))
    _ = ((rowSets j).card : ℝ) * dist z w := by simp
    _ ≤ ((∑ j, ((rowSets j).card : ℝ≥0) : ℝ≥0) : ℝ) * dist z w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) dist_nonneg

omit [Fintype α] in
set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 560000 in
theorem coveredRowsSiteValue_ambient (U : ∀ j, Submodule ℝ (J j → ℝ))
    (d : ℕ) (y : EuclideanJetLayers U rowTypes) (s : Finset α) :
    coveredJetAmbientTorus U d (coveredRowsSiteValue rowSets U y s) =
      rowSiteAmbientTorus rowSets s (coveredJetAmbientTorus U d y) := by
  funext a
  simp only [coveredJetAmbientTorus, coveredRowsSiteValue, rowSiteAmbientTorus,
    map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical Matrix

theorem standardPhysicalSite_apply {q : ℕ} (s : Finset (Fin q)) (i : Fin q) :
    standardPhysicalSite s i = if i ∈ s then 1 else 0 := by
  simp [standardPhysicalSite, integerAffineCube, Matrix.one_apply]

theorem boundedSiteMatrix_standard {q h : ℕ} (s : Finset (Fin q))
    (e : BoundedCoefficientExponent (Fin q) h) :
    boundedSiteMatrix h standardPhysicalSite s e = if e.val.support ⊆ s then 1 else 0 := by
  change (∏ i ∈ e.val.support, standardPhysicalSite s i ^ e.val i) = _
  simp only [standardPhysicalSite_apply]
  by_cases hs : e.val.support ⊆ s
  · rw [ite_eq_left hs]
    exact Finset.prod_eq_one (fun i hi => by rw [ite_eq_left (hs hi), one_pow])
  · rw [ite_eq_right hs]
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp hs
    exact Finset.prod_eq_zero hi (by rw [ite_eq_right his, zero_pow (Finsupp.mem_support_iff.mp hi)])

theorem boundedCoefficientJetMatrix_standard {q h : ℕ} {O : Type*}
    (rows : O → Finset (Fin q)) (o : O) (e : BoundedCoefficientExponent (Fin q) h) :
    boundedCoefficientJetMatrix (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ) h rows o e =
      if rows o = e.val.support then 1 else 0 := by
  rw [← booleanJetExtractionMatrix_mul_boundedSite]
  change (booleanJetExtractionMatrix rows *ᵥ (fun s => boundedSiteMatrix h standardPhysicalSite s e)) o = _
  rw [booleanJetExtractionMatrix_mulVec]
  simp only [boundedSiteMatrix_standard]
  exact booleanCoefficient_monomial e.val.support (rows o)

theorem coefficientExponent_support_card_le {K : Type*} (e : K →₀ ℕ) :
    e.support.card ≤ e.degree := by
  calc
    _ = ∑ _i ∈ e.support, 1 := by simp
    _ ≤ ∑ i ∈ e.support, e i := Finset.sum_le_sum
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    _ = _ := rfl

noncomputable def standardJetFrequency {m q : ℕ} {J : Fin m → Type*}
    (d : ℕ) (frequency : JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → ℤ) :
    ∀ j, (Fin q →₀ ℕ) → J j → ℤ :=
  jetAmbientCoefficientFrequency (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) d frequency

theorem standardJetFrequency_apply {m q : ℕ} {J : Fin m → Type*}
    (d : ℕ) (frequency : JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → ℤ)
    (j : Fin m) (e : Fin q →₀ ℕ) (he : e.degree ≤ j.val + 1) (i : J j) :
    standardJetFrequency d frequency j e i =
      frequency ⟨j, ⟨e.support, (coefficientExponent_support_card_le e).trans he⟩, i⟩ * (d : ℤ) := by
  unfold standardJetFrequency jetAmbientCoefficientFrequency
  rw [coefficientSlotFrequency, dite_eq_left he]
  simp only [boundedCoefficientJetMatrix_standard]
  let s : BoundedBooleanJet (Fin q) (j.val + 1) :=
    ⟨e.support, (coefficientExponent_support_card_le e).trans he⟩
  rw [Finset.sum_eq_single s]
  · simp [s]
  · intro b _ hbs
    have hb : b.val ≠ e.support := fun h => hbs (Subtype.ext h)
    simp [hb]
  · simp

theorem standardJetFrequency_bound {m q : ℕ} {J : Fin m → Type*}
    (d : ℕ) (frequency : JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → ℤ)
    {C : ℝ} (hf : ∀ a, |(frequency a : ℝ)| ≤ C)
    (j : Fin m) (e : Fin q →₀ ℕ) (he : e.degree ≤ j.val + 1) (i : J j) :
    |(standardJetFrequency d frequency j e i : ℝ)| ≤ C * d := by
  rw [standardJetFrequency_apply d frequency j e he i, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  exact mul_le_mul_of_nonneg_right (hf _) (Nat.cast_nonneg d)

theorem standardJetFrequency_character {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (frequency : JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → ℤ)
    (x : CoefficientTorus (K := Fin q) U) :
    (∏ a, CircleFourier.character
      (frequency a • coveredJetAmbientTorus U d (standardPhysicalJetMap U x) a)) =
      coefficientTorusCharacter U (standardJetFrequency d frequency) x :=
  jetAmbientCoefficientFrequency_character U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) d frequency x

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalSingleSiteAmbient
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) [NeZero d]
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 560000 in
theorem physicalSingleSiteValue_ambient (w : X → ℝ) :
    coveredJetAmbientTorus U d (physicalSingleSiteValue U d p hm w) =
      fun a : JetAmbientIndex (fun _ : Fin m => Unit) J =>
        ((eval w (p a.1)) a.2.2 : UnitAddCircle) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  funext a
  rcases a with ⟨j, t, i⟩
  cases t
  change subspaceAmbientTorus (U j) (euclideanSubspaceTorusEquiv (U j)
    (d • (euclideanSubspaceTorusEquiv (U j)).symm
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
        (fun _ => (d : ℝ)⁻¹ • eval w (restrictCoefficients (U j) (p j) (hm j)))))) i = _
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  change subspaceAmbientTorus (U j) (quotientIntegerCover _ d
    (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
      (fun _ => (d : ℝ)⁻¹ • eval w (restrictCoefficients (U j) (p j) (hm j))))) i = _
  rw [quotientIntegerCover_mk, subspaceAmbientTorus_mk]
  simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hd, one_smul]
  rw [eval_restrictCoefficients]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalFactorCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
variable {X : Type*} {m : ℕ} {J : Fin m → Type*}

noncomputable def physicalMaskedFactorInput (period : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ) :
    (JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle) :=
  ((fun a => (eval t (p a.1) a.2.2 : UnitAddCircle)),
    (fun a => ((eval t (p a.1) a.2 / period : ℝ) : UnitAddCircle)))

noncomputable def physicalGridFactorInput (period : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ) :
    (Σ j, J j) → UnitAddCircle :=
  fun a => ((eval t (p a.1) a.2 / period : ℝ) : UnitAddCircle)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MeasureDegreeZeroTwistTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical NNReal

structure NormalizedPolynomialTwist (X : Type*) [Fintype X]
    (Y : Type*) [Fintype Y] (periodCap coverCap : ℝ) (L : ℝ≥0) where
  modulus : ℕ
  modulus_pos : 0 < modulus
  modulus_bound : (modulus : ℝ) ≤ periodCap
  cover : ℕ
  cover_pos : 0 < cover
  cover_bound : (cover : ℝ) ≤ coverCap
  mask : (X → ZMod modulus) → ℂ
  mask_bound : ∀ z, ‖mask z‖ ≤ 1
  smooth : (X → ℝ) × (Y → UnitAddCircle) → ℂ
  smooth_bound : ∀ z, ‖smooth z‖ ≤ 1
  smooth_lipschitz : LipschitzWith L smooth

namespace NormalizedPolynomialTwist
variable {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def eval (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) : ℂ :=
  W.mask (fun i => (u i : ZMod W.modulus)) *
    W.smooth (fun i => (u i : ℝ) / N i, physicalGridFactorInput W.cover p (fun i => (u i : ℝ)))

theorem norm_eval_le (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    ‖W.eval N p u‖ ≤ 1 := by
  unfold eval
  rw [norm_mul]
  exact (mul_le_mul (W.mask_bound _) (W.smooth_bound _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

noncomputable def mono {Y : Type*} [Fintype Y]
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    {periodCap' coverCap' : ℝ} {L' : ℝ≥0}
    (hp : periodCap ≤ periodCap') (hc : coverCap ≤ coverCap') (hL : L ≤ L') :
    NormalizedPolynomialTwist X Y periodCap' coverCap' L' :=
  { W with
    modulus_bound := W.modulus_bound.trans hp
    cover_bound := W.cover_bound.trans hc
    smooth_lipschitz := W.smooth_lipschitz.weaken hL }

@[simp] theorem eval_mono (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    {periodCap' coverCap' : ℝ} {L' : ℝ≥0}
    (hp : periodCap ≤ periodCap') (hc : coverCap ≤ coverCap') (hL : L ≤ L')
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.mono hp hc hL).eval N p u = W.eval N p u := rfl

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped NNReal Classical

variable {X : Type*} {m : ℕ} {J : Fin m → Type*}

theorem physicalGridFactorInput_subtractConstant (period : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ) (t : X → ℝ) :
    physicalGridFactorInput period (fun j => subtractConstant (c j) (p j)) t =
      physicalGridFactorInput period p t -
        (fun a : Σ j, J j => ((c a.1 a.2 / period : ℝ) : UnitAddCircle)) := by
  funext a
  simp only [physicalGridFactorInput, eval_subtractConstant, Pi.sub_apply, sub_div,
    AddCircle.coe_sub]

namespace NormalizedPolynomialTwist

variable [Fintype X] [∀ j, Fintype (J j)]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def shiftConstant
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) :
    NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L :=
  { W with
    smooth := fun z => W.smooth (z.1, z.2 -
      (fun a : Σ j, J j => ((c a.1 a.2 / W.cover : ℝ) : UnitAddCircle)))
    smooth_bound := fun z => W.smooth_bound _
    smooth_lipschitz := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Prod.dist_eq, dist_sub_right] using W.smooth_lipschitz.dist_le_mul
        (x.1, x.2 - (fun a : Σ j, J j => ((c a.1 a.2 / W.cover : ℝ) : UnitAddCircle)))
        (y.1, y.2 - (fun a : Σ j, J j => ((c a.1 a.2 / W.cover : ℝ) : UnitAddCircle))) }

@[simp] theorem shiftConstant_modulus
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) : (W.shiftConstant c).modulus = W.modulus := rfl

@[simp] theorem shiftConstant_cover
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) : (W.shiftConstant c).cover = W.cover := rfl

@[simp] theorem shiftConstant_mask
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) : (W.shiftConstant c).mask = W.mask := rfl

@[simp] theorem eval_shiftConstant
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) (N : X → ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.shiftConstant c).eval N p u =
      W.eval N (fun j => subtractConstant (c j) (p j)) u := by
  simp only [eval, shiftConstant, physicalGridFactorInput_subtractConstant]
  rfl

end NormalizedPolynomialTwist

theorem twistedNativeSampleFunctions_subtractConstant_subset
    [Fintype X] [∀ j, Fintype (J j)] {Ω : Type*}
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) (budget : ℝ) :
    twistedNativeSampleFunctions w degree budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) t =>
        W.eval N (fun j => subtractConstant (c j) (p j)) (sample t)) ⊆
    twistedNativeSampleFunctions w degree budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) t =>
        W.eval N p (sample t)) := by
  rintro f (rfl | ⟨W, g, hg, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨W.shiftConstant c, g, hg, ?_⟩
    funext t
    simp only [NormalizedPolynomialTwist.eval_shiftConstant]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

theorem NativeSampleModel.exists_constant_of_degree_zero
    {σ Ω : Type*} {w : σ → ℕ} {p : ℝ} {sample : Ω → σ → ℤ} {f : Ω → ℂ}
    (F : NativeSampleModel w 0 p sample f) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x, f x = c := by
  let c := F.test.observable (QuotientGroup.mk (1 : F.model.RealGroup))
  refine ⟨c, (F.test.norm_le _).trans F.norm, ?_⟩
  intro x
  rw [F.eval, RationalFilteredNilmanifold.Niltest.eval_step_zero]

namespace VectorPolynomial.NormalizedPolynomialTwist

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def scaleMask
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    (c : ℂ) (hc : ‖c‖ ≤ 1) : NormalizedPolynomialTwist X Y periodCap coverCap L :=
  { W with
    mask := fun z => c * W.mask z
    mask_bound := fun z => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (W.mask_bound z) }

@[simp] theorem scaleMask_eval {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (N : X → ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.scaleMask c hc).eval N poly u = c * W.eval N poly u := by
  simp only [eval, scaleMask, mul_assoc]
  rfl

theorem absorb_degree_zero {Ω : Type*} {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (N : X → ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (budget : ℝ)
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    {g : Ω → ℂ} (G : NativeSampleModel w 0 budget sample g) :
    ∃ W' : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      ∀ u, star (W.eval N poly (sample u)) * g u = star (W'.eval N poly (sample u)) := by
  obtain ⟨c, hc, hg⟩ := G.exists_constant_of_degree_zero
  refine ⟨W.scaleMask (star c) (by simpa only [norm_star] using hc), ?_⟩
  intro u
  rw [scaleMask_eval, star_mul, star_star, hg u]

end VectorPolynomial.NormalizedPolynomialTwist

namespace VectorPolynomial

theorem twistedNativeSampleFunctions_degree_zero
    {X Ω : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (budget : ℝ) {f : Ω → ℂ}
    (hf : f ∈ twistedNativeSampleFunctions w 0 budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) u =>
        W.eval N poly (sample u))) :
    f = 0 ∨ ∃ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      f = fun u => star (W.eval N poly (sample u)) := by
  rcases hf with hzero | ⟨W, g, ⟨G⟩, hf⟩
  · exact Or.inl hzero
  · obtain ⟨W', hW'⟩ := W.absorb_degree_zero N poly sample w budget G
    exact Or.inr ⟨W', hf.trans (funext hW')⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal

theorem subtractConstant_neg_cancel {X R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (c : V) (p : VectorPolynomial X R V) :
    subtractConstant (-c) (subtractConstant c p) = p := by
  simp [subtractConstant, monomial, TensorProduct.tmul_neg]

namespace NormalizedPolynomialTwist

variable {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*}
variable [∀ j, Fintype (J j)] {periodCap coverCap : ℝ} {L : ℝ≥0}

@[simp] theorem eval_shiftConstant_neg_subtractConstant
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (c : ∀ j, J j → ℝ) (N : X → ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.shiftConstant (fun j => -c j)).eval N
      (fun j => subtractConstant (c j) (poly j)) u = W.eval N poly u := by
  rw [eval_shiftConstant]
  simp only [subtractConstant_neg_cancel]

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

theorem degreeZero_finiteLaw_model_atom_comparison
    {X Ω T : Type*} [Fintype X] [Fintype Ω] [Fintype T]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (budget : ℝ)
    (left : FiniteProbabilityWeights Ω) (right : FiniteProbabilityWeights T)
    (ψ : T → Ω) (a : Ω → ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hcompare : ∀ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      ‖left.complexMean (fun x => (a x : ℂ) * W.eval N poly (sample x)) -
        right.complexMean (fun t => W.eval N poly (sample (ψ t)))‖ ≤ η)
    {f : Ω → ℂ}
    (hf : f ∈ twistedNativeSampleFunctions w 0 budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) x =>
        W.eval N poly (sample x))) :
    ‖left.complexMean (fun x => (a x : ℂ) * f x) -
      right.complexMean (fun t => f (ψ t))‖ ≤ η := by
  rcases twistedNativeSampleFunctions_degree_zero N poly sample w budget hf with rfl | ⟨W, rfl⟩
  · simpa only [Pi.zero_apply, mul_zero, FiniteProbabilityWeights.complexMean,
      Finset.sum_const_zero, sub_zero, norm_zero] using hη
  · have hleft : left.complexMean (fun x => (a x : ℂ) * star (W.eval N poly (sample x))) =
        star (left.complexMean (fun x => (a x : ℂ) * W.eval N poly (sample x))) := by
      rw [← FiniteProbabilityWeights.complexMean_star]
      congr 1
      funext x
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      exact mul_comm _ _
    rw [hleft, FiniteProbabilityWeights.complexMean_star, ← star_sub, norm_star]
    exact hcompare W

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open scoped BigOperators NNReal

theorem finiteWeightedTest_star_real {Ω T : Type*} [Fintype T]
    (ψ : T → Ω) (w : T → ℝ) (f : Ω → ℂ) :
    finiteWeightedTest ψ (fun t => (w t : ℂ)) (fun x => star (f x)) =
      star (finiteWeightedTest ψ (fun t => (w t : ℂ)) f) := by
  change (𝔼 t, (w t : ℂ) * star (f (ψ t))) = star (𝔼 t, (w t : ℂ) * f (ψ t))
  rw [← expect_star]
  apply Finset.expect_congr rfl
  intro t _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

namespace VectorPolynomial

theorem degreeZero_model_atom_comparison
    {X Ω T U : Type*} [Fintype X] [Fintype T] [Fintype U]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (budget : ℝ)
    (ψ : T → Ω) (φ : U → Ω) (a : T → ℝ) (b : U → ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hcompare : ∀ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      ‖(𝔼 t, (a t : ℂ) * W.eval N poly (sample (ψ t))) -
        (𝔼 u, (b u : ℂ) * W.eval N poly (sample (φ u)))‖ ≤ η)
    {f : Ω → ℂ}
    (hf : f ∈ twistedNativeSampleFunctions w 0 budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) u =>
        W.eval N poly (sample u))) :
    ‖(𝔼 t, (a t : ℂ) * f (ψ t)) - (𝔼 u, (b u : ℂ) * f (φ u))‖ ≤ η := by
  rcases twistedNativeSampleFunctions_degree_zero N poly sample w budget hf with rfl | ⟨W, rfl⟩
  · simpa using hη
  · change ‖finiteWeightedTest ψ (fun t => (a t : ℂ)) (fun x => star (W.eval N poly (sample x))) -
      finiteWeightedTest φ (fun u => (b u : ℂ)) (fun x => star (W.eval N poly (sample x)))‖ ≤ η
    rw [finiteWeightedTest_star_real, finiteWeightedTest_star_real, ← star_sub, norm_star]
    exact hcompare W

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_finiteLaw_degreeZero_forecast_transfer
    {H X U I F : Type*} [Fintype H] [Fintype X] [DecidableEq X]
    [Fintype U] [Fintype I]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (hN : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (budget : ℝ)
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (localLaw : H → FiniteProbabilityWeights U) (ψ : H → U → integerBox N)
    (forecast : F → integerBox N → ℂ) (select : H → F)
    (hreal : ∀ h ∈ productive, ∀ x, ((forecast (select h) x).re : ℂ) = forecast (select h) x)
    (v : integerBox N → ℝ) (models : I → integerBox N → ℂ)
    (coeff : I → ℂ) (err : integerBox N → ℂ)
    (hmodels : ∀ i, models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) 0 budget
      (fun x : integerBox N => x.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
        (x : integerBox N) => W.eval N poly x.val))
    (hmodel : (fun x => (v x : ℂ)) = (∑ i, coeff i • models i) + err)
    {τ ρ R T Q E u : ℝ} (hT : 0 ≤ T)
    (hρ : Real.exp (-R) ≤ ρ) (hτ : Real.exp (-T) ≤ τ)
    (hu : R + T + 6 ≤ u) (hE : Q + (T + R) + 8 ≤ E)
    (hc : (∑ i, ‖coeff i‖) ≤ Real.exp Q) (hmass : τ ≤ law.mass productive)
    (hcompare : ∀ h ∈ productive,
      ∀ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      ‖(localLaw h).complexMean (fun a => W.eval N poly (ψ h a).val) -
        (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).complexMean
          (fun x => W.eval N poly x.val * forecast (select h) x)‖ ≤ Real.exp (-E))
    (hforecast : ∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hN).correlation
      err (forecast f)‖ ≤ Real.exp (-u))
    (hlocal : law.mean (fun h => if h ∈ productive then
      ‖(localLaw h).complexMean (fun a => err (ψ h a))‖ else 0) ≤ Real.exp (-u))
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean (fun a => v (ψ h a))) :
    ∃ h ∈ productive, ρ / 2 ≤ 𝔼 x, (forecast (select h) x).re * v x := by
  let : Nonempty (integerBox N) := hN.to_subtype
  apply exists_finiteLaw_forecast_model_transfer law productive localLaw ψ
    (fun h x => (forecast (select h) x).re) v models coeff err hmodel
    hT hρ hτ hu hE hc hmass ?_ ?_ hlocal hscore
  · intro h hh i
    have hatom := degreeZero_finiteLaw_model_atom_comparison N poly
      (fun x : integerBox N => x.val) (1 : X → ℕ) budget
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hN)
      (localLaw h) (ψ h) (fun x => (forecast (select h) x).re)
      (Real.exp_nonneg (-E)) (fun W => ?_) (hmodels i)
    · simpa only [FiniteProbabilityWeights.uniformFinset,
        FiniteProbabilityWeights.uniform_complexMean] using hatom
    · simpa only [hreal h hh, mul_comm, norm_sub_rev] using hcompare h hh W
  · intro h hh
    have he := hforecast (select h)
    have hstar (x : integerBox N) : star (forecast (select h) x) = forecast (select h) x := by
      rw [← hreal h hh x]
      simp only [Complex.star_def, Complex.conj_ofReal]
    simpa only [FiniteProbabilityWeights.correlation_eq_complexMean,
      FiniteProbabilityWeights.uniformFinset, FiniteProbabilityWeights.uniform_complexMean,
      hstar, hreal h hh, mul_comm] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators NNReal

theorem exists_measure_degreeZero_twist_transfer
    {H X Ω T I : Type*} [MeasurableSpace H] [Fintype X] [Fintype Ω]
    [Fintype T] [Fintype I]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (budget : ℝ)
    (μ : Measure H) [IsProbabilityMeasure μ]
    (productive bad : Set H) (hprod : MeasurableSet productive) (hbad : MeasurableSet bad)
    (Good : H → Prop) (hGood : ∀ᵐ h ∂μ, Good h)
    (ψ : H → T → Ω) (a : H → Ω → ℝ) (b : H → T → ℝ)
    (reference : H → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L → ℂ)
    (v : Ω → ℝ) (e : Ω → ℂ) (models : I → Ω → ℂ) (coeff : I → ℝ)
    (hmodels : ∀ i, models i ∈ twistedNativeSampleFunctions w 0 budget sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) x =>
        W.eval N poly (sample x)))
    (hmodel : (fun x => (v x : ℂ)) = (∑ i, coeff i • models i) + e)
    {τ ρ R P Q u E : ℝ} (hP : 0 ≤ P)
    (hρ : Real.exp (-R) ≤ ρ) (hτ : Real.exp (-P) ≤ τ)
    (hu : R + P + 6 ≤ u) (hE : Q + R + 8 ≤ E)
    (hc : (∑ i, |coeff i|) ≤ Real.exp Q)
    (hmass : τ ≤ μ.real productive) (hbadmass : μ.real bad ≤ τ / 4)
    (hambient : ∀ h ∈ productive, h ∉ bad → Good h → ∀ W,
      ‖(𝔼 x, (a h x : ℂ) * W.eval N poly (sample x)) - reference h W‖ ≤ Real.exp (-E))
    (hslice : ∀ h ∈ productive, h ∉ bad → Good h → ∀ W,
      ‖(𝔼 t, (b h t : ℂ) * W.eval N poly (sample (ψ h t))) - reference h W‖ ≤ Real.exp (-E))
    (he : Integrable (fun h => 𝔼 t, (b h t : ℂ) * e (ψ h t)) μ)
    (hlocal : (∫ h, ‖𝔼 t, (b h t : ℂ) * e (ψ h t)‖ ∂μ) ≤ Real.exp (-u))
    (hforecast : ∀ h ∈ productive, h ∉ bad → Good h →
      ‖𝔼 x, (a h x : ℂ) * e x‖ ≤ Real.exp (-u))
    (hscore : ∀ h ∈ productive, h ∉ bad → Good h → ρ ≤ 𝔼 t, b h t * v (ψ h t)) :
    ∃ h ∈ productive, h ∉ bad ∧ Good h ∧ ρ / 2 ≤ 𝔼 x, a h x * v x := by
  let A := fun h => finiteWeightedTest id (fun x => (a h x : ℂ))
  let B := fun h => finiteWeightedTest (ψ h) (fun t => (b h t : ℂ))
  have hmodel' : (fun x => (v x : ℂ)) = (∑ i, (coeff i : ℂ) • models i) + e := by
    rw [hmodel]
    congr 1
  have hc' : (∑ i, ‖(coeff i : ℂ)‖) ≤ Real.exp Q := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc
  have hatom : ∀ h ∈ productive, h ∉ bad → Good h → ∀ i,
      ‖A h (models i) - B h (models i)‖ ≤ 2 * Real.exp (-E) := by
    intro h hp hb hg i
    apply degreeZero_model_atom_comparison N poly sample w budget id (ψ h) (a h) (b h)
      (by positivity) ?_ (hmodels i)
    intro W
    simp only [id_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (reference h W) _).trans (by
      rw [norm_sub_rev (reference h W)]
      linarith [hambient h hp hb hg W, hslice h hp hb hg W])
  have hprecision := model_transfer_residual_precision hP hρ hτ hu
  obtain ⟨h, hp, hb, hg, hs⟩ := exists_measure_model_transfer_of_uniform_good_comparison μ
    productive bad hprod hbad A B _ e models (fun i => (coeff i : ℂ)) hmodel' Good hGood
    ((Real.exp_pos _).trans_le hτ) ((Real.exp_pos _).trans_le hρ)
    (by positivity) hc' hmass hbadmass hatom he (hlocal.trans hprecision.1)
    (fun h hp hb hg => (hforecast h hp hb hg).trans hprecision.2)
    (model_transfer_atom_precision hρ le_rfl hE)
    (by simpa only [B, finiteWeightedTest_real] using hscore)
  exact ⟨h, hp, hb, hg, by simpa only [A, finiteWeightedTest_real, id_eq] using hs⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistNativeApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_native_approximation
    {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {periodCap coverCap : ℝ} {lip : ℝ≥0}
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : FiniteProbabilityWeights Ω)
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (w : X → ℕ) (degree : ℕ) (complexity : ℝ)
    {K C cap beta tau εtail : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hcap : 0 < cap)
    (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      (tau / cap ^ 2) / max 1 (K * (2 * C) / tau) ≤
        sampledSliceSeminorm μ site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        beta ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass (μ.siteLaw physical) C ≤ εtail)
    (input : integerBox N → ℂ) (hinput : ∀ u, ‖input u‖ ≤ cap) :
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (Q : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, Q i ∈ twistedNativeSampleFunctions w degree complexity
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • Q i) + err ∧
      (∑ i, |coeff i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        2 * tau + 2 * K * (cap + 2 / beta) * εtail ∧
      (nterms : ℝ) ≤ 1 + 4 * (K * (2 * C)) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let : Nonempty (integerBox N) := (integerBox_nonempty N).to_subtype
  have htwist (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
      (u : integerBox N) : ‖W.eval N poly u.val‖ ≤ 1 := W.norm_eval_le N poly u.val
  have hdetector (g : integerBox N → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1)
      (hlarge : (tau / cap ^ 2) / max 1 (K * (2 * C) / tau) ≤
        sampledSliceSeminorm μ physical slices tests g) :
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        beta ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation g
          (fun u => star (W.eval N poly u.val) * G u)‖ := by
    let ext := finiteSiteExtension (Subtype.val : integerBox N → X → ℤ) g
    let signal := zeroExtendFinset (integerBox N) ext
    have hsignal (u) : ‖signal u‖ ≤ 1 :=
      zeroExtendFinset_norm_le_one (integerBox N) ext
        (fun u _ => finiteSiteExtension_norm_le _ g hg u) u
    have hzero (u) (hu : u ∉ integerBox N) : signal u = 0 := by
      simp only [signal, zeroExtendFinset, ite_eq_right hu]
    have hvalue (u : integerBox N) : signal u.val = g u := by
      simpa only [signal, zeroExtendFinset, ite_eq_left u.property, ext] using
        finiteSiteExtension_apply Subtype.val Subtype.val_injective g u
    have hseminorm := sampledSliceSeminorm_congr_values μ site physical slices tests
      hsize htests signal g (fun z t => by rw [← hphysical z t]; exact hvalue _)
    obtain ⟨W, G, hG, hc⟩ := hdetect signal hsignal hzero
      (hseminorm.symm ▸ hlarge)
    exact ⟨W, G, hG, by simpa only [hvalue] using hc⟩
  have hr (u : integerBox N) : 0 <
      (FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).weight u := by
    change 0 < (Fintype.card (integerBox N) : ℝ)⁻¹
    positivity
  exact exists_sampled_native_model μ physical slices tests
    (FiniteProbabilityWeights.uniformFinset (integerBox N) (integerBox_nonempty N)) hr
    w degree complexity (fun u : integerBox N => u.val)
    (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
      (u : integerBox N) => W.eval N poly u.val)
    htwist hK hC hcap hbeta htau hsize htests hdetector hexcess input hinput

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedTwistNativeApproximationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def allocatedModelTestLog (u p : ℝ) : ℝ := 2 * u + 5 * p + 12

noncomputable def allocatedModelUnitThreshold (u p K C : ℝ) : ℝ :=
  (Real.exp (-(u + 3)) / Real.exp p ^ 2) /
    max 1 (K * (2 * C) / Real.exp (-(u + 3)))

theorem allocatedModelUnitThreshold_bounds {u p K C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) :
    0 < allocatedModelUnitThreshold u p K C ∧
      allocatedModelUnitThreshold u p K C ≤ 1 ∧
      Real.exp (-(2 * u + 4 * p + 7)) ≤ allocatedModelUnitThreshold u p K C := by
  let τ := Real.exp (-(u + 3))
  let D := max 1 (K * (2 * C) / τ)
  have hτ : 0 < τ := Real.exp_pos _
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hep : 1 ≤ Real.exp p := Real.one_le_exp hp
  have hnum : τ / Real.exp p ^ 2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos (Real.exp_pos p))).mpr (by nlinarith)
  have hbound : D ≤ 2 * Real.exp (2 * p + u + 3) := by
    apply max_le
    · have he : 1 ≤ Real.exp (2 * p + u + 3) := Real.one_le_exp (by positivity)
      linarith
    · calc
        _ ≤ Real.exp p * (2 * Real.exp p) / τ := by gcongr
        _ = 2 * Real.exp (2 * p + u + 3) := by
          dsimp only [τ]
          rw [show 2 * p + u + 3 = p + p + (u + 3) by ring]
          simp only [Real.exp_add, Real.exp_neg, div_eq_mul_inv, inv_inv]
          ring
  refine ⟨div_pos (div_pos hτ (sq_pos_of_pos (Real.exp_pos p))) hD,
    (div_le_iff₀ hD).mpr (by nlinarith [le_max_left 1 (K * (2 * C) / τ)]), ?_⟩
  change _ ≤ (τ / Real.exp p ^ 2) / D
  calc
    _ ≤ Real.exp (-(2 * u + 4 * p + 6)) / 2 := by
      rw [show -(2 * u + 4 * p + 7) = -(2 * u + 4 * p + 6) - 1 by ring,
        Real.exp_sub]
      exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    _ = (τ / Real.exp p ^ 2) / (2 * Real.exp (2 * p + u + 3)) := by
      dsimp only [τ]
      rw [show -(2 * u + 4 * p + 6) = -(u + 3) - (p + p) - (2 * p + u + 3) by ring,
        Real.exp_sub, Real.exp_sub, Real.exp_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD hbound

theorem allocatedModelTestLog_detection {u p K C d : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) (hd : d ≤ Real.exp p) :
    0 ≤ allocatedModelTestLog u p ∧
      d * Real.exp (-allocatedModelTestLog u p) ≤ allocatedModelUnitThreshold u p K C / 8 ∧
      Real.exp (-allocatedModelTestLog u p) ≤ allocatedModelUnitThreshold u p K C / 4 := by
  have hα := (allocatedModelUnitThreshold_bounds hu hp hK hC hKp hCp).2.2
  have h8 : (8 : ℝ) ≤ Real.exp 5 := by
    have h2 := Real.add_one_le_exp (2 : ℝ)
    have h3 := Real.add_one_le_exp (3 : ℝ)
    have he : Real.exp 5 = Real.exp 2 * Real.exp 3 := by
      rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]
    rw [he]
    nlinarith
  have hsmall : Real.exp (-(2 * u + 4 * p + 12)) ≤
      allocatedModelUnitThreshold u p K C / 8 := by
    calc
      _ = Real.exp (-(2 * u + 4 * p + 7)) / Real.exp 5 := by
        rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-(2 * u + 4 * p + 7)) / 8 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) h8
      _ ≤ _ := div_le_div_of_nonneg_right hα (by norm_num)
  have htest : Real.exp (-allocatedModelTestLog u p) ≤
      Real.exp (-(2 * u + 4 * p + 12)) := by
    apply Real.exp_le_exp.mpr
    unfold allocatedModelTestLog
    linarith
  refine ⟨by unfold allocatedModelTestLog; positivity, ?_, ?_⟩
  · calc
      _ ≤ Real.exp p * Real.exp (-allocatedModelTestLog u p) := by gcongr
      _ = Real.exp (-(2 * u + 4 * p + 12)) := by
        rw [← Real.exp_add]; congr 1; unfold allocatedModelTestLog; ring
      _ ≤ _ := hsmall
  · have hpos := (allocatedModelUnitThreshold_bounds hu hp hK hC hKp hCp).1
    linarith [htest.trans hsmall]

theorem allocatedModel_size_bounds {u p Q K C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) :
    2 / Real.exp (-Q) ≤ Real.exp (Q + 2) ∧
      1 + 4 * (K * (2 * C)) ^ 2 /
        (Real.exp (-Q) ^ 2 * Real.exp (-(u + 3)) ^ 2) ≤
        Real.exp (2 * Q + 2 * u + 4 * p + 30) := by
  constructor
  · rw [Real.exp_neg, div_eq_mul_inv, inv_inv, Real.exp_add]
    nlinarith [Real.add_one_le_exp (2 : ℝ), Real.exp_pos Q]
  · let L := 2 * Q + 2 * u + 4 * p + 6
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hlarge : 1 ≤ Real.exp L := Real.one_le_exp hL
    have hratio : 4 * (K * (2 * C)) ^ 2 /
        (Real.exp (-Q) ^ 2 * Real.exp (-(u + 3)) ^ 2) ≤ 16 * Real.exp L := by
      calc
        _ ≤ 4 * (Real.exp p * (2 * Real.exp p)) ^ 2 /
            (Real.exp (-Q) ^ 2 * Real.exp (-(u + 3)) ^ 2) := by gcongr
        _ = 16 * Real.exp L := by
          dsimp only [L]
          rw [Real.exp_neg, Real.exp_neg,
            show 2 * Q + 2 * u + 4 * p + 6 = Q + Q + ((u + 3) + (u + 3)) + ((p + p) + (p + p)) by ring]
          simp only [Real.exp_add]
          field_simp
          ring
    calc
      _ ≤ 17 * Real.exp L := by linarith
      _ ≤ Real.exp L * Real.exp 24 := by
        nlinarith [Real.add_one_le_exp (24 : ℝ)]
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [L]; ring

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_native_approximation_with_budget
    {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {periodCap coverCap : ℝ} {lip : ℝ≥0}
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : FiniteProbabilityWeights Ω)
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (w : X → ℕ) (degree : ℕ)
    {u p budget K C : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ budget)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ t, ‖signal t‖ ≤ 1) →
      (∀ t, t ∉ integerBox N → signal t = 0) →
      allocatedModelUnitThreshold u p K C ≤ sampledSliceSeminorm μ site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree budget (fun t : integerBox N => t.val) G) ∧
        Real.exp (-budget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun t => signal t.val)
            (fun t => star (W.eval N poly t.val) * G t)‖)
    {Ptail : ℝ} (hPtail : u + 2 * p + budget + 30 ≤ Ptail)
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass (μ.siteLaw physical) C ≤
        6 * positiveProjectionAccuracy Ptail)
    (input : integerBox N → ℂ) (hinput : ∀ t, ‖input t‖ ≤ Real.exp p) :
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (Q : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, Q i ∈ twistedNativeSampleFunctions w degree budget
        (fun t : integerBox N => t.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
          (t : integerBox N) => W.eval N poly t.val)) ∧
      input = (∑ i, coeff i • Q i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (budget + 2) ∧
      sampledSliceSeminorm μ physical slices tests err ≤ Real.exp (-u) ∧
      (nterms : ℝ) ≤ Real.exp (2 * budget + 2 * u + 4 * p + 30) := by
  obtain ⟨nterms, hnterms, Q, coeff, err, hQ, heq, hcoeff, herr, hterms⟩ :=
    exists_normalizedTwist_native_approximation N poly μ physical site hphysical slices tests
      w degree budget hK hC (Real.exp_pos p) (Real.exp_pos (-budget))
      (Real.exp_pos (-(u + 3))) hsize htests hdetect hexcess input hinput
  have hbounds := allocatedModel_size_bounds hu hp hbudget hK hC hKp hCp
  refine ⟨nterms, hnterms, Q, coeff, err, hQ, heq, hcoeff.trans hbounds.1,
    herr.trans ?_, hterms.trans hbounds.2⟩
  exact allocated_native_approximation_error hu hp hbudget hK (Real.exp_nonneg p)
    hKp le_rfl le_rfl hPtail le_rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DetectedCanonicalEarlyRadiusModelBounds
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

noncomputable def allocatedEarlyModelLog (P pSlice : ℝ) (count : ℕ) : ℝ :=
  (pSlice + 1) * (count + 1) + earlyFiberCapLog P + P + 4

theorem IsDenseCommonStrideBox.mono_parameter {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → ℕ} {p q : ℝ} {A : Finset (I → ℤ)}
    (h : IsDenseCommonStrideBox N p A) (hpq : p ≤ q) :
    IsDenseCommonStrideBox N q A := by
  obtain ⟨c, step, H, hstep, hH, hsub, hdense, heq⟩ := h
  refine ⟨c, step, H, hstep, hH, hsub, fun i => ?_, heq⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
    (Nat.cast_nonneg _)).trans (hdense i)

theorem allocatedEarlyDetector_parameters {m : ℕ}
    (a n : Fin m → ℕ) (R V : Fin m → ℝ) (count : ℕ) {P pSlice u : ℝ}
    (hP : 0 ≤ P) (hpSlice : 0 ≤ pSlice) (hu : 0 ≤ u)
    (hm : (m : ℝ) ≤ P) (hcount : (count : ℝ) ≤ P)
    (hR : ∀ j, 0 < R j) (hV : ∀ j, 0 ≤ V j)
    (ha : ∀ j, (a j : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hVP : ∀ j, V j ≤ Real.exp P) :
    let pModel := allocatedEarlyModelLog P pSlice count
    let Ctail := 4 * ∏ j, earlyConstantDensityCap (a j) (n j) (R j) (V j)
    let K := Real.exp (pSlice * count)
    let pDetect := allocatedModelTestLog u pModel
    let α := allocatedModelUnitThreshold u pModel K Ctail
    let aDetect := 2 * u + 4 * pModel + 7
    0 ≤ pModel ∧ pSlice * count ≤ pModel ∧
      0 ≤ Ctail ∧ Ctail ≤ Real.exp pModel ∧ K ≤ Real.exp pModel ∧
      (count : ℝ) ≤ Real.exp pModel ∧
      0 ≤ pDetect ∧ pSlice ≤ pDetect ∧
      0 < α ∧ α ≤ 1 ∧ 0 ≤ aDetect ∧ Real.exp (-aDetect) ≤ α ∧
      count * Real.exp (-pDetect) ≤ α / 8 ∧ Real.exp (-pDetect) ≤ α / 4 := by
  intro pModel Ctail K pDetect α aDetect
  have hcap0 := earlyFiberCapLog_nonneg hP
  have hcnt0 : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  have hp0 : 0 ≤ pModel := by dsimp only [pModel, allocatedEarlyModelLog]; positivity
  have hslice : pSlice * count ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  have hpSliceModel : pSlice ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  have hPModel : P ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  have hcap : earlyFiberCapLog P + 4 ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  have htail0 : 0 ≤ Ctail := by
    apply mul_nonneg (by norm_num)
    exact Finset.prod_nonneg (fun j _ => earlyConstantDensityCap_nonneg _ _ (hR j) (hV j))
  have htail : Ctail ≤ Real.exp pModel := by
    calc
      _ ≤ Real.exp 4 * Real.exp (earlyFiberCapLog P) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (4 : ℝ)])
          (earlyFiberCap_exp_bound a n R V hP hm hR hV ha hn hA hRP hVP)
          (Finset.prod_nonneg (fun j _ => earlyConstantDensityCap_nonneg _ _ (hR j) (hV j)))
          (Real.exp_nonneg _)
      _ = Real.exp (earlyFiberCapLog P + 4) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hcap
  have hK : K ≤ Real.exp pModel := Real.exp_le_exp.mpr hslice
  have hcountExp : (count : ℝ) ≤ Real.exp pModel :=
    hcount.trans (hPModel.trans (by linarith [Real.add_one_le_exp pModel]))
  have hthreshold := allocatedModelUnitThreshold_bounds hu hp0 (Real.exp_nonneg _) htail0 hK htail
  have hdetect := allocatedModelTestLog_detection hu hp0 (Real.exp_nonneg _) htail0 hK htail hcountExp
  have hsliceDetect : pSlice ≤ pDetect := by
    dsimp only [pDetect, allocatedModelTestLog]
    linarith
  exact ⟨hp0, hslice, htail0, htail, hK, hcountExp, hdetect.1, hsliceDetect,
    hthreshold.1, hthreshold.2.1, by dsimp only [aDetect]; positivity,
    hthreshold.2.2, hdetect.2.1, hdetect.2.2⟩

theorem exists_allocatedEarlyDetector_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P pSlice u : ℝ} {count : ℕ},
      0 ≤ P → pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P → (count : ℝ) ≤ P →
      let pModel := allocatedEarlyModelLog P pSlice count
      pModel ∈ Set.Icc 0 ((P + C) ^ C) ∧
      allocatedModelTestLog u pModel ∈ Set.Icc 0 ((P + C) ^ C) ∧
      (2 * u + 4 * pModel + 7) ∈ Set.Icc 0 ((P + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let M := (X + 1) * (X + 1) + 3 * X ^ 3 + 17 * X ^ 2 + X + 4
  let D := 2 * X + 5 * M + 12
  let A := 2 * X + 4 * M + 7
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (M + D + A)
  refine ⟨C, hC, ?_⟩
  intro P pSlice u count hP hpSlice hu hcount pModel
  have hpSlice0 := hpSlice.1
  have hu0 := hu.1
  let modelBound := (P + 1) * (P + 1) + 3 * P ^ 3 + 17 * P ^ 2 + P + 4
  have hmodel0 : 0 ≤ modelBound := by dsimp only [modelBound]; positivity
  have hmodel : pModel ≤ modelBound := by
    dsimp only [pModel, allocatedEarlyModelLog, earlyFiberCapLog, modelBound]
    calc
      _ ≤ (P + 1) * (P + 1) + (3 * P ^ 3 + 17 * P ^ 2) + P + 4 := by
        gcongr
        exact hpSlice.2
      _ = _ := by ring
  have hp0 : 0 ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog, earlyFiberCapLog]
    positivity
  have hbudget : modelBound + (2 * P + 5 * modelBound + 12) +
      (2 * P + 4 * modelBound + 7) ≤ (P + C) ^ C := by
    simpa [M, D, A, X, modelBound, Polynomial.eval₂_pow] using hbound P hP
  refine ⟨⟨hp0, by linarith⟩, ⟨?_, ?_⟩, ⟨by positivity, ?_⟩⟩
  · unfold allocatedModelTestLog
    positivity
  · unfold allocatedModelTestLog
    linarith [hu.2]
  · linarith [hu.2]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem detectedCanonicalEarlyRadiusModel_bounds
    {Pearly pSlice : ℝ} (count : ℕ)
    (hPearly : 0 ≤ Pearly) (hpSlice : 0 ≤ pSlice)
    (hcount : (count : ℝ) ≤ Pearly) :
    let pModel := allocatedEarlyModelLog Pearly pSlice count
    0 ≤ pModel ∧ pSlice ≤ pModel ∧ Pearly ≤ pModel ∧
      (count : ℝ) ≤ Real.exp pModel := by
  intro pModel
  have hcap := earlyFiberCapLog_nonneg hPearly
  have hcount0 : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  have hproduct := mul_nonneg hpSlice hcount0
  have hslice : pSlice ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  have hearly : Pearly ≤ pModel := by
    dsimp only [pModel, allocatedEarlyModelLog]
    nlinarith
  refine ⟨hPearly.trans hearly, hslice, hearly, ?_⟩
  exact hcount.trans (hearly.trans (by linarith [Real.add_one_le_exp pModel]))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CanonicalDetectedScaleInputBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem natCeil_le_exp_succ_of_le {x p : ℝ} (hp : 0 ≤ p) (hx : x ≤ Real.exp p) :
    (⌈x⌉₊ : ℝ) ≤ Real.exp (p+1) := by
  calc
    _ ≤ (⌈Real.exp p⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hx
    _ ≤ Real.exp p+1 := (Nat.ceil_lt_add_one (Real.exp_pos p).le).le
    _ = 1+Real.exp p := add_comm _ _
    _ ≤ _ := one_add_le_exp_succ hp le_rfl

def scalarCubeGridRatioLog (a : ℕ) : ℝ := ((a : ℝ)+1)^2+4*a+3

theorem scalarCubeGridRatioLog_nonneg (a : ℕ) : 0 ≤ scalarCubeGridRatioLog a := by
  unfold scalarCubeGridRatioLog
  positivity

theorem scalarCubeGridRatio_le_exp (α : Type*) [Fintype α] [DecidableEq α] :
    2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α) ≤
      Real.exp (scalarCubeGridRatioLog (Fintype.card α)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ)^3 := by norm_num
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hv := scalarCubeDomainDensity_le_exp α
  have hv0 := (scalarCubeDomainDensity_pos α).le
  have ha := Real.add_one_le_exp (Fintype.card α : ℝ)
  have heq : 2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α) =
      8*(2 : ℝ)^Fintype.card α*4^Fintype.card α*((Fintype.card α : ℝ)+1)*scalarCubeDomainDensity α := by
    unfold scalarCubeGridBoundaryConstant scalarCubeDomainDensity
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset]
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ Real.exp 3*(Real.exp 1)^Fintype.card α*(Real.exp 2)^Fintype.card α*
        Real.exp (Fintype.card α : ℝ)*Real.exp (((Fintype.card α : ℝ)+1)^2) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold scalarCubeGridRatioLog
      ring

def scalarTupleToleranceLog (a n : ℕ) (v k e : ℝ) : ℝ :=
  scalarCubeGridRatioLog a+a+n+v+k+e+1

theorem scalarTupleToleranceLog_nonneg (a n : ℕ) {v k e : ℝ}
    (hv : 0 ≤ v) (hk : 0 ≤ k) (he : 0 ≤ e) : 0 ≤ scalarTupleToleranceLog a n v k e := by
  have hr := scalarCubeGridRatioLog_nonneg a
  unfold scalarTupleToleranceLog
  positivity

theorem scalarTupleToleranceCutoff_le_exp (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] {m : ℕ} {K ε v k e : ℝ}
    (hv : 0 ≤ v) (hk : 0 ≤ k) (he : 0 ≤ e) (hK0 : 0 ≤ K) (hε : 0 < ε)
    (hm : (m : ℝ) ≤ Real.exp v) (hK : K ≤ Real.exp k) (hi : ε⁻¹ ≤ Real.exp e) :
    (scalarTupleToleranceCutoff α T m K ε : ℝ) ≤
      Real.exp (scalarTupleToleranceLog (Fintype.card α) (Fintype.card T) v k e) := by
  let U := scalarCubeGridRatioLog (Fintype.card α)+Fintype.card α+Fintype.card T+v+k+e
  have hr := scalarCubeGridRatioLog_nonneg (Fintype.card α)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hsize : (((Fintype.card α+1)*m : ℕ) : ℝ) ≤ Real.exp U := by
    calc
      _ = ((Fintype.card α : ℝ)+1)*m := by push_cast; rfl
      _ ≤ Real.exp (Fintype.card α : ℝ)*Real.exp v :=
        mul_le_mul (Real.add_one_le_exp _) hm (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (Fintype.card α+v) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [U]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card T)])
  have hb : 2*scalarCubeGridBoundaryConstant α*m/volume.real (scalarCubeDomain α) ≤ Real.exp U := by
    calc
      _ = (2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α))*m := by ring
      _ ≤ Real.exp (scalarCubeGridRatioLog (Fintype.card α))*Real.exp v :=
        mul_le_mul (scalarCubeGridRatio_le_exp α) hm (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (scalarCubeGridRatioLog (Fintype.card α)+v) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        dsimp only [U]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α), Nat.cast_nonneg (α := ℝ) (Fintype.card T)])
  have ht : (Fintype.card T+1 : ℝ)*m*K/ε ≤ Real.exp U := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (Fintype.card T : ℝ)*Real.exp v*Real.exp k*Real.exp e := by
        gcongr
        exact Real.add_one_le_exp _
      _ = Real.exp (Fintype.card T+v+k+e) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [U]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  change _ ≤ Real.exp (U+1)
  unfold scalarTupleToleranceCutoff
  simp only [Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp_iff.mpr (by linarith))
    (max_le (hsize.trans (Real.exp_le_exp.mpr (by linarith)))
      (max_le (natCeil_le_exp_succ_of_le hU hb) (natCeil_le_exp_succ_of_le hU ht)))

end Erdos3

end

section

namespace Erdos3

noncomputable def slicedDetectionGainLog (s C count : ℕ) (p q a : ℝ) : ℝ :=
  (5 * p + 20) * count + p + 2 + a + 1 + (2 ^ (s + 1) : ℕ) * (q + C) ^ C

theorem slicedDetectionGainLog_nonneg (s C count : ℕ) {p q a : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    0 ≤ slicedDetectionGainLog s C count p q a := by
  unfold slicedDetectionGainLog
  positivity

theorem slicedDetectionGain_lower (s C count : ℕ) {p q a α : ℝ}
    (hα : Real.exp (-a) ≤ α) :
    Real.exp (-slicedDetectionGainLog s C count p q a) ≤
      (Real.exp (-((5 * p + 20) * count + p + 2)) * (α / 2)) *
        Real.exp (-((q + C) ^ C)) ^ (2 ^ (s + 1)) := by
  have hhalf : Real.exp (-(a + 1)) ≤ α / 2 := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hh : 2 * Real.exp (-(a + 1)) ≤ Real.exp (-a) := by
      calc
        _ ≤ Real.exp 1 * Real.exp (-(a + 1)) := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    linarith
  calc
    _ = (Real.exp (-((5 * p + 20) * count + p + 2)) * Real.exp (-(a + 1))) *
          Real.exp (-((q + C) ^ C)) ^ (2 ^ (s + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold slicedDetectionGainLog
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf (Real.exp_nonneg _)) (by positivity)

theorem slicedDetection_kernel_cutoff_bound (s C count : ℕ) (G : Type*) [Fintype G]
    {p q a α : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hα : Real.exp (-a) ≤ α) :
    let gain := (Real.exp (-((5 * p + 20) * count + p + 2)) * (α / 2)) *
      Real.exp (-((q + C) ^ C)) ^ (2 ^ (s + 1))
    let gainLog := slicedDetectionGainLog s C count p q a
    let R := gainLog + p + 4
    (scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊ (gain / 2) : ℝ) ≤
      Real.exp (scalarKernelLogarithmicBudget (Fin (s + 1)) G R) := by
  intro gain gainLog R
  have hgain := slicedDetectionGain_lower s C count (p := p) (q := q) hα
  have hg : 0 < gain := (Real.exp_pos _).trans_le hgain
  have hlog : 0 ≤ gainLog := slicedDetectionGainLog_nonneg s C count hp hq ha
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hD : (⌈Real.exp (p + 1)⌉₊ : ℝ) ≤ Real.exp (p + 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using
      natCeil_le_exp_succ_of_le (show 0 ≤ p + 1 by linarith) (le_refl (Real.exp (p + 1)))
  have hη : (gain / 2)⁻¹ ≤ Real.exp R := by
    have hgi : gain⁻¹ ≤ Real.exp gainLog := by
      simpa only [← Real.exp_neg, neg_neg] using (inv_le_inv₀ hg (Real.exp_pos _)).mpr hgain
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * gain⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 1 * Real.exp gainLog := mul_le_mul htwo hgi (inv_nonneg.mpr hg.le) (Real.exp_nonneg _)
      _ = Real.exp (1 + gainLog) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [R]; linarith)
  exact scalarKernelCutoff_le_exp (Fin (s + 1)) G (by decide)
    (Nat.ceil_pos.mpr (Real.exp_pos _)) (half_pos hg) hR
    (by simpa only [Nat.cast_one] using Real.one_le_exp hR)
    (hD.trans (Real.exp_le_exp.mpr (by dsimp only [R]; linarith))) hη

theorem exists_slicedDetection_uniform_budget (s C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p q a : ℝ} {count : ℕ} (G : Type*) [Fintype G],
      0 ≤ D → 0 ≤ p → 0 ≤ q → 0 ≤ a →
      (count : ℝ) ≤ D → (Fintype.card G : ℝ) ≤ D →
      slicedDetectionGainLog s C count p q a ≤ (D + p + q + a + A) ^ A ∧
      scalarKernelLogarithmicBudget (Fin (s + 1)) G
        (slicedDetectionGainLog s C count p q a + p + 4) ≤ (D + p + q + a + A) ^ A := by
  let X : Polynomial ℕ := Polynomial.X
  let g : Polynomial ℕ := (5 * X + 20) * X + X + 2 + X + 1 +
    Polynomial.C (2 ^ (s + 1)) * (X + Polynomial.C C) ^ C
  let dim : Polynomial ℕ := Polynomial.C (s + 1)
  let k : Polynomial ℕ := 2 * ((4 + 3 * (X * (dim + 1) * dim)) *
    (16 * (10 + dim + X + X * (dim + 1) + (g + X + 4)) ^ 3 + 2)) + 8
  obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget (g + k)
  refine ⟨A, hA, ?_⟩
  intro D p q a count G _ hD hp hq ha hcount hG
  let R := D + p + q + a
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hDR : D ≤ R := by dsimp only [R]; linarith
  have hpR : p ≤ R := by dsimp only [R]; linarith
  have hqR : q ≤ R := by dsimp only [R]; linarith
  have haR : a ≤ R := by dsimp only [R]; linarith
  have hcR := hcount.trans hDR
  have hGR := hG.trans hDR
  let gainR := (5 * R + 20) * R + R + 2 + R + 1 + (2 ^ (s + 1) : ℕ) * (R + C) ^ C
  let kernelR := 2 * ((4 + 3 * (R * ((s + 1 : ℕ) + 1) * (s + 1 : ℕ))) *
    (16 * (10 + (s + 1 : ℕ) + R + R * ((s + 1 : ℕ) + 1) + (gainR + R + 4)) ^ 3 + 2)) + 8
  have hgainR : slicedDetectionGainLog s C count p q a ≤ gainR := by
    dsimp only [slicedDetectionGainLog, gainR]
    gcongr
  have hgain0 : 0 ≤ gainR := by dsimp only [gainR]; positivity
  have hk0 : 0 ≤ kernelR := by dsimp only [kernelR]; positivity
  have hgainActual := slicedDetectionGainLog_nonneg s C count hp hq ha
  have hkernelR : scalarKernelLogarithmicBudget (Fin (s + 1)) G
      (slicedDetectionGainLog s C count p q a + p + 4) ≤ kernelR := by
    rw [scalarKernelLogarithmicBudget_eq]
    simp only [Fintype.card_fin]
    dsimp only [kernelR]
    push_cast
    gcongr
  have hbound : gainR + kernelR ≤ (R + A) ^ A := by
    simpa [X, g, k, dim, gainR, kernelR, Polynomial.eval₂_pow] using hb R hR
  exact ⟨hgainR.trans ((le_add_of_nonneg_right hk0).trans hbound),
    hkernelR.trans ((le_add_of_nonneg_left hgain0).trans hbound)⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_canonicalDetectedScaleInput_budget (s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P pSlice u : ℝ} {count : ℕ},
      0 ≤ P → pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P → (count : ℝ) ≤ P →
      let pModel := allocatedEarlyModelLog P pSlice count
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let gainLog := slicedDetectionGainLog s Cdetect count pDetect pDetect aDetect
      let target := gainLog + 32
      let budget := (P + C) ^ C
      P ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
        aDetect ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget := by
  obtain ⟨Adet, _, hdet⟩ := exists_allocatedEarlyDetector_budget
  let X : Polynomial ℕ := Polynomial.X
  let detectorPoly := (X + Polynomial.C Adet) ^ Adet
  let gainPoly := (5 * detectorPoly + 20) * X + detectorPoly + 2 + detectorPoly + 1 +
    Polynomial.C (2 ^ (s + 1)) * (detectorPoly + Polynomial.C Cdetect) ^ Cdetect
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget
    (X + detectorPoly + gainPoly + 32)
  refine ⟨C, hC, ?_⟩
  intro P pSlice u count hP hpSlice hu hc pModel pDetect aDetect gainLog target budget
  obtain ⟨hM, hD, hA⟩ := hdet hP hpSlice hu hc
  let detectorBound := (P + Adet) ^ Adet
  let gainBound := (5 * detectorBound + 20) * P + detectorBound + 2 + detectorBound + 1 +
    (2 ^ (s + 1) : ℕ) * (detectorBound + Cdetect) ^ Cdetect
  have hdet0 : 0 ≤ detectorBound := by dsimp only [detectorBound]; positivity
  have hgainBound0 : 0 ≤ gainBound := by dsimp only [gainBound]; positivity
  have hgain0 : 0 ≤ gainLog := slicedDetectionGainLog_nonneg s Cdetect count hD.1 hD.1 hA.1
  have hgain : gainLog ≤ gainBound := by
    dsimp only [gainLog, slicedDetectionGainLog, gainBound]
    have hD0 := hD.1
    gcongr <;> first | exact hD.2 | exact hA.2
  have hsum : P + detectorBound + gainBound + 32 ≤ budget := by
    simpa [X, detectorPoly, gainPoly, detectorBound, gainBound, Polynomial.eval₂_pow] using hbound P hP
  refine ⟨?_, ⟨hM.1, ?_⟩, ⟨hD.1, ?_⟩, ⟨hA.1, ?_⟩, ⟨hgain0, ?_⟩,
    ⟨by dsimp only [target]; positivity, ?_⟩⟩
  all_goals try dsimp only [target]
  all_goals linarith only [hP, hdet0, hgainBound0, hsum, hM.2, hD.2, hA.2, hgain]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelComparisonScales
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def kernelFamilyOutputLog {Q α J : Type*} [Fintype Q] [Fintype α] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)] (degree : Q → ℕ) (p : ℝ) : ℝ :=
  1 + ∑ q, kernelRowOutputLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
    (Fintype.card (BoundedIntegerExponent J (degree q))) (Fintype.card (N q)) (degree q) p

theorem kernelFamilyOutputLog_nonneg {Q α J : Type*} [Fintype Q] [Fintype α] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)] (degree : Q → ℕ)
    {p : ℝ} (hp : 0 ≤ p) : 0 ≤ kernelFamilyOutputLog (α := α) (J := J) O N degree p := by
  unfold kernelFamilyOutputLog
  exact add_nonneg zero_le_one (Finset.sum_nonneg (fun q _ => kernelRowOutputLog_nonneg _ _ _ _ _ _ hp))

theorem kernelRowOutputLog_le_family {Q α J : Type*} [Fintype Q] [Fintype α] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)] (degree : Q → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (q : Q) :
    kernelRowOutputLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
      (Fintype.card (BoundedIntegerExponent J (degree q))) (Fintype.card (N q)) (degree q) p ≤
        kernelFamilyOutputLog (α := α) (J := J) O N degree p := by
  unfold kernelFamilyOutputLog
  exact (Finset.single_le_sum (fun r _ => kernelRowOutputLog_nonneg (Fintype.card α) (Fintype.card J)
      (Fintype.card (O r)) (Fintype.card (BoundedIntegerExponent J (degree r))) (Fintype.card (N r)) (degree r) hp)
    (Finset.mem_univ q)).trans (le_add_of_nonneg_left zero_le_one)

theorem fixedKernel_family_output_bound {Q α J : Type*}
    [Fintype Q] [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {O N : Q → Type*} [∀ q, Fintype (O q)] [∀ q, DecidableEq (O q)] [∀ q, Fintype (N q)]
    {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (x : J → IntegerScalarCubeBox α L)
    (degree : Q → ℕ) (rows : ∀ q, O q → Finset α)
    (s : ∀ q, O q ↪ BoundedIntegerExponent J (degree q))
    (hs : ∀ q, ((scalarKernelIntegerJet x (degree q) (rows q)).submatrix id (s q)).det ≠ 0)
    (hi : ∀ q, ‖(scalarKernelFixedPivot hL x (degree q) (rows q) (s q) (hs q)).symm.toContinuousLinearMap‖ ≤
      kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card (O q)) (degree q) (1/(M : ℝ)))
    (δ R : Q → ℝ≥0) (hδ : ∀ q, 0 < δ q) {p : ℝ} (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p)
    (hR : ∀ q, (R q : ℝ) ≤ Real.exp p) (hδp : ∀ q, (δ q : ℝ)⁻¹ ≤ Real.exp p)
    (H : Q → ℝ) (hH : ∀ q, 0 < H q) :
    let C : ℝ≥0 := ⟨Real.exp (kernelFamilyOutputLog (α := α) (J := J) O N degree p), (Real.exp_pos _).le⟩
    let E := fun q => normalizedPivotEquiv _ (hs q)
      (fun i => kernelJetCoefficientScale J (degree q) L (H q) (s q i)) (fun _ => H q)
      (fun i => kernelJetCoefficientScale_pos J (degree q) (by exact_mod_cast hL) (hH q) (s q i))
      (fun _ => hH q)
    let F := fun q => matrixSupCLM (normalizedIntegerColumns
      (remainingMatrixColumns (scalarKernelIntegerJet x (degree q) (rows q)) (s q))
      (fun j => kernelJetCoefficientScale J (degree q) L (H q) j.val) (fun _ => H q))
    1 ≤ C ∧
    (∀ q, pivotKernelCap (UnselectedColumn (s q)) (E q) (R q)
      ((δ q)⁻¹^Fintype.card (BoundedIntegerExponent J (degree q))) ≤ C) ∧
    (∀ q, pivotKernelLip (UnselectedColumn (s q)) (E q) (R q)
      (affineProductProfileLip (BoundedIntegerExponent J (degree q)) (δ q)) ≤ C) ∧
    (∀ q, normalizedJetOutputRadius α (N q) (E q) (F q) (degree q) (R q) (R q) ≤ C) := by
  dsimp only
  have hE (q) := scalarKernel_pivot_scale_independent hL x (degree q) (rows q) (s q) (hs q) (hH q)
  have hF (q) := scalarKernel_free_scale_independent x (degree q) (rows q) (s q) (hH q).ne'
  simp_rw [hE, hF]
  have hrow (q) := fixedKernel_output_le_exp (N := N q) hL hM x (degree q) (rows q) (s q) (hs q)
    (hi q) (δ q) (R q) (hδ q) hp hMp (hR q) (hδp q)
  have hbound (q) := Real.exp_le_exp.mpr (kernelRowOutputLog_le_family (α := α) (J := J) O N degree hp q)
  refine ⟨?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact_mod_cast Real.one_le_exp_iff.mpr (kernelFamilyOutputLog_nonneg (α := α) (J := J) O N degree hp)
  · exact_mod_cast (hrow q).1.trans (hbound q)
  · exact_mod_cast (hrow q).2.1.trans (hbound q)
  · exact_mod_cast (hrow q).2.2.trans (hbound q)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def kernelFamilyTupleLog {Q P α J : Type*}
    [Fintype Q] [Fintype P] [Fintype α] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)]
    (degree : Q → ℕ) (p : ℝ) : ℝ :=
  Fintype.card Q + ∑ q, affineJetL1Log (Fintype.card P) (Fintype.card α)
    (Fintype.card (BoundedIntegerExponent J (degree q))) (Fintype.card (N q)) (degree q) p
    (kernelGeometryLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
      (Fintype.card (BoundedIntegerExponent J (degree q))) (degree q) p)

theorem kernelFamilyTupleLog_nonneg {Q P α J : Type*}
    [Fintype Q] [Fintype P] [Fintype α] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)]
    (degree : Q → ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ kernelFamilyTupleLog (P := P) (α := α) (J := J) O N degree p := by
  unfold kernelFamilyTupleLog
  exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ =>
    affineJetL1Log_nonneg _ _ _ _ _ hp (kernelGeometryLog_bounds _ _ _ _ _ hp).1)

theorem fixedKernel_family_tuple_bound {Q P α J : Type*}
    [Fintype Q] [Fintype P] [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {O N : Q → Type*} [∀ q, Fintype (O q)] [∀ q, DecidableEq (O q)] [∀ q, Fintype (N q)]
    {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (x : J → IntegerScalarCubeBox α L)
    (degree : Q → ℕ) (rows : ∀ q, O q → Finset α)
    (s : ∀ q, O q ↪ BoundedIntegerExponent J (degree q))
    (hs : ∀ q, ((scalarKernelIntegerJet x (degree q) (rows q)).submatrix id (s q)).det ≠ 0)
    (hi : ∀ q, ‖(scalarKernelFixedPivot hL x (degree q) (rows q) (s q) (hs q)).symm.toContinuousLinearMap‖ ≤
      kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card (O q)) (degree q) (1/(M : ℝ)))
    (δ R : Q → ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p)
    (hR : ∀ q, (R q : ℝ) ≤ Real.exp p) (hδp : ∀ q, (δ q : ℝ)⁻¹ ≤ Real.exp p)
    (H : Q → ℝ) (hH : ∀ q, 0 < H q) :
    let E := fun q => normalizedPivotEquiv _ (hs q)
      (fun i => kernelJetCoefficientScale J (degree q) L (H q) (s q i)) (fun _ => H q)
      (fun i => kernelJetCoefficientScale_pos J (degree q) (by exact_mod_cast hL) (hH q) (s q i))
      (fun _ => hH q)
    (∑ q, (affineJetL1Cost P α (BoundedIntegerExponent J (degree q)) (N q)
      (E q) (degree q) (δ q) (R q) : ℝ)) ≤
      Real.exp (kernelFamilyTupleLog (P := P) (α := α) (J := J) O N degree p) := by
  classical
  dsimp only
  simp_rw [scalarKernel_pivot_scale_independent hL]
  let b := fun q => affineJetL1Log (Fintype.card P) (Fintype.card α)
    (Fintype.card (BoundedIntegerExponent J (degree q))) (Fintype.card (N q)) (degree q) p
    (kernelGeometryLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
      (Fintype.card (BoundedIntegerExponent J (degree q))) (degree q) p)
  have hb (q) : 0 ≤ b q :=
    affineJetL1Log_nonneg _ _ _ _ _ hp (kernelGeometryLog_bounds _ _ _ _ _ hp).1
  have hrow (q) := affineJetL1Cost_le_exp P α (BoundedIntegerExponent J (degree q)) (N q)
    (scalarKernelFixedPivot hL x (degree q) (rows q) (s q) (hs q)) (degree q) (δ q) (R q)
    (hδp q) (hR q) (fixedKernel_geometry_le_exp hL hM x (degree q) (rows q)
      (s q) (hs q) (hi q) hp hMp).2.1
  calc
    _ ≤ ∑ _q : Q, Real.exp (∑ r, b r) := by
      apply Finset.sum_le_sum
      intro q _
      exact (hrow q).trans (Real.exp_le_exp.mpr (Finset.single_le_sum (fun r _ => hb r) (Finset.mem_univ q)))
    _ = (Fintype.card Q : ℝ) * Real.exp (∑ r, b r) := by simp
    _ ≤ Real.exp (Fintype.card Q : ℝ) * Real.exp (∑ r, b r) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (Fintype.card Q : ℝ)]
    _ = _ := by rw [← Real.exp_add]; rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem halfAccuracy_inverse_le_exp {η u : ℝ} (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp u) :
    (η/2)⁻¹ ≤ Real.exp (u+2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ = 2*η⁻¹ := by rw [inv_div]; ring
    _ ≤ Real.exp 2*Real.exp u := mul_le_mul h2 hi (inv_nonneg.mpr hη.le) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

def kernelQuadratureLog (q j : ℕ) (B : ℝ) : ℝ :=
  let V := q+(q+1)*B+2
  j*(V+4)+V

theorem kernelQuadratureLog_nonneg (q j : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ kernelQuadratureLog q j B := by unfold kernelQuadratureLog; positivity

theorem kernelQuadrature_le_exp (q j : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (2*Real.exp B+2)^j *
      ((q : ℝ)*Real.exp B*(Real.exp B)^q+(q : ℝ)*Real.exp B*(Real.exp B)^q) ≤
        Real.exp (kernelQuadratureLog q j B) := by
  let V : ℝ := q+(q+1)*B+2
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hBV : B ≤ V := by dsimp only [V]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hq : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hK : (q : ℝ)*Real.exp B*(Real.exp B)^q+(q : ℝ)*Real.exp B*(Real.exp B)^q ≤ Real.exp V := by
    calc
      _ = 2*q*Real.exp B*(Real.exp B)^q := by ring
      _ ≤ Real.exp 2*Real.exp q*Real.exp B*(Real.exp B)^q := by gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [V]
        ring
  exact outputGridQuadratureAllowance_le_exp j (Real.exp_pos _).le (by positivity)
    hV (Real.exp_le_exp.mpr hBV) hK

def kernelTupleAccuracyLog (q : ℕ) (g u : ℝ) : ℝ := 2*(q*g+u+2)+4

theorem kernelTupleAccuracyLog_nonneg (q : ℕ) {g u : ℝ} (hg : 0 ≤ g) (hu : 0 ≤ u) :
    0 ≤ kernelTupleAccuracyLog q g u := by unfold kernelTupleAccuracyLog; positivity

theorem kernelTupleAccuracy_inverse_le_exp (q : ℕ) {g u η : ℝ}
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp u) :
    (mixedCoefficientAccuracy ((Real.exp g)^q) (η/2))⁻¹ ≤
      Real.exp (kernelTupleAccuracyLog q g u) := by
  apply mixedCoefficientAccuracy_inverse_le_exp (by positivity) (half_pos hη)
    (show 0 ≤ (q : ℝ)*g+u+2 by positivity)
  · rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · exact (halfAccuracy_inverse_le_exp hη hi).trans
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q]))

def kernelOutputMeshLog (q j : ℕ) (g B u : ℝ) : ℝ :=
  3*(q*g+kernelQuadratureLog q j B+u+2)+8

theorem kernelOutputMeshLog_nonneg (q j : ℕ) {g B u : ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hu : 0 ≤ u) : 0 ≤ kernelOutputMeshLog q j g B u := by
  have hK := kernelQuadratureLog_nonneg q j hB
  unfold kernelOutputMeshLog
  positivity

theorem kernelOutputMesh_inverse_le_exp (q j : ℕ) {g B u η : ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hu : 0 ≤ u) (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp u) :
    (outputGridAccuracy ((Real.exp g)^q)
      ((2*Real.exp B+2)^j * ((q : ℝ)*Real.exp B*(Real.exp B)^q+(q : ℝ)*Real.exp B*(Real.exp B)^q))
      (η/2))⁻¹ ≤ Real.exp (kernelOutputMeshLog q j g B u) := by
  have hK := kernelQuadratureLog_nonneg q j hB
  have hqg : 0 ≤ (q : ℝ)*g := by positivity
  apply outputGridAccuracy_inverse_le_exp (by positivity) (by positivity) (half_pos hη)
    (show 0 ≤ (q : ℝ)*g+kernelQuadratureLog q j B+u+2 by positivity)
  · rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · exact (kernelQuadrature_le_exp q j hB).trans (Real.exp_le_exp.mpr (by linarith))
  · exact (halfAccuracy_inverse_le_exp hη hi).trans (Real.exp_le_exp.mpr (by linarith))

theorem kernelTupleAllowance_le_exp (α : Type*) [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 ≤ t) :
    2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α)+Real.exp t ≤
      Real.exp (scalarCubeGridRatioLog (Fintype.card α)+t+1) := by
  have hr := scalarCubeGridRatioLog_nonneg (Fintype.card α)
  have hsum : 0 ≤ scalarCubeGridRatioLog (Fintype.card α)+t := by positivity
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp (scalarCubeGridRatioLog (Fintype.card α)+t)+
        Real.exp (scalarCubeGridRatioLog (Fintype.card α)+t) :=
      add_le_add ((scalarCubeGridRatio_le_exp α).trans (Real.exp_le_exp.mpr (by linarith)))
        (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp (scalarCubeGridRatioLog (Fintype.card α)+t)*2 := by ring
    _ ≤ Real.exp (scalarCubeGridRatioLog (Fintype.card α)+t)*Real.exp 1 :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

def kernelPrincipalLengthLog (a n q s : ℕ) (p t g u : ℝ) : ℝ :=
  scalarTupleToleranceLog a n (s*p) (scalarCubeGridRatioLog a+t+1) (kernelTupleAccuracyLog q g u)

theorem kernelPrincipalLengthLog_nonneg (a n q s : ℕ) {p t g u : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    0 ≤ kernelPrincipalLengthLog a n q s p t g u := by
  have hr := scalarCubeGridRatioLog_nonneg a
  exact scalarTupleToleranceLog_nonneg a n (by positivity) (by positivity)
    (kernelTupleAccuracyLog_nonneg q hg hu)

theorem kernelPrincipalLength_le_exp (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] (q s : ℕ) {M : ℕ} {p t g u η : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hM : (M : ℝ) ≤ Real.exp p) (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp u) :
    (scalarTupleToleranceCutoff α T (M^s)
      (2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α)+Real.exp t)
      (mixedCoefficientAccuracy ((Real.exp g)^q) (η/2)) : ℝ) ≤
        Real.exp (kernelPrincipalLengthLog (Fintype.card α) (Fintype.card T) q s p t g u) := by
  have hr := scalarCubeGridRatioLog_nonneg (Fintype.card α)
  have hB := (scalarCubeGridBoundaryConstant_pos α).le
  have hV := (scalarCubeDomain_volumeReal_pos α).le
  apply scalarTupleToleranceCutoff_le_exp α T (by positivity) (by positivity)
    (kernelTupleAccuracyLog_nonneg q hg hu) (by positivity)
    (mixedCoefficientAccuracy_pos (by positivity) (half_pos hη))
  · push_cast
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM s
  · exact kernelTupleAllowance_le_exp α ht
  · exact kernelTupleAccuracy_inverse_le_exp q hg hu hη hi

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem kernelFamily_scale_choices {Q α P T J : Type*}
    [Fintype Q] [Fintype α] [DecidableEq α] [Fintype P] [Fintype T] [Fintype J]
    (O N : Q → Type*) [∀ q, Fintype (O q)] [∀ q, Fintype (N q)]
    (degree : Q → ℕ) (smax M base : ℕ) {p u c η : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hc : 0 ≤ c) (hM : (M : ℝ) ≤ Real.exp p)
    (hbase : (base : ℝ) ≤ Real.exp c) (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp u) :
    let g := kernelFamilyIndexLog O smax p
    let B := kernelFamilyOutputLog (α := α) (J := J) O N degree p
    let t := kernelFamilyTupleLog (P := P) (α := α) (J := J) O N degree p
    let A := (Real.exp g)^Fintype.card Q
    let D := (2*Real.exp B+2)^Fintype.card (Σ q, O q) *
      ((Fintype.card Q : ℝ)*Real.exp B*(Real.exp B)^Fintype.card Q+
        (Fintype.card Q : ℝ)*Real.exp B*(Real.exp B)^Fintype.card Q)
    let mesh := outputGridAccuracy A D (η/2)
    let z := kernelOutputMeshLog (Fintype.card Q) (Fintype.card (Σ q, O q)) g B u
    let v := kernelPrincipalLengthLog (Fintype.card α) (Fintype.card T) (Fintype.card Q) smax p t g u
    let L := ⌈Real.exp v⌉₊
    let ℓ := max base L
    let l := c+v+1
    let b := fun q => kernelCoefficientLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
      (Fintype.card (BoundedIntegerExponent J (degree q))) (degree q) p g
    let H := fun q => Real.exp (coefficientToleranceLog (Fintype.card (O q))
      (Fintype.card (BoundedIntegerExponent J (degree q) ⊕ N q)) (degree q)
      (b q) p (Fintype.card Q+u+4) l z)
    0 < L ∧ L ≤ ℓ ∧ base ≤ ℓ ∧ 0 < ℓ ∧ (ℓ : ℝ) ≤ Real.exp l ∧
    scalarTupleToleranceCutoff α T (M^smax)
      (2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α)+Real.exp t)
      (mixedCoefficientAccuracy A (η/2)) ≤ L ∧
    (∀ q, 0 < H q ∧ 1 ≤ H q) ∧
    ∀ q (s : O q ↪ BoundedIntegerExponent J (degree q)),
      coefficientToleranceScale (J := BoundedIntegerExponent J (degree q) ⊕ N q)
        (s.trans Function.Embedding.inl) (b q) p
        (coefficientRowAccuracy (Fintype.card Q) η) ℓ mesh (degree q) ≤ H q := by
  let g := kernelFamilyIndexLog O smax p
  let B := kernelFamilyOutputLog (α := α) (J := J) O N degree p
  let t := kernelFamilyTupleLog (P := P) (α := α) (J := J) O N degree p
  let A := (Real.exp g)^Fintype.card Q
  let D := (2*Real.exp B+2)^Fintype.card (Σ q, O q) *
    ((Fintype.card Q : ℝ)*Real.exp B*(Real.exp B)^Fintype.card Q+
      (Fintype.card Q : ℝ)*Real.exp B*(Real.exp B)^Fintype.card Q)
  let mesh := outputGridAccuracy A D (η/2)
  let z := kernelOutputMeshLog (Fintype.card Q) (Fintype.card (Σ q, O q)) g B u
  let v := kernelPrincipalLengthLog (Fintype.card α) (Fintype.card T) (Fintype.card Q) smax p t g u
  let L := ⌈Real.exp v⌉₊
  let ℓ := max base L
  let l := c+v+1
  let b := fun q => kernelCoefficientLog (Fintype.card α) (Fintype.card J) (Fintype.card (O q))
    (Fintype.card (BoundedIntegerExponent J (degree q))) (degree q) p g
  have hg : 0 ≤ g := kernelFamilyIndexLog_nonneg O smax hp
  have hB : 0 ≤ B := kernelFamilyOutputLog_nonneg O N degree hp
  have ht : 0 ≤ t := kernelFamilyTupleLog_nonneg O N degree hp
  have hz : 0 ≤ z := kernelOutputMeshLog_nonneg _ _ hg hB hu
  have hv : 0 ≤ v := kernelPrincipalLengthLog_nonneg _ _ _ _ hp ht hg hu
  have hl : 0 ≤ l := by dsimp only [l]; positivity
  have hb (q) : 0 ≤ b q :=
    add_nonneg hg (kernelGeometryLog_bounds _ _ _ _ _ hp).1
  have hL : 0 < L := Nat.one_le_ceil_iff.mpr (Real.exp_pos v)
  have hLℓ : L ≤ ℓ := le_max_right _ _
  have hℓ : 0 < ℓ := hL.trans_le hLℓ
  have hLv : (L : ℝ) ≤ Real.exp (v+1) := natCeil_le_exp_succ_of_le hv le_rfl
  have hℓl : (ℓ : ℝ) ≤ Real.exp l := by
    change ((max base L : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le (hbase.trans (Real.exp_le_exp.mpr (by dsimp only [l]; linarith)))
      (hLv.trans (Real.exp_le_exp.mpr (by dsimp only [l]; linarith)))
  have hcut : scalarTupleToleranceCutoff α T (M^smax)
      (2*scalarCubeGridBoundaryConstant α/volume.real (scalarCubeDomain α)+Real.exp t)
      (mixedCoefficientAccuracy A (η/2)) ≤ L := by
    exact_mod_cast (kernelPrincipalLength_le_exp α T (Fintype.card Q) smax hp ht hg hu hM hη hi).trans
      (Nat.le_ceil (Real.exp v))
  have he : 0 ≤ (Fintype.card Q : ℝ)+u+4 := by positivity
  have hε : 0 < coefficientRowAccuracy (Fintype.card Q) η := coefficientRowAccuracy_pos _ hη
  have hεe := coefficientRowAccuracy_inverse_le_exp (Fintype.card Q) hη hi
  have hmz : mesh⁻¹ ≤ Real.exp z := kernelOutputMesh_inverse_le_exp _ _ hg hB hu hη hi
  refine ⟨hL, hLℓ, le_max_left _ _, hℓ, hℓl, hcut, ?_, ?_⟩
  · intro q
    exact ⟨Real.exp_pos _, Real.one_le_exp_iff.mpr
      (coefficientToleranceLog_nonneg _ _ _ (hb q) hp he hl hz)⟩
  · intro q s
    exact coefficientToleranceScale_le_exp (s.trans Function.Embedding.inl) (degree q)
      (hb q) hp he hl hz hε (Nat.cast_nonneg ℓ) hεe hℓl hmz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedDensityParameterBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (rows : O → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)

noncomputable def allocatedNormalizedProfileJet (a : LayerSamplerAxis I n)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (r : SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) (o : O) : ℝ :=
  booleanCoefficient (fun t => MvPolynomial.eval (normalizedCubeTuple input fixedReal y t)
    (allocatedAxisProfilePolynomial B R σ a r)) (rows o)

omit [DecidableEq O] in
theorem allocatedNormalizedProfileJet_measurable (a : LayerSamplerAxis I n) :
    Measurable (fun p :
      (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) ×
        (SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) =>
      allocatedNormalizedProfileJet B U basis S x u rows a p.1 p.2) := by
  rcases a with ⟨j, a⟩
  cases a with
  | inl i =>
    exact originalMonomialJetMap_measurable_comp Subtype.val input rows
      (allocatedContinuousProfileCenters (G := G) B R j i)
      (allocatedContinuousProfileWidths (G := G) B R σ j i)
      (fun _ => fixedReal) (fun _ => measurable_const) Prod.fst
      (fun k => (measurable_pi_apply k).comp measurable_fst) Prod.snd
      (fun k => (measurable_pi_apply k).comp measurable_snd)
  | inr i =>
    exact originalMonomialJetMap_measurable_comp Subtype.val input rows
      (allocatedIntegerProfileCenters (G := G) B R j i)
      (allocatedIntegerProfileWidths (G := G) B R σ j i)
      (fun _ => fixedReal) (fun _ => measurable_const) Prod.fst
      (fun k => (measurable_pi_apply k).comp measurable_fst) Prod.snd
      (fun k => (measurable_pi_apply k).comp measurable_snd)

theorem allocatedNormalizedKernelJet_eq (j : Fin m)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns (scalarKernelIntegerJet x (j.val + 1) rows)
        (kernelJetCoefficientScale G (j.val + 1) S.value H) (fun _ => H) =
      realJetMatrix (fun d => MvPolynomial.monomial
        (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val + 1) d).val 1)
        (normalizedCubeTuple input fixedReal y) rows := by
  have ht := normalizedMappedKernelJet_eq (j.val + 1) input fixedReal y x (fun _ _ => rfl) rows hH
  exact normalizedIntegerColumns_eq_of_instances ht

theorem allocatedMonomialProfile_unit_law (j : Fin m)
    (s : O ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ((scalarKernelIntegerJet x (j.val + 1) rows).submatrix id s).det ≠ 0)
    {H : ℝ} (hH : 0 < H)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (c w : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ)
    (hw : ∀ e, 0 < w e) (L : ℝ≥0) (hbound : ∀ e, |c e| + w e ≤ L) :
    (unitCoefficientSource (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))).map
        (originalMonomialJetMap Subtype.val input fixedReal rows c w y) =
      realDensityMeasure volume (affineSelectedJetDensity s
        (normalizedPivotEquiv ((scalarKernelIntegerJet x (j.val + 1) rows).submatrix id s) hA
          (fun o => kernelJetCoefficientScale G (j.val + 1) S.value H (s o)) (fun _ => H)
          (fun o => kernelJetCoefficientScale_pos G (j.val + 1) (Nat.cast_pos.mpr S.positive) hH (s o))
          (fun _ => hH))
        (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns (scalarKernelIntegerJet x (j.val + 1) rows) s)
          (fun e => kernelJetCoefficientScale G (j.val + 1) S.value H e.val) (fun _ => H)))
        (allocatedNonkernelExponent B j) input fixedReal rows
        (c ∘ allocatedKernelCoefficientEquiv B j) (w ∘ allocatedKernelCoefficientEquiv B j) y) := by
  have hlaw := originalMonomialJetMap_unit_law
    (allocatedKernelCoefficientEquiv (G := G) B j) Subtype.val
    (scalarKernelIntegerJet x (j.val + 1) rows) s hA
    (kernelJetCoefficientScale G (j.val + 1) S.value H)
    (kernelJetCoefficientScale_pos G (j.val + 1) (Nat.cast_pos.mpr S.positive) hH)
    hH input fixedReal rows y
    (allocatedNormalizedKernelJet_eq B U basis S x u rows j y hH.ne') c w hw L hbound
  have he : (fun d : AllocatedNonkernelCoefficient (G := G) B j =>
      (allocatedKernelCoefficientEquiv (G := G) B j (.inr d)).val) =
      allocatedNonkernelExponent (G := G) B j := rfl
  rw [he] at hlaw
  exact hlaw

include hR hσ in
theorem allocatedContinuousProfileJet_unit_law (j : Fin m) (i : I j)
    (s : O ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ((scalarKernelIntegerJet x (j.val + 1) rows).submatrix id s).det ≠ 0)
    (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (unitCoefficientSource (SamplerCoefficientSlot G B (layerSamplerDegree I n) ⟨j, .inl i⟩)).map
        (allocatedNormalizedProfileJet B U basis S x u rows ⟨j, .inl i⟩ y) =
      realDensityMeasure volume (allocatedContinuousKernelDensity B U basis S j i x u rows s hA y) := by
  change (unitCoefficientSource (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))).map
      (originalMonomialJetMap Subtype.val input fixedReal rows
        (allocatedContinuousProfileCenters (G := G) B R j i)
        (allocatedContinuousProfileWidths (G := G) B R σ j i) y) = _
  exact allocatedMonomialProfile_unit_law B U basis S x u rows j s hA zero_lt_one y
    (allocatedContinuousProfileCenters (G := G) B R j i)
    (allocatedContinuousProfileWidths (G := G) B R σ j i)
    (allocatedContinuousProfileWidths_pos B hR hσ j i) ⟨R j, (hR j).le⟩
    (allocatedContinuousProfile_bound B hR hσ j i hσ1)

include hR hσ in
theorem allocatedIntegerProfileJet_unit_law (j : Fin m) (i : Fin (n j))
    (s : O ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ((scalarKernelIntegerJet x (j.val + 1) rows).submatrix id s).det ≠ 0)
    (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (unitCoefficientSource (SamplerCoefficientSlot G B (layerSamplerDegree I n) ⟨j, .inr i⟩)).map
        (allocatedNormalizedProfileJet B U basis S x u rows ⟨j, .inr i⟩ y) =
      realDensityMeasure volume (allocatedIntegerKernelDensity B U basis S j i x u rows s hA y) := by
  have hH : 0 < (basisAxisScale (basis j) i : ℝ) := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  change (unitCoefficientSource (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))).map
      (originalMonomialJetMap Subtype.val input fixedReal rows
        (allocatedIntegerProfileCenters (G := G) B R j i)
        (allocatedIntegerProfileWidths (G := G) B R σ j i) y) = _
  exact allocatedMonomialProfile_unit_law B U basis S x u rows j s hA hH y
    (allocatedIntegerProfileCenters (G := G) B R j i)
    (allocatedIntegerProfileWidths (G := G) B R σ j i)
    (allocatedIntegerProfileWidths_pos B hR hσ j i) ⟨R j, (hR j).le⟩
    (allocatedKernelProfile_bound B hR hσ j i hσ1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

noncomputable def allocatedNormalizedLongJetFactor (y : activeInput → ℝ) :
    ∀ a : {a // ¬grid a}, (O a.val.1 → ℝ) → ℝ
  | ⟨⟨j, .inl i⟩, _⟩ => allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y
  | ⟨⟨j, .inr i⟩, _⟩ => allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y

noncomputable def allocatedNormalizedLongJetMap (y : activeInput → ℝ) :
    (activeCoefficient → ℝ) → (realOutput → ℝ) :=
  sigmaAxisSampler (fun a : {a // ¬grid a} =>
    allocatedNormalizedProfileJet B U basis S x u (rows a.val.1) a.val y)

noncomputable def allocatedNormalizedLongJetDensity (y : activeInput → ℝ) :
    (realOutput → ℝ) → ℝ :=
  sigmaAxisWeight (allocatedNormalizedLongJetFactor B U basis S x u rows s hA y)

noncomputable def allocatedContinuousLongJetProxy : (realOutput → ℝ) → ℝ :=
  densityMixture (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))
    (allocatedNormalizedLongJetDensity B U basis S x u rows s hA)

include hR hσ in
theorem allocatedNormalizedLongJetFactor_probability (hσ1 : ∀ j, σ j ≤ 1)
    (y : activeInput → ℝ) (a : {a // ¬grid a}) :
    (∀ v, 0 ≤ allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a v) ∧
    Integrable (allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a) ∧
    (∫ v, allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a v) = 1 := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i => exact allocatedContinuousKernelDensity_probability_data B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j) y
  | inr i => exact allocatedIntegerKernelDensity_probability_data B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j) y

include hR hσ in
theorem allocatedNormalizedLongJetFactor_measurable (hσ1 : ∀ j, σ j ≤ 1)
    (a : {a // ¬grid a}) :
    Measurable (fun p : (activeInput → ℝ) × (O a.val.1 → ℝ) =>
      allocatedNormalizedLongJetFactor B U basis S x u rows s hA p.1 a p.2) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i => exact allocatedContinuousKernelDensity_measurable B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j)
  | inr i => exact allocatedIntegerKernelDensity_measurable B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j)

omit [∀ j, DecidableEq (O j)] in
theorem allocatedNormalizedLongJetMap_measurable :
    Measurable (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u rows p.1 p.2) := by
  unfold allocatedNormalizedLongJetMap sigmaAxisSampler
  apply Measurable.of_eval
  intro o
  have hc : Measurable (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      (p.1, fun e : SamplerCoefficientSlot G B (layerSamplerDegree I n) o.1.val => p.2 ⟨o.1, e⟩)) :=
    measurable_fst.prodMk (Measurable.of_eval (fun e =>
      (measurable_pi_apply (⟨o.1, e⟩ : activeCoefficient)).comp measurable_snd))
  exact (measurable_pi_apply o.2).comp
    ((allocatedNormalizedProfileJet_measurable B U basis S x u (rows o.1.val.1) o.1.val).comp
      (f := fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
        (p.1, fun e => p.2 ⟨o.1, e⟩)) hc)

include hR hσ in
theorem allocatedNormalizedLongJetDensity_measurable (hσ1 : ∀ j, σ j ≤ 1) :
    Measurable (Function.uncurry (allocatedNormalizedLongJetDensity B U basis S x u rows s hA)) := by
  change Measurable (fun p : (activeInput → ℝ) × (realOutput → ℝ) =>
    ∏ a, allocatedNormalizedLongJetFactor B U basis S x u rows s hA p.1 a (fun o => p.2 ⟨a, o⟩))
  apply Finset.measurable_prod
  intro a _
  have hc : Measurable (fun p : (activeInput → ℝ) × (realOutput → ℝ) =>
      (p.1, fun o : O a.val.1 => p.2 ⟨a, o⟩)) :=
    measurable_fst.prodMk (Measurable.of_eval (fun o =>
      (measurable_pi_apply (⟨a, o⟩ : realOutput)).comp measurable_snd))
  exact (allocatedNormalizedLongJetFactor_measurable B U basis hR hσ S x u rows s hA hσ1 a).comp
    (f := fun p : (activeInput → ℝ) × (realOutput → ℝ) => (p.1, fun o => p.2 ⟨a, o⟩)) hc

include hR hσ in
theorem allocatedNormalizedLongJetDensity_probability (hσ1 : ∀ j, σ j ≤ 1)
    (y : activeInput → ℝ) :
    (∀ v, 0 ≤ allocatedNormalizedLongJetDensity B U basis S x u rows s hA y v) ∧
    Integrable (allocatedNormalizedLongJetDensity B U basis S x u rows s hA y) ∧
    (∫ v, allocatedNormalizedLongJetDensity B U basis S x u rows s hA y v) = 1 := by
  have hp := allocatedNormalizedLongJetFactor_probability B U basis hR hσ S x u rows s hA hσ1 y
  have hm : (∫ v, allocatedNormalizedLongJetDensity B U basis S x u rows s hA y v) = 1 := by
    unfold allocatedNormalizedLongJetDensity
    rw [sigmaAxisWeight_integral]
    exact Finset.prod_eq_one (fun a _ => (hp a).2.2)
  exact ⟨sigmaAxisWeight_nonneg _ (fun a => (hp a).1),
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero), hm⟩

include hR hσ in
theorem allocatedNormalizedLongJetDensity_unit_law (hσ1 : ∀ j, σ j ≤ 1)
    (y : activeInput → ℝ) :
    (unitCoefficientSource activeCoefficient).map
        (allocatedNormalizedLongJetMap B U basis S x u rows y) =
      realDensityMeasure volume (allocatedNormalizedLongJetDensity B U basis S x u rows s hA y) := by
  have hm (a : {a // ¬grid a}) :
      Measurable (allocatedNormalizedProfileJet B U basis S x u (rows a.val.1) a.val y) :=
    Measurable.of_uncurry_left
      (f := allocatedNormalizedProfileJet B U basis S x u (rows a.val.1) a.val) (x := y)
      (allocatedNormalizedProfileJet_measurable B U basis S x u (rows a.val.1) a.val)
  have hlaw (a : {a // ¬grid a}) :
      (unitCoefficientSource (SamplerCoefficientSlot G B (layerSamplerDegree I n) a.val)).map
          (allocatedNormalizedProfileJet B U basis S x u (rows a.val.1) a.val y) =
        realDensityMeasure volume (allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a) := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => exact allocatedContinuousProfileJet_unit_law B U basis hR hσ S x u (rows j) j i (s j) (hA j) (hσ1 j) y
    | inr i => exact allocatedIntegerProfileJet_unit_law B U basis hR hσ S x u (rows j) j i (s j) (hA j) (hσ1 j) y
  unfold allocatedNormalizedLongJetMap
  rw [unitCoefficientSource_sigma, sigmaAxisSampler_image_law _ _ hm]
  simp_rw [hlaw]
  have hp := allocatedNormalizedLongJetFactor_probability B U basis hR hσ S x u rows s hA hσ1 y
  exact sigmaAxisMeasure_density _ (fun a => (hp a).2.1) (fun a => (hp a).1)

include hR hσ in
theorem allocatedContinuousLongJetProxy_image_law (hσ1 : ∀ j, σ j ≤ 1) :
    ((jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)).map
        (fun p => allocatedNormalizedLongJetMap B U basis S x u rows p.1 p.2) =
      realDensityMeasure volume (allocatedContinuousLongJetProxy B U basis S x u rows s hA) :=
  densityMixture_image_law _ _ _ _
    (allocatedNormalizedLongJetMap_measurable B U basis S x u rows) _
    (allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u rows s hA hσ1)
    (allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u rows s hA hσ1)
    (allocatedNormalizedLongJetDensity_unit_law B U basis hR hσ S x u rows s hA hσ1)

include hR hσ in
theorem allocatedContinuousLongJetProxy_probability (hσ1 : ∀ j, σ j ≤ 1) :
    (∀ v, 0 ≤ allocatedContinuousLongJetProxy B U basis S x u rows s hA v) ∧
    Integrable (allocatedContinuousLongJetProxy B U basis S x u rows s hA) ∧
    (∫ v, allocatedContinuousLongJetProxy B U basis S x u rows s hA v) = 1 :=
  densityMixture_probability_density _ _ _
    (allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u rows s hA hσ1)
    (Filter.Eventually.of_forall
      (allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u rows s hA hσ1))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem principalAxisParameter_card_le {D α : Type*} [Fintype D] [Fintype α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] :
    Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) P) ≤
      Fintype.card (JointBlockParameter B h α) := by
  apply Fintype.card_le_of_injective
    (fun z : PrincipalAxisParameter (B := B) (h := h) (α := α) P =>
      (⟨z.1.val, z.2⟩ : JointBlockParameter B h α))
  intro a b hab
  rcases a with ⟨⟨a, ha⟩, x⟩
  rcases b with ⟨⟨b, hb⟩, y⟩
  cases hab
  rfl

theorem principalAxisColumnLip_le_exp {D α : Type*} [Fintype D] [Fintype α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] (n d : ℕ) :
    (n : ℝ) * polynomialBoxLip
        (Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) P))
        d (normalizedJetMass α d) ≤
      Real.exp (n + 3*(Fintype.card (JointBlockParameter B h α) : ℝ)*d +
        (Fintype.card α : ℝ)*(d+1)) := by
  apply (normalizedJetColumnLip_le_exp α n _ d).trans
  apply Real.exp_le_exp.mpr
  have hc := principalAxisParameter_card_le (α := α) B h P
  gcongr

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedDensityColumnLog (α : Type*) [Fintype α] (j : Fin m) : ℝ :=
  Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) +
    3*(Fintype.card (JointBlockParameter B (layerSamplerDegree I n) α) : ℝ)*(j.val+1) +
    (Fintype.card α : ℝ)*(j.val+2)

noncomputable def allocatedDensityLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P : ℝ) : ℝ :=
  kernelFamilyOutputLog (α := α) (J := G) O
      (AllocatedNonkernelCoefficient (G := G) B) (fun j => j.val+1) (4*(P+8)) +
    P + ∑ j, allocatedDensityColumnLog (G := G) B α j

theorem allocatedDensityLog_bounds (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P : ℝ} (hP : 0 ≤ P) :
    let K := kernelFamilyOutputLog (α := α) (J := G) O
      (AllocatedNonkernelCoefficient (G := G) B) (fun j => j.val+1) (4*(P+8))
    0 ≤ allocatedDensityLog (G := G) B α O P ∧
      K ≤ allocatedDensityLog (G := G) B α O P ∧
      ∀ j, K + allocatedDensityColumnLog (G := G) B α j + P ≤
        allocatedDensityLog (G := G) B α O P := by
  dsimp only
  have hK := kernelFamilyOutputLog_nonneg (α := α) (J := G) O
    (AllocatedNonkernelCoefficient (G := G) B) (fun j => j.val+1)
    (show 0 ≤ 4*(P+8) by positivity)
  have hj (j : Fin m) : 0 ≤ allocatedDensityColumnLog (G := G) B α j := by
    unfold allocatedDensityColumnLog
    positivity
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hj j)
  unfold allocatedDensityLog
  refine ⟨by positivity, by linarith, ?_⟩
  intro j
  have h := Finset.single_le_sum (fun k _ => hj k) (Finset.mem_univ j)
  linarith

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m,
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "budget" => allocatedDensityLog (G := G) B α O P
local notation "bound" => NNReal.mk (Real.exp budget) (le_of_lt (Real.exp_pos budget))
local notation "radius" j => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" j => NNReal.mk
  (allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (Fin.val j+1))))
  (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedDensityKernel_bounds (j : Fin m) {H : ℝ} (hH : 0 < H) :
    let E := normalizedPivotEquiv _ (hA j)
      (fun o => kernelJetCoefficientScale G (j.val+1) S.value H (s j o)) (fun _ => H)
      (fun o => kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) hH (s j o))
      (fun _ => hH)
    pivotKernelCap (UnselectedColumn (s j)) E (radius j)
        ((delta j)⁻¹^Fintype.card (BoundedIntegerExponent G (j.val+1))) ≤ bound ∧
      pivotKernelLip (UnselectedColumn (s j)) E (radius j)
          (affineProductProfileLip (BoundedIntegerExponent G (j.val+1)) (delta j)) *
        (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) *
          polynomialBoxLip
            (Fintype.card (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
              (α := α) (fun a => ¬grid a))) (j.val+1) (normalizedJetMass α (j.val+1))) *
        (radius j) ≤ bound := by
  dsimp only
  have hp' : 0 ≤ 4*(P+8) := by positivity
  have hPP : Real.exp P ≤ Real.exp (4*(P+8)) := Real.exp_le_exp.mpr (by linarith)
  have hb := allocatedDensityLog_bounds (G := G) B α O hP
  have hf := fixedKernel_family_output_bound (N := AllocatedNonkernelCoefficient (G := G) B)
    S.positive hM x (fun j : Fin m => j.val+1) rows s hA hi
    (fun j => delta j) (fun j => radius j)
    (fun j => allocatedUnitProfileWidth_pos (hR j) (hσ j) _) hp' (hMP.trans hPP)
    (fun j => (hRP j).trans hPP)
    (fun j => allocatedUnitProfileWidth_inverse_exp _ hP (hR j) (hσ j) (hRi j) (hσi j) (hcount j))
    (fun _ => H) (fun _ => hH)
  let K := kernelFamilyOutputLog (α := α) (J := G) O
    (AllocatedNonkernelCoefficient (G := G) B) (fun j => j.val+1) (4*(P+8))
  constructor
  · exact (hf.2.1 j).trans (by exact_mod_cast Real.exp_le_exp.mpr hb.2.1)
  · apply NNReal.coe_le_coe.mp
    have hmid :
        (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) : ℝ) *
          polynomialBoxLip
            (Fintype.card (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
              (α := α) (fun a => ¬grid a))) (j.val+1) (normalizedJetMass α (j.val+1)) ≤
        Real.exp (allocatedDensityColumnLog (G := G) B α j) := by
      convert principalAxisColumnLip_le_exp (α := α) B (layerSamplerDegree I n)
        (fun a => ¬grid a) (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j)) (j.val+1) using 1
      congr 1
      simp only [allocatedDensityColumnLog, Nat.cast_add, Nat.cast_one]
      ring
    have hlip := hf.2.2.1 j
    have hlip' := NNReal.coe_le_coe.mpr hlip
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk]
    calc
      _ ≤ Real.exp K * Real.exp (allocatedDensityColumnLog (G := G) B α j) * Real.exp P :=
        mul_le_mul (mul_le_mul hlip' hmid (by positivity) (Real.exp_pos _).le)
          (hRP j) (hR j).le (by positivity)
      _ = Real.exp (K + allocatedDensityColumnLog (G := G) B α j + P) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp budget := Real.exp_le_exp.mpr (hb.2.2 j)

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

theorem allocatedContinuousKernelDensity_exp_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : I j) (z : O j → ℝ) :
    (∀ y, |allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z| ≤ bound) ∧
      LipschitzOnWith bound
        (fun y => allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z)
        (Metric.closedBall 0 1) := by
  have hb := allocatedDensityKernel_bounds B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount j zero_lt_one
  have hd := allocatedContinuousKernelDensity_bounds B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j) z
  exact ⟨fun y => (hd.1 y).trans (by exact_mod_cast hb.1), hd.2.weaken hb.2⟩

theorem allocatedIntegerKernelDensity_exp_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : Fin (n j)) (z : O j → ℝ) :
    (∀ y, |allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z| ≤ bound) ∧
      LipschitzOnWith bound
        (fun y => allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z)
        (Metric.closedBall 0 1) := by
  have hb := allocatedDensityKernel_bounds B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount j
    (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
  have hd := allocatedIntegerKernelDensity_bounds B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j) z
  exact ⟨fun y => (hd.1 y).trans (by exact_mod_cast hb.1), hd.2.weaken hb.2⟩

theorem allocatedLongJetTarget_exp_bounds (hσ1 : ∀ j, σ j ≤ 1) :
    1 ≤ bound ∧
      (∀ y a z, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ bound) ∧
      (∀ a z, LipschitzOnWith bound
        (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z) (Metric.closedBall 0 1)) := by
  have hrow (a : {a // ¬grid a}) (z : CoefficientJetAxisRow O a.val) :
      (∀ y, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ bound) ∧
        LipschitzOnWith bound (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z)
          (Metric.closedBall 0 1) := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i =>
      exact allocatedContinuousKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i z
    | inr i =>
      exact allocatedIntegerKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i
        (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))
  refine ⟨?_, fun y a z => (hrow a z).1 y, fun a z => (hrow a z).2⟩
  exact_mod_cast Real.one_le_exp_iff.mpr (allocatedDensityLog_bounds (G := G) B α O hP).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedNormalizedLongJetDensity_parameter_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (z : (Σ a : {a // ¬grid a}, O a.val.1) → ℝ) :
    (∀ y, |allocatedNormalizedLongJetDensity B U basis S x u rows s hA y z| ≤ cap) ∧
    LipschitzOnWith lip (fun y => allocatedNormalizedLongJetDensity B U basis S x u rows s hA y z)
      (Metric.closedBall 0 1) := by
  let f := fun (a : {a // ¬grid a}) y =>
    allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a (fun o => z ⟨a,o⟩)
  have hrow (a : {a // ¬grid a}) :
      (∀ y, |f a y| ≤ bound) ∧ LipschitzOnWith bound (f a) (Metric.closedBall 0 1) := by
    rcases a with ⟨⟨j,a⟩,ha⟩
    cases a with
    | inl i =>
      exact allocatedContinuousKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i _
    | inr i =>
      exact allocatedIntegerKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i _
  have hbound : 1 ≤ bound := by
    exact_mod_cast Real.one_le_exp_iff.mpr (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hc : Fintype.card {a // ¬grid a} ≤ Fintype.card (LayerSamplerAxis I n) :=
    Fintype.card_subtype_le _
  have hpow : bound ^ Fintype.card {a // ¬grid a} ≤ cap := pow_le_pow_right₀ hbound hc
  have hcn : (Fintype.card {a // ¬grid a} : ℝ≥0) ≤ Fintype.card (LayerSamplerAxis I n) := by
    exact_mod_cast hc
  have hlip : (Fintype.card {a // ¬grid a} : ℝ≥0) * bound * bound ^ Fintype.card {a // ¬grid a} ≤ lip :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcn zero_le) hpow zero_le zero_le
  have hb := finiteProduct_cap f (NNReal.coe_nonneg bound) (fun a => (hrow a).1)
  have hl := finiteProduct_lipschitzOn f (Metric.closedBall 0 1) bound bound hbound
    (fun a => (hrow a).2) (fun a y _ => (hrow a).1 y)
  exact ⟨fun y => (hb y).trans (NNReal.coe_le_coe.mpr hpow), hl.weaken hlip⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ContainedFullIntervalResidueIdentity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (modulus : ℕ) (hm : 0 < modulus)
variable (r : PrincipalTupleIndex B h → Option α → ZMod modulus)
variable (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)

local notation "weights" => principalResidueWeights B h H hH modulus hm r hsize
local notation "tupleMap" => containedProgressionTupleMap B h L H step c hL hsubset

theorem principalResidueWeights_cube_support
    (v : PrincipalIntegerTuples B h α H) (hv : (weights).weight v ≠ 0)
    (j : PrincipalTupleIndex B h) : IntegerScalarCube (H j) (fun i => (v j i : ℤ)) := by
  apply scalarCubeResidueWeights_cube_support α (H j) modulus (hH j)
    (fun _ => modulus) (r j) (fun _ => hm) (fun _ => le_rfl) (hsize j)
  exact FiniteProbabilityWeights.pi_weight_pos_component _ v
    (lt_of_le_of_ne ((weights).nonneg v) (Ne.symm hv)) j

noncomputable def containedProgressionResidueLaw :
    FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) := (weights).fiberLaw tupleMap

theorem containedProgressionResidueLaw_mean (f : (JointBlockParameter B h α → ℝ) → ℝ) :
    (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).mean
        (fun v => f (principalTupleNormalized L v)) =
      (weights).mean (fun v => f (principalTupleFlatten B h α
        (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j))) := by
  exact containedProgressionTupleLaw_mean B h L H step c hL hsubset weights
    (principalResidueWeights_cube_support B h H hH modulus hm r hsize) f

theorem containedProgressionResidueLaw_support
    (v : PrincipalIntegerTuples B h α L)
    (hv : (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).weight v ≠ 0) :
    ∀ j i, ((v j i : ℤ) : ZMod modulus) =
      (if i = none then (c j : ZMod modulus) else 0) + (step j : ZMod modulus) * r j i := by
  apply (weights).fiberLaw_support tupleMap
    (fun v => ∀ j i, ((v j i : ℤ) : ZMod modulus) =
      (if i = none then (c j : ZMod modulus) else 0) + (step j : ZMod modulus) * r j i) _ v hv
  intro z hz j i
  have hc := principalResidueWeights_cube_support B h H hH modulus hm r hsize z hz j
  have hr := scalarCubeResiduePi_support H (fun _ => modulus) hH
    (fun _ _ => modulus) r (fun _ _ => hm) (fun _ _ => le_rfl) hsize z hz j i
  change ((containedProgressionCubeMap α (L j) (H j) (step j) (c j) (hL j) (hsubset j) (z j) i : ℤ) : ZMod modulus) = _
  rw [containedProgressionCubeMap_value _ _ _ _ _ _ _ _ hc]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero, hr]

theorem containedProgressionResidueLaw_matrix {Z K I N : Type*}
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (z : Z → ℤ) (rows : I → Finset α)
    (v v₀ : PrincipalIntegerTuples B h α L)
    (hv : (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).weight v ≠ 0)
    (hv₀ : (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).weight v₀ ≠ 0) :
    integerResidueMatrix (integerMappedJetMatrix e input z rows (principalTupleIntegers v)) modulus =
      integerResidueMatrix (integerMappedJetMatrix e input z rows (principalTupleIntegers v₀)) modulus := by
  apply integerMappedJetMatrix_residue
  funext a
  change ((v ⟨a.1,a.2.1,a.2.2.1⟩ a.2.2.2 : ℤ) : ZMod modulus) =
    ((v₀ ⟨a.1,a.2.1,a.2.2.1⟩ a.2.2.2 : ℤ) : ZMod modulus)
  rw [containedProgressionResidueLaw_support B h L H step c hL hH hsubset modulus hm r hsize v hv,
    containedProgressionResidueLaw_support B h L H step c hL hH hsubset modulus hm r hsize v₀ hv₀]

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem containedProgressionResidueLaw_label_eq
    {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
    (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (modulus : ℕ) (hm : 0 < modulus)
    (r : PrincipalTupleIndex B h → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
    (v v₀ : PrincipalIntegerTuples B h α L)
    (hv : (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).weight v ≠ 0)
    (hv₀ : (containedProgressionResidueLaw B h L H step c hL hH hsubset modulus hm r hsize).weight v₀ ≠ 0) :
    principalResidueLabel modulus v = principalResidueLabel modulus v₀ := by
  funext j i
  exact (containedProgressionResidueLaw_support B h L H step c hL hH hsubset modulus hm r hsize v hv j i).trans
    (containedProgressionResidueLaw_support B h L H step c hL hH hsubset modulus hm r hsize v₀ hv₀ j i).symm

end Erdos3

end

section

namespace Erdos3

open scoped Classical NNReal

theorem FiniteProbabilityWeights.toPMF_injective {X : Type*} [Fintype X] :
    Function.Injective (fun p : FiniteProbabilityWeights X => p.toPMF) := by
  intro p q hpq
  change p.toPMF = q.toPMF at hpq
  have hw : p.weight = q.weight := by
    funext x
    exact (FiniteProbabilityWeights.toPMF_toReal p x).symm.trans
      ((congrArg (fun μ : PMF X => (μ x).toReal) hpq).trans
        (FiniteProbabilityWeights.toPMF_toReal q x))
  cases p
  cases q
  cases hw
  rfl

variable {D α : Type*} [Fintype α] [DecidableEq α]
variable (B : D → Type*) (h : D → ℕ)
variable (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hsize : ∀ t, (Fintype.card α + 1) * q ≤ L t)

noncomputable def principalResidueNormalizedSource (t : PrincipalTupleIndex B h) :
    NormalizedScalarCubeSource α :=
  normalizedUniformCubeSource α (L t) q (hL t) (fun _ => q) (r t)
    (fun _ => hq) (fun _ => le_rfl) (hsize t)

local notation "sources" => principalResidueNormalizedSource B h L hL q hq r hsize

theorem principalResidueNormalizedSource_toPMF (t : PrincipalTupleIndex B h) :
    ((sources) t).source.toPMF =
      (scalarCubeResidueWeights α (L t) q (hL t) (fun _ => q) (r t)
        (fun _ => hq) (fun _ => le_rfl) (hsize t)).toPMF :=
  normalizedUniformCubeSource_toPMF α (L t) q (hL t) (fun _ => q) (r t)
    (fun _ => hq) (fun _ => le_rfl) (hsize t)

theorem principalResidueNormalizedSource_source (t : PrincipalTupleIndex B h) :
    ((sources) t).source =
      scalarCubeResidueWeights α (L t) q (hL t) (fun _ => q) (r t)
        (fun _ => hq) (fun _ => le_rfl) (hsize t) :=
  FiniteProbabilityWeights.toPMF_injective
    (principalResidueNormalizedSource_toPMF B h L hL q hq r hsize t)

theorem principalResidueNormalizedSource_primitive (t : PrincipalTupleIndex B h) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget ((sources) t) A (scalarCubePrimitiveEnvelope α A 1 0 q) :=
  normalizedUniformCubeSource_primitive α (L t) q (hL t) (fun _ => q) (r t)
    (fun _ => hq) (fun _ => le_rfl) (hsize t) A

variable [Fintype D] [DecidableEq D] [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]

theorem principalResidueWeights_normalized_law :
    (principalResidueWeights B h L hL q hq r hsize).toPMF =
      dependentProductPMF (fun t => ((sources) t).source.toPMF) := by
  have hp : (principalResidueWeights B h L hL q hq r hsize).toPMF =
      dependentProductPMF (fun t => (scalarCubeResidueWeights α (L t) q (hL t)
        (fun _ => q) (r t) (fun _ => hq) (fun _ => le_rfl) (hsize t)).toPMF) :=
    FiniteProbabilityWeights.toPMF_pi (fun t => scalarCubeResidueWeights α (L t) q (hL t)
      (fun _ => q) (r t) (fun _ => hq) (fun _ => le_rfl) (hsize t))
  exact hp.trans (congrArg
    (fun p : ∀ t, PMF (IntegerScalarCubeBox α (L t)) => dependentProductPMF p)
    (funext (fun t => (principalResidueNormalizedSource_toPMF B h L hL q hq r hsize t).symm)))

theorem principalResidueWeights_eq_normalized_pi :
    principalResidueWeights B h L hL q hq r hsize =
      FiniteProbabilityWeights.pi (fun t => ((sources) t).source) := by
  apply FiniteProbabilityWeights.toPMF_injective
  exact (principalResidueWeights_normalized_law B h L hL q hq r hsize).trans
    (FiniteProbabilityWeights.toPMF_pi (fun t => ((sources) t).source)).symm

theorem principalResidueWeights_normalized_blocks :
    (principalResidueWeights B h L hL q hq r hsize).toPMF.map
      (fun y a b v => y ⟨a, b, v⟩) =
      dependentProductPMF (fun a => dependentProductPMF (fun b =>
        dependentProductPMF (fun v => ((sources) ⟨a, b, v⟩).source.toPMF))) := by
  have hp := congrArg (fun p : PMF (PrincipalIntegerTuples B h α L) =>
    p.map (fun y a b v => y ⟨a, b, v⟩))
    (principalResidueWeights_normalized_law B h L hL q hq r hsize)
  exact hp.trans (dependentProductPMF_sigma_curry
    (fun a b v => ((sources) ⟨a, b, v⟩).source.toPMF))

theorem principalTuple_complex_disintegrate_normalized [NeZero q]
    (f : (PrincipalTupleIndex B h → Option α → ZMod q) → PrincipalIntegerTuples B h α L → ℂ) :
    (principalTupleWeights (α := α) B h L hL).complexMean
        (fun y => f (principalResidueLabel q y) y) =
      ((principalTupleWeights (α := α) B h L hL).fiberLaw (principalResidueLabel q)).complexMean
        (fun residue => (FiniteProbabilityWeights.pi (fun t =>
          (principalResidueNormalizedSource B h L hL q hq residue hsize t).source)).complexMean
            (f residue)) := by
  refine (principalTuple_complex_disintegrate B h L hL q hq hsize f).trans ?_
  apply congrArg (fun g : (PrincipalTupleIndex B h → Option α → ZMod q) → ℂ =>
    ((principalTupleWeights (α := α) B h L hL).fiberLaw (principalResidueLabel q)).complexMean g)
  funext residue
  exact congrArg (fun p : FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) =>
    p.complexMean (f residue))
    (principalResidueWeights_eq_normalized_pi B h L hL q hq residue hsize)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hsize : ∀ t, (Fintype.card α + 1) * q ≤ L t) (a : D)

local notation "sources" => principalResidueNormalizedSource B h L hL q hq r hsize
local notation "law" => FiniteProbabilityWeights.toPMF (principalResidueWeights B h L hL q hq r hsize)

theorem principalResidueWeights_axis_pair_law :
    (law).map (fun y (bv : B a × Fin (h a)) => y ⟨a, bv⟩) =
      dependentProductPMF (fun bv : B a × Fin (h a) => ((sources) ⟨a, bv⟩).source.toPMF) := by
  have hp := congrArg (fun p : PMF (PrincipalIntegerTuples B h α L) =>
    p.map (fun y (bv : B a × Fin (h a)) => y ⟨a, bv⟩))
    (principalResidueWeights_normalized_law B h L hL q hq r hsize)
  exact hp.trans (dependentProductPMF_marginal (fun t => ((sources) t).source.toPMF)
    (fun bv : B a × Fin (h a) => ⟨a, bv⟩) (by intro v w h; simpa using h))

theorem principalResidueWeights_axis_block_law :
    (law).map (fun y (b : B a) (v : Fin (h a)) => y ⟨a, b, v⟩) =
      dependentProductPMF (fun b : B a => dependentProductPMF
        (fun v : Fin (h a) => ((sources) ⟨a, b, v⟩).source.toPMF)) := by
  have hp := congrArg
    (fun p : PMF (∀ bv : B a × Fin (h a), IntegerScalarCubeBox α (L ⟨a, bv⟩)) =>
      p.map (fun y b v => y (b, v)))
    (principalResidueWeights_axis_pair_law B h L hL q hq r hsize a)
  have hc := PMF.map_comp (fun (y : PrincipalIntegerTuples B h α L) (bv : B a × Fin (h a)) => y ⟨a, bv⟩)
    (law) (fun y b v => y (b, v))
  exact hc.symm.trans (hp.trans (dependentProductPMF_curry
    (fun (b : B a) (v : Fin (h a)) => ((sources) ⟨a, b, v⟩).source.toPMF)))

theorem principalResidueWeights_axis_integer_law :
    (law).map (fun y (b : B a) (v : Fin (h a)) i => (y ⟨a, b, v⟩ i : ℤ)) =
      dependentProductPMF (fun b : B a =>
        (dependentProductPMF (fun v : Fin (h a) => ((sources) ⟨a, b, v⟩).source.toPMF)).map
          (fun y v i => (y v i : ℤ))) := by
  have hp := congrArg
    (fun p : PMF (∀ b : B a, ∀ v : Fin (h a), IntegerScalarCubeBox α (L ⟨a, b, v⟩)) =>
      p.map (fun y b v i => (y b v i : ℤ)))
    (principalResidueWeights_axis_block_law B h L hL q hq r hsize a)
  have hc := PMF.map_comp (fun (y : PrincipalIntegerTuples B h α L) (b : B a) (v : Fin (h a)) => y ⟨a, b, v⟩)
    (law) (fun y b v i => (y b v i : ℤ))
  refine hc.symm.trans (hp.trans ?_)
  exact dependentProductPMF_map
    (fun b : B a => dependentProductPMF
      (fun v : Fin (h a) => ((sources) ⟨a, b, v⟩).source.toPMF))
    (fun _ y v i => (y v i : ℤ))

noncomputable def principalResidueAxisJetPMF
    (c : B a → NormalizedScalarCubeSource Empty) (rows : Finset (Finset α))
    (offset : B a → ℤ) (shift : rows → ℤ) : PMF (rows → ℤ) :=
  (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
    (fun z => (law).map (fun y => shift + ∑ b : B a, fun row : rows =>
      (offset b + z b) * integerBooleanBlockJet
        (fun v : Fin (h a) => fun i => (y ⟨a, b, v⟩ i : ℤ)) row))

theorem principalResidueWeightedAxis_jet_sum_law
    (c : B a → NormalizedScalarCubeSource Empty) (rows : Finset (Finset α))
    (offset : B a → ℤ) (shift : rows → ℤ) :
    ((weightedModerateIntegerProductSource c (fun b v => (sources) ⟨a, b, v⟩)).toPMF).map
      (weightedModerateIntegerJetSum c (fun b v => (sources) ⟨a, b, v⟩) rows offset shift) =
      principalResidueAxisJetPMF B h L hL q hq r hsize a c rows offset shift := by
  unfold principalResidueAxisJetPMF
  have hp := weightedModerateProductSource_jet_sum_law c
    (fun b v => (sources) ⟨a, b, v⟩) rows offset shift
  refine hp.trans ?_
  have ht := congrArg (fun p : PMF (B a → Fin (h a) → Option α → ℤ) =>
    (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
      (fun z => p.map (fun y => shift + ∑ b : B a, fun row : rows =>
        (offset b + z b) * integerBooleanBlockJet (y b) row)))
    (principalResidueWeights_axis_integer_law B h L hL q hq r hsize a).symm
  simpa only [PMF.map_comp, Function.comp_def] using ht

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hsize : ∀ t, (Fintype.card α + 1) * q ≤ L t) (a : D)
variable (c : B a → NormalizedScalarCubeSource Empty) (rows : Finset (Finset α))
variable (offset : B a → ℤ) (shift : rows → ℤ)

local notation "sources" => principalResidueNormalizedSource B h L hL q hq r hsize

noncomputable def principalResidueAxisGridDensity (K M : ℕ) (z : rows → ℤ) : ℝ :=
  (K : ℝ) ^ rows.card *
    (((principalResidueAxisJetPMF B h L hL q hq r hsize a c rows offset shift).map
      (integerGridResidue M)) (integerGridResidue M z)).toReal

theorem principalResidueAxisGridDensity_eq_normalized (K M : ℕ) (z : rows → ℤ) :
    principalResidueAxisGridDensity B h L hL q hq r hsize a c rows offset shift K M z =
      integerGridDensity (weightedModerateIntegerProductSource c
        (fun b v => (sources) ⟨a, b, v⟩))
        (weightedModerateIntegerJetSum c (fun b v => (sources) ⟨a, b, v⟩) rows offset shift)
        K M z := by
  symm
  have hp := integerGridDensity_eq_of_pmf_image
    (weightedModerateIntegerProductSource c (fun b v => (sources) ⟨a, b, v⟩))
    (weightedModerateIntegerJetSum c (fun b v => (sources) ⟨a, b, v⟩) rows offset shift)
    (principalResidueAxisJetPMF B h L hL q hq r hsize a c rows offset shift)
    (principalResidueWeightedAxis_jet_sum_law B h L hL q hq r hsize a c rows offset shift)
    K M z
  simpa only [principalResidueAxisGridDensity, Fintype.card_coe] using hp

theorem principalResidueAxisGridDensity_error_of_tail
    (K M : ℕ) [NeZero M] (S : Finset (rows → Fin M)) {ε : ℝ}
    (htail : spectrumTail S (fun k =>
      ‖∏ b : B a, weightedModerateGridCoefficient (c b)
        (fun v => (sources) ⟨a, b, v⟩) (offset b : ℝ) M rows k‖) ≤ ε)
    (z : rows → ℤ) :
    ‖(principalResidueAxisGridDensity B h L hL q hq r hsize a c rows offset shift K M z : ℂ) -
      weightedModerateGridApproximation c (fun b v => (sources) ⟨a, b, v⟩)
        K M rows offset shift z S‖ ≤ ((K : ℝ) / M) ^ rows.card * ε := by
  have he := congrArg (fun t : ℝ => ‖(t : ℂ) -
    weightedModerateGridApproximation c (fun b v => (sources) ⟨a, b, v⟩)
      K M rows offset shift z S‖)
    (principalResidueAxisGridDensity_eq_normalized B h L hL q hq r hsize a c rows offset shift K M z)
  exact he.trans_le (weightedModerateGridDensity_error_of_tail c
    (fun b v => (sources) ⟨a, b, v⟩) K M rows offset S htail shift z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem fullIntervalProgression_eq (H : ℕ) :
    integerProgressionSupport 0 (1 : ℤ) H = Finset.Ico (0 : ℤ) (H : ℤ) := by
  simp [integerProgressionSupport, translateSupport, integerStrideHom]

theorem fullIntervalProgression_subset (H : ℕ) :
    integerProgressionSupport 0 (1 : ℤ) H ⊆ Finset.Ico (0 : ℤ) (H : ℤ) :=
  (fullIntervalProgression_eq H).subset

theorem fullIntervalProgression_card (H : ℕ) :
    (integerProgressionSupport 0 (1 : ℤ) H).card = H := by
  rw [fullIntervalProgression_eq]
  simp

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (H : PrincipalTupleIndex B h → ℕ) (hH : ∀ j, 0 < H j)

omit [Fintype D] [DecidableEq D] [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] in
theorem containedProgressionTupleMap_fullInterval_of_cube
    (y : PrincipalIntegerTuples B h α H)
    (hy : ∀ j, IntegerScalarCube (H j) (fun i => (y j i : ℤ))) :
    containedProgressionTupleMap B h H H (fun _ => 1) (fun _ => 0) hH
      (fun j => fullIntervalProgression_subset (H j)) y = y := by
  funext j i
  apply Subtype.ext
  change (containedProgressionCubeMap α (H j) (H j) 1 0 (hH j)
    (fullIntervalProgression_subset (H j)) (y j) i : ℤ) = (y j i : ℤ)
  rw [containedProgressionCubeMap_value _ _ _ _ _ _ _ _ (hy j)]
  simp

theorem principalCubeWeights_fullInterval_fiberLaw
    (p : FiniteProbabilityWeights (PrincipalIntegerTuples B h α H))
    (hp : ∀ y, p.weight y ≠ 0 → ∀ j, IntegerScalarCube (H j) (fun i => (y j i : ℤ))) :
    p.fiberLaw (containedProgressionTupleMap B h H H (fun _ => 1) (fun _ => 0) hH
      (fun j => fullIntervalProgression_subset (H j))) = p := by
  apply FiniteProbabilityWeights.toPMF_injective
  exact (p.toPMF_fiberLaw _).trans ((p.toPMF_map_congr_on_support _ id (fun y hy =>
    containedProgressionTupleMap_fullInterval_of_cube B h H hH y (hp y hy))).trans
      (PMF.map_id p.toPMF))

theorem containedProgressionResidueLaw_fullInterval
    (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
    (hsize : ∀ j, (Fintype.card α + 1) * q ≤ H j) :
    containedProgressionResidueLaw B h H H (fun _ => 1) (fun _ => 0) hH hH
      (fun j => fullIntervalProgression_subset (H j)) q hq r hsize =
      principalResidueWeights B h H hH q hq r hsize := by
  exact principalCubeWeights_fullInterval_fiberLaw B h H hH _
    (principalResidueWeights_cube_support B h H hH q hq r hsize)

theorem containedSupportedProgressionLaw_fullInterval
    (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
    containedSupportedProgressionLaw B h H H (fun _ => 1) (fun _ => 0) hH hH
      (fun j => fullIntervalProgression_subset (H j)) q r hcell =
      (principalTupleWeights (α := α) B h H hH).condition
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell := by
  exact principalCubeWeights_fullInterval_fiberLaw B h H hH _
    (principalSupportedResidue_cube_support B h H hH q r hcell)

theorem containedProgressionResidueLaw_fullInterval_eq_condition
    (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
    (hsize : ∀ j, (Fintype.card α + 1) * q ≤ H j)
    (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
    containedProgressionResidueLaw B h H H (fun _ => 1) (fun _ => 0) hH hH
      (fun j => fullIntervalProgression_subset (H j)) q hq r hsize =
      (principalTupleWeights (α := α) B h H hH).condition
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell := by
  rw [containedProgressionResidueLaw_fullInterval B h H hH q hq r hsize]
  exact principalResidueWeights_eq_condition B h H hH q hq r hsize

theorem containedProgressionResidueLaw_fullInterval_integer_law
    (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
    (hsize : ∀ j, (Fintype.card α + 1) * q ≤ H j) :
    (containedProgressionResidueLaw B h H H (fun _ => 1) (fun _ => 0) hH hH
      (fun j => fullIntervalProgression_subset (H j)) q hq r hsize).toPMF.map
        principalTupleIntegers =
      (principalResidueWeights B h H hH q hq r hsize).toPMF.map principalTupleIntegers := by
  rw [containedProgressionResidueLaw_fullInterval B h H hH q hq r hsize]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelJointComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_principal_comparison {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value) :
    let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
    let W : ℝ := layerKernelIndexBound m M
    ∃ (modulus : ℕ) (hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus)
        (hsize : ∀ d, (Fintype.card α+1)*modulus ≤ lengths d),
      (∀ d, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/lengths d) <
        volume.real (scalarCubeDomain α)) →
      ∃ residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus),
        (∀ v, (allocatedLongResidueWeights B U basis S modulus hm r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U basis S O,
        |(allocatedLongResidueWeights B U basis S modulus hm r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
              allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
          (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
            (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
              ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤
          Fintype.card {a // ¬grid a} * ε * (1+W*C+ε)^Fintype.card {a // ¬grid a} +
            W^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
              (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
              (Fintype.card {a // ¬grid a}) C C lengths modulus := by
  dsimp only
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, herr⟩ :=
    allocatedGoodKernel_replacement B U basis hR hσ S x rows hM selection hx hq hinj hrows hσ1
      hP he hε hMP hRP hRi hσi hcount hεe hlarge
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, ?_⟩
  intro u r hsize hsmall
  let residue := fun j => integerResidueMatrix
    (integerMappedJetMatrix (allocatedNonkernelExponent B j)
      (partitionedPrincipalInput grid (fun g a => (g, a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (rows j) (principalResidueLift modulus r)) modulus
  have hr : ∀ v, (allocatedLongResidueWeights B U basis S modulus hm r hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j := by
    intro v hv j
    exact allocatedLongResidueWeights_matrix B U basis S modulus hm r hsize x u rows
      (principalResidueLift modulus r) (principalResidueLift_spec modulus r) j v hv
  have herror := herr u (allocatedLongResidueWeights B U basis S modulus hm r hsize) residue hr
  obtain ⟨hC, hcap, hLip⟩ := allocatedLongJetTarget_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hW : (1 : ℝ) ≤ layerKernelIndexBound m M := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  refine ⟨residue, hr, ?_⟩
  intro z
  exact allocatedLongJet_principal_comparison B U basis hR hσ S modulus hm r hsize x u rows s hA hσ1
    residue hsmall _ _ hC hW hε.le hcap hLip
    (fun j i hj => (herror j i hj).1) (fun v hv j i hj z => (herror j i hj).2 v hv z) z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedJetSupportBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedJetSupportLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P : ℝ) : ℝ :=
  allocatedDensityLog (G := G) B α O P + P +
    ∑ j : Fin m,
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) +
        (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1))

theorem allocatedJetSupportLog_bounds (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedJetSupportLog (G := G) B α O P ∧
      allocatedDensityLog (G := G) B α O P ≤ allocatedJetSupportLog (G := G) B α O P ∧
      ∀ j : Fin m,
        (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) +
          (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1) + P ≤ allocatedJetSupportLog (G := G) B α O P := by
  have hQ := (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hj (j : Fin m) : 0 ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) +
        (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1) := by positivity
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hj j)
  unfold allocatedJetSupportLog
  refine ⟨by positivity, by linarith, ?_⟩
  intro j
  have he := Finset.single_le_sum (fun k _ => hj k) (Finset.mem_univ j)
  linarith

theorem allocatedJetSupport_budget (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P R : ℝ} (hP : 0 ≤ P)
    (hR : R ≤ Real.exp P) (j : Fin m) :
    Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) *
      kernelJetEntryAllowance (Fintype.card α) (j.val+1) * R ≤
        Real.exp (allocatedJetSupportLog (G := G) B α O P) := by
  calc
    _ ≤ Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) *
        kernelJetEntryAllowance (Fintype.card α) (j.val+1) * Real.exp P :=
      mul_le_mul_of_nonneg_left hR (mul_nonneg (Nat.cast_nonneg _) (kernelJetEntryAllowance_pos _ _).le)
    _ ≤ Real.exp ((Fintype.card
        (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) +
        (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1)) * Real.exp P :=
      mul_le_mul_of_nonneg_right (nat_mul_kernelEntry_le_exp _ _ _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((allocatedJetSupportLog_bounds (G := G) B α O hP).2.2 j)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixed" => Sum.elim (fun ga : G × Option α => (x (Prod.fst ga) (Prod.snd ga) : ℤ))
  (principalTupleIntegers u)

theorem allocatedPartitionedJet_normalized_bound (j : Fin m) {H : ℝ} (hH : H ≠ 0) :
    ∀ o d, |normalizedIntegerColumns (allocatedPartitionedJetMatrix B U basis S x u v rows j)
      (fun d => H / monomialScale (layerSamplerBox B U basis S) d.val) (fun _ => H) o d| ≤
        kernelJetEntryAllowance (Fintype.card α) (j.val+1) := by
  have hn := allocatedPartitionedInput_bound B U basis S x u v
  simpa only [allocatedPartitionedJetMatrix, integerMappedJetMatrix, integerMappedCubeTuple] using
    normalizedAffineMonomialJetMatrix_bound
      (fun k => Sum.elim fixed (principalTupleIntegers v) (input k none))
      (fun a k => Sum.elim fixed (principalTupleIntegers v) (input k (some a)))
      (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
      (rows j) (layerSamplerBox B U basis S) (fun d => d.property)
      (fun k => hn k none) (fun a k => hn k (some a)) hH

theorem allocatedPartitionedJet_radius_bound (j : Fin m) (i : Fin (n j))
    {P : ℝ} (hP : 0 ≤ P) (hR0 : 0 ≤ R j) (hRP : R j ≤ Real.exp P) :
    ‖matrixSupCLM (normalizedIntegerColumns (allocatedPartitionedJetMatrix B U basis S x u v rows j)
      (allocatedIntegerProfileScales B U basis S j i) (fun _ => (basisAxisScale (basis j) i : ℝ)))‖ * R j ≤
        Real.exp (allocatedJetSupportLog (G := G) B α O P) := by
  have hm := matrixSupCLM_norm_le _ (kernelJetEntryAllowance_pos (Fintype.card α) (j.val+1)).le
    (allocatedPartitionedJet_normalized_bound B U basis S x u v rows j
      (Nat.cast_ne_zero.mpr (basisAxisScale_pos (basis j) i).ne'))
  exact (mul_le_mul_of_nonneg_right hm hR0).trans (allocatedJetSupport_budget (G := G) B α O hP hRP j)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ControlledRefilteredResidueExpansion
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

theorem exists_controlled_refiltered_residue_expansion (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      1 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
            (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
          E.filtration = (pi D).filtration.gradedRefiltration W ∧
          E.lattice = (pi D).lattice.comap
            (NilpotentLieBCHGroup.map
              (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
              ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
          E.GeometryComplexityLE ((p + C) ^ C) ∧
          ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
            ∃ Q : RationalFilteredNilmanifold
                (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
              Q.filtration = E.filtration.quotientTop ∧
              Q.lattice = E.lattice.map
                (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
              Q.GeometryComplexityLE ((p + C) ^ C) ∧
              (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + C) ^ C) ∧
              RefilteredResidueExpansionSpec D a W E Q p q r P ((p + C) ^ C) := by
  obtain ⟨k₀, _, hslowValues⟩ := exists_slow_inverse_control (s + 1) r
  let k := max r k₀
  obtain ⟨a₀, _, hreps⟩ := exists_native_residue_representatives (s + 1)
  obtain ⟨b₀, _, hmodels⟩ := exists_controlled_lower_refiltered_reconstruction s k
  obtain ⟨c₀, _, hexpand⟩ := exists_lower_refiltered_cyclic_expansion s k
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C a₀) ^ a₀
  let B := (T + Polynomial.C b₀) ^ b₀
  let F := (T + Polynomial.C c₀) ^ c₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + B + F)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  classical
  let w₁ := fun _ : Unit => 1
  have hp₀ : 0 ≤ p := by linarith
  obtain ⟨P, m, hP, hm, hPb, hmb, hperiod⟩ :=
    hreps (D a) w₁ (fun _ => by decide) p hp₀ (hD a)
      (by simpa only [Fintype.card_unit, Nat.cast_one] using hp) q hq hqp
  let t := p + (p + a₀) ^ a₀
  let cost := (p + C) ^ C
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp₀.trans hpt
  have hat : (p + a₀) ^ a₀ ≤ t := le_add_of_nonneg_left hp₀
  have hsum : t + (t + b₀) ^ b₀ + (t + c₀) ^ c₀ ≤ cost := by
    simpa [T, B, F, X, t, cost, Polynomial.eval₂_pow] using hbudget p hp₀
  have hb₀ : 0 ≤ (t + b₀) ^ b₀ := pow_nonneg (by positivity) _
  have hc₀ : 0 ≤ (t + c₀) ^ c₀ := pow_nonneg (by positivity) _
  have htCost : t ≤ cost := by linarith
  have hmodelCost : (t + b₀) ^ b₀ ≤ cost := by linarith
  have hfreezeCost : (t + c₀) ^ c₀ ≤ cost := by linarith
  have hcost : 0 ≤ cost := ht.trans htCost
  obtain ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, hrec⟩ :=
    hmodels D a w hF W v₀ hspan ht (hι.trans hpt) (fun i => (hD i).mono (D i) hpt)
      (hκ.trans hpt) (fun i b => (hv i b).trans hpt) m hm
      (hmb.trans (Real.exp_le_exp.mpr hat))
  have hbase := hexpand D a W E Q (hp.trans hpt) hcost hQF
    (LowerRefilteredRecoveryFamily.mono_cost D a W E Q hrec hmodelCost)
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr (hat.trans htCost)), E, hEF, hEL,
    hE.mono E hmodelCost, n, hn, Q, hQF, hQL, hQ.mono Q hmodelCost,
    htarget.mono _ hmodelCost, ?_⟩
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := realification_moduleTopology_t2 Q.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Q', hQ'F, hQ'b, hQ'le, hQ', Z, hZF, hZb, hZle, hZ, hbase⟩ := hbase
  refine ⟨Q', hQ'F, hQ'b, hQ'le, hQ', Z, hZF, hZb, hZle, hZ, ?_⟩
  let := Z.metricSpace
  dsimp only
  intro J₀ freq hfreq N _ I J _ _ A₁ B₁ label ρ η hρ hη hA hB hAsum hBsum hres hcircle
    S hS hpositive hinvariant slow middle rat κ₁ g hκ₁ hfactor hslow hrat hmiddle hdiam
  obtain ⟨anchor, hanchor, hnear⟩ := exists_cyclic_cell_anchors N A₁ hρ hcircle
  choose right left hright hvalue using fun h => hperiod (rat h) (hrat h)
  let r₀ := fun i h => right h (fun _ => label i)
  have hrightGrid (i : I) (h : ZMod N) :
      ((D a).basis.baseChange ℝ).equivFun (r₀ i h).coord ∈ realDenominatorGrid m :=
    (hright h _).2.1
  have hclass (i : I) (h x : ZMod N) (_hx : x ∉ cyclicWrapExceptional h ρ) (hAx : 0 < A₁ i x) :
      (QuotientGroup.mk ((D a).filtration.adaptedPolynomialRealValueHom w₁
        (fun _ => (x.val : ℝ)) (rat h)) : (D a).Space) = QuotientGroup.mk (r₀ i h) := by
    obtain ⟨γ, hγ, heq⟩ := (hvalue h (fun _ => (x.val : ℤ))).1
    have hclass' :
        (QuotientGroup.mk ((D a).filtration.adaptedPolynomialRealValueHom w₁
          (fun _ => ((x.val : ℤ) : ℝ)) (rat h)) : (D a).Space) =
          QuotientGroup.mk (right h (fun _ => ((x.val : ℤ) : ZMod P))) := by
      rw [heq]
      exact QuotientGroup.mk_mul_of_mem _ hγ
    simpa only [Int.cast_natCast, r₀, hres i x hAx] using hclass'
  have hpower {j : ℕ} (hj : j ≤ k) : (p + 2) ^ j ≤ (t + 2) ^ k :=
    (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ p + 2)
      (by linarith : p + 2 ≤ t + 2) j).trans
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t + 2) hj)
  have hslow' (h : ZMod N) : (D a).filtration.PolynomialSlowBound (D a).basis w₁
      (fun _ => (N : ℝ)) (Real.exp ((t + 2) ^ k)) (slow h) :=
    (D a).filtration.polynomialSlowBound_mono (D a).basis w₁
      (fun _ => (N : ℝ)) (fun _ => Nat.cast_pos.mpr (NeZero.pos N))
      (Real.exp_le_exp.mpr (hpower (le_max_left _ _))) (slow h) (hslow h)
  have hleft (i : I) (h : ZMod N) (b : Fin (d a)) :
      |((D a).basis.baseChange ℝ).repr
        ((D a).filtration.adaptedPolynomialRealValueHom w₁ (fun _ => anchor i h) (slow h)).coord b| ≤
          Real.exp ((t + 2) ^ k) := by
    have hinv := ((D a).filtration.polynomialSlowBound_inv_iff (D a).basis w₁
      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)).mpr (hslow h)
    have hval := (hslowValues (D a) w₁ (fun _ => by decide) p hp₀ (hD a)
      (by simpa only [Fintype.card_unit, Nat.cast_one] using hp)
      (fun _ => (N : ℝ)) (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) (slow h)⁻¹ hinv).1
        (fun _ => anchor i h) (fun _ => hanchor i h) b
    have hval' :
        |((D a).basis.baseChange ℝ).repr
          ((D a).filtration.adaptedPolynomialRealValueHom w₁ (fun _ => anchor i h) (slow h)).coord b| ≤
            Real.exp ((p + 2) ^ k₀) := by
      simpa only [map_inv, inv_inv] using hval
    exact hval'.trans (Real.exp_le_exp.mpr (hpower (le_max_right _ _)))
  obtain ⟨U, hU, hUcomplexity, hUempty, err, herr, hmean⟩ :=
    hbase freq hfreq N A₁ B₁ hρ hη hA hB hAsum hBsum S
      (fun h => (hS h).mono hpt) hpositive hinvariant slow middle rat κ₁ g
      hκ₁ hfactor hslow' hmiddle anchor r₀ hanchor hleft hrightGrid hnear hclass hdiam
  refine ⟨U, hU, hUcomplexity, hUempty, err, herr, ?_⟩
  intro h
  calc
    _ ≤ Real.exp ((t + c₀) ^ c₀) * ρ + Real.exp cost * η + 6 * ρ + 3 / N := hmean h
    _ ≤ Real.exp cost * (ρ + η) + 6 * ρ + 3 / N := by
      have hb := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hfreezeCost) hρ.le
      nlinarith

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedPhysicalCoveredDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped Classical

def standardLatticeClosedQuarterBox (J : Type*) [Fintype J] : Set (EuclideanSpace ℝ J) :=
  {x | ∀ i, |x i| ≤ 1 / 4}

theorem standardLatticeClosedQuarterBox_isCompact (J : Type*) [Fintype J] :
    IsCompact (standardLatticeClosedQuarterBox J) := by
  have he : standardLatticeClosedQuarterBox J =
      (PiLp.homeomorph 2 (fun _ : J => ℝ)) ⁻¹'
        Set.Icc (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ)) := by
    ext x
    simp only [standardLatticeClosedQuarterBox, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Icc, Pi.le_def, abs_le, forall_and]
    rfl
  rw [he]
  exact (PiLp.homeomorph 2 (fun _ : J => ℝ)).isClosedEmbedding.isCompact_preimage isCompact_Icc

theorem standardLatticeClosedQuarterBox_subset_smallBox (J : Type*) [Fintype J] :
    standardLatticeClosedQuarterBox J ⊆ standardLatticeSmallBox J := by
  intro x hx i
  exact (hx i).trans_lt (by norm_num)

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem allocatedCoveredDensity_global {α : Type*} [Fintype α] [DecidableEq α]
    {O E : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Fintype (E j)]
    (root : LayerSamplerVariables G I n B → ℤ)
    (A : Matrix α (LayerSamplerVariables G I n B) ℤ) (rows : ∀ j, O j → Finset α)
    (hroot : ∀ k, |(root k : ℝ) / layerSamplerBox B U b S k| ≤ 1)
    (hA : ∀ i k, |(A i k : ℝ) / layerSamplerBox B U b S k| ≤ 1)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
      id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hjet : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4)
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (g : EuclideanJetLayers U O → ℝ) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hlaw : (realDensityMeasure μ (fun y => allocatedCoefficientDensity B U b hb o hR hσ S
      (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d y))).map
      (euclideanCoefficientJetMap U root A rows) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g) :
    (∀ x, mixedCoveredJetCoordinates U o d x ∈
        coveredJetSourceRegion U b d (fun j _ => standardLatticeSmallBox (J j)) →
      g (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) =
        canonicalCoveredArrayDensity U root A rows pivot hpivot
          (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
          (allocatedLayerIntegerPMFs B U b hR hσ S) d x) ∧
    (∀ z ∉ coveredJetChart U b hb bW d ''
        coveredJetSourceRegion U b d (fun j _ => standardLatticeClosedQuarterBox (J j)), g z = 0) := by
  apply coefficientCoveredDensity_global U root A rows pivot hpivot
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S) o b hb bW d μ ν
    (fun j _ => standardLatticeClosedQuarterBox (J j)) (fun j _ => standardLatticeSmallBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_isCompact (J j))
    (fun j _ => standardLatticeSmallBox_isOpen (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (fun _ _ => Set.Subset.rfl) (allocatedLayerWidths_pos B U b hR hσ S)
    (allocatedLayerColumns_chart B U b hR hσ S o hσ1 C hC hchart hsmall)
    (fun j a ha t i => allocatedLayerSupported_jet_quarter B U b hR hσ S root A rows
      hroot hA hσ1 o C hC hchart hjet j a ha t i) g hg hg0 hlaw

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))

local notation "root" => allocatedPhysicalCubeRoot B U b S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x y

theorem allocatedPhysicalCoveredDensity_global
    {O E : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Fintype (E j)]
    (rows : ∀ j, O j → Finset α)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix
      id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    {H : ℝ} (hH : 1 ≤ H) (hc : allocatedPhysicalRootAllowance B U b S c ≤ H)
    (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C H j)
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (g : EuclideanJetLayers U O → ℝ) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hlaw : (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
      (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
      (euclideanCoefficientJetMap U root dirs rows) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g) :
    (∀ z, mixedCoveredJetCoordinates U o d z ∈
        coveredJetSourceRegion U b d (fun j _ => standardLatticeSmallBox (J j)) →
      g (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d z)) =
        canonicalCoveredArrayDensity U root dirs rows pivot hpivot
          (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
          (allocatedLayerIntegerPMFs B U b hR hσ S) d z) ∧
    (∀ z ∉ coveredJetChart U b hb bW d ''
        coveredJetSourceRegion U b d (fun j _ => standardLatticeClosedQuarterBox (J j)), g z = 0) := by
  have hHc := allocatedPhysicalRootAllowance_one_le B U b S c
  have hjet := allocatedPhysicalChartRadius_bound (G := G) B α C hC hH
    (fun j => (hR j).le) hsmall hHc hc
  have hsmallChart := allocatedJetRadius_implies_chartRadius (B := B) (hR := hR) hHc C hC hjet
  apply coefficientCoveredDensity_global U root dirs rows pivot hpivot
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S) o b hb bW d μ ν
    (fun j _ => standardLatticeClosedQuarterBox (J j)) (fun j _ => standardLatticeSmallBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_isCompact (J j))
    (fun j _ => standardLatticeSmallBox_isOpen (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (fun _ _ => Set.Subset.rfl) (allocatedLayerWidths_pos B U b hR hσ S)
    (allocatedLayerColumns_chart B U b hR hσ S o hσ1 C hC hchart hsmallChart)
    (fun j a ha t i => allocatedLayerSupported_jet_root_allowance B U b hR hσ S root dirs rows
      hHc (allocatedPhysicalCube_root_normalized B U b S x y c)
      (allocatedPhysicalCube_directions_normalized B U b S x y)
      hσ1 o C hC hchart hjet j a ha t i) g hg hg0 hlaw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PrincipalCubeSupportedCell
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (P : D → Prop) [DecidablePred P]

local notation "BP" => (fun a : {a // P a} => B (Subtype.val a))
local notation "hP" => (fun a : {a // P a} => h (Subtype.val a))
local notation "embed" => (fun j : PrincipalTupleIndex BP hP => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B h))
local notation "rP" => (fun j : PrincipalTupleIndex BP hP => r (embed j))
local notation "hHP" => (fun j : PrincipalTupleIndex BP hP => hH (embed j))
local notation "conditioned" => FiniteProbabilityWeights.condition (principalTupleWeights B h H hH)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

include hq in
theorem principalSupportedResidue_restrict
    (hsize : ∀ j : PrincipalTupleIndex BP hP, (Fintype.card α + 1) * q ≤ H (embed j)) :
    (conditioned).toPMF.map (principalAxisRestrict P) =
      (principalResidueWeights BP hP (principalAxisLength P H) hHP q hq rP hsize).toPMF := by
  have hinj : Function.Injective embed := by
    intro a b hab
    rcases a with ⟨⟨a, ha⟩, av⟩
    rcases b with ⟨⟨b, hb⟩, bv⟩
    cases hab
    rfl
  have hm := FiniteProbabilityWeights.pi_condition_positive_fiber_marginal
    (fun j => integerScalarCubeWeights α (H j) (hH j))
    (fun j (z : IntegerScalarCubeBox α (H j)) a => ((z a : ℤ) : ZMod q)) r hcell embed hinj
  have hres := principalResidueWeights_eq_condition BP hP (principalAxisLength P H) hHP q hq rP hsize
  have hcond := principalSupportedResidueWeights_eq_pi BP hP (principalAxisLength P H) hHP q rP
    (principalResidueCell_mass_pos BP hP (principalAxisLength P H) hHP q hq rP hsize)
  have hpmf := congrArg (fun p : FiniteProbabilityWeights
    (PrincipalIntegerTuples BP hP α (principalAxisLength P H)) => p.toPMF) (hres.trans hcond)
  have hpi := FiniteProbabilityWeights.toPMF_pi (principalSupportedCoordinateWeights BP hP
    (principalAxisLength P H) hHP q rP (principalResidueCell_mass_pos BP hP (principalAxisLength P H) hHP q hq rP hsize))
  exact hm.trans (hpmf.trans hpi).symm

include hq in
theorem containedSupportedProgressionLaw_restrict
    (hsize : ∀ j : PrincipalTupleIndex BP hP, (Fintype.card α + 1) * q ≤ H (embed j)) :
    (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).toPMF.map
        (principalAxisRestrict P) =
      (containedProgressionResidueLaw BP hP (principalAxisLength P L) (principalAxisLength P H)
        (principalAxisLength P step) (fun j => c (embed j)) (fun j => hL (embed j)) hHP
        (fun j => hsubset (embed j)) q hq rP hsize).toPMF := by
  have hm := congrArg (fun p => p.map (containedProgressionTupleMap BP hP
      (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
      (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j))))
    (principalSupportedResidue_restrict B h H hH q hq r hcell P hsize)
  rw [PMF.map_comp] at hm
  simp only [containedSupportedProgressionLaw, containedProgressionResidueLaw,
    FiniteProbabilityWeights.toPMF_fiberLaw, PMF.map_comp]
  refine Eq.trans ?_ hm
  apply congrArg (fun f : PrincipalIntegerTuples B h α H → PrincipalAxisTuples (α := α) P L =>
    (conditioned).toPMF.map f)
  funext y j
  rfl

end Erdos3

end

section

namespace Erdos3
open scoped Classical BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (P : D → Prop) [DecidablePred P]

local notation "BP" => (fun a : {a // P a} => B (Subtype.val a))
local notation "hP" => (fun a : {a // P a} => h (Subtype.val a))
local notation "embed" => (fun j : PrincipalTupleIndex BP hP => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B h))
local notation "rP" => (fun j : PrincipalTupleIndex BP hP => r (embed j))
local notation "hHP" => (fun j : PrincipalTupleIndex BP hP => hH (embed j))
local notation "conditioned" => FiniteProbabilityWeights.condition (principalTupleWeights B h H hH)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

noncomputable def containedSupportedProgressionAxisLaw :
    FiniteProbabilityWeights (PrincipalAxisTuples (α := α) P L) :=
  (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex BP hP =>
    principalSupportedCoordinateWeights B h H hH q r hcell (embed j))).fiberLaw
      (containedProgressionTupleMap BP hP (principalAxisLength P L) (principalAxisLength P H)
        (principalAxisLength P step) (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j)))

theorem containedSupportedProgressionLaw_partition (f : PrincipalIntegerTuples B h α L → ℂ) :
    (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).complexMean f =
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).complexMean (fun u =>
        (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell (fun a => ¬P a)).complexMean
          (fun v => f (principalAxisJoin P u v))) := by
  let w := principalSupportedCoordinateWeights B h H hH q r hcell
  let map := containedProgressionTupleMap (α := α) B h L H step c hL hsubset
  let wL := FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex BP hP => w (embed j))
  let wR := FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex
    (fun a : {a // ¬P a} => B a.val) (fun a => h a.val) => w ⟨j.1.val,j.2⟩)
  let mapL := containedProgressionTupleMap (α := α) BP hP (principalAxisLength P L) (principalAxisLength P H)
    (principalAxisLength P step) (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j))
  let mapR := containedProgressionTupleMap (α := α) (fun a : {a // ¬P a} => B a.val) (fun a => h a.val)
    (principalAxisLength (fun a => ¬P a) L) (principalAxisLength (fun a => ¬P a) H)
    (principalAxisLength (fun a => ¬P a) step) (fun j => c ⟨j.1.val,j.2⟩)
    (fun j => hL ⟨j.1.val,j.2⟩) (fun j => hsubset ⟨j.1.val,j.2⟩)
  have hjoin (u : PrincipalAxisTuples (α := α) P H) (v : PrincipalAxisTuples (α := α) (fun a => ¬P a) H) :
      map (principalAxisJoin P u v) = principalAxisJoin P (mapL u) (mapR v) := by
    funext j
    rcases j with ⟨a, bv⟩
    by_cases ha : P a <;>
      simp only [map, mapL, mapR, containedProgressionTupleMap, principalAxisJoin, ha, ↓reduceDIte] <;> rfl
  have hpart := principalCoordinateWeights_partition P H w (fun y => f (map y))
  have hpart' := hpart.trans (congrArg (fun g => wL.complexMean g) (funext (fun u =>
    congrArg (fun g => wR.complexMean g) (funext (fun v => congrArg f (hjoin u v))))))
  have hleft := (conditioned).fiberLaw_complexMean map f
  have hright := wL.fiberLaw_complexMean mapL (fun u =>
    (wR.fiberLaw mapR).complexMean (fun v => f (principalAxisJoin P u v)))
  have hinner (u : PrincipalAxisTuples (α := α) P L) :=
    wR.fiberLaw_complexMean mapR (fun v => f (principalAxisJoin P u v))
  have hright' := hright.trans (congrArg (fun g => wL.complexMean g)
    (funext (fun u => hinner (mapL u))))
  exact hleft.trans ((congrArg (fun p => p.complexMean (fun y => f (map y)))
    (principalSupportedResidueWeights_eq_pi B h H hH q r hcell)).trans (hpart'.trans hright'.symm))

include hq in
theorem containedSupportedProgressionAxisLaw_eq_of_size
    (hsize : ∀ j : PrincipalTupleIndex BP hP, (Fintype.card α + 1) * q ≤ H (embed j)) :
    containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P =
      containedProgressionResidueLaw BP hP (principalAxisLength P L) (principalAxisLength P H)
        (principalAxisLength P step) (fun j => c (embed j)) (fun j => hL (embed j)) hHP
        (fun j => hsubset (embed j)) q hq rP hsize := by
  have hres := principalResidueWeights_eq_condition BP hP (principalAxisLength P H) hHP q hq rP hsize
  have hcond := principalSupportedResidueWeights_eq_pi BP hP (principalAxisLength P H) hHP q rP
    (principalResidueCell_mass_pos BP hP (principalAxisLength P H) hHP q hq rP hsize)
  exact congrArg (fun w => w.fiberLaw (containedProgressionTupleMap BP hP
    (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
    (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j)))) (hres.trans hcond).symm

theorem containedSupportedProgressionAxisLaw_cube_support
    (u : PrincipalAxisTuples (α := α) P L)
    (hu : (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight u ≠ 0)
    (j : PrincipalTupleIndex BP hP) :
    IntegerScalarCube (principalAxisLength P L j) (fun a => (u j a : ℤ)) := by
  apply FiniteProbabilityWeights.fiberLaw_support _ _
    (fun u => IntegerScalarCube (principalAxisLength P L j) (fun a => (u j a : ℤ))) _ u hu
  intro z _
  exact containedProgressionCubeMap_cube α _ _ _ _ _ _ (z j)

theorem containedSupportedProgressionLaw_partition_comparison
    (f : PrincipalIntegerTuples B h α L → ℂ) (g : PrincipalAxisTuples (α := α) P L → ℂ) {E : ℝ}
    (hpoint : ∀ u,
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight u ≠ 0 →
      ‖(containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell (fun a => ¬P a)).complexMean
        (fun v => f (principalAxisJoin P u v)) - g u‖ ≤ E) :
    ‖(containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).complexMean f -
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).complexMean g‖ ≤ E := by
  rw [containedSupportedProgressionLaw_partition B h L H step c hL hH hsubset q r hcell P f]
  exact ((containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).norm_complexMean_sub_le
    _ _ (fun _ => E) hpoint).trans_eq (FiniteProbabilityWeights.mean_const _ E)

theorem containedSupportedProgressionLaw_axis_marginal :
    (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).toPMF.map
      (principalAxisRestrict P) =
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).toPMF := by
  let w := principalSupportedCoordinateWeights B h H hH q r hcell
  have hinj : Function.Injective embed := by
    intro a b hab
    rcases a with ⟨⟨a, ha⟩, av⟩
    rcases b with ⟨⟨b, hb⟩, bv⟩
    cases hab
    rfl
  have hraw := FiniteProbabilityWeights.pi_condition_positive_fiber_marginal
    (fun j => integerScalarCubeWeights α (H j) (hH j))
    (fun j (z : IntegerScalarCubeBox α (H j)) a => ((z a : ℤ) : ZMod q)) r hcell embed hinj
  have hpi := FiniteProbabilityWeights.toPMF_pi (fun j : PrincipalTupleIndex BP hP => w (embed j))
  have hraw' : (conditioned).toPMF.map (principalAxisRestrict P) =
      (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex BP hP => w (embed j))).toPMF := hraw.trans hpi.symm
  have hm := congrArg (fun p => p.map (containedProgressionTupleMap BP hP
      (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
      (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j)))) hraw'
  rw [PMF.map_comp] at hm
  have hout := FiniteProbabilityWeights.toPMF_fiberLaw
    (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex BP hP => w (embed j)))
    (containedProgressionTupleMap BP hP (principalAxisLength P L) (principalAxisLength P H)
      (principalAxisLength P step) (fun j => c (embed j)) (fun j => hL (embed j)) (fun j => hsubset (embed j)))
  simp only [containedSupportedProgressionLaw, containedSupportedProgressionAxisLaw,
    FiniteProbabilityWeights.toPMF_fiberLaw, PMF.map_comp]
  refine Eq.trans ?_ (hm.trans hout.symm)
  apply congrArg (fun f : PrincipalIntegerTuples B h α H → PrincipalAxisTuples (α := α) P L =>
    (conditioned).toPMF.map f)
  funext y j
  rfl

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped Classical BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (P : D → Prop) [DecidablePred P]

local notation "BP" => (fun a : {a // P a} => B (Subtype.val a))
local notation "hP" => (fun a : {a // P a} => h (Subtype.val a))
local notation "embed" => (fun j : PrincipalTupleIndex BP hP => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B h))
local notation "rP" => (fun j : PrincipalTupleIndex BP hP => r (embed j))
local notation "hHP" => (fun j : PrincipalTupleIndex BP hP => hH (embed j))
local notation "conditioned" => FiniteProbabilityWeights.condition (principalTupleWeights B h H hH)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

theorem containedSupportedProgressionLaw_integral_comparison
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → PrincipalIntegerTuples B h α L → ℂ) (hf : ∀ y, Integrable (fun p => f p y) μ)
    (g : PrincipalAxisTuples (α := α) P L → ℂ) {E : ℝ}
    (hpoint : ∀ u,
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight u ≠ 0 →
      ‖(∫ p, (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell (fun a => ¬P a)).complexMean
        (fun v => f p (principalAxisJoin P u v)) ∂μ) - g u‖ ≤ E) :
    ‖(∫ p, (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).complexMean (f p) ∂μ) -
      (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).complexMean g‖ ≤ E := by
  rw [FiniteProbabilityWeights.integral_complexMean _ μ f hf]
  apply containedSupportedProgressionLaw_partition_comparison B h L H step c hL hH hsubset q r hcell P
  intro u hu
  have he := (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell (fun a => ¬P a)).integral_complexMean
    μ (fun p v => f p (principalAxisJoin P u v)) (fun v => hf (principalAxisJoin P u v))
  exact he ▸ hpoint u hu

end Erdos3

end

section

namespace Erdos3
open scoped Classical BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)

theorem principalTupleWeights_weight_pos_of_cube (y : PrincipalIntegerTuples B h α L)
    (hy : ∀ j, IntegerScalarCube (L j) (fun a => (y j a : ℤ))) :
    0 < (principalTupleWeights B h L hL).weight y := by
  apply Finset.prod_pos
  intro j _
  apply (FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ (y j)).mpr
  refine ⟨(mem_integerScalarCubeSet (L j) (y j)).mpr (hy j), ?_⟩
  let : Nonempty (IntegerScalarCubeBox α (L j)) := ⟨y j⟩
  change 0 < (Fintype.card (IntegerScalarCubeBox α (L j)) : ℝ)⁻¹
  positivity

theorem principalResidueCell_pos_of_cube (q : ℕ) (y : PrincipalIntegerTuples B h α L)
    (hy : ∀ j, IntegerScalarCube (L j) (fun a => (y j a : ℤ))) :
    0 < (principalTupleWeights B h L hL).mass
      (Finset.univ.filter (fun z => principalResidueLabel q z = principalResidueLabel q y)) := by
  apply lt_of_lt_of_le (principalTupleWeights_weight_pos_of_cube B h L hL y hy)
  exact Finset.single_le_sum (fun z _ => (principalTupleWeights B h L hL).nonneg z)
    (by simp : y ∈ Finset.univ.filter (fun z => principalResidueLabel q z = principalResidueLabel q y))

omit [Fintype D] [DecidableEq D] [DecidableEq α]
  [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] in
theorem principalAxisJoin_cube (P : D → Prop) [DecidablePred P]
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun a => ¬P a) L)
    (hu : ∀ j, IntegerScalarCube (principalAxisLength P L j) (fun a => (u j a : ℤ)))
    (hv : ∀ j, IntegerScalarCube (principalAxisLength (fun a => ¬P a) L j) (fun a => (v j a : ℤ))) :
    ∀ j, IntegerScalarCube (L j) (fun a => (principalAxisJoin P u v j a : ℤ)) := by
  rintro ⟨a, bv⟩
  by_cases ha : P a
  · simpa only [principalAxisJoin, ha, ↓reduceDIte, principalAxisLength] using hu ⟨⟨a, ha⟩, bv⟩
  · simpa only [principalAxisJoin, ha, ↓reduceDIte, principalAxisLength] using hv ⟨⟨a, ha⟩, bv⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRefinedJointTolerance
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedJointAccuracyLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E : ℝ) : ℝ :=
  E + Fintype.card (LayerSamplerAxis I n) + 3 +
    Fintype.card (LayerSamplerAxis I n) *
      (2+(m*2^(m+1) : ℕ)*P+allocatedDensityLog (G := G) B α O P)

theorem allocatedJointAccuracyLog_nonneg (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ allocatedJointAccuracyLog (G := G) B α O P E := by
  have hQ := (allocatedDensityLog_bounds (G := G) B α O hP).1
  unfold allocatedJointAccuracyLog
  positivity

theorem allocatedJointAccuracy_spec (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E η : ℝ} {M : ℕ}
    (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηE : η⁻¹ ≤ Real.exp E) :
    let ε := maskedProductAccuracy (Fintype.card (LayerSamplerAxis I n))
      (layerKernelIndexBound m M) (Real.exp (allocatedDensityLog (G := G) B α O P)) η
    0 < ε ∧ ε ≤ 1 ∧ ε⁻¹ ≤ Real.exp (allocatedJointAccuracyLog (G := G) B α O P E) := by
  dsimp only
  refine ⟨maskedProductAccuracy_pos _ (Nat.cast_nonneg _) (Real.exp_pos _).le hη,
    maskedProductAccuracy_le_one _ (Nat.cast_nonneg _) (Real.exp_pos _).le hη1, ?_⟩
  exact maskedProductAccuracy_inverse_exp _ (Nat.cast_nonneg _) (Real.exp_pos _).le hη
    (by positivity) (allocatedDensityLog_bounds (G := G) B α O hP).1
    (layerKernelIndexBound_le_exp m hMP) le_rfl hηE

noncomputable def allocatedJointTupleCutoff (α : Type*) [Fintype α] [DecidableEq α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P : ℝ) (M : ℕ) (η : ℝ) : ℕ :=
  scalarTupleToleranceCutoff α (PrincipalTupleIndex B (layerSamplerDegree I n)) (M^(m+1))
    (maskedJointTupleBudget α (Fintype.card (LayerSamplerAxis I n))
      (layerKernelIndexBound m M) (Real.exp (allocatedDensityLog (G := G) B α O P))) (η/2)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedJointTupleCutoff_spec {P η : ℝ} {M modulus : ℕ}
    (hP : 0 ≤ P) (hM : 0 < M) (hη : 0 < η) (hη1 : η ≤ 1)
    (hmodulus : modulus ≤ M^(m+1))
    (hlarge : allocatedJointTupleCutoff (G := G) B α O P M η ≤ S.value) :
    let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
    let W : ℝ := layerKernelIndexBound m M
    let ε := maskedProductAccuracy (Fintype.card (LayerSamplerAxis I n)) W C η
    (∀ d, (Fintype.card α+1)*modulus ≤ lengths d) ∧
      (∀ d, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/lengths d) <
        volume.real (scalarCubeDomain α)) ∧
      Fintype.card {a // ¬grid a} * ε * (1+W*C+ε)^Fintype.card {a // ¬grid a} +
        W^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
          (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
          (Fintype.card {a // ¬grid a}) C C lengths modulus ≤ η := by
  let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
  let W : ℝ := layerKernelIndexBound m M
  let K := maskedJointTupleBudget α (Fintype.card (LayerSamplerAxis I n)) W C
  have hK : 0 ≤ K := maskedJointTupleBudget_nonneg α _ (Nat.cast_nonneg _) C.coe_nonneg
  have hc := principalAxisTupleIndex_card_le B (layerSamplerDegree I n) (fun a => ¬grid a)
  have hcard := scalarTupleToleranceCutoff_card_le α
    (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
    (PrincipalTupleIndex B (layerSamplerDegree I n)) hc modulus hK (half_pos hη).le
  have hmod := scalarTupleToleranceCutoff_mono_modulus α
    (PrincipalTupleIndex B (layerSamplerDegree I n)) hmodulus hK (half_pos hη).le
  have hlen (d) : scalarTupleToleranceCutoff α
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
      modulus K (η/2) ≤ lengths d := by
    rw [allocatedPrincipalSides_long_restricted]
    exact hcard.trans (hmod.trans hlarge)
  have ht := scalarTupleToleranceCutoff_spec α
    (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
    (half_pos hη) hlen
  refine ⟨ht.2.1, ht.2.2.1, ?_⟩
  have hn : Fintype.card {a // ¬grid a} ≤ Fintype.card (LayerSamplerAxis I n) := Fintype.card_subtype_le _
  have hW : 1 ≤ W := by
    change (1 : ℝ) ≤ (layerKernelIndexBound m M : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  have hC : 1 ≤ C := by
    exact_mod_cast Real.one_le_exp_iff.mpr (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hr := maskedProductAccuracy_error hn (zero_le_one.trans hW) C.coe_nonneg hη hη1
  have hq := (maskedJointTupleQuadrature_le
    (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
    hn hW C hC lengths modulus).trans ht.2.2.2
  exact (add_le_add hr hq).trans (by linarith)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedRefinedJointTupleCutoff (α : Type*) [Fintype α] [DecidableEq α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P : ℝ) (M Q : ℕ) (η : ℝ) : ℕ :=
  scalarTupleToleranceCutoff α (PrincipalTupleIndex B (layerSamplerDegree I n)) Q
    (maskedJointTupleBudget α (Fintype.card (LayerSamplerAxis I n))
      (layerKernelIndexBound m M) (Real.exp (allocatedDensityLog (G := G) B α O P))) (η/2)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedRefinedJointTupleCutoff_spec {P η : ℝ} {M modulus Q : ℕ}
    (hP : 0 ≤ P) (hM : 0 < M) (hη : 0 < η) (hη1 : η ≤ 1)
    (hmodulus : modulus ≤ Q)
    (hlarge : allocatedRefinedJointTupleCutoff (G := G) B α O P M Q η ≤ S.value) :
    let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
    let W : ℝ := layerKernelIndexBound m M
    let ε := maskedProductAccuracy (Fintype.card (LayerSamplerAxis I n)) W C η
    (∀ d, (Fintype.card α+1)*modulus ≤ lengths d) ∧
      (∀ d, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/lengths d) <
        volume.real (scalarCubeDomain α)) ∧
      Fintype.card {a // ¬grid a} * ε * (1+W*C+ε)^Fintype.card {a // ¬grid a} +
        W^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
          (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
          (Fintype.card {a // ¬grid a}) C C lengths modulus ≤ η := by
  let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
  let W : ℝ := layerKernelIndexBound m M
  let K := maskedJointTupleBudget α (Fintype.card (LayerSamplerAxis I n)) W C
  have hK : 0 ≤ K := maskedJointTupleBudget_nonneg α _ (Nat.cast_nonneg _) C.coe_nonneg
  have hc := principalAxisTupleIndex_card_le B (layerSamplerDegree I n) (fun a => ¬grid a)
  have hcard := scalarTupleToleranceCutoff_card_le α
    (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
    (PrincipalTupleIndex B (layerSamplerDegree I n)) hc modulus hK (half_pos hη).le
  have hmod := scalarTupleToleranceCutoff_mono_modulus α
    (PrincipalTupleIndex B (layerSamplerDegree I n)) hmodulus hK (half_pos hη).le
  have hlen (d) : scalarTupleToleranceCutoff α
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
      modulus K (η/2) ≤ lengths d := by
    rw [allocatedPrincipalSides_long_restricted]
    exact hcard.trans (hmod.trans hlarge)
  have ht := scalarTupleToleranceCutoff_spec α
    (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val))
    (half_pos hη) hlen
  refine ⟨ht.2.1, ht.2.2.1, ?_⟩
  have hn : Fintype.card {a // ¬grid a} ≤ Fintype.card (LayerSamplerAxis I n) := Fintype.card_subtype_le _
  have hW : 1 ≤ W := by
    change (1 : ℝ) ≤ (layerKernelIndexBound m M : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  have hC : 1 ≤ C := by
    exact_mod_cast Real.one_le_exp_iff.mpr (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hr := maskedProductAccuracy_error hn (zero_le_one.trans hW) C.coe_nonneg hη hη1
  have hq := (maskedJointTupleQuadrature_le
    (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
    hn hW C hC lengths modulus).trans ht.2.2.2
  exact (add_le_add hr hq).trans (by linarith)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedIntegerSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedIntegerKernelPMF_zero_off_box (j : Fin m) (i : Fin (n j))
    (hσ1 : σ j ≤ 1) (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i)
    {P : ℝ} (hP : 0 ≤ P) (hRP : R j ≤ Real.exp P) (z : O j → ℤ)
    (hz : z ∉ rectangularWeightIndices (fun _ => 0) (fun _ => (basisAxisScale (basis j) i : ℝ))
      (Real.exp (allocatedJetSupportLog (G := G) B α O P))) :
    allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i hσ1 henormous z = 0 := by
  exact coefficientImagePMF_zero_off_box (allocatedPartitionedJetMatrix B U basis S x u v rows j)
    (allocatedIntegerProfileScales B U basis S j i) (fun _ => (basisAxisScale (basis j) i : ℝ))
    (allocatedIntegerProfileScales_pos B U basis S j i)
    (fun _ => Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
    (affineProductProfile (allocatedIntegerProfileCenters (G := G) B R j i)
      (allocatedIntegerProfileWidths B R σ j i))
    (affineProductProfile_nonneg _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i))
    (allocatedIntegerProfile_support B hR hσ j i hσ1)
    (allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)
    (allocatedPartitionedJet_radius_bound B U basis S x u v rows j i hP (hR j).le hRP) z hz

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m)
variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ((scalarKernelIntegerJet x (j.val+1) rows).submatrix id s).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixed" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ)/(S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)
local notation "radius" => NNReal.mk (R j) (le_of_lt (hR j))
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j

section Continuous

variable (i : I j)
local notation "scale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) 1
local notation "pivot" => normalizedPivotEquiv (Matrix.submatrix (scalarKernelIntegerJet x (j.val+1) rows) id s) hA
  (fun o => scale (s o)) (fun _ => 1)
  (fun o => kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr (LayerSamplerScale.positive S)) zero_lt_one (s o))
  (fun _ => zero_lt_one)
local notation "free" => matrixSupCLM (normalizedIntegerColumns
  (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) rows) s)
  (fun d => scale (Subtype.val d)) (fun _ => 1))

include hσ in
theorem allocatedContinuousKernelDensity_support_data (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (hy : ‖y‖ ≤ 1) (z : O → ℝ)
    (hz : (normalizedJetOutputRadius α (AllocatedNonkernelCoefficient (G := G) B j)
      pivot free (j.val+1) radius radius : ℝ) < ‖z‖) :
    allocatedContinuousKernelDensity B U basis S j i x u rows s hA y z = 0 := by
  have hs := affineSelectedJetDensity_output_support s pivot free (allocatedNonkernelExponent B j)
    input fixed (allocatedPartitionedInput_frozen_bound B U basis S x u) rows
    (allocatedNonkernelExponent_degree B j)
    (allocatedContinuousProfileCenters (G := G) B R j i ∘ reindex)
    (allocatedContinuousProfileWidths (G := G) B R σ j i ∘ reindex)
    (fun d => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex d)) radius
    (fun d => allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex d)) y hy z hz
  exact hs

end Continuous

section Integer

variable (i : Fin (n j))
local notation "height" => (basisAxisScale (basis j) i : ℝ)
local notation "heightPos" => Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
local notation "scale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) height
local notation "pivot" => normalizedPivotEquiv (Matrix.submatrix (scalarKernelIntegerJet x (j.val+1) rows) id s) hA
  (fun o => scale (s o)) (fun _ => height)
  (fun o => kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr (LayerSamplerScale.positive S)) heightPos (s o))
  (fun _ => heightPos)
local notation "free" => matrixSupCLM (normalizedIntegerColumns
  (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) rows) s)
  (fun d => scale (Subtype.val d)) (fun _ => height))

include hσ in
theorem allocatedIntegerKernelDensity_support_data (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (hy : ‖y‖ ≤ 1) (z : O → ℝ)
    (hz : (normalizedJetOutputRadius α (AllocatedNonkernelCoefficient (G := G) B j)
      pivot free (j.val+1) radius radius : ℝ) < ‖z‖) :
    allocatedIntegerKernelDensity B U basis S j i x u rows s hA y z = 0 := by
  have hs := affineSelectedJetDensity_output_support s pivot free (allocatedNonkernelExponent B j)
    input fixed (allocatedPartitionedInput_frozen_bound B U basis S x u) rows
    (allocatedNonkernelExponent_degree B j)
    (allocatedIntegerProfileCenters (G := G) B R j i ∘ reindex)
    (allocatedIntegerProfileWidths (G := G) B R σ j i ∘ reindex)
    (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) radius
    (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)) y hy z hz
  exact hs

end Integer
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [dG : DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m,
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "radius" j => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" j => NNReal.mk
  (allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (Fin.val j+1))))
  (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))
local notation "outputRadius" => Real.exp (allocatedJetSupportLog (G := G) B α O P)

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedKernelRadius_bound (j : Fin m) {H : ℝ} (hH : 0 < H) :
    let E := normalizedPivotEquiv _ (hA j)
      (fun o => kernelJetCoefficientScale G (j.val+1) S.value H (s j o)) (fun _ => H)
      (fun o => kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) hH (s j o))
      (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns
      (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) (rows j)) (s j))
      (fun d => kernelJetCoefficientScale G (j.val+1) S.value H d.val) (fun _ => H))
    (normalizedJetOutputRadius α (AllocatedNonkernelCoefficient (G := G) B j) E F
      (j.val+1) (radius j) (radius j) : ℝ) ≤ outputRadius := by
  have hp' : 0 ≤ 4*(P+8) := by positivity
  have hPP : Real.exp P ≤ Real.exp (4*(P+8)) := Real.exp_le_exp.mpr (by linarith)
  have hf := fixedKernel_family_output_bound (N := AllocatedNonkernelCoefficient (G := G) B)
    S.positive hM x (fun j : Fin m => j.val+1) rows s hA hi
    (fun j => delta j) (fun j => radius j)
    (fun j => allocatedUnitProfileWidth_pos (hR j) (hσ j) _) hp' (hMP.trans hPP)
    (fun j => (hRP j).trans hPP)
    (fun j => allocatedUnitProfileWidth_inverse_exp _ hP (hR j) (hσ j) (hRi j) (hσi j) (hcount j))
    (fun _ => H) (fun _ => hH)
  have hlog := (allocatedDensityLog_bounds (G := G) B α O hP).2.1.trans
    (allocatedJetSupportLog_bounds (G := G) B α O hP).2.1
  exact (NNReal.coe_le_coe.mpr (hf.2.2.2 j)).trans (Real.exp_le_exp.mpr hlog)

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

theorem allocatedContinuousKernelDensity_zero_off_box (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : I j)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (hy : ‖y‖ ≤ 1) (z : O j → ℝ) (hz : outputRadius < ‖z‖) :
    allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z = 0 := by
  cases Subsingleton.elim dG (Classical.decEq G)
  have hr := allocatedKernelRadius_bound B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount j
    (H := 1) zero_lt_one
  have hz' := hr.trans_lt hz
  exact allocatedContinuousKernelDensity_support_data B U basis hR hσ S j x u (rows j) (s j) (hA j) i
    (hσ1 j) y hy z hz'

theorem allocatedIntegerKernelDensity_zero_off_box (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : Fin (n j))
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (hy : ‖y‖ ≤ 1) (z : O j → ℤ)
    (hz : z ∉ rectangularWeightIndices (fun _ => 0) (fun _ => (basisAxisScale (basis j) i : ℝ)) outputRadius) :
    allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y
      (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ)) = 0 := by
  cases Subsingleton.elim dG (Classical.decEq G)
  have hH : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hn : outputRadius < ‖fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ)‖ :=
    lt_of_not_ge (fun h => hz (mem_rectangularWeightIndices_zero_of_norm_le _ (fun _ => hH) z h))
  have hr := allocatedKernelRadius_bound B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount j hH
  have hz' := hr.trans_lt hn
  exact allocatedIntegerKernelDensity_support_data B U basis hR hσ S j x u (rows j) (s j) (hA j) i
    (hσ1 j) y hy _ hz'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoveredJetAmbientLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule _root_.Set
open scoped Classical

theorem smallBoxTorusKernel_recover {D : Type*} [Fintype D]
    (H : (D → ℝ) → ℝ) (y : D → UnitAddCircle) (hy : smallBoxTorusKernel H y ≠ 0) :
    ∃ z : D → ℝ, (∀ i, (z i : UnitAddCircle) = y i) ∧ H z ≠ 0 := by
  let a : D → ℝ := fun i => (AddCircle.equivIoc 1 0 (y i)).val
  have hn : ∃ n : D → ℤ, H (fun i => a i + (n i : ℝ)) ≠ 0 := by
    by_contra h
    have hz : ∀ n : D → ℤ, H (fun i => a i + (n i : ℝ)) = 0 := by
      simpa only [not_exists, not_not] using h
    apply hy
    change (∑' n : D → ℤ, H (fun i => a i + (n i : ℝ))) = 0
    simp only [hz, tsum_zero]
  obtain ⟨n, hn⟩ := hn
  refine ⟨fun i => a i + (n i : ℝ), ?_, hn⟩
  intro i
  have hz : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n i, by simp⟩
  simpa only [AddCircle.coe_add, hz, add_zero, a] using (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := y i))

namespace VectorPolynomial

variable {m : ℕ} {O J I Q : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (Q j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem coveredJetAmbientTorus_smallBox_mem_chart (y : EuclideanJetLayers U O)
    (v : JetAmbientIndex O J → ℝ)
    (hv : ∀ a, (v a : UnitAddCircle) = coveredJetAmbientTorus U d y a)
    (hsmall : ∀ a, |v a| < 1 / 2) :
    y ∈ mixedCoveredJetChart U o b hb bW d ''
      mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeSmallBox (J j)) := by
  rw [mixedCoveredJetChart_image, coveredJetChart_image]
  intro j _ t _
  let Γ := (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective Γ (quotientIntegerCover Γ d (y j t))
  have hphase (i : J j) : (w.val i : UnitAddCircle) = (v ⟨j, t, i⟩ : UnitAddCircle) := by
    have h := hv ⟨j, t, i⟩
    change (v ⟨j, t, i⟩ : UnitAddCircle) = subspaceAmbientTorus (U j)
      (euclideanSubspaceTorusEquiv (U j) (quotientIntegerCover Γ d (y j t))) i at h
    rw [← hw, euclideanSubspaceTorusEquiv_mk, subspaceAmbientTorus_mk, euclideanSubspaceArrayEquiv_apply] at h
    exact h.symm
  let p := (EuclideanSpace.equiv (J j) ℝ).symm (fun i => v ⟨j, t, i⟩)
  have hp : w.val - p ∈ standardEuclideanLattice (J j) := by
    apply (mem_standardEuclideanLattice (J j) _).mpr
    intro i
    have hz : ((w.val i - v ⟨j, t, i⟩ : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hphase, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    refine ⟨k, ?_⟩
    change (k : ℝ) = w.val i - v ⟨j, t, i⟩
    simpa only [zsmul_eq_mul, mul_one] using hk
  obtain ⟨z, hz, hq⟩ := exists_normalized_chart_lift (euclideanSubspace (U j)) (b j) (hb j) w p hp
  refine ⟨z, ?_, hq.trans hw⟩
  change normalizedLatticePoint (euclideanSubspace (U j)) (b j) z ∈ standardLatticeSmallBox (J j)
  rw [hz]
  exact fun i => hsmall ⟨j, t, i⟩

end VectorPolynomial
end Erdos3

end

end OAI
end

