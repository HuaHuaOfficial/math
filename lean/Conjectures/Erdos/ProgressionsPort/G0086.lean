import Conjectures.Erdos.ProgressionsPort.G0080
import Conjectures.Erdos.ProgressionsPort.G0083

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.NativeRetainedIntegerMultilinearQuadruples
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def cyclicBranchOffset {N : ℕ} (h : ZMod N) (branch : Bool) : ℤ :=
  (h.val : ℤ) - if branch then (N : ℤ) else 0

theorem cyclicTranslationOffset_eq_branch {N : ℕ} (h : ZMod N) (a : ℕ) :
    cyclicTranslationOffset h a = cyclicBranchOffset h (decide (N - h.val ≤ a)) := by
  by_cases hwrap : N - h.val ≤ a <;> simp [cyclicTranslationOffset, cyclicBranchOffset, hwrap]

theorem exists_two_shift_integer_interval {N : ℕ} [NeZero N]
    (f R : ℤ → ℂ) (h h0 : ZMod N) {rho : ℝ} (hrho : 0 < rho)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hcorr : rho ≤ ‖𝔼 x : ZMod N,
      f x.val * R ((x + h).val : ℤ) * star (R ((x + h0).val : ℤ))‖) :
    ∃ (branch branch0 : Bool) (a len : ℕ), 0 < len ∧ a + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      rho / 20 ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        f n * R (n + cyclicBranchOffset h branch) * star (R (n + cyclicBranchOffset h0 branch0))‖ ∧
      rho / 20 ≤ (len : ℝ) / N := by
  let shifts : Fin 2 → ZMod N := ![h, h0]
  let u : Fin 2 → ℤ → ℂ := ![(fun n => star (R n)), R]
  have heval (x : ZMod N) : translatedCyclicProduct shifts u x =
      star (R ((x + h).val : ℤ)) * R ((x + h0).val : ℤ) := by
    simp [translatedCyclicProduct, shifts, u, Fin.prod_univ_two, add_comm]
  have hucap (x : ZMod N) : ‖translatedCyclicProduct shifts u x‖ ≤ 1 := by
    rw [heval, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _)).trans (hR _)
  have hc : rho ≤ ‖finiteCorrelation Finset.univ (fun x : ZMod N => f x.val)
      (translatedCyclicProduct shifts u)‖ := by
    convert hcorr using 1
    congr 1
    unfold finiteCorrelation
    apply Finset.expect_congr rfl
    intro x _
    rw [heval]
    simp only [star_mul, star_star]
    ring
  obtain ⟨a, hlen, hbound, hshort, hcor, hvol⟩ := exists_correlating_integer_product_interval
    shifts u (fun x : ZMod N => f x.val) hrho (by norm_num : (0 : ℝ) < 1)
    (fun x => hf x.val) hucap hc
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hcor hvol
  let branch := decide (N - h.val ≤ a.val)
  let branch0 := decide (N - h0.val ≤ a.val)
  let len := intervalCutUpper (commonCyclicCuts shifts) N a.val - a.val
  have hprod (n : ℤ) : (∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) =
      star (R (n + cyclicBranchOffset h branch)) * R (n + cyclicBranchOffset h0 branch0) := by
    simp only [Fin.prod_univ_two, shifts, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      cyclicTranslationOffset_eq_branch, branch, branch0]
    rfl
  have heq : finiteCorrelation (Finset.Ico (a.val : ℤ) (a.val + len))
      (fun n => f ((n : ZMod N).val : ℤ))
      (fun n => ∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) =
      𝔼 n ∈ Finset.Ico (a.val : ℤ) (a.val + len),
        f n * R (n + cyclicBranchOffset h branch) * star (R (n + cyclicBranchOffset h0 branch0)) := by
    unfold finiteCorrelation
    apply Finset.expect_congr rfl
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hrep : (((n : ZMod N).val : ℕ) : ℤ) = n := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    change f (((n : ZMod N).val : ℕ) : ℤ) *
      star (∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) = _
    rw [hrep, hprod, star_mul, star_star]
    ring
  refine ⟨branch, branch0, a.val, len, hlen, hbound, hshort, ?_, ?_⟩
  · rw [← heq]
    exact hcor
  · exact hvol

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_fourPoint_integer_interval {N : ℕ} [NeZero N]
    (f₁ f₂ f₃ f₄ : ℤ → ℂ) (a : ZMod N) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B)
    (hbound : ∀ x : ZMod N,
      ‖fourPointProduct (fun x : ZMod N => f₁ x.val) (fun x : ZMod N => f₂ x.val)
        (fun x : ZMod N => f₃ x.val) (fun x : ZMod N => f₄ x.val) a x‖ ≤ B)
    (hcorr : ρ ≤ ‖𝔼 x : ZMod N,
      fourPointProduct (fun x : ZMod N => f₁ x.val) (fun x : ZMod N => f₂ x.val)
        (fun x : ZMod N => f₃ x.val) (fun x : ZMod N => f₄ x.val) a x‖) :
    ∃ (branch : Bool) (c len : ℕ), 0 < len ∧ c + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      ρ / 20 ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
        fourPointProduct f₁ f₂ f₃ f₄ (cyclicBranchOffset a branch) n‖ ∧
      ρ / (20 * B) ≤ (len : ℝ) / N := by
  let shifts : Fin 2 → ZMod N := ![0, a]
  let u : Fin 2 → ℤ → ℂ := ![(fun n => f₁ n * star (f₃ n)), (fun n => star (f₂ n) * f₄ n)]
  have heval (x : ZMod N) : star (translatedCyclicProduct shifts u x) =
      fourPointProduct (fun x : ZMod N => f₁ x.val) (fun x : ZMod N => f₂ x.val)
        (fun x : ZMod N => f₃ x.val) (fun x : ZMod N => f₄ x.val) a x := by
    simp only [translatedCyclicProduct, shifts, u, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, star_mul, star_star,
      fourPointProduct, add_comm a x]
    ring
  have hu (x : ZMod N) : ‖translatedCyclicProduct shifts u x‖ ≤ B := by
    rw [← norm_star, heval]
    exact hbound x
  have hc : ρ ≤ ‖finiteCorrelation Finset.univ (fun _ : ZMod N => (1 : ℂ))
      (translatedCyclicProduct shifts u)‖ := by
    simpa only [finiteCorrelation, one_mul, heval] using hcorr
  obtain ⟨c, hlen, hN, hshort, hcor, hvol⟩ := exists_correlating_integer_product_interval
    shifts u (fun _ : ZMod N => (1 : ℂ)) hρ hB (fun _ => by norm_num) hu hc
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hcor hvol
  let len := intervalCutUpper (commonCyclicCuts shifts) N c.val - c.val
  have hcN : c.val < N := by omega
  have hoff : cyclicTranslationOffset (shifts 0) c.val = 0 := by
    simp [shifts, cyclicTranslationOffset, Nat.not_le.mpr hcN]
  let branch := decide (N - a.val ≤ c.val)
  have hprod (n : ℤ) : star (∏ i, u i (n + cyclicTranslationOffset (shifts i) c.val)) =
      fourPointProduct f₁ f₂ f₃ f₄ (cyclicBranchOffset a branch) n := by
    rw [Fin.prod_univ_two, hoff]
    simp only [u, shifts, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      cyclicTranslationOffset_eq_branch, star_mul, star_star, fourPointProduct, branch]
    ring
  refine ⟨branch, c.val, len, hlen, hN, hshort, ?_, ?_⟩
  · simpa only [finiteCorrelation, one_mul, hprod] using hcor
  · exact hvol

end Erdos3

end

section

namespace Erdos3.NativeCrossWitnesses

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f₀ f₁ : ZMod N → ℂ}
  {m : ZMod N → ZMod N → ℂ} {H : Finset (ZMod N)}
  (U : NativeCrossWitnesses s N p f₀ f₁ m H)

noncomputable def integerLower (h : H) (n : ℤ) : ℂ := (U h).test.eval (fun _ => n)

noncomputable def integerProduct (M : ZMod N → ℤ → ℂ) (h : H) (n : ℤ) : ℂ :=
  M h.val n * U.integerLower h n

theorem integerLower_val (h : H) (x : ZMod N) : U.integerLower h x.val = U.lower h x := rfl

theorem integerProduct_val (M : ZMod N → ℤ → ℂ)
    (hM : ∀ h x, m h x = M h x.val) (h : H) (x : ZMod N) :
    U.integerProduct M h x.val = U.product h x := by
  rw [integerProduct, integerLower_val, product, hM]
  rfl

theorem extension_quadruple_integer (M : ZMod N → ℤ → ℂ)
    (hM : ∀ h x, m h x = M h x.val) (a h k : ZMod N)
    (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H) :
    additiveQuadrupleCorrelation U.extension a h k =
      ‖𝔼 x : ZMod N,
        fourPointProduct (fun x : ZMod N => U.integerProduct M ⟨h, h₁⟩ x.val)
          (fun x : ZMod N => U.integerProduct M ⟨h - a, h₂⟩ x.val)
          (fun x : ZMod N => U.integerProduct M ⟨k, h₃⟩ x.val)
          (fun x : ZMod N => U.integerProduct M ⟨k - a, h₄⟩ x.val) a x‖ := by
  simp only [additiveQuadrupleCorrelation, fourPointProduct, U.integerProduct_val M hM,
    U.extension_of_mem h h₁, U.extension_of_mem (h - a) h₂,
    U.extension_of_mem k h₃, U.extension_of_mem (k - a) h₄]

theorem exists_integer_quadruple_interval (M : ZMod N → ℤ → ℂ)
    (hM : ∀ h x, m h x = M h x.val) (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (a h k : ZMod N) (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H)
    {ρ : ℝ} (hρ : 0 < ρ) (hcorr : ρ ≤ additiveQuadrupleCorrelation U.extension a h k) :
    ∃ (branch : Bool) (c len : ℕ), 0 < len ∧ c + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      ρ / 20 ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
        fourPointProduct (U.integerProduct M ⟨h, h₁⟩) (U.integerProduct M ⟨h - a, h₂⟩)
          (U.integerProduct M ⟨k, h₃⟩) (U.integerProduct M ⟨k - a, h₄⟩)
          (cyclicBranchOffset a branch) n‖ ∧
      ρ / (20 * Real.exp (4 * p)) ≤ (len : ℝ) / N := by
  apply exists_fourPoint_integer_interval _ _ _ _ a hρ (Real.exp_pos _)
  · intro x
    simp only [fourPointProduct, U.integerProduct_val M hM, norm_mul, norm_star]
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp p * Real.exp p :=
        mul_le_mul (mul_le_mul (mul_le_mul (U.product_norm hm _ _) (U.product_norm hm _ _)
          (norm_nonneg _) (Real.exp_nonneg _)) (U.product_norm hm _ _)
          (norm_nonneg _) (by positivity)) (U.product_norm hm _ _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · rwa [← U.extension_quadruple_integer M hM a h k h₁ h₂ h₃ h₄]

theorem integerProduct_fourPoint_factorization (A B : ZMod N → ℤ → ℂ)
    (h₁ h₂ h₃ h₄ : H) (a n : ℤ) :
    fourPointProduct (U.integerProduct (fun h x => A h x * B h x) h₁)
      (U.integerProduct (fun h x => A h x * B h x) h₂)
      (U.integerProduct (fun h x => A h x * B h x) h₃)
      (U.integerProduct (fun h x => A h x * B h x) h₄) a n =
      fourPointProduct (A h₁) (A h₂) (A h₃) (A h₄) a n *
      fourPointProduct (B h₁) (B h₂) (B h₃) (B h₄) a n *
      fourPointProduct (U.integerLower h₁) (U.integerLower h₂)
        (U.integerLower h₃) (U.integerLower h₄) a n := by
  simp only [fourPointProduct, integerProduct, star_mul]
  ring

theorem exists_integer_quadruple_interval_budget (M : ZMod N → ℤ → ℂ)
    (hM : ∀ h x, m h x = M h x.val) (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (a h k : ZMod N) (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H)
    {b : ℝ} (hcorr : Real.exp (-b) ≤ additiveQuadrupleCorrelation U.extension a h k) :
    ∃ (branch : Bool) (c len : ℕ), 0 < len ∧ c + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      Real.exp (-(b + 4 * p + 5)) ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
        fourPointProduct (U.integerProduct M ⟨h, h₁⟩) (U.integerProduct M ⟨h - a, h₂⟩)
          (U.integerProduct M ⟨k, h₃⟩) (U.integerProduct M ⟨k - a, h₄⟩)
          (cyclicBranchOffset a branch) n‖ ∧
      Real.exp (-(b + 4 * p + 5)) ≤ (len : ℝ) / N := by
  have hp : 0 ≤ p := (Nat.cast_nonneg (U ⟨h, h₁⟩).dim).trans (U ⟨h, h₁⟩).complexity.1.1
  have h20 : (20 : ℝ) ≤ Real.exp 5 :=
    (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans (two_pow_le_exp_of_le 5 le_rfl)
  have hfrac : Real.exp (-(b + 4 * p + 5)) ≤ Real.exp (-b) / (20 * Real.exp (4 * p)) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * Real.exp (4 * p))).mpr
    calc
      _ ≤ Real.exp (-(b + 4 * p + 5)) * (Real.exp 5 * Real.exp (4 * p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h20 (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hone : 1 ≤ Real.exp (4 * p) := Real.one_le_exp_iff.mpr (by positivity)
  have hfrac' : Real.exp (-(b + 4 * p + 5)) ≤ Real.exp (-b) / 20 :=
    hfrac.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
      (by nlinarith only [hone]))
  obtain ⟨branch, c, len, hlen, hN, hshort, hc, hvol⟩ := U.exists_integer_quadruple_interval
    M hM hm a h k h₁ h₂ h₃ h₄ (Real.exp_pos (-b)) hcorr
  exact ⟨branch, c, len, hlen, hN, hshort, hfrac'.trans hc, hfrac.trans hvol⟩

end Erdos3.NativeCrossWitnesses

end

section

namespace Erdos3

open scoped BigOperators

structure NativeIntegerQuadrupleWitness {s N : ℕ} [NeZero N] {p : ℝ}
    {f₀ f₁ : ZMod N → ℂ} {m : ZMod N → ZMod N → ℂ} {H : Finset (ZMod N)}
    (U : NativeCrossWitnesses s N p f₀ f₁ m H) (M : ZMod N → ℤ → ℂ)
    (q : ℝ) (t : ZMod N × ZMod N × ZMod N) where
  first_mem : t.2.1 ∈ H
  second_mem : t.2.1 - t.1 ∈ H
  third_mem : t.2.2 ∈ H
  fourth_mem : t.2.2 - t.1 ∈ H
  integer_relation :
    -(t.2.1.val : ℤ) + (t.2.1 - t.1).val + t.2.2.val - (t.2.2 - t.1).val = 0
  cyclic_correlation : Real.exp (-q) ≤ additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2
  branch : Bool
  start : ℕ
  length : ℕ
  length_pos : 0 < length
  endpoint_le : start + length ≤ N
  length_short : 2 * ((length : ℤ) - 1) < N
  correlation : Real.exp (-q) ≤ ‖𝔼 n ∈ Finset.Ico (start : ℤ) (start + length),
    fourPointProduct
      (U.integerProduct M ⟨t.2.1, first_mem⟩)
      (U.integerProduct M ⟨t.2.1 - t.1, second_mem⟩)
      (U.integerProduct M ⟨t.2.2, third_mem⟩)
      (U.integerProduct M ⟨t.2.2 - t.1, fourth_mem⟩)
      (cyclicBranchOffset t.1 branch) n‖
  length_ratio : Real.exp (-q) ≤ (length : ℝ) / N

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace NativeCorrelationStructure

noncomputable def multilinearFactor {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
    (W : NativeCorrelationStructure s r N p f)
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) q)
    (k : Fin V.outputDim) (i : Fin W.family.outputDim) (h : ZMod N) (n : ℤ) : ℂ :=
  V.eval k (fun j => correlationInput (h.val : ℤ) n j.1) * W.family.eval i h n

end NativeCorrelationStructure

theorem exists_integer_multilinear_quadruples (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          CyclicShortShiftSet H ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∃ U : NativeCrossWitnesses (s - 1) N ((p + C) ^ C)
              (fun x => f x * star (weight x)) f
              (fun h x => W.multilinearFactor V k i h x.val) H,
            ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, ∃ (h₁ : t.2.1 ∈ H) (h₂ : t.2.1 - t.1 ∈ H)
                (h₃ : t.2.2 ∈ H) (h₄ : t.2.2 - t.1 ∈ H),
                -(t.2.1.val : ℤ) + (t.2.1 - t.1).val + t.2.2.val - (t.2.2 - t.1).val = 0 ∧
                Real.exp (-((p + C) ^ C)) ≤
                  additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 ∧
                ∃ (branch : Bool) (c len : ℕ), 0 < len ∧ c + len ≤ N ∧
                  2 * ((len : ℤ) - 1) < N ∧
                  Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
                    fourPointProduct
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.1, h₁⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.1 - t.1, h₂⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.2, h₃⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.2 - t.1, h₄⟩)
                      (cyclicBranchOffset t.1 branch) n‖ ∧
                  Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N := by
  obtain ⟨a, _, hmulti⟩ := exists_multilinear_quadruples s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (17 * (X + Polynomial.C a) ^ a + 20)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : 17 * q + 20 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hHC : q + 1 ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hQC : 13 * (q + 1) + 2 ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hIC : 13 * (q + 1) + 2 + 4 * q + 5 ≤ (p + C) ^ C := by linarith only [hcost]
  obtain ⟨V, hdim, hsymm, k, i, weight, H, hweight, hsub, hH, hdense, U, _⟩ := hmulti W hf
  let M := W.multilinearFactor V k i
  have hm (h x : ZMod N) : ‖M h x.val‖ ≤ 1 := by
    dsimp only [M, NativeCorrelationStructure.multilinearFactor]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hf₀ (x : ZMod N) : ‖f x * star (weight x)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hweight x)
  obtain ⟨S, hSH, hS, hshort, hSsize, Q, hQ, hQsize, hquad⟩ :=
    U.exists_short_quadruples hH hf₀ hf hm hdense
  refine ⟨V.mono hqC, hdim, hsymm, k, i, weight, S, hweight,
    fun x hx => hsub (hSH hx), hS, hshort, ?_, (U.restrict hSH).mono hqC, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hHC))
      (Nat.cast_nonneg _)).trans hSsize
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hQC))
      (by positivity)).trans hQsize
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hrel, hc⟩ := hquad t ht
    obtain ⟨branch, c, len, hlen, hN, hlenShort, hcor, hvol⟩ :=
      U.exists_integer_quadruple_interval_budget M (fun _ _ => rfl) hm
        t.1 t.2.1 t.2.2 (hSH h₁) (hSH h₂) (hSH h₃) (hSH h₄) hc
    refine ⟨h₁, h₂, h₃, h₄, hrel, ?_, branch, c, len, hlen, hN, hlenShort, ?_, ?_⟩
    · change Real.exp (-((p + C) ^ C)) ≤
        additiveQuadrupleCorrelation (U.restrict hSH).extension t.1 t.2.1 t.2.2
      rw [U.restrict_quadruple hSH t.1 t.2.1 t.2.2 h₁ h₂ h₃ h₄]
      exact (Real.exp_le_exp.mpr (neg_le_neg hQC)).trans hc
    · change Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
        fourPointProduct (U.integerProduct M ⟨t.2.1, hSH h₁⟩)
          (U.integerProduct M ⟨t.2.1 - t.1, hSH h₂⟩)
          (U.integerProduct M ⟨t.2.2, hSH h₃⟩)
          (U.integerProduct M ⟨t.2.2 - t.1, hSH h₄⟩) (cyclicBranchOffset t.1 branch) n‖
      exact (Real.exp_le_exp.mpr (neg_le_neg hIC)).trans hcor
    · exact (Real.exp_le_exp.mpr (neg_le_neg hIC)).trans hvol

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_integer_multilinear_quadruples_with_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C) W.mixed.eval
          (fun k x => V.eval k (fun j => x j.1)) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          CyclicShortShiftSet H ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∃ U : NativeCrossWitnesses (s - 1) N ((p + C) ^ C)
              (fun x => f x * star (weight x)) f
              (fun h x => W.multilinearFactor V k i h x.val) H,
            ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, ∃ (h₁ : t.2.1 ∈ H) (h₂ : t.2.1 - t.1 ∈ H)
                (h₃ : t.2.2 ∈ H) (h₄ : t.2.2 - t.1 ∈ H),
                -(t.2.1.val : ℤ) + (t.2.1 - t.1).val + t.2.2.val - (t.2.2 - t.1).val = 0 ∧
                Real.exp (-((p + C) ^ C)) ≤
                  additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 ∧
                ∃ (branch : Bool) (c len : ℕ), 0 < len ∧ c + len ≤ N ∧
                  2 * ((len : ℤ) - 1) < N ∧
                  Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
                    fourPointProduct
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.1, h₁⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.1 - t.1, h₂⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.2, h₃⟩)
                      (U.integerProduct (W.multilinearFactor V k i) ⟨t.2.2 - t.1, h₄⟩)
                      (cyclicBranchOffset t.1 branch) n‖ ∧
                  Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N := by
  obtain ⟨a, _, hmulti⟩ := exists_multilinear_quadruples_with_equivalence s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (17 * (X + Polynomial.C a) ^ a + 20)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : 17 * q + 20 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hHC : q + 1 ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hQC : 13 * (q + 1) + 2 ≤ (p + C) ^ C := by linarith only [hq, hcost]
  have hIC : 13 * (q + 1) + 2 + 4 * q + 5 ≤ (p + C) ^ C := by linarith only [hcost]
  obtain ⟨V, hdim, hsymm, E, k, i, weight, H, hweight, hsub, hH, hdense, U, _⟩ := hmulti W hf
  let M := W.multilinearFactor V k i
  have hm (h x : ZMod N) : ‖M h x.val‖ ≤ 1 := by
    dsimp only [M, NativeCorrelationStructure.multilinearFactor]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hf₀ (x : ZMod N) : ‖f x * star (weight x)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hweight x)
  obtain ⟨S, hSH, hS, hshort, hSsize, Q, hQ, hQsize, hquad⟩ :=
    U.exists_short_quadruples hH hf₀ hf hm hdense
  refine ⟨V.mono hqC, hdim, hsymm, E.mono hqC, k, i, weight, S, hweight,
    fun x hx => hsub (hSH hx), hS, hshort, ?_, (U.restrict hSH).mono hqC, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hHC))
      (Nat.cast_nonneg _)).trans hSsize
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hQC))
      (by positivity)).trans hQsize
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hrel, hc⟩ := hquad t ht
    obtain ⟨branch, c, len, hlen, hN, hlenShort, hcor, hvol⟩ :=
      U.exists_integer_quadruple_interval_budget M (fun _ _ => rfl) hm
        t.1 t.2.1 t.2.2 (hSH h₁) (hSH h₂) (hSH h₃) (hSH h₄) hc
    refine ⟨h₁, h₂, h₃, h₄, hrel, ?_, branch, c, len, hlen, hN, hlenShort, ?_, ?_⟩
    · change Real.exp (-((p + C) ^ C)) ≤
        additiveQuadrupleCorrelation (U.restrict hSH).extension t.1 t.2.1 t.2.2
      rw [U.restrict_quadruple hSH t.1 t.2.1 t.2.2 h₁ h₂ h₃ h₄]
      exact (Real.exp_le_exp.mpr (neg_le_neg hQC)).trans hc
    · change Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n ∈ Finset.Ico (c : ℤ) (c + len),
        fourPointProduct (U.integerProduct M ⟨t.2.1, hSH h₁⟩)
          (U.integerProduct M ⟨t.2.1 - t.1, hSH h₂⟩)
          (U.integerProduct M ⟨t.2.2, hSH h₃⟩)
          (U.integerProduct M ⟨t.2.2 - t.1, hSH h₄⟩) (cyclicBranchOffset t.1 branch) n‖
      exact (Real.exp_le_exp.mpr (neg_le_neg hIC)).trans hcor
    · exact (Real.exp_le_exp.mpr (neg_le_neg hIC)).trans hvol

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BiasedNativeTerminal
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped BigOperators

def SynchronizedNativeTerminalSpec (s C : ℕ) : Prop :=
  ∀ {σ ι τ L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
    [LieRing L] [LieAlgebra ℚ L] {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H l m : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hl : 0 < l) (_hm : 0 < m) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hd : (d : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hgrid : (D.grid : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (_hb : ∀ i j, RationalHeightLE (b.repr (D.basis j) i) H)
    (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (v : τ → D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hW : BasisGradedSubmodule
      (D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers b ω hF)) (fun i => squareBasisWeight ω i.val) W.toSubmodule)
    (_hh : ∀ i j, RationalHeightLE
      ((D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers b ω hF)).repr (v i) j) H)
    (η : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ D.filtration.fullFastGradedRelative b ω hF W,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hF) ω (s + 1) x = x → η x = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (S : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ S)
    (_hbox : ∀ h ∈ S, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hdense : Real.exp (-p) * ∏ i, T i ≤ (S.card : ℝ))
    (_hdata : D.SynchronizedNativeSquareData b ω hF T g S h₀ W p p l m),
    ∃ A B R : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
      A * B * R = g ∧
      D.filtration.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp p) A.coord ∧
      D.filtration.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l R.coord ∧
      D.filtration.SymbolTerminalFactorization b ω hF W η T
        (D.filtration.realPolynomialSymbolHom b ω hF (fun _ => 1)
          (D.filtration.realAdaptedPolynomialGroupHom (fun _ => 1) B)) ((p + C) ^ C)

theorem exists_synchronized_native_terminal (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SynchronizedNativeTerminalSpec s C := by
  obtain ⟨a, _, hcommon⟩ := exists_synchronized_native_common_coefficients s
  obtain ⟨b, _, hterminal⟩ := exists_unnormalized_common_symbolFactorization_bound s
  let Q : Polynomial ℕ := ((Polynomial.X + 2) ^ 3 + 3 * Polynomial.X + 1 + Polynomial.C a) ^ a
  let P : Polynomial ℕ := Polynomial.X + Q
  let R : Polynomial ℕ := P + (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ d D e ω hF H l m p hH hl hm hp hs hι hσ hτ hd hHp hlp hmp hgrid hc hb
    W v hv hW hh η hη T hT g S h₀ hh₀ hbox hdense hdata
  let q : ℝ := ((p + 2) ^ 3 + 3 * p + 1 + a) ^ a
  let r : ℝ := p + q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := add_nonneg hp hq
  have hpr : p ≤ r := le_add_of_nonneg_right hq
  have hqr : q ≤ r := le_add_of_nonneg_left hp
  have hterminalPos : 0 ≤ (r + b) ^ b := by positivity
  have hbound : r + (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [R, P, Q, r, q, Polynomial.eval₂_pow] using hfinal p hp
  have hterminalC : (r + b) ^ b ≤ (p + C) ^ C := by linarith
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  obtain ⟨n, hn, hnq, _, _, A, B, D₀, small, rational, Z, hprod, hB, hA, hD, _, _, _, hgood⟩ :=
    hcommon D e ω hF H l m p hH hl hm hp hι hσ hd hHp hlp hmp hgrid hc hb
      T hTpos g S h₀ hh₀ W hbox hdata
  let B' : D.filtration.realFastDiagonalSubgroup (fun _ : σ => 1)
      (D.filtration.fastPointwiseSquare e ω hF (fun _ => 1) W) := ⟨B, hB⟩
  have hfactor := hterminal D.filtration e ω hF W H r hH hr hs
    (hι.trans hpr) (hσ.trans hpr) (hτ.trans hpr) (hHp.trans (Real.exp_le_exp.mpr hpr)) hc
    hW v hv hh η hη B' T (fun i => (Real.exp_le_exp.mpr hterminalC).trans (hT i))
    (Real.exp q) (Real.exp_nonneg q) (Real.exp_le_exp.mpr hqr)
    n hn (hnq.trans (Real.exp_le_exp.mpr hqr)) S h₀ hh₀ small rational Z
    hbox (fun h hh => (hgood h hh).1) (fun h hh => (hgood h hh).2.1) (fun h hh => (hgood h hh).2.2)
    (Real.exp (-p)) (Real.exp_pos _) (by
      simpa only [Real.exp_neg, inv_inv] using Real.exp_le_exp.mpr hpr) hdense
  exact ⟨A, B, D₀, hprod, hA, hD,
    SymbolTerminalFactorization.mono D.filtration e ω hF W hfactor hterminalC hTpos⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def BiasedNativeTerminalSpec (s C : ℕ) : Prop :=
  ∀ (_hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        ∃ (l : ℕ) (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
          (A B R : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
          0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ A * B * R = g ∧
          D.filtration.RealAdaptedCoefficientBound e ω hF (fun _ => 1)
            (fun i => (lengths i : ℝ)) (Real.exp ((p + C) ^ C)) A.coord ∧
          D.filtration.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l R.coord ∧
          D.filtration.SymbolTerminalFactorization e ω hF W (D.filtration.gradedFrequency e ω hF η)
            (fun i => (lengths i : ℝ))
            (D.filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)
              (D.filtration.realAdaptedPolynomialGroupHom (fun _ => 1) B)) ((p + C) ^ C)

theorem exists_biased_native_terminal (s c : ℕ)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedNativeTerminalSpec.{uσ, uL} s C := by
  obtain ⟨a, _, hfamily⟩ := exists_biased_synchronized_square_family s c hI
  obtain ⟨b, _, hterminal⟩ := exists_synchronized_native_terminal s
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let G : Polynomial ℕ := ((Polynomial.X + 3) ^ 11 + 2 * Polynomial.X + 5) ^ 11
  let Q : Polynomial ℕ := B + (Polynomial.X + 4) ^ 11 + (Polynomial.X + 4) ^ 5 + G + Polynomial.X + 2
  let P : Polynomial ℕ := B + (Q + 1) + (Q + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let k : ℝ := (p + a) ^ a
  let q : ℝ := k + (p + 4) ^ 11 + (p + 4) ^ 5 + squareGeometryBudget p + p + 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h11 : 0 ≤ (p + 4) ^ 11 := by positivity
  have h5 : 0 ≤ (p + 4) ^ 5 := by positivity
  have hgeom := squareGeometryBudget_nonneg hp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hkq : k ≤ q := by dsimp [q]; linarith
  have h11q : (p + 4) ^ 11 ≤ q := by dsimp [q]; linarith
  have h5q : (p + 4) ^ 5 ≤ q := by dsimp [q]; linarith
  have hGq : squareGeometryBudget p ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq1 : 0 ≤ q + 1 := by linarith
  have hlast : 0 ≤ (q + 1 + b) ^ b := by positivity
  have hbound : k + (q + 1) + (q + 1 + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Q, B, G, k, q, squareGeometryBudget, Polynomial.eval₂_pow] using hfinal p hp
  have hkC : k ≤ (p + C) ^ C := by linarith
  have hqC : q + 1 ≤ (p + C) ^ C := by linarith
  have hbC : (q + 1 + b) ^ b ≤ (p + C) ^ C := by linarith
  have hkq1 : k ≤ q + 1 := by linarith
  have hpq1 : p ≤ q + 1 := by linarith
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, hconstruct⟩ := hfamily hs D p hp T hT
  obtain ⟨hdim, hinverse, hstructure⟩ := D.basis_geometry_of_forward_height e hp hT.1 he
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, ?_⟩
  intro g hgOrbit η hvert origin lengths hlengths hσ hlarge hbias
  have hTpos : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  obtain ⟨S, h₀, l, m, W, u, hh₀, hcount, hl, hlk, hm, hmk, _, hu, hW, hheight, hη, hshift, hdata⟩ :=
    hconstruct g hgOrbit η hvert origin lengths hlengths hσ
      (fun i => (Real.exp_le_exp.mpr hkC).trans (hlarge i)) hbias
  let H := ⌈Real.exp q⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp q
  have hHp : (H : ℝ) ≤ Real.exp (q + 1) := ceil_exp_le_exp_add_one hq
  have hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H :=
    fun i j k => rationalHeightLE_ceil_exp ((hstructure i j k).trans h11q)
  have hb : ∀ i j, RationalHeightLE (e.repr (D.basis j) i) H :=
    fun i j => rationalHeightLE_ceil_exp ((hinverse j i).trans h5q)
  have hh : ∀ i j, RationalHeightLE
      ((D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers e ω hF)).repr (u i) j) H :=
    fun i j => rationalHeightLE_ceil_exp ((hheight i j).trans hkq)
  have hτ : (Fintype.card (Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i})) : ℝ) ≤ q + 1 := by
    rw [Fintype.card_fin]
    exact hgeometry.1.trans (hGq.trans (by linarith))
  have hdense : Real.exp (-(q + 1)) * (∏ i, (lengths i : ℝ)) ≤ S.card :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hkq1))
      (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (lengths i)))).trans hcount
  have hdata' := RationalFilteredNilmanifold.SynchronizedNativeSquareData.mono
    D e ω hF hdata hkq1 hkq1 hTpos
  obtain ⟨A, M, R, hprod, hA, hR, hfactor⟩ := hterminal D e ω hF H l m (q + 1)
    hH hl hm hq1 hs (hdim.trans hpq1) (hσ.trans hpq1) hτ (hT.1.1.trans hpq1) hHp
    (hlk.trans (Real.exp_le_exp.mpr hkq1)) (hmk.trans (Real.exp_le_exp.mpr hkq1))
    (hT.1.2.1.trans (Real.exp_le_exp.mpr hpq1)) hc hb W u hu hW hh
    (D.filtration.gradedFrequency e ω hF η) hη (fun i => (lengths i : ℝ))
    (fun i => (Real.exp_le_exp.mpr hbC).trans (hlarge i)) g S h₀ hh₀
    (fun h hh => (hshift h hh).1) hdense hdata'
  exact ⟨l, W, A, M, R, hl, hlk.trans (Real.exp_le_exp.mpr hkC), hprod,
    D.filtration.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1)
      (fun i => (lengths i : ℝ)) hTpos (Real.exp_le_exp.mpr hqC) A.coord hA, hR,
    SymbolTerminalFactorization.mono D.filtration e ω hF W hfactor hbC hTpos⟩

theorem exists_stepTwo_biased_native_terminal :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedNativeTerminalSpec.{uσ, uL} 1 C :=
  exists_biased_native_terminal 1 4 translatedStepDropSpec_one

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DiagramNativeExternalNetMonotone
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

def DiagramNativeExternalNetConclusion (s t k : ℕ)
{H M L₀ ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {e f d₀ : ℕ} {d : ι → ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀)
      (F : ∀ i, RationalFilteredNilmanifold (L i) t (d i))
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) (p cost : ℝ) (q : ℕ) : Prop :=
      let Z₀ := pi F
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := realification_moduleTopology_t2 Z₀.basis
      ∃ Q' : RationalFilteredNilmanifold L₀ s d₀,
        Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
        Q'.GeometryComplexityLE cost ∧
        ∃ Z : RationalFilteredNilmanifold (∀ i, L i) t (Fintype.card (Σ i, Fin (d i))),
          Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
          Z.GeometryComplexityLE cost ∧
          ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp cost ∧
          letI := Q'.metricSpace
          letI := Z.metricSpace
          let diagram := fun x : E.RealGroup =>
            ((QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Q'.filtration.lowerCentralSeries_eq_bot) ψ₀ x) : Q'.Space),
              (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Z.filtration.lowerCentralSeries_eq_bot) (liePiMap ψ) x) : Z.Space))
          ∀ {O R IO : Type*} [Fintype R] [Fintype IO]
            (S : O → D.Space → ℂ) (oc : IO → O) (r : R → D.RealGroup)
            (ℓ B : ℝ≥0) {ε : ℝ},
            (ℓ : ℝ) ≤ Real.exp p → 1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ k) →
            0 < ε → 1 / ε ≤ Real.exp p →
            (Fintype.card IO : ℝ) ≤ Real.exp p → (Fintype.card R : ℝ) ≤ Real.exp p →
            (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
            (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
            (∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ ε / 3) →
            (∀ j, (D.basis.baseChange ℝ).equivFun (r j).coord ∈ realDenominatorGrid q) →
            let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
              (D.basis.baseChange ℝ) B
            let frozen := fun o (a : A) j (x : E.RealGroup) =>
              S o (QuotientGroup.mk (a.val * realificationMap
                (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r j))
            ∃ n : ℕ, (n : ℝ) ≤ Real.exp cost ∧
              ∃ centers : Fin n → Q'.Space → ℂ,
                (∀ i, LipschitzWith K (centers i)) ∧
                (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
                (∀ i y, ‖centers i y‖ ≤ 1) ∧
                (∀ o a j x, positiveImageSlice diagram K (frozen o a j)
                  (diagram x).2 (diagram x).1 = frozen o a j x) ∧
                ∀ o a j z, ∃ i, ∀ y,
                  ‖positiveImageSlice diagram K (frozen o a j) z y - centers i y‖ ≤ ε

end Erdos3.RationalFilteredNilmanifold

end

section

universe u uO uR uIO uX

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem DiagramNativeExternalNetConclusion.exists_physical_family (s t k : ℕ)
{H M L₀ ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {e f d₀ : ℕ} {d : ι → ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀)
      (F : ∀ i, RationalFilteredNilmanifold (L i) t (d i))
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) (p cost : ℝ) (q : ℕ)
    (h : DiagramNativeExternalNetConclusion.{u, uO, uR, uIO} s t k E D Q F φ ψ₀ ψ p cost q) :
      let Z₀ := pi F
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := realification_moduleTopology_t2 Z₀.basis
      ∃ Q' : RationalFilteredNilmanifold L₀ s d₀,
        Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
        Q'.GeometryComplexityLE cost ∧
        ∃ Z : RationalFilteredNilmanifold (∀ i, L i) t (Fintype.card (Σ i, Fin (d i))),
          Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
          Z.GeometryComplexityLE cost ∧
          ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp cost ∧
          letI := Q'.metricSpace
          letI := Z.metricSpace
          let diagram := fun x : E.RealGroup =>
            ((QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Q'.filtration.lowerCentralSeries_eq_bot) ψ₀ x) : Q'.Space),
              (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Z.filtration.lowerCentralSeries_eq_bot) (liePiMap ψ) x) : Z.Space))
          ∀ {O : Type uO} {R : Type uR} {IO : Type uIO} [Fintype R] [Fintype IO]
            (S : O → D.Space → ℂ) (oc : IO → O) (r : R → D.RealGroup)
            (ℓ B : ℝ≥0) {ε : ℝ},
            (ℓ : ℝ) ≤ Real.exp p → 1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ k) →
            0 < ε → 1 / ε ≤ Real.exp p →
            (Fintype.card IO : ℝ) ≤ Real.exp p → (Fintype.card R : ℝ) ≤ Real.exp p →
            (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
            (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
            (∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ ε / 3) →
            (∀ j, (D.basis.baseChange ℝ).equivFun (r j).coord ∈ realDenominatorGrid q) →
            let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
              (D.basis.baseChange ℝ) B
            let frozen := fun o (a : A) j (x : E.RealGroup) =>
              S o (QuotientGroup.mk (a.val * realificationMap
                (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r j))
            ∃ n : ℕ, (n : ℝ) ≤ Real.exp cost ∧
              ∃ centers : Fin n → Q'.Space → ℂ,
                (∀ i, LipschitzWith K (centers i)) ∧
                (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
                (∀ i y, ‖centers i y‖ ≤ 1) ∧
                (∀ o a j x, positiveImageSlice diagram K (frozen o a j)
                  (diagram x).2 (diagram x).1 = frozen o a j x) ∧
                (∀ o a j z, ∃ i, ∀ y,
                  ‖positiveImageSlice diagram K (frozen o a j) z y - centers i y‖ ≤ ε) ∧
                ∀ {X : Type uX} [Nonempty X]
                  (observableAt : X → O) (leftAt : X → A) (rightAt : X → R)
                  (externalAt : X → Z.Space),
                  let physicalFunction := fun x y => positiveImageSlice diagram K
                    (frozen (observableAt x) (leftAt x) (rightAt x)) (externalAt x) y
                  (∀ x, LipschitzWith K (physicalFunction x)) ∧
                  (∀ x y, (physicalFunction x y).im = 0 ∧
                    0 ≤ (physicalFunction x y).re ∧ (physicalFunction x y).re ≤ 1) ∧
                  (∀ x y, ‖physicalFunction x y‖ ≤ 1) ∧
                  (∀ x, ∃ i, ∀ y, ‖physicalFunction x y - centers i y‖ ≤ ε) ∧
                  ∀ x (source : E.RealGroup), externalAt x = (diagram source).2 →
                    physicalFunction x (diagram source).1 =
                      frozen (observableAt x) (leftAt x) (rightAt x) source := by
  let Z₀ := pi F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Q', hQF, hQb, hQle, hQgeom, Z, hZF, hZb, hZle, hZgeom,
    K, hK, hnet⟩ := h
  refine ⟨Q', hQF, hQb, hQle, hQgeom, Z, hZF, hZb, hZle, hZgeom, K, hK, ?_⟩
  let := Q'.metricSpace
  let := Z.metricSpace
  intro diagram O J IO _ _ S oc r ℓ Bbox ε hℓ hB hBbound hε hεinv hIO hJ hS hpositive hO hr
  obtain ⟨n, hn, centers, hLip, hunit, hcap, heval, hcover⟩ :=
    hnet (O := O) (R := J) (IO := IO) S oc r ℓ Bbox hℓ hB hBbound hε hεinv hIO hJ
      hS hpositive hO hr
  refine ⟨n, hn, centers, hLip, hunit, hcap, heval, hcover, ?_⟩
  intro X _ observableAt leftAt rightAt externalAt physicalFunction
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact positiveImageSlice_lipschitz diagram K _
      (fun source => (hpositive (observableAt x) _).2.1) (externalAt x)
  · intro x y
    exact positiveImageExtension_unit_interval diagram K _ (y, externalAt x)
  · intro x y
    exact positiveImageExtension_norm_le_one diagram K _ (y, externalAt x)
  · intro x
    exact hcover (observableAt x) (leftAt x) (rightAt x) (externalAt x)
  · intro x source hexternal
    change positiveImageSlice diagram K _ (externalAt x) (diagram source).1 = _
    rw [hexternal]
    exact heval (observableAt x) (leftAt x) (rightAt x) source

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v w z

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem DiagramNativeExternalNetConclusion.mono (s t k : ℕ)
{H M L₀ ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {e f d₀ : ℕ} {d : ι → ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀)
      (F : ∀ i, RationalFilteredNilmanifold (L i) t (d i))
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) {p p' cost cost' : ℝ} (q : ℕ)
    (h : DiagramNativeExternalNetConclusion.{u, v, w, z} s t k E D Q F φ ψ₀ ψ p cost q)
    (hp' : 0 ≤ p') (hpp : p' ≤ p) (hcost : cost ≤ cost') :
    DiagramNativeExternalNetConclusion.{u, v, w, z} s t k E D Q F φ ψ₀ ψ p' cost' q := by
  let Z₀ := pi F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Q', hQF, hQb, hQle, hQgeom, Z, hZF, hZb, hZle, hZgeom, K, hK, hnet⟩ := h
  refine ⟨Q', hQF, hQb, hQle, hQgeom.mono Q' hcost,
    Z, hZF, hZb, hZle, hZgeom.mono Z hcost,
    K, hK.trans (Real.exp_le_exp.mpr hcost), ?_⟩
  let := Q'.metricSpace
  let := Z.metricSpace
  intro diagram O R IO _ _ S oc r ℓ B ε hℓ hB hBbound hε hεinv hIO hR hS hpositive hO hr
  have hexp := Real.exp_le_exp.mpr hpp
  have hBbound' : (B : ℝ) ≤ Real.exp ((p + 2) ^ k) := hBbound.trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
  obtain ⟨n, hn, centers, hLip, hunit, hcap, heval, hcover⟩ :=
    hnet (O := O) (R := R) (IO := IO) S oc r ℓ B (hℓ.trans hexp) hB hBbound' hε
      (hεinv.trans hexp) (hIO.trans hexp) (hR.trans hexp) hS hpositive hO hr
  exact ⟨n, hn.trans (Real.exp_le_exp.mpr hcost), centers, hLip, hunit, hcap, heval, hcover⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AntisymmetricPartitionApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

structure NativeAntisymmetricOrbitFactors {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (N : ℕ) (q : ℝ) where
  leftIndex : Fin W.outputDim
  rightIndex : Fin W.outputDim
  basis : Basis (Fin (finrank ℚ (Fin 8 → W.L))) ℚ (Fin 8 → W.L)
  weight : Fin (finrank ℚ (Fin 8 → W.L)) → ℕ
  adapted : ∀ k, (pi (fun _ : Fin 8 => W.model)).filtration.layer k =
    Submodule.span ℚ (basis '' {i | k ≤ weight i})
  basis_height : ∀ i j,
    rationalLogHeight ((pi (fun _ : Fin 8 => W.model)).basis.repr (basis i) j) ≤ q
  subalgebra : LieSubalgebra ℚ (pi (fun _ : Fin 8 => W.model)).filtration.AssociatedGraded
  generator : Fin (finrank ℚ (Fin 8 → W.L)) →
    (pi (fun _ : Fin 8 => W.model)).filtration.AssociatedGraded
  spanning : Submodule.span ℚ (Set.range generator) = subalgebra.toSubmodule
  graded : BasisGradedSubmodule
    ((pi (fun _ : Fin 8 => W.model)).filtration.associatedGradedBasis basis weight adapted)
    weight subalgebra.toSubmodule
  generator_height : ∀ i j, rationalLogHeight
    (((pi (fun _ : Fin 8 => W.model)).filtration.associatedGradedBasis basis weight adapted).repr
      (generator i) j) ≤ q
  kills_top : ∀ z ∈ (pi (fun _ : Fin 8 => W.model)).filtration.realGradedRefiltrationLayer
      subalgebra (∑ k, mixedCorrelationDegree 1 k),
    realifyFunctional (piFrequency W.antisymmetricBoxFrequencies) z = 0
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp q
  latticeConstant : (pi (fun _ : Fin 8 => W.model)).RealGroup
  latticeConstant_mem : latticeConstant ∈ (pi (fun _ : Fin 8 => W.model)).realLattice
  slow :
    ((pi (fun _ : Fin 8 => W.model)).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 4 => 1)).Group
  middle :
    ((pi (fun _ : Fin 8 => W.model)).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 4 => 1)).Group
  rational :
    ((pi (fun _ : Fin 8 => W.model)).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 4 => 1)).Group
  product : slow * middle * rational *
    (pi (fun _ : Fin 8 => W.model)).filtration.realification.adaptedConstantGroupHom
      (fun _ : Fin 4 => 1) latticeConstant = W.antisymmetricBoxPolynomial leftIndex rightIndex
  slow_bound : ∀ α i, |(basis.baseChange ℝ).repr
    (coefficients (slow.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) α) i| ≤
      Real.exp q / monomialScale (fun _ : Fin 4 => (N : ℝ)) α
  rational_grid : (fun z : ((Fin 4) →₀ ℕ) × Fin (finrank ℚ (Fin 8 → W.L)) =>
    (basis.baseChange ℝ).repr
      (coefficients (rational.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) z.1) z.2) ∈
        realDenominatorGrid denominator
  middle_zero : coefficients
    (middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) 0 = 0
  rational_zero : coefficients
    (rational.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) 0 = 0
  middle_coefficients : ∀ α, coefficients
    (middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) α ∈
      (pi (fun _ : Fin 8 => W.model)).filtration.realGradedRefiltrationLayer subalgebra
        (Finsupp.weight (fun _ => 1) α)

namespace NativeAntisymmetricOrbitFactors

variable {p q : ℝ} {N : ℕ}
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
  (V : NativeAntisymmetricOrbitFactors W N q)

theorem middle_values (t : Fin 4 → ℝ) :
    eval₂ t (V.middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) ∈
      realificationLieSubalgebra
        ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra) := by
  apply (eval₂_mem_iff_coefficients
    (realificationLieSubalgebra
      ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)).toSubmodule
    (V.middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L)))).mpr
  exact (pi (fun _ : Fin 8 => W.model)).filtration.normalized_refiltration_coefficients_mem_first
    (fun _ : Fin 4 => 1) V.subalgebra (fun _ => Nat.zero_lt_one) V.middle.coord
    V.middle_coefficients V.middle_zero

theorem middle_top_frequency (α : (Fin 4) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional (piFrequency W.antisymmetricBoxFrequencies)
      (coefficients (V.middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) α) = 0 := by
  apply V.kills_top
  simpa only [hα] using V.middle_coefficients α

theorem middle_bracket_frequency (α β : (Fin 4) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional (piFrequency W.antisymmetricBoxFrequencies)
      ⁅coefficients (V.middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) α,
        coefficients (V.middle.coord : VectorPolynomial (Fin 4) ℚ (ℝ ⊗[ℚ] (Fin 8 → W.L))) β⁆ = 0 := by
  apply V.kills_top
  simpa only [hαβ] using
    (pi (fun _ : Fin 8 => W.model)).filtration.realGradedRefiltrationLayer_lie_mem V.subalgebra
      (V.middle_coefficients α) (V.middle_coefficients β)

end NativeAntisymmetricOrbitFactors

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra

theorem exists_antisymmetric_coefficient_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} [NeZero N] (V : NativeAntisymmetricOrbitFactors W N p), 0 ≤ p →
      let D := pi (fun _ : Fin 8 => W.model)
      D.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          D.filtration.PolynomialRationalGrid D.basis (fun _ : Fin 4 => 1) m V.rational ∧
          D.filtration.PolynomialSlowBound D.basis (fun _ : Fin 4 => 1)
            (fun _ => (N : ℝ)) (Real.exp ((p + C) ^ C)) V.slow := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 10) ^ 2 + X + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + 2) ^ 3 + R + (R + 3) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro p W N _ V hp
  let D := pi (fun _ : Fin 8 => W.model)
  let r := (p + 10) ^ 2 + p + 10
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 10)]
  have hD : D.GeometryComplexityLE r := by
    have h := pi_geometry (fun _ : Fin 8 => W.model) (by linarith : 0 ≤ p + 8)
      (by norm_num; linarith)
      (fun _ => W.complexity.1.mono W.model (by linarith : p ≤ p + 8))
    exact h.mono D (by dsimp [r]; nlinarith)
  have hdim : (Fintype.card (Fin (finrank ℚ (Fin 8 → W.L))) : ℝ) ≤ r := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  have hdimD : (Fintype.card (Fin (Fintype.card ((_ : Fin 8) × Fin W.dim))) : ℝ) ≤ r := by
    simpa only [Fintype.card_fin] using hD.1
  let m := matrixDenominator (fun i j => D.basis.repr (V.basis j) i) * V.denominator
  have hmb : (m : ℝ) ≤ Real.exp ((r + 2) ^ 3 + r) :=
    NilpotentLieFiltration.original_coordinate_denominator_bound V.basis D.basis hr hdim hdimD
      (fun i j => (V.basis_height i j).trans hpr) V.denominator
      (V.denominator_bound.trans (Real.exp_le_exp.mpr hpr))
  have hsum : (r + 2) ^ 3 + r + (r + 3) ^ 2 ≤ (p + C) ^ C := by
    simpa [R, X, r, Polynomial.eval₂_pow] using hbudget p hp
  have hdenC : (r + 2) ^ 3 + r ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hsum
  have hrC : r ≤ (p + C) ^ C := (le_add_of_nonneg_left (by positivity)).trans hdenC
  have hslowC : (r + 3) ^ 2 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hsum
  have hN : ∀ _i : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hs := D.filtration.polynomialSlowBound_change_basis_exp V.basis D.basis
    (fun _ : Fin 4 => 1) (fun _ => (N : ℝ)) hN hr hdim
    (fun i j => (V.basis_height i j).trans hpr) V.slow
    (D.filtration.polynomialSlowBound_mono V.basis (fun _ => 1) (fun _ => (N : ℝ)) hN
      (Real.exp_le_exp.mpr hpr) V.slow V.slow_bound)
  refine ⟨hD.mono D hrC, m, Nat.mul_pos (matrixDenominator_pos _) V.denominator_pos,
    hmb.trans (Real.exp_le_exp.mpr hdenC), ?_, ?_⟩
  · exact D.filtration.polynomialRationalGrid_change_basis V.basis D.basis
      (fun _ : Fin 4 => 1) V.denominator V.rational V.rational_grid
  · exact D.filtration.polynomialSlowBound_mono D.basis (fun _ : Fin 4 => 1)
      (fun _ => (N : ℝ)) hN (Real.exp_le_exp.mpr hslowC) V.slow hs

end Erdos3

end

section

namespace Erdos3.NativeAntisymmetricOrbitFactors

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p q : ℝ} {N : ℕ}
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
  (V : NativeAntisymmetricOrbitFactors W N q)
  [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]

theorem eval_factors (hp : 0 ≤ p) (n : Fin 4 → ℤ) :
    W.antisymmetricBoxValue V.leftIndex V.rightIndex n =
      (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable (QuotientGroup.mk
        ((pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun i => (n i : ℝ)) V.slow *
          (pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun i => (n i : ℝ)) V.middle *
          (pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun i => (n i : ℝ)) V.rational)) := by
  rw [← W.antisymmetricBoxNiltest_eval hp]
  exact Niltest.eval_of_lattice_factorization (pi (fun _ : Fin 8 => W.model)) (fun _ : Fin 4 => 1)
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex) V.slow V.middle V.rational
    V.latticeConstant V.latticeConstant_mem
    (V.product.trans (W.antisymmetricBoxPolynomial_eq_test hp V.leftIndex V.rightIndex)) n

theorem top_layer_invariant (hp : 0 ≤ p)
    (z : (pi (fun _ : Fin 8 => W.model)).RealGroup)
    (hz : z.coord ∈ (pi (fun _ : Fin 8 => W.model)).filtration.realGradedRefiltrationLayer
      V.subalgebra (∑ k, mixedCorrelationDegree 1 k))
    (x : (pi (fun _ : Fin 8 => W.model)).Space) :
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable (z • x) =
      (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable x := by
  have htop : z ∈ (pi (fun _ : Fin 8 => W.model)).filtration.realification.subgroup
      (∑ k, mixedCorrelationDegree 1 k) :=
    (pi (fun _ : Fin 8 => W.model)).filtration.realGradedRefiltrationLayer_le V.subalgebra _ hz
  rw [W.antisymmetricBoxNiltest_vertical hp V.leftIndex V.rightIndex z htop,
    V.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.NativeAntisymmetricOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

noncomputable def NativeAntisymmetricOrbitFactors.mono {p p' q q' : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
    (V : NativeAntisymmetricOrbitFactors W N q) (hp : p ≤ p') (hq : q ≤ q') :
    NativeAntisymmetricOrbitFactors (W.mono hp) N q' := by
  have hproduct := V.product.trans
    (W.antisymmetricBoxPolynomial_mono hp V.leftIndex V.rightIndex).symm
  exact {
    leftIndex := V.leftIndex
    rightIndex := V.rightIndex
    basis := V.basis
    weight := V.weight
    adapted := V.adapted
    basis_height := fun i j => (V.basis_height i j).trans hq
    subalgebra := V.subalgebra
    generator := V.generator
    spanning := V.spanning
    graded := V.graded
    generator_height := fun i j => (V.generator_height i j).trans hq
    kills_top := V.kills_top
    denominator := V.denominator
    denominator_pos := V.denominator_pos
    denominator_bound := V.denominator_bound.trans (Real.exp_le_exp.mpr hq)
    latticeConstant := V.latticeConstant
    latticeConstant_mem := V.latticeConstant_mem
    slow := V.slow
    middle := V.middle
    rational := V.rational
    product := hproduct
    slow_bound := fun α i => (V.slow_bound α i).trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr hq)
      (monomialScale_pos (fun _ : Fin 4 => (N : ℝ))
        (fun _ => by exact_mod_cast NeZero.pos N) α).le)
    rational_grid := V.rational_grid
    middle_zero := V.middle_zero
    rational_zero := V.rational_zero
    middle_coefficients := V.middle_coefficients }

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra

theorem exists_antisymmetric_outer_bounds :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} [NeZero N] (V : NativeAntisymmetricOrbitFactors W N p), 0 ≤ p →
      let D := pi (fun _ : Fin 8 => W.model)
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ x : Fin 4 → ℤ, (D.basis.baseChange ℝ).equivFun
          (D.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 4 => 1)
            (fun i => (x i : ℝ)) V.rational).coord ∈ realDenominatorGrid m) ∧
        ∀ x : Fin 4 → ℤ, (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → ∀ i,
          |(D.basis.baseChange ℝ).repr
            (D.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 4 => 1)
              (fun j => (x j : ℝ)) V.slow).coord i| ≤ Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 10) ^ 2 + X + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + 2) ^ 3 + R + (R + 82) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro p W N _ V hp
  let D := pi (fun _ : Fin 8 => W.model)
  let r := (p + 10) ^ 2 + p + 10
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 10)]
  have hD : D.GeometryComplexityLE r := by
    have h := pi_geometry (fun _ : Fin 8 => W.model) (by linarith : 0 ≤ p + 8)
      (by norm_num; linarith)
      (fun _ => W.complexity.1.mono W.model (by linarith : p ≤ p + 8))
    exact h.mono D (by dsimp [r]; nlinarith)
  have hdim : (Fintype.card (Fin (finrank ℚ (Fin 8 → W.L))) : ℝ) ≤ r := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  have hdimD : (Fintype.card (Fin (Fintype.card ((_ : Fin 8) × Fin W.dim))) : ℝ) ≤ r := by
    simpa only [Fintype.card_fin] using hD.1
  let m := matrixDenominator (fun i j => D.basis.repr (V.basis j) i) * V.denominator
  have hm : 0 < m := Nat.mul_pos (matrixDenominator_pos _) V.denominator_pos
  have hmb : (m : ℝ) ≤ Real.exp ((r + 2) ^ 3 + r) :=
    NilpotentLieFiltration.original_coordinate_denominator_bound V.basis D.basis hr hdim hdimD
      (fun i j => (V.basis_height i j).trans hpr) V.denominator
      (V.denominator_bound.trans (Real.exp_le_exp.mpr hpr))
  have hsum : (r + 2) ^ 3 + r + (r + 82) ^ 2 ≤ (p + C) ^ C := by
    simpa [R, X, r, Polynomial.eval₂_pow] using hbudget p hp
  have hdenC : (r + 2) ^ 3 + r ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hsum
  have hslowC : (r + 82) ^ 2 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hsum
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hdenC), ?_, ?_⟩
  · intro x
    exact real_basis_coordinates_grid V.basis D.basis V.denominator _
      (D.filtration.polynomialRationalGrid_value V.basis (fun _ : Fin 4 => 1)
        V.denominator V.rational V.rational_grid x)
  · intro x hx i
    have hs (j) : |(V.basis.baseChange ℝ).repr
        (D.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 4 => 1)
          (fun k => (x k : ℝ)) V.slow).coord j| ≤ 75 * Real.exp p := by
      have h := D.filtration.polynomialSlowBound_value V.basis (fun _ : Fin 4 => 1)
        (fun _ => Nat.zero_lt_one) (fun _ => (N : ℝ))
        (fun _ => by exact_mod_cast NeZero.pos N) (Real.exp_nonneg p)
        V.slow V.slow_bound (fun k => (x k : ℝ)) hx j
      convert h using 1
      norm_num [show (∑ k, mixedCorrelationDegree 1 k) = 2 by decide]
    have h75 : (75 : ℝ) ≤ Real.exp 75 := by linarith [Real.add_one_le_exp (75 : ℝ)]
    have hs' (j) : |(V.basis.baseChange ℝ).repr
        (D.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 4 => 1)
          (fun k => (x k : ℝ)) V.slow).coord j| ≤ Real.exp (r + 80) := by
      apply (hs j).trans
      calc
        _ ≤ Real.exp 75 * Real.exp p := mul_le_mul_of_nonneg_right h75 (Real.exp_nonneg p)
        _ = Real.exp (75 + p) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hH : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (r + 80) :=
      (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by linarith))
    have hbound := real_basis_coordinates_exp_bound V.basis D.basis
      (by linarith : 0 ≤ r + 80) (hdim.trans (by linarith)) hH
      (fun i j => rationalHeightLE_ceil_exp (V.basis_height j i)) _ hs' i
    apply hbound.trans
    apply Real.exp_le_exp.mpr
    simpa only [show r + 80 + 2 = r + 82 by ring] using hslowC

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra

theorem exists_antisymmetric_local_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} [NeZero N] (V : NativeAntisymmetricOrbitFactors W N p)
      [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))],
      0 ≤ p →
      let D := pi (fun _ : Fin 8 => W.model)
      let a := fun x : Fin 4 → ℤ => D.filtration.adaptedPolynomialRealValueHom
        (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.slow
      let r := fun x : Fin 4 → ℤ => D.filtration.adaptedPolynomialRealValueHom
        (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.rational
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ x y : Fin 4 → ℤ, (∀ i, (P : ℤ) ∣ x i - y i) →
          ((QuotientGroup.mk (r x) : D.Space) = QuotientGroup.mk (r y)) ∧
          ((QuotientGroup.mk (r x)⁻¹ : D.Space) = QuotientGroup.mk (r y)⁻¹)) ∧
        (letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
         ∀ (x y : Fin 4 → ℤ) (δ : ℝ), 0 ≤ δ →
           (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
           (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
           dist (a x) (a y) ≤ Real.exp ((p + C) ^ C) * δ) := by
  obtain ⟨A, _, hcoeff⟩ := exists_antisymmetric_coefficient_control
  obtain ⟨B, _, hperiod⟩ := exists_native_rational_period 2
  obtain ⟨K, _, hmetric⟩ := exists_polynomialSlowBound_dist_exp 2 1
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Q + Polynomial.C B) ^ B + (Q + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p W N _ V _ _ _ _ hp
  let D := pi (fun _ : Fin 8 => W.model)
  obtain ⟨hD, m, hm, hmb, hgrid, hslow⟩ := hcoeff W V hp
  let q := (p + A) ^ A + 4
  have hq0 : 0 ≤ (p + A) ^ A := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hAq : (p + A) ^ A ≤ q := by dsimp [q]; linarith
  have h4q : (Fintype.card (Fin 4) : ℝ) ≤ q := by norm_num; dsimp [q]; linarith
  have hsum : (q + B) ^ B + (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : (q + B) ^ B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hKC : (q + K) ^ K ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hsum
  obtain ⟨P, hP, hPb, hcosets⟩ := hperiod D (fun _ : Fin 4 => 1) (fun _ => Nat.zero_lt_one)
    q hq (hD.mono D hAq) h4q m hm (hmb.trans (Real.exp_le_exp.mpr hAq))
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hBC), ?_, ?_⟩
  · exact hcosets V.rational hgrid
  · let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    intro x y δ hδ hx hy hxy
    have hN : ∀ _i : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
    have hs := D.filtration.polynomialSlowBound_mono D.basis (fun _ : Fin 4 => 1)
      (fun _ => (N : ℝ)) hN
      (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith : (p + A) ^ A ≤ (q + 2) ^ 1))
      V.slow hslow
    have hd := hmetric D (fun _ : Fin 4 => 1) (fun _ => Nat.zero_lt_one)
      q hq (hD.mono D hAq) h4q (fun _ => (N : ℝ)) hN V.slow hs
      (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) δ hδ hx hy hxy
    exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hKC) hδ)

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

structure NativeAntisymmetricFrozenDescent {p : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N : ℕ}
    (V : NativeAntisymmetricOrbitFactors W N p) (q : ℝ) where
  nonnegative : 0 ≤ p
  [productTopology : TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [productTopologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [productContinuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [productHausdorff : T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  outerBudget : ℝ
  outer_nonnegative : 0 ≤ outerBudget
  outer_bound : outerBudget ≤ q
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp outerBudget
  rational_values : ∀ x : Fin 4 → ℤ,
    ((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).equivFun
      ((pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
        (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.rational).coord ∈
      realDenominatorGrid denominator
  slow_values : ∀ x : Fin 4 → ℤ, (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → ∀ i,
    |((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).repr
      ((pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
        (fun _ : Fin 4 => 1) (fun j => (x j : ℝ)) V.slow).coord i| ≤ Real.exp outerBudget
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L 1 dim
  model_complexity : model.GeometryComplexityLE q
  orbit : model.filtration.realification.PolynomialOrbit (fun _ : Fin 4 => 1)
  descend : ∀ a r : (pi (fun _ : Fin 8 => W.model)).RealGroup,
    (∀ i, |((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).repr a.coord i| ≤
      Real.exp outerBudget) →
    ((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).equivFun r.coord ∈
      realDenominatorGrid denominator →
    ∃ S : model.Niltest (fun _ : Fin 4 => 1), S.orbit = orbit ∧
      S.normBound = (W.antisymmetricBoxNiltest nonnegative V.leftIndex V.rightIndex).normBound ∧
      S.ComplexityLE q ∧ ∀ x : Fin 4 → ℤ,
        S.eval x = (W.antisymmetricBoxNiltest nonnegative V.leftIndex V.rightIndex).observable
          (QuotientGroup.mk (a *
            (pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
              (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.middle * r))

attribute [local instance] NativeAntisymmetricFrozenDescent.lie NativeAntisymmetricFrozenDescent.algebra
  NativeAntisymmetricFrozenDescent.topology NativeAntisymmetricFrozenDescent.topologicalAdd
  NativeAntisymmetricFrozenDescent.continuousSMul NativeAntisymmetricFrozenDescent.hausdorff

noncomputable def NativeAntisymmetricFrozenDescent.mono {p q q' : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N : ℕ}
    {V : NativeAntisymmetricOrbitFactors W N p} (R : NativeAntisymmetricFrozenDescent V q)
    (hqq' : q ≤ q') : NativeAntisymmetricFrozenDescent V q' :=
  { R with
    outer_bound := R.outer_bound.trans hqq'
    model_complexity := R.model_complexity.mono R.model hqq'
    descend := by
      intro a r ha hr
      obtain ⟨S, hSo, hSn, hSc, hSe⟩ := R.descend a r ha hr
      exact ⟨S, hSo, hSn, hSc.mono hqq', hSe⟩ }

theorem NativeAntisymmetricFrozenDescent.exists_diagonal_niltest {p q : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N : ℕ}
    {V : NativeAntisymmetricOrbitFactors W N p} (R : NativeAntisymmetricFrozenDescent V q)
    (x : Fin 4 → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ (N : ℝ)) :
    ∃ S : R.model.Niltest (fun _ : Fin 4 => 1), S.orbit = R.orbit ∧
      S.ComplexityLE q ∧ S.eval x = W.antisymmetricBoxValue V.leftIndex V.rightIndex x := by
  let := R.productTopology
  let := R.productTopologicalAdd
  let := R.productContinuousSMul
  let := R.productHausdorff
  obtain ⟨S, hSo, _, hSc, hSe⟩ := R.descend _ _ (R.slow_values x hx) (R.rational_values x)
  exact ⟨S, hSo, hSc, (hSe x).trans (V.eval_factors R.nonnegative x).symm⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

theorem RationalFilteredNilmanifold.observable_frozen_right_eq
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (u : D.Space → ℂ)
    (a b r r' : D.RealGroup)
    (h : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r') :
    u (QuotientGroup.mk (a * b * r)) = u (QuotientGroup.mk (a * b * r')) :=
  congrArg (fun x : D.Space => u ((a * b) • x)) h

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeAntisymmetricFrozenDescent.lie NativeAntisymmetricFrozenDescent.algebra
  NativeAntisymmetricFrozenDescent.topology NativeAntisymmetricFrozenDescent.topologicalAdd
  NativeAntisymmetricFrozenDescent.continuousSMul NativeAntisymmetricFrozenDescent.hausdorff

structure NativeAntisymmetricLocalModels {p q : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N : ℕ}
    {V : NativeAntisymmetricOrbitFactors W N p} (R : NativeAntisymmetricFrozenDescent V q)
    (b : ℝ) where
  period : ℕ
  period_pos : 0 < period
  period_bound : (period : ℝ) ≤ Real.exp b
  local_model : ∀ y : Fin 4 → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
    ∃ S : R.model.Niltest (fun _ : Fin 4 => 1), S.orbit = R.orbit ∧ S.ComplexityLE q ∧
      ∀ (x : Fin 4 → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (period : ℤ) ∣ x i - y i) →
        (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
        ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex x - S.eval x‖ ≤ Real.exp b * δ

theorem exists_antisymmetric_local_models :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {V : NativeAntisymmetricOrbitFactors W N p}
      (R : NativeAntisymmetricFrozenDescent V q),
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ y : Fin 4 → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
          ∃ S : R.model.Niltest (fun _ : Fin 4 => 1), S.orbit = R.orbit ∧ S.ComplexityLE q ∧
            ∀ (x : Fin 4 → ℤ) (δ : ℝ), 0 ≤ δ →
              (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (P : ℤ) ∣ x i - y i) →
              (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
              ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex x - S.eval x‖ ≤
                Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨A, _, hcontrol⟩ := exists_antisymmetric_local_control
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + 8
  let T := (Y + 2) ^ 2 + Y + (Y + (Y ^ 2 + Y + 3) ^ 2) + Y ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + T)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ V R
  have hp := R.nonnegative
  let := R.productTopology
  let := R.productTopologicalAdd
  let := R.productContinuousSMul
  let := R.productHausdorff
  let D := pi (fun _ : Fin 8 => W.model)
  let T₀ := W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex
  let a := fun x : Fin 4 → ℤ => D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.slow
  let b := fun x : Fin 4 → ℤ => D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.middle
  let r := fun x : Fin 4 → ℤ => D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.rational
  let t := productNiltestBudget (p + 8)
  have ht : 0 ≤ t := by dsimp [t]; unfold productNiltestBudget productObservableLipBudget; positivity
  have hsum : (p + A) ^ A + t ≤ (p + C) ^ C := by
    simpa [T, Y, X, t, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget p hp
  have hAC : (p + A) ^ A ≤ (p + C) ^ C := (le_add_of_nonneg_right ht).trans hsum
  obtain ⟨P, hP, hPb, hperiod, hmotion⟩ := hcontrol W V hp
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hLip : (T₀.lipBound : ℝ) ≤ Real.exp t := by
    have h := T₀.observable_budget (W.antisymmetricBoxNiltest_complexity hp V.leftIndex V.rightIndex)
    linarith [T₀.normBound.coe_nonneg]
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hAC), ?_⟩
  intro y hy
  obtain ⟨S, hSo, _, hSc, hSe⟩ := R.descend (a y) (r y) (R.slow_values y hy) (R.rational_values y)
  refine ⟨S, hSo, hSc, ?_⟩
  intro x δ hδ hx hres hnear
  have heq : W.antisymmetricBoxValue V.leftIndex V.rightIndex x =
      T₀.observable (QuotientGroup.mk (a x * b x * r y)) :=
    (V.eval_factors hp x).trans
      (D.observable_frozen_right_eq T₀.observable (a x) (b x) (r x) (r y)
        (hperiod x y hres).1)
  have hchange := D.frozen_observable_change_left T₀.observable T₀.lipschitz (a x) (a y) (b x) (r y)
  have hdist := hmotion x y δ hδ hx hy hnear
  apply (congrArg₂ (fun z w : ℂ => ‖z - w‖) heq (hSe x)).trans_le
  apply hchange.trans
  calc
    _ ≤ Real.exp t * (Real.exp ((p + A) ^ A) * δ) :=
      mul_le_mul hLip hdist dist_nonneg (Real.exp_nonneg t)
    _ = Real.exp (t + (p + A) ^ A) * δ := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hδ

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeAntisymmetricFrozenDescent.lie NativeAntisymmetricFrozenDescent.algebra
  NativeAntisymmetricFrozenDescent.topology NativeAntisymmetricFrozenDescent.topologicalAdd
  NativeAntisymmetricFrozenDescent.continuousSMul NativeAntisymmetricFrozenDescent.hausdorff

theorem NativeAntisymmetricLocalModels.select_partition {p q b : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N : ℕ} [NeZero N]
    {V : NativeAntisymmetricOrbitFactors W N p} {R : NativeAntisymmetricFrozenDescent V q}
    (L : NativeAntisymmetricLocalModels R b) {I : Type*} [Fintype I]
    (B : Finset (ZMod N)) (A : I → (Fin 4 → ZMod N) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ j x, 0 ≤ A j x) (hsum : ∀ x, ∑ j, A j x = 1)
    (hcells : ∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
      (∀ i, (L.period : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
      (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) :
    ∃ S : I → R.model.Niltest (fun _ : Fin 4 => 1),
      (∀ j, (S j).orbit = R.orbit) ∧ (∀ j, (S j).ComplexityLE q) ∧
      (𝔼 x : Fin 4 → ZMod N,
        ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex (fun i => ((x i).val : ℤ)) -
          ∑ j, (A j x : ℂ) * (S j).evalCyclic N x‖) ≤
        Real.exp b * ρ + 8 * Real.exp q * B.card / N := by
  classical
  let v := fun (x : Fin 4 → ZMod N) (i : Fin 4) => ((x i).val : ℤ)
  have hv (x : Fin 4 → ZMod N) (i : Fin 4) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  let F := fun x : Fin 4 → ZMod N => W.antisymmetricBoxValue V.leftIndex V.rightIndex (v x)
  let E := coordinateExceptional (ι := Fin 4) B
  have hchoose (j : I) : ∃ y : Fin 4 → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  choose S hSo hSc hSe using fun j => L.local_model (v (y j)) (hv (y j))
  have hpoint (j : I) (x : Fin 4 → ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖F x - (S j).evalCyclic N x‖ ≤ Real.exp b * ρ := by
    have hx' := (not_mem_coordinateExceptional B x).mp hx
    obtain ⟨hy', hAy⟩ := hy j x hx' hAx
    obtain ⟨hres, hnear⟩ := hcells j x (y j) hx' hy' hAx hAy
    exact hSe j (v x) ρ hρ (hv x) hres (by simpa only [v, Int.cast_natCast] using hnear)
  have hF (x : Fin 4 → ZMod N) : ‖F x‖ ≤ Real.exp q := by
    obtain ⟨T, _hTo, hTc, hTx⟩ := R.exists_diagonal_niltest (v x) (hv x)
    rw [show F x = T.eval (v x) from hTx.symm]
    exact T.eval_budget hTc (v x)
  have hcap (x : Fin 4 → ZMod N) :
      ‖F x - ∑ j, (A j x : ℂ) * (S j).evalCyclic N x‖ ≤ 2 * Real.exp q := by
    apply norm_sub_positive_sum_le (fun j => A j x) (fun j => (S j).evalCyclic N x)
      (F x) (2 * Real.exp q) (fun j => hA j x) (hsum x)
    intro j _
    have hSj : ‖(S j).evalCyclic N x‖ ≤ Real.exp q := (S j).eval_budget (hSc j) (v x)
    exact (norm_sub_le _ _).trans (by linarith [hSj, hF x])
  have hgood (x : Fin 4 → ZMod N) (hx : x ∉ E) :
      ‖F x - ∑ j, (A j x : ℂ) * (S j).evalCyclic N x‖ ≤ Real.exp b * ρ :=
    norm_sub_positive_sum_le (fun j => A j x) (fun j => (S j).evalCyclic N x)
      (F x) (Real.exp b * ρ) (fun j => hA j x) (hsum x) (fun j => hpoint j x hx)
  have herr := expect_abs_le_of_exceptional_set E
    (fun x => ‖F x - ∑ j, (A j x : ℂ) * (S j).evalCyclic N x‖)
    (mul_nonneg (Real.exp_nonneg b) hρ)
    (fun x => by simpa only [abs_of_nonneg (norm_nonneg _)] using hcap x)
    (fun x hx => by simpa only [abs_of_nonneg (norm_nonneg _)] using hgood x hx)
  have hdensity : (E.card : ℝ) / Fintype.card (Fin 4 → ZMod N) ≤ 4 * (B.card : ℝ) / N := by
    simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] using
      coordinateExceptional_density_le (ι := Fin 4) B
  refine ⟨S, hSo, hSc, ?_⟩
  have herr' : (𝔼 x : Fin 4 → ZMod N, ‖F x - ∑ j, (A j x : ℂ) * (S j).evalCyclic N x‖) ≤
      Real.exp b * ρ + (2 * Real.exp q) * ((E.card : ℝ) / Fintype.card (Fin 4 → ZMod N)) := by
    simpa only [abs_of_nonneg (norm_nonneg _), mul_div_assoc] using herr
  apply herr'.trans
  calc
    _ ≤ Real.exp b * ρ + (2 * Real.exp q) * (4 * (B.card : ℝ) / N) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdensity
        (show (0 : ℝ) ≤ 2 * Real.exp q by positivity))
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeAntisymmetricFrozenDescent.lie NativeAntisymmetricFrozenDescent.algebra
  NativeAntisymmetricFrozenDescent.topology NativeAntisymmetricFrozenDescent.topologicalAdd
  NativeAntisymmetricFrozenDescent.continuousSMul NativeAntisymmetricFrozenDescent.hausdorff

theorem exists_antisymmetric_partition_approximation (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q b t : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {V : NativeAntisymmetricOrbitFactors W N p}
      (R : NativeAntisymmetricFrozenDescent V q) (L : NativeAntisymmetricLocalModels R b),
      letI : NeZero L.period := ⟨L.period_pos.ne'⟩
      0 ≤ t → q ≤ t → b ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧
        (Fintype.card (Fin 4 → Fin n × ZMod L.period) : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        ∃ A : (Fin n × ZMod L.period) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} 1 N ((t + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          ∃ S : (Fin 4 → Fin n × ZMod L.period) → R.model.Niltest (fun _ : Fin 4 => 1),
            (∀ j, (S j).orbit = R.orbit) ∧ (∀ j, (S j).ComplexityLE ((t + C) ^ C)) ∧
            (𝔼 x : Fin 4 → ZMod N,
              ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex (fun i => ((x i).val : ℤ)) -
                ∑ j, ((∏ i, A (j i) (x i)) : ℝ) * (S j).evalCyclic N x‖) ≤
              Real.exp (t + 73) * (ρ + 1 / N) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  let P := X + 73 + 4 * (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p q b t W N _ V R L
  let : NeZero L.period := ⟨L.period_pos.ne'⟩
  intro ht hqt hbt ρ hρ hprec
  have hM : (L.period : ℝ) ≤ Real.exp t := L.period_bound.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨n, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N L.period ht hM hρ hprec
  have hsumcost : t + 73 + 4 * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget t ht
  have hbase : 0 ≤ (t + B) ^ B := by positivity
  have hfour : 4 * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have htC : t + 73 ≤ (t + C) ^ C := by linarith
  let w := productPartitionWeight (fun _ : Fin 4 => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin 4 => A) i j x :=
    fun _ j x => ((hA j).unit_interval x).1
  have hw : ∀ j x, 0 ≤ w j x := productPartitionWeight_nonneg _ hnonneg
  have hwSum : ∀ x, ∑ j, w j x = 1 := sum_productPartitionWeight _ (fun _ => hsum)
  have hcells : ∀ j x y, (∀ i, x i ∉ E) → (∀ i, y i ∉ E) → 0 < w j x → 0 < w j y →
      (∀ i, (L.period : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
      (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ) := by
    intro j x y hx hy hwx hwy
    have hposx := productPartitionWeight_pos_coordinate _ hnonneg j x hwx
    have hposy := productPartitionWeight_pos_coordinate _ hnonneg j y hwy
    exact ⟨fun i => (hdiam (j i) (x i) (y i) (hx i) (hy i) (hposx i) (hposy i)).2,
      fun i => (hdiam (j i) (x i) (y i) (hx i) (hy i) (hposx i) (hposy i)).1⟩
  obtain ⟨S, hSo, hSc, herr⟩ := L.select_partition E w hρ.le hw hwSum hcells
  refine ⟨n, hn, ?_, A, fun j => (hA j).mono le_rfl hcost, hsum,
    S, hSo, fun j => (hSc j).mono (hqt.trans (by linarith)), ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((t + B) ^ B)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 4
      _ = Real.exp (4 * (t + B) ^ B) := (Real.exp_nat_mul _ 4).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfour
  · have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hqexp : Real.exp q ≤ Real.exp t := Real.exp_le_exp.mpr hqt
    have hbexp : Real.exp b ≤ Real.exp t := Real.exp_le_exp.mpr hbt
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    have h73 : (73 : ℝ) ≤ Real.exp 73 := by linarith [Real.add_one_le_exp (73 : ℝ)]
    apply herr.trans
    calc
      _ = Real.exp b * ρ + (8 * Real.exp q) * ((E.card : ℝ) / N) := by ring
      _ ≤ Real.exp b * ρ + (8 * Real.exp q) * (6 * ρ + 3 / N) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE
          (show (0 : ℝ) ≤ 8 * Real.exp q by positivity))
      _ ≤ Real.exp t * ρ + (8 * Real.exp t) * (6 * ρ + 3 / N) := by gcongr
      _ = Real.exp t * (49 * ρ + 24 * (1 / N)) := by ring
      _ ≤ Real.exp t * (73 * (ρ + 1 / N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg t)
      _ = 73 * Real.exp t * (ρ + 1 / N) := by ring
      _ ≤ Real.exp 73 * Real.exp t * (ρ + 1 / N) := by gcongr
      _ = Real.exp (t + 73) * (ρ + 1 / N) := by rw [← Real.exp_add, add_comm 73 t]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeAbsorbedIntervals
noncomputable section
namespace OAI

section

namespace Erdos3

structure NativeMultilinearIntervalFamily {s r N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℂ} (W : NativeCorrelationStructure s r N p f) (q : ℝ) where
  mixed : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) q
  mixed_dim : mixed.dim ≤ 2 ^ (s + 1) * W.mixed.dim
  mixed_symmetric : ∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
    mixed.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
      mixed.eval k x
  coordinate : Fin mixed.outputDim
  rankCoordinate : Fin W.family.outputDim
  weight : ZMod N → ℂ
  weight_norm : ∀ x, ‖weight x‖ ≤ 1
  shifts : Finset (ZMod N)
  shifts_subset : shifts ⊆ W.shifts
  shifts_nonempty : shifts.Nonempty
  shifts_short : CyclicShortShiftSet shifts
  shifts_density : Real.exp (-q) * Fintype.card (ZMod N) ≤ (shifts.card : ℝ)
  lower : NativeCrossWitnesses (s - 1) N q (fun x => f x * star (weight x)) f
    (fun h x => W.multilinearFactor mixed coordinate rankCoordinate h x.val) shifts
  quadruples : Finset (ZMod N × ZMod N × ZMod N)
  quadruples_nonempty : quadruples.Nonempty
  quadruples_density : Real.exp (-q) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (quadruples.card : ℝ)
  interval : ∀ t : quadruples, NativeIntegerQuadrupleWitness lower
    (W.multilinearFactor mixed coordinate rankCoordinate) q t

end Erdos3

end

section

namespace Erdos3.NativeMultilinearIntervalFamily

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)

noncomputable def intervalSet (t : B.quadruples) : Finset ℤ :=
  Finset.Ico ((B.interval t).start : ℤ) ((B.interval t).start + (B.interval t).length)

def delta (t : B.quadruples) : ℤ := cyclicBranchOffset t.val.1 (B.interval t).branch

def sample (t : B.quadruples) (n : ℤ) : Fin 5 → ℤ :=
  ![(t.val.2.1.val : ℤ), (t.val.2.1 - t.val.1).val, t.val.2.2.val, n, B.delta t]

noncomputable def rankProduct (t : B.quadruples) (n : ℤ) : ℂ :=
  fourPointProduct (W.family.eval B.rankCoordinate t.val.2.1)
    (W.family.eval B.rankCoordinate (t.val.2.1 - t.val.1))
    (W.family.eval B.rankCoordinate t.val.2.2)
    (W.family.eval B.rankCoordinate (t.val.2.2 - t.val.1)) (B.delta t) n

noncomputable def lowerProduct (t : B.quadruples) (n : ℤ) : ℂ :=
  fourPointProduct
    (B.lower.integerLower ⟨t.val.2.1, (B.interval t).first_mem⟩)
    (B.lower.integerLower ⟨t.val.2.1 - t.val.1, (B.interval t).second_mem⟩)
    (B.lower.integerLower ⟨t.val.2.2, (B.interval t).third_mem⟩)
    (B.lower.integerLower ⟨t.val.2.2 - t.val.1, (B.interval t).fourth_mem⟩) (B.delta t) n

noncomputable def residual (t : B.quadruples) (n : ℤ) : ℂ :=
  B.rankProduct t n * B.lowerProduct t n

theorem product_factorization (t : B.quadruples) (n : ℤ) :
    fourPointProduct
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.1, (B.interval t).first_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.1 - t.val.1, (B.interval t).second_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.2, (B.interval t).third_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.2 - t.val.1, (B.interval t).fourth_mem⟩) (B.delta t) n =
    B.residual t n * translatedMixedProduct B.mixed (fun _ => B.coordinate)
      t.val.2.1.val (t.val.2.1 - t.val.1).val t.val.2.2.val (t.val.2.2 - t.val.1).val
      (B.delta t) n := by
  have h := B.lower.integerProduct_fourPoint_factorization
    (fun h n => B.mixed.eval B.coordinate (fun j => correlationInput (h.val : ℤ) n j.1))
    (W.family.eval B.rankCoordinate)
    ⟨t.val.2.1, (B.interval t).first_mem⟩
    ⟨t.val.2.1 - t.val.1, (B.interval t).second_mem⟩
    ⟨t.val.2.2, (B.interval t).third_mem⟩
    ⟨t.val.2.2 - t.val.1, (B.interval t).fourth_mem⟩ (B.delta t) n
  calc
    _ = translatedMixedProduct B.mixed (fun _ => B.coordinate)
        t.val.2.1.val (t.val.2.1 - t.val.1).val t.val.2.2.val (t.val.2.2 - t.val.1).val
        (B.delta t) n * B.rankProduct t n * B.lowerProduct t n := h
    _ = _ := by rw [residual]; ring

theorem mixed_correlation (t : B.quadruples) :
    Real.exp (-q) ≤ ‖𝔼 n ∈ B.intervalSet t,
      B.residual t n * translatedMixedProduct B.mixed (fun _ => B.coordinate)
        t.val.2.1.val (t.val.2.1 - t.val.1).val t.val.2.2.val (t.val.2.2 - t.val.1).val
        (B.delta t) n‖ := by
  have hc := (B.interval t).correlation
  change Real.exp (-q) ≤ ‖𝔼 n ∈ B.intervalSet t,
    fourPointProduct
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.1, (B.interval t).first_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.1 - t.val.1, (B.interval t).second_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.2, (B.interval t).third_mem⟩)
      (B.lower.integerProduct (W.multilinearFactor B.mixed B.coordinate B.rankCoordinate)
        ⟨t.val.2.2 - t.val.1, (B.interval t).fourth_mem⟩) (B.delta t) n‖ at hc
  simpa only [B.product_factorization] using hc

end Erdos3.NativeMultilinearIntervalFamily

end

section

namespace Erdos3

theorem exists_native_multilinear_interval_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Nonempty (NativeMultilinearIntervalFamily W ((p + C) ^ C)) := by
  obtain ⟨C, hC, hquad⟩ := exists_integer_multilinear_quadruples s
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  obtain ⟨V, hdim, hsymm, k, i, weight, H, hweight, hsub, hH, hshort,
    hHsize, U, Q, hQ, hQsize, hinterval⟩ := hquad W hf
  classical
  have hdata (t : Q) := hinterval t.val t.property
  choose h₁ h₂ h₃ h₄ hrel hcyclic branch c len hlen hN hlenShort hcor hvol using hdata
  exact ⟨{
    mixed := V
    mixed_dim := hdim
    mixed_symmetric := hsymm
    coordinate := k
    rankCoordinate := i
    weight := weight
    weight_norm := hweight
    shifts := H
    shifts_subset := hsub
    shifts_nonempty := hH
    shifts_short := hshort
    shifts_density := hHsize
    lower := U
    quadruples := Q
    quadruples_nonempty := hQ
    quadruples_density := hQsize
    interval := fun t => {
      first_mem := h₁ t
      second_mem := h₂ t
      third_mem := h₃ t
      fourth_mem := h₄ t
      integer_relation := hrel t
      cyclic_correlation := hcyclic t
      branch := branch t
      start := c t
      length := len t
      length_pos := hlen t
      endpoint_le := hN t
      length_short := hlenShort t
      correlation := hcor t
      length_ratio := hvol t } }⟩

end Erdos3

end

section

namespace Erdos3

structure NativeRetainedMultilinearIntervalFamily {s r N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℂ} (W : NativeCorrelationStructure s r N p f) (q : ℝ)
    extends NativeMultilinearIntervalFamily W q where
  equivalence : NativeIntegerVectorEquivalence s q W.mixed.eval
    (fun k x => mixed.eval k (fun j => x j.1))

theorem exists_native_retained_multilinear_interval_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Nonempty (NativeRetainedMultilinearIntervalFamily W ((p + C) ^ C)) := by
  obtain ⟨C, hC, hquad⟩ := exists_integer_multilinear_quadruples_with_equivalence s
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  obtain ⟨V, hdim, hsymm, E, k, i, weight, H, hweight, hsub, hH, hshort,
    hHsize, U, Q, hQ, hQsize, hinterval⟩ := hquad W hf
  classical
  have hdata (t : Q) := hinterval t.val t.property
  choose h₁ h₂ h₃ h₄ hrel hcyclic branch c len hlen hN hlenShort hcor hvol using hdata
  exact ⟨{
    mixed := V
    mixed_dim := hdim
    mixed_symmetric := hsymm
    equivalence := E
    coordinate := k
    rankCoordinate := i
    weight := weight
    weight_norm := hweight
    shifts := H
    shifts_subset := hsub
    shifts_nonempty := hH
    shifts_short := hshort
    shifts_density := hHsize
    lower := U
    quadruples := Q
    quadruples_nonempty := hQ
    quadruples_density := hQsize
    interval := fun t => {
      first_mem := h₁ t
      second_mem := h₂ t
      third_mem := h₃ t
      fourth_mem := h₄ t
      integer_relation := hrel t
      cyclic_correlation := hcyclic t
      branch := branch t
      start := c t
      length := len t
      length_pos := hlen t
      endpoint_le := hN t
      length_short := hlenShort t
      correlation := hcor t
      length_ratio := hvol t } }⟩

end Erdos3

end

section

namespace Erdos3.NativeMultilinearIntervalFamily

variable {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)

theorem intervalSet_nonempty (t : B.quadruples) : (B.intervalSet t).Nonempty := by
  refine ⟨((B.interval t).start : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (B.interval t).length_pos)

theorem sample_update (t : B.quadruples) (n : ℤ) :
    B.sample t n = Function.update (B.sample t 0) (3 : Fin 5) n := by
  funext k
  fin_cases k <;> rfl

end Erdos3.NativeMultilinearIntervalFamily

end

section

namespace Erdos3.NativeMultilinearIntervalFamily

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

noncomputable def lowerProductExpansion {s r N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ} {W : NativeCorrelationStructure s r N p f}
    (B : NativeMultilinearIntervalFamily W q) (t : B.quadruples) :
    NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) (mixedErrorBudget (q + 2))
      (fun x => B.lowerProduct t (x ())) := by
  have hq : 0 ≤ q := (Nat.cast_nonneg B.mixed.dim).trans B.mixed.complexity.1.1
  let h : Fin 4 → B.shifts :=
    ![⟨t.val.2.1, (B.interval t).first_mem⟩,
      ⟨t.val.2.1 - t.val.1, (B.interval t).second_mem⟩,
      ⟨t.val.2.2, (B.interval t).third_mem⟩,
      ⟨t.val.2.2 - t.val.1, (B.interval t).fourth_mem⟩]
  let v (i : Fin 4) := B.lower.integerLower (h i)
  let E (i : Fin 4) : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) (q + 2)
      (fun x => v i (x ())) :=
    NativeIntegerExpansion.ofTest (B.lower (h i)).test
      ((B.lower (h i)).complexity.mono (by linarith)) (fun _ => rfl)
  exact NativeIntegerExpansion.fourPoint v E (by linarith) (B.delta t)

end Erdos3.NativeMultilinearIntervalFamily

end

section

namespace Erdos3.NativeMultilinearIntervalFamily

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p q P : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)

theorem reduce_mixed (D : NativeMixedReductionData B.mixed P) :
    ∃ (a : D.ReductionCode (fun _ => B.coordinate)) (R : Finset B.quadruples), R.Nonempty ∧
      Real.exp (-(q + 5 * P)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (R.card : ℝ) ∧
      ∀ t ∈ R, ∃ c : D.LowerCode a.translations (t.val.2.1 - t.val.1).val
          (t.val.2.2 - t.val.1).val (B.delta t),
        Real.exp (-(q + 7 * P)) ≤ ‖𝔼 n ∈ B.intervalSet t,
          B.residual t n * D.globalError (fun _ => B.coordinate) a (B.sample t n) *
            D.translationLower a.translations (t.val.2.1 - t.val.1).val
              (t.val.2.2 - t.val.1).val (B.delta t) c n‖ := by
  classical
  have hnonempty : (Finset.univ : Finset B.quadruples).Nonempty := by
    obtain ⟨t, ht⟩ := B.quadruples_nonempty
    exact ⟨⟨t, ht⟩, Finset.mem_univ _⟩
  obtain ⟨a, R, _, hR, hsize, hcor⟩ := D.reduce_family Finset.univ hnonempty
    B.intervalSet (fun _ n => n)
    (fun t => (t.val.2.1.val : ℤ)) (fun t => ((t.val.2.1 - t.val.1).val : ℤ))
    (fun t => (t.val.2.2.val : ℤ)) (fun t => ((t.val.2.2 - t.val.1).val : ℤ))
    B.delta (fun _ => B.coordinate) B.residual q
    (fun t _ => (B.interval t).integer_relation) (fun t _ => B.mixed_correlation t)
  refine ⟨a, R, hR, ?_, hcor⟩
  calc
    Real.exp (-(q + 5 * P)) * (Fintype.card (ZMod N) : ℝ) ^ 3 =
        Real.exp (-(5 * P)) * (Real.exp (-q) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(5 * P)) * (B.quadruples.card : ℝ) :=
      mul_le_mul_of_nonneg_left B.quadruples_density (Real.exp_nonneg _)
    _ ≤ (R.card : ℝ) := by simpa only [Finset.card_univ, Fintype.card_coe] using hsize

end Erdos3.NativeMultilinearIntervalFamily

end

section

namespace Erdos3

open scoped BigOperators

structure NativeReducedIntervalFamily {s r N : ℕ} [NeZero N] {p q P : ℝ}
    {f : ZMod N → ℂ} {W : NativeCorrelationStructure s r N p f}
    (B : NativeMultilinearIntervalFamily W q) (D : NativeMixedReductionData B.mixed P)
    (K : ℝ) where
  base_budget : q ≤ K
  correlation_budget : q + 7 * P ≤ K
  global_budget : mixedErrorBudget P ≤ K
  lower_budget : mixedErrorPairBudget P ≤ K
  code : D.ReductionCode (fun _ => B.coordinate)
  retained : Finset B.quadruples
  retained_nonempty : retained.Nonempty
  density : Real.exp (-K) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (retained.card : ℝ)
  lowerChoice : ∀ t : retained,
    D.LowerCode code.translations (t.val.val.2.1 - t.val.val.1).val
      (t.val.val.2.2 - t.val.val.1).val (B.delta t.val)
  correlation : ∀ t : retained, Real.exp (-K) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
    B.residual t.val n * D.globalError (fun _ => B.coordinate) code (B.sample t.val n) *
      D.translationLower code.translations (t.val.val.2.1 - t.val.val.1).val
        (t.val.val.2.2 - t.val.val.1).val (B.delta t.val) (lowerChoice t) n‖

end Erdos3

end

section

namespace Erdos3.NativeMultilinearIntervalFamily

theorem reduce_with_budget {s r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
    {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)
    (D : NativeMixedReductionData B.mixed P) (hq : q ≤ K) (hc : q + 7 * P ≤ K)
    (hg : mixedErrorBudget P ≤ K) (hl : mixedErrorPairBudget P ≤ K) :
    Nonempty (NativeReducedIntervalFamily B D K) := by
  obtain ⟨a, R, hR, hsize, hcor⟩ := B.reduce_mixed D
  have hp : 0 ≤ P := le_trans (by norm_num) D.budget_two
  have hsize' : Real.exp (-K) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (R.card : ℝ) := by
    apply le_trans _ hsize
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith only [hp, hc]
  classical
  exact ⟨{
    base_budget := hq
    correlation_budget := hc
    global_budget := hg
    lower_budget := hl
    code := a
    retained := R
    retained_nonempty := hR
    density := hsize'
    lowerChoice := fun t => Classical.choose (hcor t.val t.property)
    correlation := fun t => (Real.exp_le_exp.mpr (neg_le_neg hc)).trans
      (Classical.choose_spec (hcor t.val t.property)) }⟩

end Erdos3.NativeMultilinearIntervalFamily

end

section

namespace Erdos3.NativeReducedIntervalFamily

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
  {D : NativeMixedReductionData B.mixed P} (R : NativeReducedIntervalFamily B D K)

noncomputable def localLower (t : R.retained) (n : ℤ) : ℂ :=
  B.lowerProduct t.val n *
    D.translationLower R.code.translations (t.val.val.2.1 - t.val.val.1).val
      (t.val.val.2.2 - t.val.val.1).val (B.delta t.val) (R.lowerChoice t) n

noncomputable def globalExpansion :
    NativeIntegerExpansion (fun _ : Fin 5 => 1) s K
      (D.globalError (fun _ => B.coordinate) R.code) :=
  (D.globalErrorExpansion (fun _ => B.coordinate) R.code).mono R.global_budget

noncomputable def localExpansion (t : R.retained) :
    NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) (intervalErrorBudget K)
      (fun x => R.localLower t (x ())) := by
  have hq : 0 ≤ q := (Nat.cast_nonneg B.mixed.dim).trans B.mixed.complexity.1.1
  have hK : 0 ≤ K := hq.trans R.base_budget
  have hbase := intervalErrorBaseBudget_bounds hK
  have hfirst : mixedErrorBudget (q + 2) ≤ intervalErrorBaseBudget K :=
    (mixedErrorBudget_mono (by linarith) (by linarith [R.base_budget])).trans hbase.2.2
  have hsecond : mixedErrorPairBudget P ≤ intervalErrorBaseBudget K :=
    R.lower_budget.trans hbase.2.1
  exact ((B.lowerProductExpansion t.val).mono hfirst).mul
    ((D.translationLowerExpansion R.code.translations (t.val.val.2.1 - t.val.val.1).val
      (t.val.val.2.2 - t.val.val.1).val (B.delta t.val) (R.lowerChoice t)).mono hsecond) hbase.1

theorem rank_correlation (t : R.retained) :
    Real.exp (-K) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
      B.rankProduct t.val n * D.globalError (fun _ => B.coordinate) R.code (B.sample t.val n) *
        R.localLower t n‖ := by
  simpa only [localLower, NativeMultilinearIntervalFamily.residual,
    mul_assoc, mul_left_comm, mul_comm] using R.correlation t

theorem interval_length_ratio (t : R.retained) :
    Real.exp (-K) ≤ ((B.interval t.val).length : ℝ) / N :=
  (Real.exp_le_exp.mpr (neg_le_neg R.base_budget)).trans (B.interval t.val).length_ratio

noncomputable def retainedTriples : Finset (ZMod N × ZMod N × ZMod N) :=
  R.retained.map ⟨Subtype.val, Subtype.val_injective⟩

theorem retainedTriples_card : R.retainedTriples.card = R.retained.card := by
  simp only [retainedTriples, Finset.card_map]

theorem retainedTriples_subset : R.retainedTriples ⊆ B.quadruples := by
  intro t ht
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
  exact u.property

end Erdos3.NativeReducedIntervalFamily

end

section

namespace Erdos3

theorem exists_native_reduced_interval_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ (q : ℝ) (B : NativeMultilinearIntervalFamily W q) (P : ℝ)
        (D : NativeMixedReductionData B.mixed P),
        Nonempty (NativeReducedIntervalFamily B D ((p + C) ^ C)) := by
  obtain ⟨a, _, hfamily⟩ := exists_native_multilinear_interval_family s
  obtain ⟨b, _, hreduce⟩ := exists_mixed_quadruple_budget s
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Y + (Y + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : 0 ≤ (q + b) ^ b := by positivity
  have hcost : q + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Y, q, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨B⟩ := hfamily W hf
  obtain ⟨P, ⟨D⟩, hP, hl, hg⟩ := hreduce B.mixed
  refine ⟨q, B, P, D, B.reduce_with_budget D ?_ ?_ ?_ ?_⟩
  · linarith only [hb, hcost]
  · linarith only [hP, hcost]
  · exact hg.trans (by linarith only [hq, hcost])
  · exact hl.trans (by linarith only [hq, hcost])

end Erdos3

end

section

namespace Erdos3.NativeReducedIntervalFamily

open scoped BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_fixed_global_term {s r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
    {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
    {D : NativeMixedReductionData B.mixed P} (R : NativeReducedIntervalFamily B D K) :
    ∃ (j : Fin R.globalExpansion.count) (S : Finset R.retained), S.Nonempty ∧
      Real.exp (-(2 * K)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (S.card : ℝ) ∧
      ∀ t ∈ S, Real.exp (-(2 * K)) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
        B.rankProduct t.val n * (R.globalExpansion.test j).eval (B.sample t.val n) *
          R.localLower t n‖ := by
  classical
  let rel (t : R.retained) (_ : Unit) (j : Fin R.globalExpansion.count) : Prop :=
    Real.exp (-(2 * K)) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
      B.rankProduct t.val n * (R.globalExpansion.test j).eval (B.sample t.val n) * R.localLower t n‖
  have hnonempty : (Finset.univ : Finset R.retained).Nonempty := by
    obtain ⟨t, ht⟩ := R.retained_nonempty
    exact ⟨⟨t, ht⟩, Finset.mem_univ _⟩
  have hchoice : ∀ t ∈ (Finset.univ : Finset R.retained), ∀ b, ∃ j, rel t b j := by
    intro t _ _
    have hc : Real.exp (-K) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
        (B.rankProduct t.val n * R.localLower t n) *
          D.globalError (fun _ => B.coordinate) R.code (B.sample t.val n)‖ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using R.rank_correlation t
    obtain ⟨j, hj⟩ := R.globalExpansion.select_sample_product_correlation
      (B.intervalSet t.val) (B.sample t.val) (fun n => B.rankProduct t.val n * R.localLower t n) hc
    refine ⟨j, ?_⟩
    rw [show K + K = 2 * K by ring] at hj
    simpa only [rel, mul_assoc, mul_left_comm, mul_comm] using hj
  have hcount : (Fintype.card (Fin R.globalExpansion.count) : ℝ) ≤ Real.exp K := by
    simpa only [Fintype.card_fin] using R.globalExpansion.count_bound
  obtain ⟨j, S, _, hS, hsize, hfixed⟩ :=
    exists_large_fixed_choices Finset.univ hnonempty rel hchoice hcount
  refine ⟨j (), S, hS, ?_, fun t ht => hfixed t ht ()⟩
  calc
    Real.exp (-(2 * K)) * (Fintype.card (ZMod N) : ℝ) ^ 3 =
        Real.exp (-K) * (Real.exp (-K) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-K) * (R.retained.card : ℝ) :=
      mul_le_mul_of_nonneg_left R.density (Real.exp_nonneg _)
    _ ≤ (S.card : ℝ) := by
      simpa only [Fintype.card_unit, Nat.cast_one, mul_one, Finset.card_univ, Fintype.card_coe] using hsize

end Erdos3.NativeReducedIntervalFamily

end

section

namespace Erdos3

namespace NativeMultilinearIntervalFamily

theorem rankProduct_norm {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
    {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)
    (t : B.quadruples) (n : ℤ) : ‖B.rankProduct t n‖ ≤ 1 := by
  simp only [rankProduct, fourPointProduct, norm_mul, norm_star]
  calc
    _ ≤ (1 : ℝ) * 1 * 1 * 1 := by
      gcongr <;> exact W.family.norm_eval _ _ _
    _ = 1 := by norm_num

end NativeMultilinearIntervalFamily

namespace NativeReducedIntervalFamily

variable {s r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
  {D : NativeMixedReductionData B.mixed P} (R : NativeReducedIntervalFamily B D K)

theorem localLower_norm (t : R.retained) (n : ℤ) :
    ‖R.localLower t n‖ ≤ Real.exp (2 * intervalErrorBudget K) :=
  (R.localExpansion t).norm_eval_le (fun _ => n)

theorem scalar_norm (t : R.retained) (n : ℤ) :
    ‖B.rankProduct t.val n * R.localLower t n‖ ≤ Real.exp (2 * intervalErrorBudget K) := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul (B.rankProduct_norm t.val n) (R.localLower_norm t n)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

end NativeReducedIntervalFamily

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def IntervalGlobalReductionStatement (s c : ℕ) : Prop :=
  ∀ {r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
    {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
    {D : NativeMixedReductionData B.mixed P} (R : NativeReducedIntervalFamily B D K),
    ∃ (weight : ℤ → ℂ) (Q : Finset R.retained), (∀ n, ‖weight n‖ ≤ 1) ∧ Q.Nonempty ∧
      Real.exp (-(2 * K + intervalSplitTermBudget c K)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤
        (Q.card : ℝ) ∧
      ∀ t ∈ Q, ∃ v : ℤ → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) (intervalSplitLocalBudget c K)
          (fun x => v (x ()))) ∧
        Real.exp (-intervalSplitTermBudget c K) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
          B.rankProduct t.val n * weight n * v n‖

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_interval_global_reduction (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ IntervalGlobalReductionStatement s c := by
  obtain ⟨c, hc, hreduce⟩ := exists_coordinate_error_reduction (Fin 5) s
  refine ⟨c, hc, ?_⟩
  intro r N _ p q P K f W B D R
  have hq : 0 ≤ q := (Nat.cast_nonneg B.mixed.dim).trans B.mixed.complexity.1.1
  have hK : 0 ≤ K := hq.trans R.base_budget
  have hinput := intervalSplitInput_bounds hK
  have hinput0 : 0 ≤ intervalSplitInput K := le_trans (by norm_num) hinput.1
  obtain ⟨j, S, hS, hSsize, hcorr⟩ := R.exists_fixed_global_term
  let T := R.globalExpansion.test j
  let F (t : R.retained) (n : ℤ) := B.rankProduct t.val n * R.localLower t n
  have hT : T.ComplexityLE (intervalSplitInput K) :=
    (R.globalExpansion.complexity j).mono hinput.2.1
  have hF : ∀ t ∈ S, ∀ n ∈ B.intervalSet t.val, ‖F t n‖ ≤ Real.exp (intervalSplitInput K) := by
    intro t _ n _
    exact (R.scalar_norm t n).trans (Real.exp_le_exp.mpr hinput.2.2.2)
  have hcorr' : ∀ t ∈ S, Real.exp (-intervalSplitInput K) ≤
      ‖𝔼 n ∈ B.intervalSet t.val, F t n * T.eval
        (Function.update (B.sample t.val 0) (3 : Fin 5) n)‖ := by
    intro t ht
    have h := (Real.exp_le_exp.mpr (neg_le_neg hinput.2.2.1)).trans (hcorr t ht)
    simpa only [F, T, ← B.sample_update, mul_assoc, mul_left_comm, mul_comm] using h
  obtain ⟨weight, Q, hw, _, hQ, hQsize, hcor⟩ := hreduce (3 : Fin 5) T hinput.1 hT S hS
    (fun t => B.intervalSet t.val) (fun t => B.sample t.val 0) (fun _ n => n) F
    (fun t _ => B.intervalSet_nonempty t.val) hF hcorr'
  refine ⟨weight, Q, hw, hQ, ?_, ?_⟩
  · calc
      Real.exp (-(2 * K + intervalSplitTermBudget c K)) * (Fintype.card (ZMod N) : ℝ) ^ 3 =
          Real.exp (-intervalSplitTermBudget c K) *
            (Real.exp (-(2 * K)) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-intervalSplitTermBudget c K) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hSsize (Real.exp_nonneg _)
      _ ≤ (Q.card : ℝ) := hQsize
  · intro t ht
    obtain ⟨v, _, ⟨E⟩, hcv⟩ := hcor t ht
    let w (n : ℤ) := R.localLower t n * v n
    have hL : 0 ≤ intervalErrorBudget K := intervalErrorBudget_nonneg hK
    have hJ : 0 ≤ intervalSplitTermBudget c K := by
      unfold intervalSplitTermBudget
      positivity
    have hL' : intervalErrorBudget K ≤ intervalErrorBudget K + intervalSplitTermBudget c K + 2 := by
      linarith only [hJ]
    have hJ' : intervalSplitTermBudget c K ≤ intervalErrorBudget K + intervalSplitTermBudget c K + 2 := by
      linarith only [hL]
    have htwo : 2 ≤ intervalErrorBudget K + intervalSplitTermBudget c K + 2 := by
      linarith only [hL, hJ]
    refine ⟨w, ⟨?_⟩, ?_⟩
    · exact ((R.localExpansion t).mono hL').mul (E.mono hJ') htwo
    · simpa only [F, w, intervalSplitTermBudget, mul_assoc, mul_left_comm, mul_comm] using hcv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_absorbed_interval_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
      {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
      {D : NativeMixedReductionData B.mixed P} (R : NativeReducedIntervalFamily B D K),
      ∃ (weight : ℤ → ℂ) (Q : Finset R.retained), (∀ n, ‖weight n‖ ≤ 1) ∧ Q.Nonempty ∧
        Real.exp (-((K + C) ^ C)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, ∃ v : ℤ → ℂ,
          Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((K + C) ^ C)
            (fun x => v (x ()))) ∧
          Real.exp (-((K + C) ^ C)) ≤ ‖𝔼 n ∈ B.intervalSet t.val,
            B.rankProduct t.val n * weight n * v n‖ := by
  obtain ⟨c, _, hreduce⟩ := exists_interval_global_reduction s
  obtain ⟨C, hC, hbudget⟩ := exists_interval_split_budget c
  refine ⟨C, hC, ?_⟩
  intro r N _ p q P K f W B D R
  have hq : 0 ≤ q := (Nat.cast_nonneg B.mixed.dim).trans B.mixed.complexity.1.1
  have hK : 0 ≤ K := hq.trans R.base_budget
  obtain ⟨weight, Q, hw, hQ, hsize, hcor⟩ := hreduce R
  have hF : intervalSplitTermBudget c K ≤ (K + C) ^ C := by
    linarith only [hK, (hbudget K hK).1]
  refine ⟨weight, Q, hw, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hbudget K hK).1)) (by positivity)).trans hsize
  · intro t ht
    obtain ⟨v, ⟨E⟩, hc⟩ := hcor t ht
    exact ⟨v, ⟨E.mono (hbudget K hK).2⟩, (Real.exp_le_exp.mpr (neg_le_neg hF)).trans hc⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BiasedChosenBasisStepDrop
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def BiasedChosenBasisStepDropSpec (s C : ℕ) : Prop :=
  ∀ (_hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))]
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        D.filtration.ControlledSymbolFactorization e ω hF η (fun i => (lengths i : ℝ))
          (D.filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)
            (D.filtration.realAdaptedPolynomialGroupHom (fun _ => 1) g)) ((p + C) ^ C)

theorem exists_biased_chosen_basis_step_drop (s c : ℕ)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedChosenBasisStepDropSpec.{uσ, uL} s C := by
  obtain ⟨a, _, hfamily⟩ := exists_biased_native_terminal s c hI
  obtain ⟨b, _, hcompose⟩ := exists_controlled_symbol_composition (s + 1)
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Q : Polynomial ℕ := B + (Polynomial.X + 4) ^ 11 + Polynomial.X + 2
  let P : Polynomial ℕ := B + (Q + 1) + (Q + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let k : ℝ := (p + a) ^ a
  let q : ℝ := k + (p + 4) ^ 11 + p + 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h11 : 0 ≤ (p + 4) ^ 11 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hkq : k ≤ q := by dsimp [q]; linarith
  have h11q : (p + 4) ^ 11 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq1 : 0 ≤ q + 1 := by linarith
  have hlast : 0 ≤ (q + 1 + b) ^ b := by positivity
  have hbound : k + (q + 1) + (q + 1 + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Q, B, k, q, Polynomial.eval₂_pow] using hfinal p hp
  have hkC : k ≤ (p + C) ^ C := by linarith
  have hbC : (q + 1 + b) ^ b ≤ (p + C) ^ C := by linarith
  have hkq1 : k ≤ q + 1 := by linarith
  have hpq1 : p ≤ q + 1 := by linarith
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, hconstruct⟩ := hfamily hs D p hp T hT
  obtain ⟨hdim, _, hstructure⟩ := D.basis_geometry_of_forward_height e hp hT.1 he
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, ?_⟩
  intro g hgOrbit η hvert origin lengths hlengths hσ hlarge hbias
  have hTpos : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  obtain ⟨l, W, A, M, R, hl, hlk, hprod, hA, hR, hterminal⟩ :=
    hconstruct g hgOrbit η hvert origin lengths hlengths hσ
      (fun i => (Real.exp_le_exp.mpr hkC).trans (hlarge i)) hbias
  let H := ⌈Real.exp q⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp q
  have hHp : (H : ℝ) ≤ Real.exp (q + 1) := ceil_exp_le_exp_add_one hq
  have hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H :=
    fun i j k => rationalHeightLE_ceil_exp ((hstructure i j k).trans h11q)
  let φ : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1) →*
      D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1) :=
    (D.filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)).comp
      (D.filtration.realAdaptedPolynomialGroupHom (fun _ => 1))
  have hinner : D.filtration.ControlledSymbolFactorization e ω hF η
      (fun i => (lengths i : ℝ)) (φ M) (k + 1) :=
    SymbolTerminalFactorization.controlled D.filtration e ω hF W hk hTpos hterminal
  have hinner' := ControlledSymbolFactorization.mono D.filtration e ω hF hinner
    (show k + 1 ≤ q + 1 by linarith) hTpos
  have houter : D.filtration.SymbolSlowBound e ω hF (fun _ => 1)
      (fun i => (lengths i : ℝ)) (Real.exp (q + 1)) (φ A) :=
    D.filtration.symbolSlowBound_mono e ω hF (fun _ => 1) (fun i => (lengths i : ℝ)) hTpos
      (Real.exp_le_exp.mpr hkq1) (φ A)
      (D.filtration.native_symbol_slow e ω hF (fun _ => 1) (fun i => (lengths i : ℝ)) hTpos
        (Real.exp_nonneg k) A hA)
  have hrat : D.filtration.SymbolRationalGrid e ω hF (fun _ => 1) l (φ R) :=
    D.filtration.native_symbol_grid e ω hF (fun _ => 1) l R hR
  have hfull := hcompose D.filtration e ω hF H (q + 1) hH hq1
    (hdim.trans hpq1) (hσ.trans hpq1) hHp hc (fun i => (lengths i : ℝ)) hTpos η
    l hl (hlk.trans (Real.exp_le_exp.mpr hkq1)) (φ A) (φ M) (φ R) houter hrat hinner'
  have heq : φ A * φ M * φ R = φ g := by
    rw [← map_mul, ← map_mul, hprod]
  rw [heq] at hfull
  exact ControlledSymbolFactorization.mono D.filtration e ω hF hfull hbC hTpos

theorem exists_stepTwo_chosen_basis_step_drop :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedChosenBasisStepDropSpec.{uσ, uL} 1 C :=
  exists_biased_chosen_basis_step_drop 1 4 translatedStepDropSpec_one

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AdaptedDiagramNativeExternalNet
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def nativeRefiltrationLayerEquiv (j : ℕ) (hj : 1 ≤ j) :
    (F.gradedRefiltration W).layer j ≃ₗ[ℚ] F.gradedRefiltrationLayer W j :=
  Submodule.comapSubtypeEquivOfLe (F.gradedRefiltrationLayer_antitone W hj)

theorem exists_native_refiltration_layer_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : Basis ι ℚ L) (b : Basis κ ℚ (F.gradedRefiltrationSubalgebra W))
    (j : ℕ) (hj : 1 ≤ j)
    (a : Basis (Fin (finrank ℚ (F.gradedRefiltrationLayer W j))) ℚ (F.gradedRefiltrationLayer W j))
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i k, RationalHeightLE (e.repr (b i : L) k) H)
    (ha : ∀ i k, RationalHeightLE (e.repr (a i : L) k) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ a' : Basis (Fin (finrank ℚ ((F.gradedRefiltration W).layer j))) ℚ
        ((F.gradedRefiltration W).layer j),
      ∀ i k, rationalLogHeight (b.repr (a' i : F.gradedRefiltrationSubalgebra W) k) ≤ (p + 2) ^ 8 := by
  let E := F.nativeRefiltrationLayerEquiv W j hj
  let a' := (a.map E.symm).reindex (finCongr E.finrank_eq.symm)
  have hval (i) : ((a' i : F.gradedRefiltrationSubalgebra W) : L) =
      (a ((finCongr E.finrank_eq.symm).symm i) : L) := by
    simp only [a', Basis.reindex_apply, Basis.map_apply, E, nativeRefiltrationLayerEquiv]
    rfl
  refine ⟨a', fun i k => ?_⟩
  apply rationalLogHeight_le_of_height
    (embedding_basis_coordinate_height b e (F.gradedRefiltrationSubalgebra W).incl.toLinearMap
      (fun _ _ h => Subtype.ext h) hH (fun k i => hb i k)
      (a' i : F.gradedRefiltrationSubalgebra W) (K := H) (fun k => by
        change RationalHeightLE (e.repr ((a' i : F.gradedRefiltrationSubalgebra W) : L) k) H
        rw [hval]
        exact ha _ k) k)
  exact embedding_coordinate_height_budget _ _ H H hp hι hκ hHp hHp

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_native_refiltration_model_of_bases {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (b : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W))) ℚ
      (D.filtration.gradedRefiltrationSubalgebra W))
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i k, RationalHeightLE (D.basis.repr (b i : L) k) H)
    (hlayers : ∀ j, 1 ≤ j →
      ∃ a : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W j))) ℚ
        (D.filtration.gradedRefiltrationLayer W j),
        ∀ i k, RationalHeightLE (D.basis.repr (a i : L) k) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hgrid : (D.grid : ℝ) ≤ Real.exp p) :
    ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s
        (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
      E.filtration = D.filtration.gradedRefiltration W ∧ E.basis = b ∧
      E.lattice = D.lattice.comap
        (NilpotentLieBCHGroup.map
          (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
      E.GeometryComplexityLE ((p + 2) ^ 11) := by
  classical
  let K := D.filtration.gradedRefiltrationSubalgebra W
  let F := D.filtration.gradedRefiltration W
  have hr : (finrank ℚ K : ℝ) ≤ p :=
    (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (by simpa only [Fintype.card_fin] using hd)
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hd
  have hr' : (Fintype.card (Fin (finrank ℚ K)) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hr
  have hmatrix : ∀ i j, RationalHeightLE (LinearMap.toMatrix b D.basis K.incl.toLinearMap i j) H := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    change RationalHeightLE (D.basis.repr (b j : L) i) H
    exact hb j i
  obtain ⟨N, hN, hNb, hin, hout⟩ := exists_bchSubgroup_comap_grid_exp_bound
    (hM := F.lowerCentralSeries_eq_bot) b D.basis K.incl
    (fun _ _ h => Subtype.ext h) D.lattice hH D.grid_pos hmatrix D.inner_grid D.outer_grid
    hp hd' hr' hHp hgrid
  obtain ⟨_, _, _, hbracket⟩ := exists_bounded_lie_embedding_retraction b D.basis K.incl
    (fun _ _ h => Subtype.ext h) hH hc hmatrix
  have hbracketBudget := rationalLieStructureHeight_inverse_budget d (finrank ℚ K) H hp hd hr hHp
  have hLayer : ∀ i : Fin (s + 1),
      ∃ a : Basis (Fin (finrank ℚ (F.layer (i.val + 1)))) ℚ (F.layer (i.val + 1)),
        ∀ j k, rationalLogHeight (b.repr (a j : K) k) ≤ (p + 2) ^ 8 := by
    intro i
    obtain ⟨a, ha⟩ := hlayers (i.val + 1) (Nat.le_add_left 1 _)
    exact D.filtration.exists_native_refiltration_layer_basis W D.basis b (i.val + 1)
      (Nat.le_add_left 1 _) a hH hb ha hp hd' hr' hHp
  choose a ha using hLayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := a
      lattice := D.lattice.comap (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have hp1 : 1 ≤ p + 2 := by linarith
  have h9 : (p + 2) ^ 9 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have h8 : (p + 2) ^ 8 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  refine ⟨E, rfl, rfl, rfl, hr.trans (le_power_budget hp (by decide)),
    hNb.trans (Real.exp_le_exp.mpr h9), ?_, ?_⟩
  · intro i j k
    apply rationalLogHeight_le_of_height (hbracket i j k)
    simpa only [Fintype.card_fin] using hbracketBudget
  · intro i j k
    exact (ha i j k).trans h8

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_controlled_refiltration_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + 1 + (X + 1 + (X + 1 + 2) ^ 7 + 2) ^ 9
  let P := Q + (Q + 2) ^ 11
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L κ _ _ _ s d D w hF W v hspan p hp hD hκ hv
  let A := ⌈Real.exp p⌉₊
  have hA : 1 ≤ A := one_le_ceil_exp p
  have hAp : (A : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := add_nonneg hp zero_le_one
  have hpp1 : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨B, hB, hBp, hBases⟩ := D.filtration.exists_uniform_refiltration_layer_bases D.basis w hF
    W v hspan hA (fun i k => rationalHeightLE_ceil_exp (hv i k)) hp1
    (by simpa only [Fintype.card_fin] using hD.1.trans hpp1)
    (hκ.trans hpp1) hAp
  let q := p + 1 + (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9
  have hpq : p + 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ q := hp1.trans hpq
  have hBq : (B : ℝ) ≤ Real.exp q :=
    hBp.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hp1))
  have hAq : (A : ℝ) ≤ Real.exp q := hAp.trans (Real.exp_le_exp.mpr hpq)
  let H := max B A
  have hH : 1 ≤ H := hB.trans (Nat.le_max_left _ _)
  have hHq : (H : ℝ) ≤ Real.exp q := by simpa only [H, Nat.cast_max] using max_le hBq hAq
  obtain ⟨b, hb⟩ := hBases 1
  have hLayers : ∀ j, 1 ≤ j →
      ∃ a : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W j))) ℚ
        (D.filtration.gradedRefiltrationLayer W j),
        ∀ i k, RationalHeightLE (D.basis.repr (a i : L) k) H := by
    intro j _
    obtain ⟨a, ha⟩ := hBases j
    exact ⟨a, fun i k => (ha i k).mono (Nat.le_max_left _ _)⟩
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => (rationalHeightLE_ceil_exp (hD.2.2.1 i j k)).mono (Nat.le_max_right _ _)
  obtain ⟨E, hEF, hEb, hEL, hEc⟩ := exists_native_refiltration_model_of_bases D W b hH
    (fun i k => (hb i k).mono (Nat.le_max_left _ _)) hLayers hc hq
    (hD.1.trans (hpp1.trans hpq)) hHq
    (hD.2.1.trans (Real.exp_le_exp.mpr (hpp1.trans hpq)))
  have hbound : q + (q + 2) ^ 11 ≤ (p + C) ^ C := by
    simpa [P, Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hq (by norm_num)) 11)).trans hbound
  have hcost : (q + 2) ^ 11 ≤ (p + C) ^ C := (le_add_of_nonneg_left hq).trans hbound
  refine ⟨E, hEF, hEL, hEc.mono E hcost, ?_⟩
  intro i k
  rw [hEb]
  exact (rationalLogHeight_le_of_height (hb i k) hBq).trans hqC

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_controlled_adapted_refiltration_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d n : ℕ} (D : RationalFilteredNilmanifold L s d)
      (b : Basis (Fin n) ℚ L) (w : Fin n → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis b w hF).repr (v i) j) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra U) s
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra U)),
        E.filtration = D.filtration.gradedRefiltration U ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration U).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra U).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ (p + C) ^ C := by
  obtain ⟨A, _, hmodel⟩ := exists_controlled_refiltration_model
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + 4) ^ 11 + X + 1
  let R := T + (T + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + 2) ^ 4)
  refine ⟨C, hC, ?_⟩
  intro L κ _ _ _ s d n D b w hF U v hspan p hp hD hκ hb hv
  obtain ⟨m, hm, hin, hout, hB⟩ := D.exists_prescribed_adapted_model b w hF hp hD
    (fun i j => (hb i j).trans (by linarith))
  let B := D.filtration.ofAdaptedBasis b w hF D.lattice m hm hin hout
  let t := (p + 4) ^ 11 + p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith [pow_nonneg (by linarith : 0 ≤ p + 4) 11]
  have hBt : B.GeometryComplexityLE t := hB.mono B (by dsimp [t]; linarith)
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hmodel B w hF U v hspan ht hBt
    (hκ.trans hpt) (fun i j => (hv i j).trans hpt)
  let r := t + (t + A) ^ A
  have htr : t ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 ≤ r := ht.trans htr
  have hEr : (t + A) ^ A ≤ r := le_add_of_nonneg_left ht
  have hsum : r + (r + 2) ^ 4 ≤ (p + C) ^ C := by
    simpa [T, R, X, t, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hheightC : (r + 2) ^ 4 ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans hsum
  have hn : (Fintype.card (Fin n) : ℝ) ≤ r := by
    rw [← finrank_eq_card_basis b, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1.trans (hpt.trans htr)
  refine ⟨E, hEF, hEL, hE.mono E (hEr.trans hrC), ?_⟩
  intro i j
  exact (linearMap_coordinate_logHeight b D.basis (LinearMap.id : L →ₗ[ℚ] L) hr hn
    (fun a c => (hb a c).trans (hpt.trans htr)) (E.basis i : L)
    (fun k => (hinc i k).trans hEr) j).trans hheightC

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_controlled_refiltered_target :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      {κ : Type*} [Fintype κ] {s : ℕ} {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ b i j, rationalLogHeight ((D b).basis.repr
          (((liePiEval b).comp ((pi D).filtration.gradedRefiltrationSubalgebra W).incl)
            (E.basis j)) i) ≤ (p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            (optionProduct (Q.raiseStep (Nat.le_succ s))
              (fun i : {i : ι // i ≠ a} => D i.val)).GeometryComplexityLE ((p + C) ^ C) ∧
            ∀ i j, rationalLogHeight ((optionProduct (Q.raiseStep (Nat.le_succ s))
              (fun i : {i : ι // i ≠ a} => D i.val)).basis.repr
              (optionProductMap (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
                (fun i : {i : ι // i ≠ a} =>
                  (liePiEval i.val).comp ((pi D).filtration.gradedRefiltrationSubalgebra W).incl)
                (E.basis j)) i) ≤ (p + C) ^ C := by
  obtain ⟨A, _, hsource⟩ := exists_controlled_refiltration_model
  obtain ⟨B, _, htarget⟩ := exists_topQuotientOtherTarget
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + 2) ^ 2
  let R := P + (P + Polynomial.C A) ^ A
  let T := R + (R + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ κ _ s d D a w hF W v hspan p hp hι hD hκ hv
  let t := p + (p + 2) ^ 2
  have hpt : p ≤ t := le_add_of_nonneg_right (sq_nonneg _)
  have ht : 0 ≤ t := hp.trans hpt
  have hgeom : (pi D).GeometryComplexityLE t :=
    (pi_geometry D hp hι hD).mono _ (le_add_of_nonneg_left hp)
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hsource (pi D) (productBasisWeight w)
    (pi_layer_span D w hF) W v hspan ht hgeom (hκ.trans hpt) (fun i k => (hv i k).trans hpt)
  let r := t + (t + A) ^ A
  have htr : t ≤ r := le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg A)) _)
  have hr : 0 ≤ r := ht.trans htr
  have hEr : (t + A) ^ A ≤ r := le_add_of_nonneg_left ht
  have hcomp := product_componentMap_logHeight D E.basis
    ((pi D).filtration.gradedRefiltrationSubalgebra W).incl (fun i j => hinc j i)
  have hother : (Fintype.card {i : ι // i ≠ a} : ℝ) ≤ r :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans (hι.trans (hpt.trans htr))
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hT, hmap⟩ := htarget E
    (fun i : {i : ι // i ≠ a} => D i.val)
    (fun i : {i : ι // i ≠ a} =>
      (liePiEval i.val).comp ((pi D).filtration.gradedRefiltrationSubalgebra W).incl)
    hr (hE.mono E hEr) hother (fun i => (hD i.val).mono _ (hpt.trans htr))
    (fun b i j => (hcomp b.val i j).trans hEr)
  have hsum : r + (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [T, R, P, X, t, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hr (Nat.cast_nonneg B)) _)).trans hsum
  have hTC : (r + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans hsum
  exact ⟨E, hEF, hEL, hE.mono E (hEr.trans hrC),
    fun b i j => (hcomp b i j).trans (hEr.trans hrC),
    n, hn, Q, hQF, hQL, hQ.mono Q hTC, hT.mono _ hTC,
    fun i j => (hmap i j).trans hTC⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_single_refiltered_models :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr
          ((D.filtration.gradedRefiltrationSubalgebra W).incl (E.basis j)) i) ≤ (p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            ∀ i j, rationalLogHeight (Q.basis.repr
              (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ (p + C) ^ C := by
  obtain ⟨A, _, hsource⟩ := exists_controlled_refiltration_model
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + 3) ^ 11)
  refine ⟨C, hC, ?_⟩
  intro L κ _ _ _ s d D w hF W v hspan p hp hD hκ hv
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hsource D w hF W v hspan hp hD hκ hv
  let t := p + (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hproj, _⟩ := E.exists_controlled_top_quotient ht (hE.mono E hAt)
  have hsum : t + (t + 3) ^ 11 ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hQC : (t + 3) ^ 11 ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have h5 : (t + 3) ^ 5 ≤ (t + 3) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
  exact ⟨E, hEF, hEL, hE.mono E (hAt.trans htC),
    (fun i j => (hinc j i).trans (hAt.trans htC)), n, hn, Q, hQF, hQL,
    hQ.mono Q hQC, fun i j => (hproj j i).trans (h5.trans hQC)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_adapted_single_refiltered_models :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d n : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (b : Basis (Fin n) ℚ L) (w : Fin n → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis b w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (E.basis j : L) i) ≤ (p + C) ^ C) ∧
        ∃ m : ℕ, m ≤ finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s m,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            ∀ i j, rationalLogHeight (Q.basis.repr
              (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ (p + C) ^ C := by
  obtain ⟨A, _, hsource⟩ := exists_controlled_adapted_refiltration_model
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + 3) ^ 11)
  refine ⟨C, hC, ?_⟩
  intro L κ _ _ _ s d n D b w hF W v hspan p hp hD hκ hb hv
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hsource D b w hF W v hspan hp hD hκ hb hv
  let t := p + (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  obtain ⟨m, hm, Q, hQF, hQL, hQ, hproj, _⟩ := E.exists_controlled_top_quotient ht (hE.mono E hAt)
  have hsum : t + (t + 3) ^ 11 ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hQC : (t + 3) ^ 11 ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have h5 : (t + 3) ^ 5 ≤ (t + 3) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
  exact ⟨E, hEF, hEL, hE.mono E (hAt.trans htC),
    (fun i j => (hinc j i).trans (hAt.trans htC)), m, hm, Q, hQF, hQL,
    hQ.mono Q hQC, fun i j => (hproj j i).trans (h5.trans hQC)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold NilpotentLieBCHGroup

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra

theorem exists_antisymmetric_middle_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} (V : NativeAntisymmetricOrbitFactors W N p), 0 ≤ p →
      let D := pi (fun _ : Fin 8 => W.model)
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra V.subalgebra)
          (∑ k, mixedCorrelationDegree 1 k)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra V.subalgebra)),
        E.filtration = D.filtration.gradedRefiltration V.subalgebra ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration V.subalgebra).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra V.subalgebra).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (E.basis i : Fin 8 → W.L) j) ≤ (p + C) ^ C) ∧
        ∃ g : E.filtration.realification.PolynomialOrbit (fun _ : Fin 4 => 1),
          ∀ x : Fin 4 → ℤ,
            realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
              (hM := D.filtration.lowerCentralSeries_eq_bot)
              (D.filtration.gradedRefiltrationSubalgebra V.subalgebra).incl
              (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) =
                D.filtration.adaptedPolynomialRealValueHom
                  (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.middle := by
  obtain ⟨A, _, hmodel⟩ := exists_controlled_adapted_refiltration_model
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + 10) ^ 2 + X + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p W N V hp
  let D := pi (fun _ : Fin 8 => W.model)
  let t := (p + 10) ^ 2 + p + 10
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; nlinarith [sq_nonneg (p + 10)]
  have hD : D.GeometryComplexityLE t := by
    have h := pi_geometry (fun _ : Fin 8 => W.model) (by linarith : 0 ≤ p + 8)
      (by norm_num; linarith)
      (fun _ => W.complexity.1.mono W.model (by linarith : p ≤ p + 8))
    exact h.mono D (by dsimp [t]; nlinarith)
  have hdim : (Fintype.card (Fin (finrank ℚ (Fin 8 → W.L))) : ℝ) ≤ t := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hmodel D V.basis V.weight V.adapted V.subalgebra
    V.generator V.spanning ht hD hdim (fun i j => (V.basis_height i j).trans hpt)
    (fun i j => (V.generator_height i j).trans hpt)
  have hcost : (t + A) ^ A ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨E, hEF, hEL, hE.mono E hcost, fun i j => (hinc i j).trans hcost, ?_⟩
  exact D.filtration.exists_model_refiltered_polynomial V.subalgebra E hEF
    (fun _ : Fin 4 => 1) (fun _ => Nat.zero_lt_one) V.middle
    V.middle_coefficients V.middle_zero

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold NilpotentLieBCHGroup

theorem exists_native_middle_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d)
      {g : (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p),
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra R.subalgebra)
          s (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra R.subalgebra)),
        E.filtration = D.filtration.gradedRefiltration R.subalgebra ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration R.subalgebra).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ (p + C) ^ C) ∧
        ∃ h : E.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
          ∀ x : σ → ℤ,
            realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
              (hM := D.filtration.lowerCentralSeries_eq_bot)
              (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
              (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x h) =
                D.filtration.adaptedPolynomialRealValueHom
                  (fun _ : σ => 1) (fun i => (x i : ℝ)) R.middle := by
  obtain ⟨C, hC, hmodel⟩ := exists_controlled_adapted_refiltration_model
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ s d D g eta A p R hp hD
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  obtain ⟨E, hEF, hEL, hE, hinc⟩ := hmodel D R.basis R.weight R.adapted R.subalgebra
    R.generator R.spanning hp hD hdim R.basis_height R.generator_height
  refine ⟨E, hEF, hEL, hE, hinc, ?_⟩
  exact D.filtration.exists_model_refiltered_polynomial R.subalgebra E hEF
    (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) R.middle
    R.middle_coefficients R.middle_zero

end Erdos3

end

section

universe u v uO uR uIO

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_adapted_diagram_native_external_net (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {A ι : Type u} {κ : Type v}
      [LieRing A] [LieAlgebra ℚ A] [Fintype ι] [DecidableEq ι] [Fintype κ]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] A)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] A)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] A)] [T2Space (ℝ ⊗[ℚ] A)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d n : ℕ} {dim : ι → ℕ}
      (D : RationalFilteredNilmanifold A (s + 1) d)
      (b : Basis (Fin n) ℚ A) (w : Fin n → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
      (F : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (dim i))
      (χ : ∀ i, A →ₗ⁅ℚ⁆ L i) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card ι : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis b w hF).repr (v i) j) ≤ p) →
      (∀ i, (F i).GeometryComplexityLE p) →
      (∀ a i j, rationalLogHeight ((F a).basis.repr (χ a (D.basis j)) i) ≤ p) →
      (∀ x : A, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
        (∀ i, χ i x = 0) → x = 0) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (E.basis j : A) i) ≤ (p + C) ^ C) ∧
        ∃ m : ℕ, m ≤ finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s m,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            (∀ i j, rationalLogHeight (Q.basis.repr
              (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ (p + C) ^ C) ∧
            (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))
             letI := IsModuleTopology.isTopologicalAddGroup ℝ
               (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))
             letI := realification_moduleTopology_t2 E.basis
             letI := moduleTopology ℝ
               (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)))
             letI := IsModuleTopology.isTopologicalAddGroup ℝ
               (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)))
             letI := realification_moduleTopology_t2 Q.basis
             DiagramNativeExternalNetConclusion.{u, uO, uR, uIO} s (s + 1) k E D Q F
               (D.filtration.gradedRefiltrationSubalgebra W).incl
               (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
               (fun i => (χ i).comp (D.filtration.gradedRefiltrationSubalgebra W).incl)
               p ((p + C) ^ C) q) := by
  obtain ⟨a, _, hmodels⟩ := exists_adapted_single_refiltered_models
  obtain ⟨c, _, hnet⟩ := exists_diagram_native_external_net.{u, uO, uR, uIO} s (s + 1) k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C a) ^ a
  let T := R + (R + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro A ι κ _ _ _ _ _ L _ _ _ _ _ _ _ _ _ _ d n dim D b w hF W v hspan F χ p
    hp hD hκ hι hb hv hFgeom hχ hker q hq hqp
  obtain ⟨E, hEF, hEL, hE, hinc, m, hm, Q, hQF, hQL, hQ, hproj⟩ :=
    hmodels D b w hF W v hspan hp hD hκ hb hv
  let r := p + (p + a) ^ a
  let t := r + (r + 2) ^ 4
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := le_add_of_nonneg_right (by positivity)
  have har : (p + a) ^ a ≤ r := le_add_of_nonneg_left hp
  have hrt : r ≤ t := le_add_of_nonneg_right (by positivity)
  have hfour : (r + 2) ^ 4 ≤ t := le_add_of_nonneg_left hr
  have ht : 0 ≤ t := hr.trans hrt
  have hpt : p ≤ t := hpr.trans hrt
  have hat : (p + a) ^ a ≤ t := har.trans hrt
  have hsum : t + (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [T, R, X, t, r, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hnetC : (t + c) ^ c ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have haC : (p + a) ^ a ≤ (p + C) ^ C := hat.trans htC
  refine ⟨E, hEF, hEL, hE.mono E haC, (fun i j => (hinc i j).trans haC),
    m, hm, Q, hQF, hQL, hQ.mono Q haC, (fun i j => (hproj i j).trans haC), ?_⟩
  let H := D.filtration.gradedRefiltrationSubalgebra W
  let := moduleTopology ℝ (ℝ ⊗[ℚ] H)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] H)
  let := realification_moduleTopology_t2 E.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := realification_moduleTopology_t2 Q.basis
  have hmarked : ∀ a i j,
      rationalLogHeight ((F a).basis.repr
        (((χ a).comp H.incl) (E.basis j)) i) ≤ t := by
    intro a i j
    apply le_trans ?_ hfour
    exact linearMap_coordinate_logHeight D.basis (F a).basis (χ a).toLinearMap hr
      (by simpa only [Fintype.card_fin] using hD.1.trans hpr)
      (fun j i => (hχ a i j).trans hpr) (E.basis j : A)
      (fun i => (hinc i j).trans har) i
  have hconstructed : DiagramNativeExternalNetConclusion.{u, uO, uR, uIO} s (s + 1) k E D Q F H.incl
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
      (fun i => (χ i).comp H.incl) t ((t + c) ^ c) q :=
    hnet E D Q (Nat.le_succ s) F H.incl
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
      (fun i => (χ i).comp H.incl) ht (hι.trans hpt)
      (hE.mono E hat) (hD.mono D hpt) (hQ.mono Q hat)
      (fun i => (hFgeom i).mono (F i) hpt)
      (fun i j => (hinc i j).trans hat) (fun i j => (hproj i j).trans hat)
      hmarked (refiltered_markedDiagram_injective D W E hEF χ hker)
      q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  exact DiagramNativeExternalNetConclusion.mono s (s + 1) k E D Q F H.incl
    (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
    (fun i => (χ i).comp H.incl) q hconstructed hp hpt hnetC

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AntisymmetricBoxPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeAntisymmetricFrozenDescent.lie NativeAntisymmetricFrozenDescent.algebra
  NativeAntisymmetricFrozenDescent.topology NativeAntisymmetricFrozenDescent.topologicalAdd
  NativeAntisymmetricFrozenDescent.continuousSMul NativeAntisymmetricFrozenDescent.hausdorff

theorem exists_antisymmetric_box_expansion (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q b t : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {V : NativeAntisymmetricOrbitFactors W N p}
      (R : NativeAntisymmetricFrozenDescent V q) (_L : NativeAntisymmetricLocalModels R b),
      0 ≤ t → q ≤ t → b ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ F : (Fin 4 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 ((t + C) ^ C) F) ∧
        (𝔼 x : Fin 4 → ZMod N,
          ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex (fun i => ((x i).val : ℤ)) -
            F (fun i => ((x i).val : ℤ))‖) ≤ Real.exp (t + 73) * (ρ + 1 / N) := by
  obtain ⟨A, _, hpartition⟩ := exists_antisymmetric_partition_approximation a
  obtain ⟨B, _, hweighted⟩ := exists_positive_weighted_expansion
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Q + 4 + Polynomial.C B) ^ B + Q)
  refine ⟨C, hC, ?_⟩
  intro p q b t W N _ V R L ht hqt hbt ρ hρ hprec
  classical
  let : NeZero L.period := ⟨L.period_pos.ne'⟩
  obtain ⟨n, _, hcard, ψ, hψ, hsum, S, _hSo, hSc, herr⟩ :=
    hpartition R L ht hqt hbt hρ hprec
  let r := (t + A) ^ A
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr4 : (Fintype.card (Fin 4) : ℝ) ≤ r + 4 := by simpa using hr
  have hcost : (r + 4 + B) ^ B + r ≤ (t + C) ^ C := by
    simpa [Q, X, r, Polynomial.eval₂_pow] using hbudget t ht
  have hfamily (j : Fin 4 → Fin n × ZMod L.period) :
      ∃ g : (Fin 4 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 ((r + 4 + B) ^ B) g) ∧
        ∀ x : Fin 4 → ZMod N, g (fun i => ((x i).val : ℤ)) =
          (∏ i, (ψ (j i) (x i) : ℂ)) * (S j).evalCyclic N x := by
    exact hweighted (S j) (by linarith) hr4 ((hSc j).mono (by dsimp [r]; linarith))
      (fun i => ψ (j i)) (fun i => (hψ (j i)).mono le_rfl (by dsimp [r]; linarith))
  choose g hE heval using hfamily
  let E := fun j => Classical.choice (hE j)
  let F := fun x : Fin 4 → ℤ => ∑ j, g j x
  have hcoeff : (∑ _j : Fin 4 → Fin n × ZMod L.period, ‖(1 : ℂ)‖) ≤ Real.exp r := by
    simpa using hcard
  have hEF : NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 ((t + C) ^ C) F := by
    simpa only [F, one_mul] using
      ((NativeIntegerExpansion.weightedSum E (fun _ => 1) hr hcard hcoeff).mono hcost)
  have he (x : Fin 4 → ZMod N) : F (fun i => ((x i).val : ℤ)) =
      ∑ j, ((∏ i, ψ (j i) (x i)) : ℝ) * (S j).evalCyclic N x := by
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Complex.ofReal_prod] using heval j x
  refine ⟨F, ⟨hEF⟩, ?_⟩
  simpa only [he] using herr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra

theorem exists_antisymmetric_box_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q b t r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {V : NativeAntisymmetricOrbitFactors W N p}
      (R : NativeAntisymmetricFrozenDescent V q) (_L : NativeAntisymmetricLocalModels R b),
      0 ≤ t → 0 ≤ r → q ≤ t → b ≤ t → Real.exp ((t + r + C) ^ C) ≤ (N : ℝ) →
      ∃ F : (Fin 4 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 ((t + r + C) ^ C) F) ∧
        (𝔼 x : Fin 4 → ZMod N,
          ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex (fun i => ((x i).val : ℤ)) -
            F (fun i => ((x i).val : ℤ))‖) ≤ Real.exp (-r) := by
  obtain ⟨A, _, hexpand⟩ := exists_antisymmetric_box_expansion 2
  let X : Polynomial ℕ := Polynomial.X
  let T := X + 100
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C A) ^ A + 2 * T)
  refine ⟨C, hC, ?_⟩
  intro p q b t r W N _ V R L ht hr hqt hbt hN
  let u := t + r + 100
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsum : (u + A) ^ A + 2 * u ≤ (t + r + C) ^ C := by
    simpa [T, X, u, Polynomial.eval₂_pow] using hbudget (t + r) (add_nonneg ht hr)
  have hcost : (u + A) ^ A ≤ (t + r + C) ^ C := by linarith
  have hscale : 2 * u ≤ (t + r + C) ^ C := by
    have : 0 ≤ (u + A) ^ A := by positivity
    linarith
  let ρ := Real.exp (-(2 * u))
  have hρ : 0 < ρ := Real.exp_pos _
  have hprec : 1 / ρ ≤ Real.exp ((u + 2) ^ 2) := by
    dsimp [ρ]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg u]
  obtain ⟨F, ⟨E⟩, herr⟩ := hexpand R L hu (hqt.trans (by dsimp [u]; linarith))
    (hbt.trans (by dsimp [u]; linarith)) hρ hprec
  have hrecip : 1 / (N : ℝ) ≤ ρ := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (2 * u))
      ((Real.exp_le_exp.mpr hscale).trans hN)
    simpa only [ρ, one_div, Real.exp_neg] using hh
  refine ⟨F, ⟨E.mono hcost⟩, herr.trans ?_⟩
  calc
    _ ≤ Real.exp (u + 73) * (2 * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ = 2 * Real.exp (73 - u) := by
      dsimp [ρ]
      rw [← mul_assoc, mul_comm (Real.exp (u + 73)) 2, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 2 * (Real.exp (-r) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Real.exp_le_exp.mpr (show 73 - u ≤ -r - 1 by dsimp [u]; linarith)).trans
      exact exp_sub_one_le_half_exp (-r)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankPairs
noncomputable section
namespace OAI

section

namespace Erdos3

namespace NativeDegreeRankFamily

variable {s r : ℕ} {G : Type*} [AddGroup G] {p : ℝ} (W : NativeDegreeRankFamily s r G p)

noncomputable def shiftPair (i : Fin W.outputDim) (a h : G) (δ n : ℤ) : ℂ :=
  star (W.eval i h n) * W.eval i (h - a) (n + δ)

theorem shiftPair_norm (i : Fin W.outputDim) (a h : G) (δ n : ℤ) :
    ‖W.shiftPair i a h δ n‖ ≤ 1 := by
  rw [shiftPair, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval i h n)).trans
    (W.norm_eval i (h - a) (n + δ))

theorem shiftPair_mul_star (i : Fin W.outputDim) (a h k : G) (δ n : ℤ) :
    W.shiftPair i a h δ n * star (W.shiftPair i a k δ n) =
      fourPointProduct (W.eval i h) (W.eval i (h - a))
        (W.eval i k) (W.eval i (k - a)) δ n := by
  simp only [shiftPair, fourPointProduct, star_mul, star_star]
  ring

theorem quadruple_common_anchor (i : Fin W.outputDim) (a h k : G) (δ n : ℤ) (w v : ℂ) :
    fourPointProduct (W.eval i h) (W.eval i (h - a))
        (W.eval i k) (W.eval i (k - a)) δ n * w * v =
      (w * star (W.shiftPair i a k δ n)) * (W.shiftPair i a h δ n * v) := by
  rw [← W.shiftPair_mul_star]
  ring

end NativeDegreeRankFamily

namespace NativeMultilinearIntervalFamily

theorem rankProduct_eq_shiftPairs {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
    {W : NativeCorrelationStructure s r N p f} (B : NativeMultilinearIntervalFamily W q)
    (t : B.quadruples) (n : ℤ) :
    B.rankProduct t n =
      W.family.shiftPair B.rankCoordinate t.val.1 t.val.2.1 (B.delta t) n *
        star (W.family.shiftPair B.rankCoordinate t.val.1 t.val.2.2 (B.delta t) n) :=
  (W.family.shiftPair_mul_star B.rankCoordinate t.val.1 t.val.2.1 t.val.2.2 (B.delta t) n).symm

end NativeMultilinearIntervalFamily

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnconditionalStepDrop
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
  (D : RationalFilteredNilmanifold L s d)
  (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra U) s e)
  (hEF : E.filtration = D.filtration.gradedRefiltration U)
  (u : D.Space → ℂ)
  (hu : ∀ z : D.RealGroup,
    z.coord ∈ D.filtration.realGradedRefiltrationLayer U s → ∀ x, u (z • x) = u x)

include hEF hu in
theorem frozen_refiltered_top_invariant (a r : D.RealGroup)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup s) (x : E.RealGroup) :
    u (QuotientGroup.mk (a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra U).incl (z * x) * r)) =
    u (QuotientGroup.mk (a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra U).incl x * r)) := by
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra U).incl
  have hz' : (φ z).coord ∈ D.filtration.realGradedRefiltrationLayer U s := by
    apply (D.filtration.mem_native_refiltration_layer U s z.coord).mp
    have h : z.coord ∈ E.filtration.realification.layer s := hz
    simpa only [hEF] using h
  have hcomm := D.filtration.realification.top_commutes (φ z)
    (D.filtration.realGradedRefiltrationLayer_le U s hz') a
  have heq : a * φ (z * x) * r = φ z * (a * φ x * r) := by
    calc
      a * φ (z * x) * r = (a * φ z) * φ x * r := by simp only [map_mul, mul_assoc]
      _ = (φ z * a) * φ x * r := by rw [← hcomm.eq]
      _ = φ z * (a * φ x * r) := by simp only [mul_assoc]
  change u (QuotientGroup.mk (a * φ (z * x) * r)) = _
  rw [heq]
  exact hu (φ z) hz' (QuotientGroup.mk (a * φ x * r))

include hEF hu in
theorem frozen_refiltered_coset_invariant (a r : D.RealGroup)
    (h : ∀ γ ∈ E.realLattice,
      r⁻¹ * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra U).incl γ * r ∈ D.realLattice)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup s) (x : E.Space) :
    (u ∘ frozenCosetMap E.realLattice D.realLattice
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra U).incl) a r h) (z • x) =
    (u ∘ frozenCosetMap E.realLattice D.realLattice
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra U).incl) a r h) x := by
  induction x using Quotient.inductionOn with
  | h x => exact D.frozen_refiltered_top_invariant U E hEF u hu a r z hz x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_real_module_topology {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (b : Basis ι ℚ V) :
    ∃ τ : TopologicalSpace (ℝ ⊗[ℚ] V),
      letI := τ
      IsTopologicalAddGroup (ℝ ⊗[ℚ] V) ∧ ContinuousSMul ℝ (ℝ ⊗[ℚ] V) ∧ T2Space (ℝ ⊗[ℚ] V) := by
  let τ := moduleTopology ℝ (ℝ ⊗[ℚ] V)
  let : TopologicalSpace (ℝ ⊗[ℚ] V) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] V) := (b.baseChange ℝ).finiteDimensional_of_finite
  have hc : Continuous (b.baseChange ℝ).equivFun :=
    IsModuleTopology.continuous_of_linearMap (b.baseChange ℝ).equivFun.toLinearMap
  let : T2Space (ℝ ⊗[ℚ] V) := T2Space.of_injective_continuous (b.baseChange ℝ).equivFun.injective hc
  exact ⟨τ, inferInstance, inferInstance, inferInstance⟩

namespace RationalFilteredNilmanifold.Niltest

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem symbol_of_native (T : D.Niltest w) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (g : D.filtration.RealAdaptedPolynomialGroup w) (hg : D.filtration.nativePolynomialOrbit w g = T.orbit) :
    T.symbol b ω hF = D.filtration.realPolynomialSymbolHom b ω hF w
      (D.filtration.realAdaptedPolynomialGroupHom w g) := by
  have he := congrArg (fun a : D.filtration.realification.PolynomialOrbit w =>
    D.filtration.realPolynomialSymbolHom b ω hF w ⟨⟨a.log, a.property⟩⟩) hg
  exact he.symm

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3.NativeAntisymmetricOrbitFactors

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p q : ℝ} {N e : ℕ}
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
  (V : NativeAntisymmetricOrbitFactors W N q)
  [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]

theorem frozen_coset_top_invariant
    (E : RationalFilteredNilmanifold
      ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)
      (∑ k, mixedCorrelationDegree 1 k) e)
    (hEF : E.filtration = (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltration V.subalgebra)
    (hp : 0 ≤ p) (a r : (pi (fun _ : Fin 8 => W.model)).RealGroup)
    (h : ∀ γ ∈ E.realLattice,
      r⁻¹ * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
        ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl
        γ * r ∈ (pi (fun _ : Fin 8 => W.model)).realLattice)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
    (x : E.Space) :
    ((W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable ∘
      frozenCosetMap E.realLattice (pi (fun _ : Fin 8 => W.model)).realLattice
        (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
          ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl)
        a r h) (z • x) =
    ((W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable ∘
      frozenCosetMap E.realLattice (pi (fun _ : Fin 8 => W.model)).realLattice
        (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
          ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl)
        a r h) x := by
  exact (pi (fun _ : Fin 8 => W.model)).frozen_refiltered_coset_invariant V.subalgebra E hEF
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable
    (fun z hz x => V.top_layer_invariant hp z hz x) a r h z hz x

end Erdos3.NativeAntisymmetricOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem NativeAntisymmetricOrbitFactors.frozen_group_invariant {p : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {N e : ℕ}
    (V : NativeAntisymmetricOrbitFactors W N p)
    [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]
    (E : RationalFilteredNilmanifold
      ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra) 2 e)
    (hEF : E.filtration = (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltration V.subalgebra)
    (hp : 0 ≤ p) (a r : (pi (fun _ : Fin 8 => W.model)).RealGroup)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup 2) (x : E.RealGroup) :
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable (QuotientGroup.mk
      (a * NilpotentLieBCHGroup.realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
        ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl
        (z * x) * r)) =
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable (QuotientGroup.mk
      (a * NilpotentLieBCHGroup.realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
        ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl
        x * r)) := by
  exact (pi (fun _ : Fin 8 => W.model)).frozen_refiltered_top_invariant V.subalgebra E hEF
    (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).observable
    (fun z hz x => V.top_layer_invariant hp z hz x) a r z hz x

theorem exists_prepared_antisymmetric_descent :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} (V : NativeAntisymmetricOrbitFactors W N p)
      [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]
      [TopologicalSpace (ℝ ⊗[ℚ]
        (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ]
        (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ]
        (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)]
      [T2Space (ℝ ⊗[ℚ]
        (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra)]
      {e : ℕ} (E : RationalFilteredNilmanifold
        ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra) 2 e)
      (g : E.filtration.realification.PolynomialOrbit (fun _ : Fin 4 => 1)),
      E.filtration = (pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltration V.subalgebra →
      (∀ x : Fin 4 → ℤ,
        NilpotentLieBCHGroup.realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := (pi (fun _ : Fin 8 => W.model)).filtration.lowerCentralSeries_eq_bot)
          ((pi (fun _ : Fin 8 => W.model)).filtration.gradedRefiltrationSubalgebra V.subalgebra).incl
          (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) =
        (pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
          (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.middle) →
      ∀ (hp : 0 ≤ p) {t : ℝ}, 0 ≤ t → E.GeometryComplexityLE t →
      (W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex).ComplexityLE t →
      (∀ i j, rationalLogHeight ((pi (fun _ : Fin 8 => W.model)).basis.repr
        (E.basis j : Fin 8 → W.L) i) ≤ t) →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp t →
      (∀ x : Fin 4 → ℤ, ((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).equivFun
        ((pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
          (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) V.rational).coord ∈ realDenominatorGrid m) →
      (∀ x : Fin 4 → ℤ, (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → ∀ i,
        |((pi (fun _ : Fin 8 => W.model)).basis.baseChange ℝ).repr
          ((pi (fun _ : Fin 8 => W.model)).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun j => (x j : ℝ)) V.slow).coord i| ≤ Real.exp t) →
      Nonempty (NativeAntisymmetricFrozenDescent V ((t + K) ^ K)) := by
  obtain ⟨K, hK, hdesc⟩ := exists_uniform_frozen_descent 1 1
  refine ⟨K, hK, ?_⟩
  intro p W N V _ _ _ _ _ _ _ _ e E g hEF hg hp t ht hE hT hinc m hm hmb hrat hslow
  let D := pi (fun _ : Fin 8 => W.model)
  let T := W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex
  have htK : t ≤ (t + K) ^ K := by
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    apply (le_add_of_nonneg_right (Nat.cast_nonneg K) : t ≤ t + K).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ t + K)
      (show 1 ≤ K by omega)
  obtain ⟨_Λ, _hΛ, _hchar, _hnormal, _hfinite, _hindex, n, _hn, Q, hQF, _hQL, hQ, hfamily⟩ :=
    hdesc E D (D.filtration.gradedRefiltrationSubalgebra V.subalgebra).incl T g ht hE hT hinc m hm hmb
  let : TopologicalSpace (ℝ ⊗[ℚ]
      (D.filtration.gradedRefiltrationSubalgebra V.subalgebra ⧸ E.filtration.layerIdeal 2)) :=
    moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (D.filtration.gradedRefiltrationSubalgebra V.subalgebra ⧸ E.filtration.layerIdeal 2)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  refine ⟨{
    nonnegative := hp
    productTopology := inferInstance
    productTopologicalAdd := inferInstance
    productContinuousSMul := inferInstance
    productHausdorff := inferInstance
    outerBudget := t
    outer_nonnegative := ht
    outer_bound := htK
    denominator := m
    denominator_pos := hm
    denominator_bound := hmb
    rational_values := hrat
    slow_values := hslow
    L := D.filtration.gradedRefiltrationSubalgebra V.subalgebra ⧸ E.filtration.layerIdeal 2
    lie := inferInstance
    algebra := inferInstance
    dim := n
    topology := moduleTopology ℝ _
    topologicalAdd := IsModuleTopology.isTopologicalAddGroup ℝ _
    continuousSMul := inferInstance
    hausdorff := realification_moduleTopology_t2 Q.basis
    model := Q
    model_complexity := hQ
    orbit := E.topQuotientOrbit Q hQF g
    descend := ?_ }⟩
  intro a r ha hr
  have ha' : ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((t + 2) ^ 1) :=
    fun i => (ha i).trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  have hinv := V.frozen_group_invariant E hEF hp a r
  have hS := hfamily a r ha' hr hinv
  obtain ⟨S, hSo, hSn, hSc, hSe⟩ := hS
  refine ⟨S, hSo, hSn, hSc, ?_⟩
  intro x
  exact (hSe x).trans (congrArg
    (fun z : D.RealGroup => T.observable (QuotientGroup.mk (a * z * r))) (hg x))

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_antisymmetric_frozen_descent :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} [NeZero N] (V : NativeAntisymmetricOrbitFactors W N p), 0 ≤ p →
      Nonempty (NativeAntisymmetricFrozenDescent V ((p + C) ^ C)) := by
  obtain ⟨A, _, hmodel⟩ := exists_antisymmetric_middle_model
  obtain ⟨B, _, houter⟩ := exists_antisymmetric_outer_bounds
  obtain ⟨K, _, hprepare⟩ := exists_prepared_antisymmetric_descent
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + 8
  let P := (Y + 2) ^ 2 + Y + (Y + (Y ^ 2 + Y + 3) ^ 2) + Y ^ 2 + 4
  let T := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B + P + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p W N _ V hp
  let D := pi (fun _ : Fin 8 => W.model)
  obtain ⟨E, hEF, _hEL, hE, hinc, g, hg⟩ := hmodel W V hp
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := houter W V hp
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology D.basis
  let : TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L)) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L)) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L)) := htM
  let : T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L)) := htT
  obtain ⟨σ, hsA, hsM, hsT⟩ := exists_real_module_topology E.basis
  let : TopologicalSpace
      (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra V.subalgebra) := σ
  let : IsTopologicalAddGroup
      (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra V.subalgebra) := hsA
  let : ContinuousSMul ℝ
      (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra V.subalgebra) := hsM
  let : T2Space
      (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra V.subalgebra) := hsT
  let T₀ := W.antisymmetricBoxNiltest hp V.leftIndex V.rightIndex
  let t := (p + A) ^ A + (p + B) ^ B + productNiltestBudget (p + 8) + p + 4
  have hprod : 0 ≤ productNiltestBudget (p + 8) := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hB : 0 ≤ (p + B) ^ B := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hAt : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hBt : (p + B) ^ B ≤ t := by dsimp [t]; linarith
  have hPt : productNiltestBudget (p + 8) ≤ t := by dsimp [t]; linarith
  have hT₀ : T₀.ComplexityLE t :=
    (W.antisymmetricBoxNiltest_complexity hp V.leftIndex V.rightIndex).mono hPt
  have hsum : t + (t + K) ^ K ≤ (p + C) ^ C := by
    simpa [T, P, Y, X, t, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget p hp
  have hcost : (t + K) ^ K ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  obtain ⟨R⟩ := hprepare W V E g hEF hg hp ht (hE.mono E hAt) hT₀
    (fun i j => (hinc j i).trans hAt) m hm (hmb.trans (Real.exp_le_exp.mpr hBt))
    hrat (fun x hx i => (hslow x hx i).trans (Real.exp_le_exp.mpr hBt))
  exact ⟨R.mono hcost⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

namespace NativePolynomialOrbitFactors

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
  {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}

noncomputable def frozenMiddleValue (R : NativePolynomialOrbitFactors D g eta A p)
    (a r : D.RealGroup) (x : σ → ℤ) : D.RealGroup :=
  a * D.filtration.adaptedPolynomialRealValueHom
    (fun _ : σ => 1) (fun i => (x i : ℝ)) R.middle * r

end NativePolynomialOrbitFactors

theorem exists_native_frozen_middle_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      {g : (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p)
      (T : D.Niltest (fun _ : σ => 1)), 0 ≤ p → T.ComplexityLE p →
      (∀ z : D.RealGroup,
        z.coord ∈ D.filtration.realGradedRefiltrationLayer R.subalgebra (s + 1) →
        ∀ x, T.observable (z • x) = T.observable x) →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p → ∀ a r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp p) →
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C)
          (fun x => T.observable (QuotientGroup.mk (R.frozenMiddleValue a r x)))) := by
  obtain ⟨B, _, hmodel⟩ := exists_native_middle_model
  obtain ⟨K, _, hdesc⟩ := exists_uniform_frozen_descent s 1
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + Polynomial.C B) ^ B + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ d D g eta A p R T hp hT hinv m hm hmb a r ha hr
  obtain ⟨E, hEF, _hEL, hE, hinc, h, hh⟩ := hmodel D R hp hT.1
  let : TopologicalSpace (ℝ ⊗[ℚ]
      D.filtration.gradedRefiltrationSubalgebra R.subalgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      D.filtration.gradedRefiltrationSubalgebra R.subalgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  let t := p + (p + B) ^ B + 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith [pow_nonneg (by positivity : 0 ≤ p + B) B]
  have hEt : (p + B) ^ B ≤ t := by dsimp [t]; linarith
  obtain ⟨_Λ, _hΛ, _hchar, _hnormal, _hfinite, _hindex,
      n, _hn, Q, hQF, _hQL, _hQ, hfamily⟩ :=
    hdesc E D (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl T h ht
      (hE.mono E hEt) (hT.mono hpt) (fun i j => (hinc j i).trans hEt)
      m hm (hmb.trans (Real.exp_le_exp.mpr hpt))
  let : TopologicalSpace (ℝ ⊗[ℚ]
      (D.filtration.gradedRefiltrationSubalgebra R.subalgebra ⧸
        E.filtration.layerIdeal (s + 1))) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (D.filtration.gradedRefiltrationSubalgebra R.subalgebra ⧸
        E.filtration.layerIdeal (s + 1))) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  have ha' : ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((t + 2) ^ 1) :=
    fun i => (ha i).trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  obtain ⟨S, _hSo, _hSn, hSc, hSe⟩ := hfamily a r ha' hr
    (D.frozen_refiltered_top_invariant R.subalgebra E hEF T.observable hinv a r)
  have hcost : (t + K) ^ K ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨NativeIntegerExpansion.ofTest S (hSc.mono hcost) ?_⟩
  intro x
  exact ((hSe x).trans (congrArg
    (fun z : D.RealGroup => T.observable (QuotientGroup.mk (a * z * r))) (hh x))).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_antisymmetric_orbit_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p r : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (V : NativeAntisymmetricOrbitFactors W N p),
      0 ≤ p → 0 ≤ r → Real.exp ((p + r + C) ^ C) ≤ (N : ℝ) →
      ∃ F : (Fin 4 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 ((p + r + C) ^ C) F) ∧
        (𝔼 x : Fin 4 → ZMod N,
          ‖W.antisymmetricBoxValue V.leftIndex V.rightIndex (fun i => ((x i).val : ℤ)) -
            F (fun i => ((x i).val : ℤ))‖) ≤ Real.exp (-r) := by
  obtain ⟨A, _, hdescent⟩ := exists_antisymmetric_frozen_descent
  obtain ⟨B, _, hlocal⟩ := exists_antisymmetric_local_models
  obtain ⟨C, _, hprecise⟩ := exists_antisymmetric_box_approximation
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + X + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro N _ p r W V hp hr hN
  let t := (p + A) ^ A + (p + B) ^ B
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpr : p ≤ p + r := le_add_of_nonneg_right hr
  have htbound : t ≤ (p + r + A) ^ A + (p + r + B) ^ B := by
    dsimp [t]
    gcongr
  have hbig : ((p + r + A) ^ A + (p + r + B) ^ B + (p + r) + C) ^ C ≤
      (p + r + D) ^ D := by
    simpa [T, X, Polynomial.eval₂_pow] using hbudget (p + r) (add_nonneg hp hr)
  have hcost : (t + r + C) ^ C ≤ (p + r + D) ^ D :=
    (pow_le_pow_left₀ (by positivity) (by linarith) C).trans hbig
  obtain ⟨R⟩ := hdescent W V hp
  obtain ⟨P, hP, hPb, hmodels⟩ := hlocal R
  let L : NativeAntisymmetricLocalModels R ((p + B) ^ B) := {
    period := P
    period_pos := hP
    period_bound := hPb
    local_model := hmodels }
  have hqt : (p + A) ^ A ≤ t := le_add_of_nonneg_right (by positivity)
  have hbt : (p + B) ^ B ≤ t := le_add_of_nonneg_left (by positivity)
  obtain ⟨F, ⟨E⟩, herr⟩ := hprecise R L ht hr hqt hbt
    ((Real.exp_le_exp.mpr hcost).trans hN)
  exact ⟨F, ⟨E.mono hcost⟩, herr⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

universe uσ uL

theorem exists_translated_step_drop_succ (s c : ℕ) (hs : 1 ≤ s)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ TranslatedStepDropSpec.{uσ, uL} (s + 1) C := by
  obtain ⟨a, _, hchosen⟩ := exists_biased_chosen_basis_step_drop s c hI
  obtain ⟨b, _, hchange⟩ := exists_controlled_symbol_basis_change (s + 1)
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let U : Polynomial ℕ := B + Polynomial.X + 3
  let P : Polynomial ℕ := B + U + (U + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ν hD p hp hσ T hT η _hη hvertical origin lengths hlengths hlarge hbias
  let k : ℝ := (p + a) ^ a
  let u : ℝ := k + p + 3
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hku : k ≤ u := by dsimp [u]; linarith
  have hpu : p ≤ u := by dsimp [u]; linarith
  have hp2u : p + 2 ≤ u := by dsimp [u]; linarith
  have hlast : 0 ≤ (u + b) ^ b := by positivity
  have hbound : k + u + (u + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, U, B, k, u, Polynomial.eval₂_pow] using hfinal p hp
  have hkC : k ≤ (p + C) ^ C := by linarith
  have hbC : (u + b) ^ b ≤ (p + C) ^ C := by linarith
  obtain ⟨τS, hSA, hSM, hST⟩ := exists_real_module_topology
    (D.filtration.squareFinBasis D.basis ν (hD 2))
  let : TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := τS
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hSA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hSM
  let : T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hST
  obtain ⟨τQ, hQA, hQM, hQT⟩ := exists_real_module_topology
    (D.filtration.reducedSquareBasis D.basis ν hD)
  let : TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1))) := τQ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1))) := hQA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1))) := hQM
  let : T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1))) := hQT
  obtain ⟨e, ω, hF, _N, _hN, _hin, _hout, he, _hgeometry, hconstruct⟩ := hchosen hs D p hp T hT
  obtain ⟨g, hg⟩ := D.filtration.nativePolynomialOrbit_surjective (fun _ : σ => 1) D.basis ν hD T.orbit
  have hTpos : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  have hfactor := hconstruct g hg η hvertical origin lengths hlengths hσ
    (fun i => (Real.exp_le_exp.mpr hkC).trans (hlarge i)) hbias
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp (p + 1)
  have hHp : (H : ℝ) ≤ Real.exp u := by
    have he := ceil_exp_le_exp_add_one (show 0 ≤ p + 1 by linarith)
    exact he.trans (Real.exp_le_exp.mpr (by linarith))
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ u := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hT.1.1.trans hpu
  have hd : (Fintype.card (Fin d) : ℝ) ≤ u := by
    simpa only [Fintype.card_fin] using hT.1.1.trans hpu
  have hentries : ∀ i j, RationalHeightLE (D.basis.repr (e i) j) H :=
    fun i j => rationalHeightLE_ceil_exp (he i j)
  have hfactor' := ControlledSymbolFactorization.mono D.filtration e ω hF hfactor hku hTpos
  have hdeclared := hchange D.filtration e ω hF D.basis ν hD H u hH hu hdim hd (hσ.trans hpu)
    hHp hentries (fun i => (lengths i : ℝ)) hTpos η _ hfactor'
  have hsym : D.filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)
      (D.filtration.realAdaptedPolynomialGroupHom (fun _ => 1) g) = T.symbol D.basis ν hD := by
    exact (D.filtration.native_symbol_basis_independent e ω hF D.basis ν hD (fun _ => 1) g).symm.trans
      (T.symbol_of_native D.basis ν hD g hg).symm
  rw [hsym] at hdeclared
  exact ControlledSymbolFactorization.mono D.filtration D.basis ν hD hdeclared hbC hTpos

theorem exists_translated_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ TranslatedStepDropSpec.{uσ, uL} s C := by
  have h : ∀ n : ℕ, ∃ C : ℕ, 2 ≤ C ∧ TranslatedStepDropSpec.{uσ, uL} (n + 1) C := by
    intro n
    induction n with
    | zero => exact ⟨4, by decide, translatedStepDropSpec_one⟩
    | succ n ih =>
      obtain ⟨C, _hC, hI⟩ := ih
      exact exists_translated_step_drop_succ (n + 1) C (by omega) hI
  cases s with
  | zero => omega
  | succ n => exact h n

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeIntervalWeightPairs
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem native_interval_weight_pairs {I : Type} [Fintype I] [Nonempty I]
    {s r d N : ℕ} [NeZero N] {p b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (out : Fin W.outputDim)
    (a k : ZMod N) (δ : ℤ) (h : I → ZMod N) (c len : I → ℕ)
    (weight : ℤ → ℂ) (v : I → ℤ → ℂ)
    (E : ∀ i, NativeIntegerExpansion (fun _ : Unit => 1) d p (fun x => v i (x ())))
    (hp : 2 ≤ p) (hw : ∀ n, ‖weight n‖ ≤ 1)
    (hN : ∀ i, c i + len i ≤ N) (hshort : ∀ i, 2 * ((len i : ℤ) - 1) < N)
    (hsize : ∀ i, Real.exp (-p) ≤ (len i : ℝ) / N)
    (hcorr : ∀ i, Real.exp (-p) ≤ ‖𝔼 n ∈ Finset.Ico (c i : ℤ) (c i + len i),
      fourPointProduct (W.eval out (h i)) (W.eval out (h i - a))
        (W.eval out k) (W.eval out (k - a)) δ n * weight n * v i n‖) :
    ∃ Q : Finset (I × I), Q.Nonempty ∧
      Real.exp (-(8 * p + 1)) * (Fintype.card I : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, ∃ c' len' : ℕ, 0 < len' ∧ c' + len' ≤ N ∧
        2 * ((len' : ℤ) - 1) < N ∧ Real.exp (-(8 * p + 1)) ≤ (len' : ℝ) / N ∧
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) d (mixedErrorPairBudget p)
          (fun x => v t.1 (x ()) * star (v t.2 (x ())))) ∧
        Real.exp (-(8 * p + 1)) ≤ ‖𝔼 n ∈ Finset.Ico (c' : ℤ) (c' + len'),
          fourPointProduct (W.eval out (h t.1)) (W.eval out (h t.1 - a))
            (W.eval out (h t.2)) (W.eval out (h t.2 - a)) δ n * (v t.1 n * star (v t.2 n))‖ := by
  let A := Finset.Ico (0 : ℤ) N
  let S (i : I) := Finset.Ico (c i : ℤ) (c i + len i)
  let B (n : ℤ) := weight n * star (W.shiftPair out a k δ n)
  have hA : A.Nonempty := by
    exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos N⟩⟩
  have hAcard : A.card = N := by simpa only [A, Nat.cast_zero, zero_add] using integerIco_card 0 N
  have hB (n : ℤ) (_ : n ∈ A) : ‖B n‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans (W.shiftPair_norm out a k δ n)
  have hcor (i : I) : Real.exp (-p) ≤ ‖𝔼 n ∈ S i, B n * (W.shiftPair out a (h i) δ n * v i n)‖ := by
    simpa only [S, B, W.quadruple_common_anchor] using hcorr i
  have hvol (i : I) : Real.exp (-p) ≤ (S i).card / (A.card : ℝ) := by
    simpa only [S, integerIco_card, hAcard] using hsize i
  obtain ⟨Q, hQ, hQsize, hpairs⟩ := native_weight_pair_removal hp A hA S
    (fun i => integerIco_subset_range (c i) (len i) N (hN i)) B
    (fun i => W.shiftPair out a (h i) δ) v E hB
    (fun i n _ => W.shiftPair_norm out a (h i) δ n) hvol hcor
  refine ⟨Q, hQ, hQsize, ?_⟩
  intro t ht
  obtain ⟨hJ, hJvol, hE, hJcor⟩ := hpairs t ht
  obtain ⟨c', len', hlen', hN', hle, _, heq⟩ := integerIco_intersection
    (c t.1) (len t.1) (c t.2) (len t.2) N (hN t.1) (hN t.2) hJ
  refine ⟨c', len', hlen', hN', ?_, ?_, hE, ?_⟩
  · have hs := hshort t.1
    omega
  · simpa only [S, heq, integerIco_card, hAcard] using hJvol
  · simpa only [S, heq, W.shiftPair_mul_star] using hJcor

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeRankZeroNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d) (hD : D.filtration.layer (s + 1) = ⊥)

noncomputable def dropTopMap : (D.dropTop hD).Space → D.Space :=
  cosetMap (D.dropTop hD).realLattice D.realLattice
    (realificationMap (hnil := (D.dropTop hD).filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L))
    (realificationMap_subgroup (LieHom.id : L →ₗ⁅ℚ⁆ L) (D.dropTop hD).lattice D.lattice
      (D.dropTop_lattice_back hD))

theorem dropTopMap_mk (x : (D.dropTop hD).RealGroup) :
    D.dropTopMap hD (QuotientGroup.mk x) =
      QuotientGroup.mk (changeStep (D.dropTop hD).filtration.realification.lowerCentralSeries_eq_bot
        D.filtration.realification.lowerCentralSeries_eq_bot x) := by
  change QuotientGroup.mk (realificationMap
    (hnil := (D.dropTop hD).filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x) = _
  rw [realificationMap_id_eq_changeStep]

theorem dropTopMap_surjective : Function.Surjective (D.dropTopMap hD) := by
  apply cosetMap_surjective
  rw [realificationMap_id_eq_changeStep]
  exact (changeStep _ _).surjective

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem dropTopMap_lipschitz :
    letI := (D.dropTop hD).metricSpace
    letI := D.metricSpace
    LipschitzWith 1 (D.dropTopMap hD) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := (D.dropTop hD).filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := (D.dropTop hD).filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hLip : LipschitzWith 1
      (realificationMap (hnil := (D.dropTop hD).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
    rw [realificationMap_id_eq_changeStep]
    exact lipschitz_changeStep (D.basis.baseChange ℝ) _ _
  exact lipschitz_cosetMap (D.dropTop hD).realLattice D.realLattice
    (D.dropTop hD).realLattice_closed_discrete.1 D.realLattice_closed_discrete.1 _ _ hLip

end Metric

noncomputable def dropTopRealOrbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) :
    (D.dropTop hD).filtration.realification.PolynomialOrbit w :=
  NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted

theorem dropTopMap_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D.dropTopMap hD (QuotientGroup.mk
      ((D.dropTop hD).filtration.realification.polynomialOrbitEval w x (D.dropTopRealOrbit hD g))) =
      QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g) := by
  rw [D.dropTopMap_mk]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L (s + 1) d} {w : σ → ℕ}

noncomputable def dropTop (T : D.Niltest w) (hD : D.filtration.layer (s + 1) = ⊥) :
    (D.dropTop hD).Niltest w where
  orbit := D.dropTopRealOrbit hD T.orbit
  observable := T.observable ∘ D.dropTopMap hD
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le _ := T.norm_le _
  lipschitz := by
    let := D.metricSpace
    let := (D.dropTop hD).metricSpace
    simpa only [mul_one] using T.lipschitz.comp (D.dropTopMap_lipschitz hD)

theorem dropTop_eval (T : D.Niltest w) (hD : D.filtration.layer (s + 1) = ⊥) (x : σ → ℤ) :
    (T.dropTop hD).eval x = T.eval x :=
  congrArg T.observable (D.dropTopMap_orbit hD T.orbit x)

theorem dropTop_evalCyclic (T : D.Niltest w) (hD : D.filtration.layer (s + 1) = ⊥)
    (N : ℕ) [NeZero N] (x : σ → ZMod N) : (T.dropTop hD).evalCyclic N x = T.evalCyclic N x :=
  T.dropTop_eval hD _

theorem dropTop_complexity (T : D.Niltest w) (hD : D.filtration.layer (s + 1) = ⊥)
    {p : ℝ} (hT : T.ComplexityLE p) : (T.dropTop hD).ComplexityLE p :=
  ⟨D.dropTop_geometry hD hT.1, hT.2⟩

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NativeDegreeRankFamily

open scoped NNReal

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s r : ℕ} {A : Type*} {p : ℝ} (W : NativeDegreeRankFamily s r A p)

noncomputable def component (i : Fin W.outputDim) (a : A) :
    W.model.Niltest (fun _ : Unit => 1) where
  orbit := W.orbit a
  observable := W.vertical.observable i
  normBound := 1
  lipBound := W.vertical.lipBound
  norm_le := W.vertical.norm i
  lipschitz := W.vertical.lipschitz i

theorem component_eval (i : Fin W.outputDim) (a : A) (n : ℤ) :
    (W.component i a).eval (fun _ => n) = W.eval i a n := rfl

theorem component_evalCyclic (N : ℕ) [NeZero N] (i : Fin W.outputDim) (a : A) (n : ZMod N) :
    (W.component i a).evalCyclic N (fun _ => n) = W.evalCyclic N i a n := rfl

theorem component_complexity (hp : 0 ≤ p) (i : Fin W.outputDim) (a : A) :
    (W.component i a).ComplexityLE (p + 4) := by
  refine ⟨W.complexity.1.mono W.model (by linarith), ?_⟩
  have h := niltest_log_bound_of_exp (1 : ℝ≥0) W.vertical.lipBound
    (a := 0) (b := p) (by norm_num) hp (by simp) W.vertical.lip_bound
  simpa only [component, zero_add] using h

end Erdos3.NativeDegreeRankFamily

end

section

namespace Erdos3.NativeDegreeRankFamily

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s : ℕ} {A : Type*} {p : ℝ} (W : NativeDegreeRankFamily (s + 1) 0 A p)

theorem rankZero_top_eq_bot : W.model.filtration.layer (s + 1) = ⊥ := by
  rw [← W.rank.associated]
  exact W.rank.filtration.rank_zero_top_eq_bot

noncomputable def lowerComponent (i : Fin W.outputDim) (a : A) :
    (W.model.dropTop W.rankZero_top_eq_bot).Niltest (fun _ : Unit => 1) :=
  (W.component i a).dropTop W.rankZero_top_eq_bot

theorem lowerComponent_eval (i : Fin W.outputDim) (a : A) (n : ℤ) :
    (W.lowerComponent i a).eval (fun _ => n) = W.eval i a n := by
  rw [lowerComponent, RationalFilteredNilmanifold.Niltest.dropTop_eval, W.component_eval]

theorem lowerComponent_evalCyclic (N : ℕ) [NeZero N] (i : Fin W.outputDim) (a : A) (n : ZMod N) :
    (W.lowerComponent i a).evalCyclic N (fun _ => n) = W.evalCyclic N i a n :=
  W.lowerComponent_eval i a _

theorem lowerComponent_complexity (hp : 0 ≤ p) (i : Fin W.outputDim) (a : A) :
    (W.lowerComponent i a).ComplexityLE (p + 4) :=
  (W.component i a).dropTop_complexity W.rankZero_top_eq_bot (W.component_complexity hp i a)

end Erdos3.NativeDegreeRankFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankUnadaptedFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

def rankVerticalSelectionBudget (p : ℝ) : ℝ := p + verticalDecompositionBudget (p + 1) + 1

theorem rankVerticalSelectionBudget_bounds {p : ℝ} (hp : 0 ≤ p) :
    p + 1 ≤ rankVerticalSelectionBudget p ∧
      verticalDecompositionBudget (p + 1) ≤ rankVerticalSelectionBudget p := by
  have h := verticalDecompositionBudget_nonneg (show 0 ≤ p + 1 by linarith)
  unfold rankVerticalSelectionBudget
  constructor <;> linarith

namespace RationalFilteredNilmanifold.Niltest

open CircleFourier

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_biased_mode_restricting_frequency (T : D.Niltest (fun _ : σ => 1))
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (S : Submodule ℚ L) (hS : S ≤ D.filtration.layer s) (η : L →ₗ[ℚ] ℚ)
    (hchar : ∀ y ∈ S, ∀ t : ℝ, ∀ x,
      T.observable ((⟨t ⊗ₜ[ℚ] y⟩ : D.RealGroup) • x) =
        character ((t * (η y : ℝ) : ℝ) : CircleFourier.Circle) * T.observable x)
    (Q : Finset (σ → ℤ)) (hQ : Q.Nonempty)
    (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ Q, T.eval x‖) :
    ∃ (ξ : L →ₗ[ℚ] ℚ) (U : D.Niltest (fun _ : σ => 1)),
      U.ComplexityLE (rankVerticalSelectionBudget p) ∧ U.orbit = T.orbit ∧
      (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ rankVerticalSelectionBudget p) ∧
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        U.observable (z • x) = character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) *
          U.observable x) ∧
      (∀ y ∈ S, ξ y = η y) ∧
      Real.exp (-rankVerticalSelectionBudget p) ≤ ‖𝔼 x ∈ Q, U.eval x‖ := by
  have hp1 : 0 ≤ p + 1 := by linarith
  have hρp : (Real.exp (-p) / 2)⁻¹ ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp p := by rw [inv_div, Real.exp_neg]; field_simp
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  obtain ⟨ξ, U, hU, hOrbit, hheight, hvert, _, hpres, hc⟩ :=
    T.exists_correlating_vertical_mode_preserving_characters hp1
      (hT.mono (by linarith)) (Real.exp_pos (-p)) hρp hQ (fun _ => 1)
      (fun _ _ => by simp) (by rwa [norm_finiteCorrelation_one])
  rw [norm_finiteCorrelation_one] at hc
  have hthreshold : Real.exp (-rankVerticalSelectionBudget p) ≤
      Real.exp (-p) / (2 * Real.exp (verticalDecompositionBudget (p + 1))) := by
    calc
      _ = Real.exp (-p - 1) / Real.exp (verticalDecompositionBudget (p + 1)) := by
        rw [← Real.exp_sub]
        congr 1
        unfold rankVerticalSelectionBudget
        ring
      _ ≤ (Real.exp (-p) / 2) / Real.exp (verticalDecompositionBudget (p + 1)) :=
        div_le_div_of_nonneg_right (exp_sub_one_le_half_exp (-p)) (Real.exp_nonneg _)
      _ = _ := by ring
  have hfinal := hthreshold.trans hc
  have hne : ∃ x, U.observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, U.eval x = 0 := fun x => hzero _
    simp only [heval, Finset.expect_const_zero, norm_zero] at hfinal
    exact (not_le_of_gt (Real.exp_pos _)) hfinal
  refine ⟨ξ, U, hU.mono (rankVerticalSelectionBudget_bounds hp).1, hOrbit,
    fun i => (hheight i).trans (rankVerticalSelectionBudget_bounds hp).2, hvert, ?_, hfinal⟩
  intro y hy
  have heq := vertical_frequency_on_real_direction D.filtration D.realLattice ξ U.observable
    hvert hne y (hS hy) (η y : ℝ) (fun t x => hpres _ _ (hchar y hy t) x)
  exact_mod_cast heq

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3

theorem exists_rank_biased_factorization_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      rankVerticalSelectionBudget p ≤ (p + C) ^ C ∧
      (rankVerticalSelectionBudget p + c) ^ c ≤ (p + C) ^ C := by
  obtain ⟨a, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + 1 + Polynomial.C a) ^ a + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Y + (Y + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hq : rankVerticalSelectionBudget p ≤ p + (p + 1 + a) ^ a + 1 := by
    have h := hvertical (p + 1) (by linarith)
    unfold rankVerticalSelectionBudget
    linarith only [h]
  have hq0 : 0 ≤ rankVerticalSelectionBudget p :=
    (show 0 ≤ p + 1 by linarith).trans (rankVerticalSelectionBudget_bounds hp).1
  have hY : 0 ≤ p + (p + 1 + a) ^ a + 1 := by positivity
  have hZ : 0 ≤ (p + (p + 1 + a) ^ a + 1 + c) ^ c := by positivity
  have hpow : (rankVerticalSelectionBudget p + c) ^ c ≤
      (p + (p + 1 + a) ^ a + 1 + c) ^ c := by gcongr
  have hbound : p + (p + 1 + a) ^ a + 1 +
      (p + (p + 1 + a) ^ a + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Y, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hq, hZ, hbound], by linarith only [hpow, hY, hbound]⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_rank_adapted_factorization_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      rankAdaptedNiltestBudget p ≤ (p + C) ^ C ∧
      (rankAdaptedNiltestBudget p + c) ^ c ≤ (p + C) ^ C ∧
      p + 1 ≤ (p + C) ^ C ∧ (p + 3) ^ 5 ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let A := (X + 3) ^ 11 + X + 2
  let B := A + (A + 2) ^ 2
  let P := B + (B + Polynomial.C c) ^ c + (X + 3) ^ 5 + X + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hB : 0 ≤ rankAdaptedNiltestBudget p := hp.trans (le_rankAdaptedNiltestBudget hp)
  have hpow : 0 ≤ (rankAdaptedNiltestBudget p + c) ^ c := by positivity
  have hinv : 0 ≤ (p + 3) ^ 5 := by positivity
  have htotal : rankAdaptedNiltestBudget p + (rankAdaptedNiltestBudget p + c) ^ c +
      (p + 3) ^ 5 + p + 1 ≤ (p + C) ^ C := by
    simpa [P, B, A, X, Polynomial.eval₂_pow, rankAdaptedNiltestBudget,
      rankAdaptedNiltestBase] using hbound p hp
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_rank_biased_symbol_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d r : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r)
      (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (T : D.Niltest (fun _ : σ => 1)) → T.ComplexityLE p →
      (η : L →ₗ[ℚ] ℚ) →
      (∀ z ∈ R.realSubgroup s r, ∀ x, T.observable (z • x) =
        character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
      ∃ ξ : L →ₗ[ℚ] ℚ,
        (∀ x ∈ R.filtration.layer s r, ξ x = η x) ∧
        D.filtration.ControlledSymbolFactorization D.basis ω hF ξ (fun i => (lengths i : ℝ))
          (T.symbol D.basis ω hF) ((p + C) ^ C) := by
  obtain ⟨c, _, hstep⟩ := exists_translated_step_drop s hs
  obtain ⟨C, hC, hbudget⟩ := exists_rank_biased_factorization_budget c
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d r _ _ _ _ D R ω hF p hp hσ T hT η hvert origin lengths hlengths hlarge hbias
  have hS : R.filtration.layer s r ≤ D.filtration.layer s := by
    intro y hy
    have h := R.filtration.layer_le_associatedDegree s r hy
    rwa [R.associated] at h
  have hchar : ∀ y ∈ R.filtration.layer s r, ∀ t : ℝ, ∀ x,
      T.observable ((⟨t ⊗ₜ[ℚ] y⟩ : D.RealGroup) • x) =
        character ((t * (η y : ℝ) : ℝ) : CircleFourier.Circle) * T.observable x := by
    intro y hy t x
    have hz : (⟨t ⊗ₜ[ℚ] y⟩ : D.RealGroup) ∈ R.realSubgroup s r :=
      Submodule.tmul_mem_baseChange_of_mem t hy
    simpa only [realifyFunctional_tmul] using hvert _ hz x
  have hQ : (translatedIntegerBox origin lengths).Nonempty := by
    refine ⟨origin, (mem_translatedIntegerBox origin lengths origin).mpr ?_⟩
    intro i
    have hi := hlengths i
    exact ⟨le_rfl, by omega⟩
  obtain ⟨ξ, U, hU, hOrbit, hheight, hUvert, hrestrict, hUbias⟩ :=
    T.exists_biased_mode_restricting_frequency hp hT _ hS η hchar _ hQ hbias
  let q := rankVerticalSelectionBudget p
  have hpq : p ≤ q := by
    have h := (rankVerticalSelectionBudget_bounds hp).1
    dsimp only [q]
    linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hfact := hstep D ω hF q hq (hσ.trans hpq) U hU ξ hheight hUvert origin lengths hlengths
    (fun i => (Real.exp_le_exp.mpr (hbudget p hp).2).trans (hlarge i)) hUbias
  have hsymbol : U.symbol D.basis ω hF = T.symbol D.basis ω hF := by
    unfold RationalFilteredNilmanifold.Niltest.symbol
    apply congrArg (D.filtration.realPolynomialSymbolHom D.basis ω hF (fun _ => 1))
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    exact congrArg (fun o : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) => o.log) hOrbit
  rw [hsymbol] at hfact
  exact ⟨ξ, hrestrict, NilpotentLieFiltration.ControlledSymbolFactorization.mono
    D.filtration D.basis ω hF hfact (hbudget p hp).2 (fun i => by exact_mod_cast hlengths i)⟩

end Erdos3

end

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_rank_biased_refiltration (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d r : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r)
      (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (T : D.Niltest (fun _ : σ => 1)) → T.ComplexityLE p →
      (η : L →ₗ[ℚ] ℚ) →
      (∀ z ∈ R.realSubgroup s r, ∀ x, T.observable (z • x) =
        character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
      R.ControlledRankBracketFactorization ω hF η (fun i => (lengths i : ℝ))
        (T.symbol D.basis ω hF) ((p + C) ^ C) := by
  obtain ⟨C, hC, hfactor⟩ := exists_rank_biased_symbol_factorization s hs
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d r _ _ _ _ D R ω hF p hp hσ T hT η hvert origin lengths hlengths hlarge hbias
  obtain ⟨ξ, hrestrict, h⟩ := hfactor D R ω hF p hp hσ T hT η hvert origin lengths hlengths hlarge hbias
  exact R.controlledRankBracketFactorization_of_frequency_restriction ω hF ξ η _ _ _ h hrestrict

end Erdos3

end

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_rank_unadapted_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d r : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r)
      (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p → R.ComplexityLE p →
      (T : D.Niltest (fun _ : σ => 1)) → T.ComplexityLE p →
      (η : L →ₗ[ℚ] ℚ) →
      (∀ z ∈ R.realSubgroup s r, ∀ x, T.observable (z • x) =
        character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
      ∃ F : R.AdaptedData,
        F.rank.ComplexityLE ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ (p + C) ^ C) ∧
        (∀ j i, rationalLogHeight (F.basis.repr (D.basis j) i) ≤ (p + C) ^ C) ∧
        F.rank.ControlledRankBracketFactorization F.weight F.layers η (fun i => (lengths i : ℝ))
          (T.symbol F.basis F.weight F.layers) ((p + C) ^ C) := by
  obtain ⟨c, _, hfactor⟩ := exists_rank_biased_refiltration s hs
  obtain ⟨C, hC, hbudget⟩ := exists_rank_adapted_factorization_budget c
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d r _ _ _ _ D R p hp hσ hR T hT η hvert origin lengths hlengths hlarge hbias
  obtain ⟨F, hFR, hforward, hback, S, horbit, hobs, hS⟩ := R.exists_adapted_niltest T hp hR hT
  let q := rankAdaptedNiltestBudget p
  have hpq : p ≤ q := le_rankAdaptedNiltestBudget hp
  have hq : 0 ≤ q := hp.trans hpq
  obtain ⟨hqC, hfactorC, hforwardC, hbackC⟩ := hbudget p hp
  have hvertS : ∀ z ∈ F.rank.realSubgroup s r, ∀ x, S.observable (z • x) =
      character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * S.observable x := by
    intro z hz x
    rw [hobs]
    exact hvert z hz x
  have heval (x : σ → ℤ) : S.eval x = T.eval x := by
    unfold RationalFilteredNilmanifold.Niltest.eval
    rw [hobs, horbit]
    rfl
  have hbiasS : Real.exp (-q) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, S.eval x‖ := by
    simp only [heval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias
  have hfact := hfactor F.model F.rank F.weight F.layers q hq (hσ.trans hpq)
    S hS η hvertS origin lengths hlengths
    (fun i => (Real.exp_le_exp.mpr hfactorC).trans (hlarge i)) hbiasS
  have hsymbol : S.symbol F.basis F.weight F.layers = T.symbol F.basis F.weight F.layers := by
    unfold RationalFilteredNilmanifold.Niltest.symbol
    apply congrArg (D.filtration.realPolynomialSymbolHom F.basis F.weight F.layers (fun _ => 1))
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    exact congrArg (fun o : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) => o.log) horbit
  change F.rank.ControlledRankBracketFactorization F.weight F.layers η (fun i => (lengths i : ℝ))
    (S.symbol F.basis F.weight F.layers) ((q + c) ^ c) at hfact
  rw [hsymbol] at hfact
  refine ⟨F, hFR.mono F.rank hqC,
    (fun i j => (hforward i j).trans hforwardC),
    (fun j i => (hback j i).trans hbackC), ?_⟩
  exact RationalFilteredNilmanifold.DegreeRankStructure.ControlledRankBracketFactorization.mono
    F.rank F.weight F.layers hfact hfactorC (fun i => by exact_mod_cast hlengths i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankRelationExistence
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rank_pair_density_loss (p : ℝ) :
    Real.exp (-(11 * p + 7)) ≤ Real.exp (-p) / 4 *
      (Real.exp (-(8 * p + 1)) * (Real.exp (-p) / 4) ^ 2) := by
  have he : Real.exp (-(8 * p + 1)) * Real.exp (-p) ^ 3 = Real.exp (-(11 * p + 1)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hright : Real.exp (-p) / 4 *
      (Real.exp (-(8 * p + 1)) * (Real.exp (-p) / 4) ^ 2) = Real.exp (-(11 * p + 1)) / 64 := by
    calc
      _ = (Real.exp (-(8 * p + 1)) * Real.exp (-p) ^ 3) / 64 := by ring
      _ = _ := by rw [he]
  rw [hright]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
  have h64 := two_pow_le_exp_of_le 6 le_rfl
  norm_num at h64
  calc
    _ ≤ Real.exp (-(11 * p + 7)) * Real.exp 6 :=
      mul_le_mul_of_nonneg_left h64 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

structure NativeWeightedRankIntervals {s r N : ℕ} [NeZero N] {b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (out : Fin W.outputDim)
    (H : Finset (ZMod N)) (p : ℝ) where
  budget_two : 2 ≤ p
  count : ℕ
  count_pos : 0 < count
  index : Fin count → ZMod N × ZMod N × ZMod N
  index_injective : Function.Injective index
  density : Real.exp (-p) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ count
  first_mem : ∀ i, (index i).2.1 ∈ H
  second_mem : ∀ i, (index i).2.1 - (index i).1 ∈ H
  third_mem : ∀ i, (index i).2.2 ∈ H
  fourth_mem : ∀ i, (index i).2.2 - (index i).1 ∈ H
  integer_relation : ∀ i,
    -((index i).2.1.val : ℤ) + ((index i).2.1 - (index i).1).val +
      (index i).2.2.val - ((index i).2.2 - (index i).1).val = 0
  branch : Fin count → Bool
  start : Fin count → ℕ
  length : Fin count → ℕ
  length_pos : ∀ i, 0 < length i
  endpoint_le : ∀ i, start i + length i ≤ N
  length_short : ∀ i, 2 * ((length i : ℤ) - 1) < N
  length_ratio : ∀ i, Real.exp (-p) ≤ (length i : ℝ) / N
  weight : ℤ → ℂ
  weight_norm : ∀ n, ‖weight n‖ ≤ 1
  lower : Fin count → ℤ → ℂ
  expansion : ∀ i, NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) p (fun x => lower i (x ()))
  correlation : ∀ i, Real.exp (-p) ≤ ‖𝔼 n ∈ Finset.Ico (start i : ℤ) (start i + length i),
    fourPointProduct (W.eval out (index i).2.1) (W.eval out ((index i).2.1 - (index i).1))
      (W.eval out (index i).2.2) (W.eval out ((index i).2.2 - (index i).1))
      (cyclicBranchOffset (index i).1 (branch i)) n * weight n * lower i n‖

end Erdos3

end

section

namespace Erdos3

structure NativeAnchoredRankFibers {s r N : ℕ} [NeZero N] {b p : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} (F : NativeWeightedRankIntervals W out H p) where
  anchor : ZMod N
  branch : Bool
  selected : Finset (Fin F.count)
  parameters : Finset (ZMod N)
  parameters_nonempty : parameters.Nonempty
  parameters_density : Real.exp (-p) / 4 * (Fintype.card (ZMod N) : ℝ) ≤ parameters.card
  anchor_eq : ∀ i ∈ selected, (F.index i).2.2 = anchor
  branch_eq : ∀ i ∈ selected, F.branch i = branch
  pair_injective : Set.InjOn (fun i => ((F.index i).1, (F.index i).2.1)) (selected : Set (Fin F.count))
  fiber_density : ∀ a ∈ parameters, Real.exp (-p) / 4 * (Fintype.card (ZMod N) : ℝ) ≤
    ((selected.filter (fun i => (F.index i).1 = a)).card : ℝ)

namespace NativeWeightedRankIntervals

theorem exists_anchored_fibers {s r N : ℕ} [NeZero N] {b p : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} (F : NativeWeightedRankIntervals W out H p) :
    Nonempty (NativeAnchoredRankFibers F) := by
  have hindex : Function.Injective (fun i => ((F.index i).1, (F.index i).2.1, (F.index i).2.2)) :=
    F.index_injective
  have hsize : Real.exp (-p) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ Fintype.card (Fin F.count) := by
    simpa only [Fintype.card_fin] using F.density
  obtain ⟨anchor, branch, T, A, hA, hAsize, hT, hinj, hfiber⟩ := exists_dense_anchored_fibers
    (fun i => (F.index i).1) (fun i => (F.index i).2.1) (fun i => (F.index i).2.2)
    F.branch hindex (Real.exp_pos (-p)) hsize
  exact ⟨{
    anchor := anchor
    branch := branch
    selected := T
    parameters := A
    parameters_nonempty := hA
    parameters_density := hAsize
    anchor_eq := fun i hi => (hT i hi).1
    branch_eq := fun i hi => (hT i hi).2
    pair_injective := hinj
    fiber_density := hfiber }⟩

end NativeWeightedRankIntervals

namespace NativeAnchoredRankFibers

variable {s r N : ℕ} [NeZero N] {b p : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim} {H : Finset (ZMod N)}
  {F : NativeWeightedRankIntervals W out H p} (A : NativeAnchoredRankFibers F)

noncomputable def fiber (a : ZMod N) : Finset (Fin F.count) :=
  A.selected.filter (fun i => (F.index i).1 = a)

theorem fiber_nonempty (a : ZMod N) (ha : a ∈ A.parameters) : (A.fiber a).Nonempty := by
  have hN : (0 : ℝ) < Fintype.card (ZMod N) := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < (A.fiber a).card :=
    lt_of_lt_of_le (by positivity) (A.fiber_density a ha)
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

theorem fiber_parameter (a : ZMod N) (i : A.fiber a) : (F.index i.val).1 = a :=
  (Finset.mem_filter.mp i.property).2

theorem fiber_anchor (a : ZMod N) (i : A.fiber a) : (F.index i.val).2.2 = A.anchor :=
  A.anchor_eq i.val (Finset.mem_filter.mp i.property).1

theorem fiber_branch (a : ZMod N) (i : A.fiber a) : F.branch i.val = A.branch :=
  A.branch_eq i.val (Finset.mem_filter.mp i.property).1

theorem fiber_shift_injective (a : ZMod N) :
    Function.Injective (fun i : A.fiber a => (F.index i.val).2.1) := by
  intro i j hij
  apply Subtype.ext
  apply A.pair_injective (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp j.property).1
  exact Prod.ext ((A.fiber_parameter a i).trans (A.fiber_parameter a j).symm) hij

end NativeAnchoredRankFibers

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

structure NativeRankInterval {s r N : ℕ} [NeZero N] {b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (out : Fin W.outputDim)
    (H : Finset (ZMod N)) (t : ZMod N × ZMod N × ZMod N)
    (branch : Bool) (p q : ℝ) where
  first_mem : t.2.1 ∈ H
  second_mem : t.2.1 - t.1 ∈ H
  third_mem : t.2.2 ∈ H
  fourth_mem : t.2.2 - t.1 ∈ H
  integer_relation :
    -(t.2.1.val : ℤ) + (t.2.1 - t.1).val + t.2.2.val - (t.2.2 - t.1).val = 0
  start : ℕ
  length : ℕ
  length_pos : 0 < length
  endpoint_le : start + length ≤ N
  length_short : 2 * ((length : ℤ) - 1) < N
  length_ratio : Real.exp (-p) ≤ (length : ℝ) / N
  lower : ℤ → ℂ
  expansion : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) q (fun x => lower (x ()))
  correlation : Real.exp (-p) ≤ ‖𝔼 n ∈ Finset.Ico (start : ℤ) (start + length),
    fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
      (W.eval out t.2.2) (W.eval out (t.2.2 - t.1))
      (cyclicBranchOffset t.1 branch) n * lower n‖

namespace NativeRankInterval

noncomputable def mono {s r N : ℕ} [NeZero N] {b p q p' q' : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
    (I : NativeRankInterval W out H t branch p q) (hp : p ≤ p') (hq : q ≤ q') :
    NativeRankInterval W out H t branch p' q' :=
  { I with
    length_ratio := (Real.exp_le_exp.mpr (neg_le_neg hp)).trans I.length_ratio
    expansion := I.expansion.mono hq
    correlation := (Real.exp_le_exp.mpr (neg_le_neg hp)).trans I.correlation }

end NativeRankInterval

end Erdos3

end

section

namespace Erdos3

theorem exists_native_weighted_rank_intervals (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p q P K : ℝ} {f : ZMod N → ℂ}
      {W : NativeCorrelationStructure s r N p f} {B : NativeMultilinearIntervalFamily W q}
      {D : NativeMixedReductionData B.mixed P} (_R : NativeReducedIntervalFamily B D K),
      Nonempty (NativeWeightedRankIntervals W.family B.rankCoordinate B.shifts
        (K + (K + C) ^ C + 2)) := by
  obtain ⟨C, hC, hexists⟩ := exists_absorbed_interval_family s
  refine ⟨C, hC, ?_⟩
  intro r N _ p q P K f W B D R
  have hq : 0 ≤ q := (Nat.cast_nonneg B.mixed.dim).trans B.mixed.complexity.1.1
  have hK : 0 ≤ K := hq.trans R.base_budget
  have hpow : 0 ≤ (K + C) ^ C := by positivity
  have hKP : K ≤ K + (K + C) ^ C + 2 := by linarith only [hpow]
  have hPP : (K + C) ^ C ≤ K + (K + C) ^ C + 2 := by linarith only [hK]
  obtain ⟨weight, Q, hw, hQ, hsize, hcor⟩ := hexists R
  classical
  obtain ⟨t₀, ht₀⟩ := hQ
  let : Nonempty Q := ⟨⟨t₀, ht₀⟩⟩
  have hdata (t : Q) := hcor t.val t.property
  choose v hE hv using hdata
  let e := (Fintype.equivFin Q).symm
  let old (i : Fin (Fintype.card Q)) : B.quadruples := (e i).val.val
  refine ⟨{
    budget_two := by linarith only [hK, hpow]
    count := Fintype.card Q
    count_pos := Fintype.card_pos
    index := fun i => (old i).val
    index_injective := ?_
    density := ?_
    first_mem := fun i => (B.interval (old i)).first_mem
    second_mem := fun i => (B.interval (old i)).second_mem
    third_mem := fun i => (B.interval (old i)).third_mem
    fourth_mem := fun i => (B.interval (old i)).fourth_mem
    integer_relation := fun i => (B.interval (old i)).integer_relation
    branch := fun i => (B.interval (old i)).branch
    start := fun i => (B.interval (old i)).start
    length := fun i => (B.interval (old i)).length
    length_pos := fun i => (B.interval (old i)).length_pos
    endpoint_le := fun i => (B.interval (old i)).endpoint_le
    length_short := fun i => (B.interval (old i)).length_short
    length_ratio := fun i => (Real.exp_le_exp.mpr (neg_le_neg hKP)).trans
      (R.interval_length_ratio (e i).val)
    weight := weight
    weight_norm := hw
    lower := fun i => v (e i)
    expansion := fun i => (Classical.choice (hE (e i))).mono hPP
    correlation := fun i => (Real.exp_le_exp.mpr (neg_le_neg hPP)).trans (hv (e i)) }⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hij
  · simpa only [Fintype.card_coe] using
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hPP)) (by positivity)).trans hsize

end Erdos3

end

section

namespace Erdos3

namespace NativeAnchoredRankFibers

variable {s r N : ℕ} [NeZero N] {b p : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim} {H : Finset (ZMod N)}
  {F : NativeWeightedRankIntervals W out H p} (A : NativeAnchoredRankFibers F)

theorem exists_interval_pairs (a : ZMod N) (ha : a ∈ A.parameters) :
    ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(8 * p + 1)) * ((A.fiber a).card : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, Nonempty (NativeRankInterval W out H (a, t) A.branch
        (8 * p + 1) (mixedErrorPairBudget p)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := A.fiber_nonempty a ha
  let : Nonempty (A.fiber a) := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨Q, hQ, hQsize, hpair⟩ := native_interval_weight_pairs W out a A.anchor
    (cyclicBranchOffset a A.branch) (fun i : A.fiber a => (F.index i.val).2.1)
    (fun i => F.start i.val) (fun i => F.length i.val) F.weight
    (fun i => F.lower i.val) (fun i => F.expansion i.val) F.budget_two F.weight_norm
    (fun i => F.endpoint_le i.val) (fun i => F.length_short i.val)
    (fun i => F.length_ratio i.val) (fun i => by
      simpa only [A.fiber_parameter a i, A.fiber_anchor a i, A.fiber_branch a i]
        using F.correlation i.val)
  let e : (A.fiber a × A.fiber a) ↪ ZMod N × ZMod N := {
    toFun := fun t => ((F.index t.1.val).2.1, (F.index t.2.val).2.1)
    inj' := by
      intro t u htu
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj htu
      exact Prod.ext (A.fiber_shift_injective a h₁) (A.fiber_shift_injective a h₂) }
  refine ⟨Q.map e, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hQ
    exact ⟨e t, Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩
  · simpa only [Finset.card_map, Fintype.card_coe] using hQsize
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨c, len, hlen, hN, hshort, hsize, ⟨E⟩, hc⟩ := hpair u hu
    refine ⟨{
      first_mem := F.first_mem u.1.val
      second_mem := ?_
      third_mem := F.first_mem u.2.val
      fourth_mem := ?_
      integer_relation := ?_
      start := c
      length := len
      length_pos := hlen
      endpoint_le := hN
      length_short := hshort
      length_ratio := hsize
      lower := fun n => F.lower u.1.val n * star (F.lower u.2.val n)
      expansion := E
      correlation := hc }⟩
    · change (F.index u.1.val).2.1 - a ∈ H
      simpa only [A.fiber_parameter a u.1] using F.second_mem u.1.val
    · change (F.index u.2.val).2.1 - a ∈ H
      simpa only [A.fiber_parameter a u.2] using F.second_mem u.2.val
    · have h₁ := F.integer_relation u.1.val
      have h₂ := F.integer_relation u.2.val
      rw [A.fiber_parameter a u.1, A.fiber_anchor a u.1] at h₁
      rw [A.fiber_parameter a u.2, A.fiber_anchor a u.2] at h₂
      change -((F.index u.1.val).2.1.val : ℤ) + ((F.index u.1.val).2.1 - a).val +
        (F.index u.2.val).2.1.val - ((F.index u.2.val).2.1 - a).val = 0
      omega

end NativeAnchoredRankFibers

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeRankInterval

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}

theorem select_lower_term (I : NativeRankInterval W out H t branch p q) :
    ∃ i : Fin I.expansion.count, Real.exp (-(p + q)) ≤
      ‖𝔼 n ∈ Finset.Ico (I.start : ℤ) (I.start + I.length),
        fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
          (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n *
            (I.expansion.test i).eval (fun _ => n)‖ :=
  I.expansion.select_sample_product_correlation
    (Finset.Ico (I.start : ℤ) (I.start + I.length)) (fun n _ => n)
    (fun n => fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
      (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n)
    I.correlation

end NativeRankInterval

theorem exists_rank_interval_raised_lower_term (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
      (I : NativeRankInterval W out H t branch p q),
      ∃ i : Fin I.expansion.count,
        ∃ R : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r,
          R.ComplexityLE ((q + C) ^ C) ∧ R.realSubgroup s r = ⊥ ∧
          ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).ComplexityLE (raisedNiltestBudget q) ∧
          Real.exp (-(p + q)) ≤
            ‖𝔼 n ∈ Finset.Ico (I.start : ℤ) (I.start + I.length),
              fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
                (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n *
                  ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).eval (fun _ => n)‖ := by
  obtain ⟨C, hC, hraise⟩ := RationalFilteredNilmanifold.exists_raised_degree_rank_structure s
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q W out H t branch I
  obtain ⟨i, hi⟩ := I.select_lower_term
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans (I.expansion.complexity i).1.1
  have hsmall : s - 1 < s := by omega
  obtain ⟨R, hR, hzero⟩ := hraise (I.expansion.model i) hsmall
    W.rank.filtration.rank_le_degree hq (I.expansion.complexity i).1
  refine ⟨i, R, hR, hzero,
    (I.expansion.test i).raiseStep_complexity (Nat.sub_le s 1) hq (I.expansion.complexity i), ?_⟩
  simpa only [RationalFilteredNilmanifold.Niltest.raiseStep_eval] using hi

end Erdos3

end

section

namespace Erdos3

structure NativeRankRelation {s r N : ℕ} [NeZero N] {b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (out : Fin W.outputDim)
    (H : Finset (ZMod N)) (p q : ℝ) where
  quadruples : Finset (ZMod N × ZMod N × ZMod N)
  quadruples_nonempty : quadruples.Nonempty
  density : Real.exp (-p) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ quadruples.card
  branch : Bool
  interval : ∀ t : quadruples, NativeRankInterval W out H t.val branch p q

namespace NativeRankRelation

noncomputable def mono {s r N : ℕ} [NeZero N] {b p q p' q' : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} (R : NativeRankRelation W out H p q) (hp : p ≤ p') (hq : q ≤ q') :
    NativeRankRelation W out H p' q' :=
  { R with
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hp))
      (by positivity)).trans R.density
    interval := fun t => (R.interval t).mono hp hq }

end NativeRankRelation

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q)

theorem monomialScale_modulus_bound (hp : 0 ≤ p) (α : Unit →₀ ℕ)
    (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s) :
    monomialScale (fun _ : Unit => (N : ℝ)) α ≤
      Real.exp ((s : ℝ) * p) * monomialScale (fun _ : Unit => (I.length : ℝ)) α := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hlength : (0 : ℝ) < I.length := by exact_mod_cast I.length_pos
  have hlower : Real.exp (-p) * (N : ℝ) ≤ I.length :=
    (le_div_iff₀ hN).mp I.length_ratio
  have hratio : (N : ℝ) ≤ Real.exp p * I.length := by
    calc
      (N : ℝ) = Real.exp p * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp p * I.length := mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le
  exact monomialScale_le_exp_mul _ _ (fun _ => hlength) (fun _ => hN) hp
    (fun _ => hratio) α hα

theorem norm_bound_on_modulus {ι : Type*} [Fintype ι]
    (hp : 0 ≤ p) (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (x : ι → ℝ)
    (hx : ‖x‖ ≤ M / monomialScale (fun _ : Unit => (I.length : ℝ)) α) :
    ‖x‖ ≤ (M * Real.exp ((s : ℝ) * p)) / monomialScale (fun _ : Unit => (N : ℝ)) α := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hlength : (0 : ℝ) < I.length := by exact_mod_cast I.length_pos
  apply hx.trans
  apply (div_le_div_iff₀ (monomialScale_pos _ (fun _ => hlength) α)
    (monomialScale_pos _ (fun _ => hN) α)).mpr
  exact (mul_le_mul_of_nonneg_left (I.monomialScale_modulus_bound hp α hα) hM).trans_eq
    (mul_assoc _ _ _).symm

end Erdos3.NativeRankInterval

end

section

namespace Erdos3.NativeRankInterval

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q)

theorem length_lower_bound : Real.exp (-p) * N ≤ (I.length : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact (le_div_iff₀ hN).mp I.length_ratio

theorem length_exp_lower_bound {A : ℝ} (hN : Real.exp (p + A) ≤ N) :
    Real.exp A ≤ (I.length : ℝ) := by
  calc
    Real.exp A = Real.exp (-p) * Real.exp (p + A) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-p) * N := mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
    _ ≤ I.length := I.length_lower_bound

end Erdos3.NativeRankInterval

end

section

namespace Erdos3

namespace NativeWeightedRankIntervals

theorem remove_weight {s r N : ℕ} [NeZero N] {b p : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} (F : NativeWeightedRankIntervals W out H p) :
    Nonempty (NativeRankRelation W out H (11 * p + 7) (mixedErrorPairBudget p)) := by
  classical
  obtain ⟨A⟩ := F.exists_anchored_fibers
  have hdata (a : A.parameters) := A.exists_interval_pairs a.val a.property
  choose P _ hPsize hP using hdata
  have hpair (a : A.parameters) :
      (Real.exp (-(8 * p + 1)) * (Real.exp (-p) / 4) ^ 2) *
        (Fintype.card (ZMod N) : ℝ) ^ 2 ≤ ((P a).card : ℝ) := by
    have hf := A.fiber_density a.val a.property
    calc
      _ = Real.exp (-(8 * p + 1)) *
          (Real.exp (-p) / 4 * (Fintype.card (ZMod N) : ℝ)) ^ 2 := by ring
      _ ≤ Real.exp (-(8 * p + 1)) * ((A.fiber a.val).card : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact pow_le_pow_left₀ (by positivity) hf 2
      _ ≤ _ := hPsize a
  obtain ⟨Q, hQsize, hQmem⟩ := dense_triple_fibers A.parameters P
    (by positivity) A.parameters_density hpair
  have hdense : Real.exp (-(11 * p + 7)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (rank_pair_density_loss p) (by positivity)).trans hQsize
  have hN : (0 : ℝ) < Fintype.card (ZMod N) := by exact_mod_cast Fintype.card_pos
  have hQpos : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hdense
  have hbudget : 8 * p + 1 ≤ 11 * p + 7 := by linarith only [F.budget_two]
  have hinterval (t : Q) : Nonempty
      (NativeRankInterval W out H t.val A.branch (11 * p + 7) (mixedErrorPairBudget p)) := by
    obtain ⟨a, ha, ht⟩ := (hQmem t.val).mp t.property
    obtain ⟨I⟩ := hP a t.val.2 ht
    have heq : (a.val, t.val.2) = t.val := Prod.ext ha rfl
    rw [heq] at I
    exact ⟨I.mono hbudget le_rfl⟩
  exact ⟨{
    quadruples := Q
    quadruples_nonempty := Finset.card_pos.mp (by exact_mod_cast hQpos)
    density := hdense
    branch := A.branch
    interval := fun t => Classical.choice (hinterval t) }⟩

end NativeWeightedRankIntervals

end Erdos3

end

section

namespace Erdos3

theorem exists_native_rank_relation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)),
        H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
        Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
        Nonempty (NativeRankRelation W.family out H ((p + C) ^ C) ((p + C) ^ C)) := by
  obtain ⟨a, _, hreduce⟩ := exists_native_reduced_interval_family s
  obtain ⟨c, _, habsorb⟩ := exists_native_weighted_rank_intervals s
  obtain ⟨C, hC, hbudget⟩ := exists_rank_relation_budget a c
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  obtain ⟨q, B, P, D, ⟨R⟩⟩ := hreduce W hf
  obtain ⟨F⟩ := habsorb R
  obtain ⟨T⟩ := F.remove_weight
  have hK : 0 ≤ (p + a) ^ a := by positivity
  have hq : q ≤ (p + C) ^ C := by
    have hpow : 0 ≤ ((p + a) ^ a + c) ^ c := by positivity
    linarith only [R.base_budget, (hbudget p hp).1, hK, hpow]
  refine ⟨B.rankCoordinate, B.shifts, B.shifts_subset, B.shifts_nonempty,
    B.shifts_short, ?_, ⟨T.mono (hbudget p hp).1 (hbudget p hp).2⟩⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hq))
    (Nat.cast_nonneg _)).trans B.shifts_density

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankIntervalFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

def rankIntervalInputBudget (c : ℕ) (p : ℝ) : ℝ :=
  (p + c) ^ c + raisedNiltestBudget p + p + 5

theorem rankIntervalInputBudget_bounds (c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    5 ≤ rankIntervalInputBudget c p ∧ p + 4 ≤ rankIntervalInputBudget c p ∧
      raisedNiltestBudget p ≤ rankIntervalInputBudget c p ∧
      (p + c) ^ c ≤ rankIntervalInputBudget c p := by
  have ha : 0 ≤ (p + c) ^ c := by positivity
  have hb : 0 ≤ raisedNiltestBudget p := by unfold raisedNiltestBudget; positivity
  unfold rankIntervalInputBudget
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exists_rank_interval_product_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      productNiltestBudget (rankIntervalInputBudget c p) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C c) ^ c + (X + (X + 2) ^ 2 + 3) + X + 5
  let P := (U + 2) ^ 2 + U + (U + (U ^ 2 + U + 3) ^ 2) + U ^ 2 + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, U, X, Polynomial.eval₂_pow, productNiltestBudget, productObservableLipBudget,
    rankIntervalInputBudget, raisedNiltestBudget] using hbound p hp

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s r : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (R : ∀ i, (D i).DegreeRankStructure r)

noncomputable def productRankLayerBasis (j k : Fin (s + 1)) :
    Basis (Σ i, Fin (finrank ℚ ((R i).filtration.layer j.val k.val))) ℚ
      ((DegreeRankLieFiltration.pi (fun i => (R i).filtration)).layer j.val k.val) :=
  (Pi.basis (fun i => (R i).basis j k)).map
    (DegreeRankLieFiltration.piLayerEquiv (fun i => (R i).filtration) j.val k.val)

noncomputable def productRankLayerFinBasis (j k : Fin (s + 1)) :
    Basis (Fin (finrank ℚ
      ((DegreeRankLieFiltration.pi (fun i => (R i).filtration)).layer j.val k.val))) ℚ
      ((DegreeRankLieFiltration.pi (fun i => (R i).filtration)).layer j.val k.val) :=
  (productRankLayerBasis D R j k).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (productRankLayerBasis D R j k)).symm)

noncomputable def piRank : (pi D).DegreeRankStructure r where
  filtration := DegreeRankLieFiltration.pi (fun i => (R i).filtration)
  associated := by
    rw [DegreeRankLieFiltration.pi_associatedDegree]
    exact congrArg NilpotentLieFiltration.pi (funext (fun i => (R i).associated))
  basis := productRankLayerFinBasis D R

theorem productRankLayerBasis_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hR : ∀ i, (R i).ComplexityLE p) (j k : Fin (s + 1))
    (a : Σ i, Fin (finrank ℚ ((R i).filtration.layer j.val k.val)))
    (b : Σ i, Fin (d i)) :
    rationalLogHeight ((Pi.basis (fun i => (D i).basis)).repr
      ((productRankLayerBasis D R j k a).val) b) ≤ p := by
  classical
  rcases a with ⟨a, m⟩
  rcases b with ⟨b, n⟩
  simp only [productRankLayerBasis, Basis.map_apply, Pi.basis_repr]
  change rationalLogHeight ((D b).basis.repr
    (((Pi.basis (fun i => (R i).basis j k)) ⟨a, m⟩ b).val) n) ≤ p
  rw [Pi.basis_apply]
  by_cases hab : a = b
  · subst b
    rw [Pi.single_eq_same]
    exact (hR a).2 j k m n
  · rw [Pi.single_eq_of_ne (Ne.symm hab)]
    simpa [rationalLogHeight] using hp

theorem piRank_complexity {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hR : ∀ i, (R i).ComplexityLE p) :
    (piRank D R).ComplexityLE ((p + 2) ^ 2) := by
  refine ⟨pi_geometry D hp hι (fun i => (hR i).1), ?_⟩
  intro j k a b
  change Fin (finrank ℚ
    ((DegreeRankLieFiltration.pi (fun i => (R i).filtration)).layer j.val k.val)) at a
  change rationalLogHeight ((productFinBasis D).repr
    ((productRankLayerFinBasis D R j k a).val) b) ≤ (p + 2) ^ 2
  rw [productFinBasis, Basis.repr_reindex_apply, productRankLayerFinBasis, Basis.reindex_apply]
  exact (productRankLayerBasis_logHeight D R hp hR j k _ _).trans (by nlinarith [sq_nonneg p])

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) {G : NilpotentLieFiltration L s}

theorem orbitEquivOfEq_log (h : F = G) (w : σ → ℕ) (g : F.PolynomialOrbit w) :
    (F.orbitEquivOfEq h w g).log = g.log := by
  subst G
  rfl

theorem orbitEquivOfEq_translate (h : F = G) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (g : F.PolynomialOrbit w) (a : σ → ℤ) :
    F.orbitEquivOfEq h w (g.translate hw a) = (F.orbitEquivOfEq h w g).translate hw a := by
  subst G
  rfl

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r)

theorem orbitEquiv_log (w : σ → ℕ) (g : D.filtration.realification.PolynomialOrbit w) :
    (R.orbitEquiv w g).log = g.log :=
  D.filtration.realification.orbitEquivOfEq_log R.real_associated.symm w g

theorem orbitEquiv_translate (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (g : D.filtration.realification.PolynomialOrbit w) (a : σ → ℤ) :
    R.orbitEquiv w (g.translate hw a) = (R.orbitEquiv w g).translate hw a :=
  D.filtration.realification.orbitEquivOfEq_translate R.real_associated.symm w hw g a

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

variable {ι σ : Type*} [Fintype ι] [Nonempty ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s r : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (R : ∀ i, (D i).DegreeRankStructure r)

theorem productProjectionHom_mem_rank (i : ι) (k j : ℕ) (g : (pi D).RealGroup)
    (hg : g ∈ (piRank D R).realSubgroup k j) :
    productProjectionHom D i g ∈ (R i).realSubgroup k j := by
  apply baseChange_mem_of_mapsTo ((piRank D R).filtration.layer k j)
    ((R i).filtration.layer k j) (liePiEval i).toLinearMap _ hg
  intro x hx
  exact (DegreeRankLieFiltration.mem_pi_layer (fun i => (R i).filtration) k j x).mp hx i

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  {w : σ → ℕ}

theorem productObservable_rank_vertical (T : ∀ i, (D i).Niltest w)
    (eta : ∀ i, L i →ₗ[ℚ] ℚ)
    (hvert : ∀ i z, z ∈ (R i).realSubgroup s r → ∀ x,
      (T i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
          (T i).observable x)
    (z : (pi D).RealGroup) (hz : z ∈ (piRank D R).realSubgroup s r)
    (x : (pi D).Space) :
    productObservable D T (z • x) =
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) *
        productObservable D T x := by
  have hchar :
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) =
        ∏ i, CircleFourier.character
          ((realifyFunctional (eta i) (productProjectionHom D i z).coord : ℝ) : CircleFourier.Circle) := by
    rw [realify_piFrequency]
    have hcoe (f : ι → ℝ) : ((∑ i, f i : ℝ) : CircleFourier.Circle) =
        ∑ i, (f i : CircleFourier.Circle) :=
      map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ
    simp only [hcoe, CircleFourier.character_fintype_sum,
      productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord]
  rw [hchar, productObservable, productObservable, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [productProjection_smul]
  exact hvert i _ (productProjectionHom_mem_rank D R i s r z hz) _

variable [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem piNiltest_rank_vertical (T : ∀ i, (D i).Niltest w)
    (eta : ∀ i, L i →ₗ[ℚ] ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hvert : ∀ i z, z ∈ (R i).realSubgroup s r → ∀ x,
      (T i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
          (T i).observable x)
    (z : (pi D).RealGroup) (hz : z ∈ (piRank D R).realSubgroup s r)
    (x : (pi D).Space) :
    (piNiltest D T hp hι hT).observable (z • x) =
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) *
        (piNiltest D T hp hι hT).observable x :=
  productObservable_rank_vertical D R T eta hvert z hz x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NativeDegreeRankFamily

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s r : ℕ} {A : Type*} {p : ℝ} (W : NativeDegreeRankFamily s r A p)

noncomputable def fourPointFactors (out : Fin W.outputDim) (a : Fin 4 → A) (δ : ℤ) :
    Fin 4 → W.model.Niltest (fun _ : Unit => 1) :=
  ![(W.component out (a 0)).conjugate,
    (W.component out (a 1)).translate (fun _ => by decide) (fun _ => δ),
    W.component out (a 2),
    ((W.component out (a 3)).translate (fun _ => by decide) (fun _ => δ)).conjugate]

noncomputable def fourPointFrequencies : Fin 4 → (W.L →ₗ[ℚ] ℚ) :=
  ![-W.vertical.frequency, W.vertical.frequency, W.vertical.frequency, -W.vertical.frequency]

theorem fourPointFactors_complexity (hp : 0 ≤ p) (out : Fin W.outputDim)
    (a : Fin 4 → A) (δ : ℤ) (i : Fin 4) :
    (W.fourPointFactors out a δ i).ComplexityLE (p + 4) := by
  fin_cases i
  · exact W.component_complexity hp out (a 0)
  · exact W.component_complexity hp out (a 1)
  · exact W.component_complexity hp out (a 2)
  · exact W.component_complexity hp out (a 3)

theorem fourPointFactors_eval (out : Fin W.outputDim) (a : Fin 4 → A) (δ n : ℤ) :
    (∏ i, (W.fourPointFactors out a δ i).eval (fun _ => n)) =
      fourPointProduct (W.eval out (a 0)) (W.eval out (a 1))
        (W.eval out (a 2)) (W.eval out (a 3)) δ n := by
  have hshift : (fun _ : Unit => n) + (fun _ => δ) = (fun _ => n + δ) := rfl
  simp [fourPointFactors, Fin.prod_univ_succ, fourPointProduct, component_eval, hshift, mul_assoc]

theorem fourPointFactors_vertical (out : Fin W.outputDim) (a : Fin 4 → A) (δ : ℤ)
    (i : Fin 4) (z : W.model.RealGroup) (hz : z ∈ W.rank.realSubgroup s r)
    (x : W.model.Space) :
    (W.fourPointFactors out a δ i).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (W.fourPointFrequencies i) z.coord : ℝ) : CircleFourier.Circle) *
          (W.fourPointFactors out a δ i).observable x := by
  have h := W.vertical.vertical out z hz x
  have hn : star (W.vertical.observable out (z • x)) =
      CircleFourier.character
        ((realifyFunctional (-W.vertical.frequency) z.coord : ℝ) : CircleFourier.Circle) *
          star (W.vertical.observable out x) := by
    rw [h, star_mul, realifyFunctional_neg, AddCircle.coe_neg, CircleFourier.character_neg]
    exact mul_comm _ _
  fin_cases i
  · exact hn
  · exact h
  · exact h
  · exact hn

variable [TopologicalSpace (ℝ ⊗[ℚ] (Fin 4 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 4 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 4 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 4 → W.L))]

noncomputable def fourPointNiltest (hp : 0 ≤ p) (out : Fin W.outputDim)
    (a : Fin 4 → A) (δ : ℤ) :
    (pi (fun _ : Fin 4 => W.model)).Niltest (fun _ : Unit => 1) :=
  piNiltest (fun _ : Fin 4 => W.model) (W.fourPointFactors out a δ)
    (by linarith) (by simpa using hp) (W.fourPointFactors_complexity hp out a δ)

theorem fourPointNiltest_complexity (hp : 0 ≤ p) (out : Fin W.outputDim)
    (a : Fin 4 → A) (δ : ℤ) :
    (W.fourPointNiltest hp out a δ).ComplexityLE (productNiltestBudget (p + 4)) :=
  piNiltest_complexity (fun _ : Fin 4 => W.model) (W.fourPointFactors out a δ)
    (by linarith) (by simpa using hp) (W.fourPointFactors_complexity hp out a δ)

theorem fourPointNiltest_eval (hp : 0 ≤ p) (out : Fin W.outputDim)
    (a : Fin 4 → A) (δ n : ℤ) :
    (W.fourPointNiltest hp out a δ).eval (fun _ => n) =
      fourPointProduct (W.eval out (a 0)) (W.eval out (a 1))
        (W.eval out (a 2)) (W.eval out (a 3)) δ n := by
  rw [fourPointNiltest, piNiltest_eval]
  exact W.fourPointFactors_eval out a δ n

theorem fourPointNiltest_vertical (hp : 0 ≤ p) (out : Fin W.outputDim)
    (a : Fin 4 → A) (δ : ℤ) (z : (pi (fun _ : Fin 4 => W.model)).RealGroup)
    (hz : z ∈ (piRank (fun _ : Fin 4 => W.model) (fun _ => W.rank)).realSubgroup s r)
    (x : (pi (fun _ : Fin 4 => W.model)).Space) :
    (W.fourPointNiltest hp out a δ).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency W.fourPointFrequencies) z.coord : ℝ) : CircleFourier.Circle) *
          (W.fourPointNiltest hp out a δ).observable x :=
  piNiltest_rank_vertical (fun _ : Fin 4 => W.model) (fun _ => W.rank)
    (W.fourPointFactors out a δ) W.fourPointFrequencies
    (by linarith) (by simpa using hp) (W.fourPointFactors_complexity hp out a δ)
    (W.fourPointFactors_vertical out a δ) z hz x

end Erdos3.NativeDegreeRankFamily

end

section

namespace Erdos3.NativeDegreeRankFamily

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {κ A : Type*} {s r : ℕ} {p : ℝ} (W : NativeDegreeRankFamily s r A p)
  (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
  (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))

noncomputable def horizontalCoefficient (α : Unit →₀ ℕ) (a : A) :
    ℝ ⊗[ℚ] W.rank.filtration.HigherHorizontal (Finsupp.weight (fun _ : Unit => 1) α) :=
  Multiplicative.toAdd (W.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ => 1) α
    (W.rank.orbitEquiv (fun _ => 1) (W.orbit a)))

theorem fourPointFactors_orbit (out : Fin W.outputDim) (a : Fin 4 → A) (δ : ℤ) (k : Fin 4) :
    (W.fourPointFactors out a δ k).orbit =
      ![W.orbit (a 0), (W.orbit (a 1)).translate (fun _ => Nat.zero_lt_one) (fun _ => δ),
        W.orbit (a 2), (W.orbit (a 3)).translate (fun _ => Nat.zero_lt_one) (fun _ => δ)] k := by
  fin_cases k <;> rfl

theorem fourPoint_horizontalCoefficient (out : Fin W.outputDim) (a : Fin 4 → A)
    (δ : ℤ) (α : Unit →₀ ℕ) (k : Fin 4) :
    Multiplicative.toAdd (W.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ => 1) α
      (W.rank.orbitEquiv (fun _ => 1) (W.fourPointFactors out a δ k).orbit)) =
        W.horizontalCoefficient hs c τ hG α (a k) := by
  rw [W.fourPointFactors_orbit]
  fin_cases k
  · rfl
  · have h := congrArg
      (fun g : W.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) =>
        W.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ => 1) α g)
      (W.rank.orbitEquiv_translate (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one)
        (W.orbit (a 1)) (fun _ => δ))
    exact congrArg Multiplicative.toAdd (h.trans
      (W.rank.filtration.nativeHorizontalCoefficientHom_translate hs c τ hG
        (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) α
        (W.rank.orbitEquiv (fun _ => 1) (W.orbit (a 1))) (fun _ => δ)))
  · rfl
  · have h := congrArg
      (fun g : W.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) =>
        W.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ => 1) α g)
      (W.rank.orbitEquiv_translate (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one)
        (W.orbit (a 3)) (fun _ => δ))
    exact congrArg Multiplicative.toAdd (h.trans
      (W.rank.filtration.nativeHorizontalCoefficientHom_translate hs c τ hG
        (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) α
        (W.rank.orbitEquiv (fun _ => 1) (W.orbit (a 3))) (fun _ => δ)))

end Erdos3.NativeDegreeRankFamily

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

def rankQuadrupleParameters {N : ℕ} (t : ZMod N × ZMod N × ZMod N) : Fin 4 → ZMod N :=
  ![t.2.1, t.2.1 - t.1, t.2.2, t.2.2 - t.1]

namespace NativeRankInterval

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q)

noncomputable def productModels (i : Fin I.expansion.count) : ∀ k : Option (Fin 4),
    RationalFilteredNilmanifold (optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) s
      (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) k) :=
  optionFactors ((I.expansion.model i).raiseStep (Nat.sub_le s 1)) (fun _ : Fin 4 => W.model)

noncomputable def productRanks (i : Fin I.expansion.count)
    (R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r) :
    ∀ k, (I.productModels i k).DegreeRankStructure r
  | none => R₀
  | some _ => W.rank

noncomputable def productTests (i : Fin I.expansion.count) :
    ∀ k, (I.productModels i k).Niltest (fun _ : Unit => 1)
  | none => (I.expansion.test i).raiseStep (Nat.sub_le s 1)
  | some k => W.fourPointFactors out (rankQuadrupleParameters t) (cyclicBranchOffset t.1 branch) k

noncomputable def productFrequencies (i : Fin I.expansion.count) :
    ∀ k, optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => W.fourPointFrequencies k

theorem productTests_eval (i : Fin I.expansion.count) (n : ℤ) :
    (∏ k, (I.productTests i k).eval (fun _ => n)) =
      fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
        (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n *
          ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).eval (fun _ => n) := by
  rw [Fintype.prod_option]
  change ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).eval (fun _ => n) *
    (∏ k, (W.fourPointFactors out (rankQuadrupleParameters t)
      (cyclicBranchOffset t.1 branch) k).eval (fun _ => n)) = _
  rw [W.fourPointFactors_eval]
  exact mul_comm _ _

theorem productTests_vertical (hs : 1 ≤ s) (i : Fin I.expansion.count)
    (R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r)
    (k : Option (Fin 4)) (z : (I.productModels i k).RealGroup)
    (hz : z ∈ (I.productRanks i R₀ k).realSubgroup s r) (x : (I.productModels i k).Space) :
    (I.productTests i k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (I.productFrequencies i k) z.coord : ℝ) : CircleFourier.Circle) *
          (I.productTests i k).observable x := by
  cases k with
  | none => exact (I.expansion.test i).raiseStep_rank_vertical (by omega) R₀ z hz x
  | some k =>
    exact W.fourPointFactors_vertical out (rankQuadrupleParameters t)
      (cyclicBranchOffset t.1 branch) k z hz x

end NativeRankInterval

end Erdos3

end

section

namespace Erdos3

def rankCoordinateTuple {N : ℕ} {ι : Type*} (β : ZMod N → ι → ℝ)
    (t : ZMod N × ZMod N × ZMod N) : (Σ _ : Fin 4, ι) → ℝ :=
  fun j => β (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1)) j.2

theorem rankCoordinateTuple_first12 {N : ℕ} {ι : Type*} (β : ZMod N → ι → ℝ)
    (a b h : ZMod N) (i : ι) : rankCoordinateTuple β (b - h, b, a) ⟨0, i⟩ = β h i := by
  simp [rankCoordinateTuple, rankQuadrupleParameters]

theorem rankCoordinateTuple_first13 {N : ℕ} {ι : Type*} (β : ZMod N → ι → ℝ)
    (c d h : ZMod N) (i : ι) :
    rankCoordinateTuple β (c - d, h + (c - d), c) ⟨0, i⟩ = β h i := by
  simp [rankCoordinateTuple, rankQuadrupleParameters]

theorem rankCoordinateTuple_fixed12 {N : ℕ} {ι : Type*} (β : ZMod N → ι → ℝ)
    (a b h h₀ : ZMod N) (j : Σ _ : ({1, 2} : Finset (Fin 4)), ι) :
    rankCoordinateTuple β (b - h, b, a) ⟨j.1, j.2⟩ =
      rankCoordinateTuple β (b - h₀, b, a) ⟨j.1, j.2⟩ := by
  have hj := j.1.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with hj | hj <;> simp [rankCoordinateTuple, rankQuadrupleParameters, hj]

theorem rankCoordinateTuple_fixed13 {N : ℕ} {ι : Type*} (β : ZMod N → ι → ℝ)
    (c d h h₀ : ZMod N) (j : Σ _ : ({1, 3} : Finset (Fin 4)), ι) :
    rankCoordinateTuple β (c - d, h + (c - d), c) ⟨j.1, j.2⟩ =
      rankCoordinateTuple β (c - d, h₀ + (c - d), c) ⟨j.1, j.2⟩ := by
  have hj := j.1.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with hj | hj <;> simp [rankCoordinateTuple, rankQuadrupleParameters, hj]

theorem card_selected_four_le {ι : Type*} [Fintype ι] (K : Finset (Fin 4)) :
    Fintype.card (Σ _ : K, ι) ≤ Fintype.card (Σ _ : Fin 4, ι) := by
  let f : (Σ _ : K, ι) → (Σ _ : Fin 4, ι) := fun j => ⟨j.1, j.2⟩
  apply Fintype.card_le_of_injective f
  intro x y h
  exact Sigma.ext (Subtype.ext (congrArg Sigma.fst h))
    (heq_of_eq (congrArg (fun z : Σ _ : Fin 4, ι => z.2) h))

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_rank_interval_product (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool},
      0 ≤ p → b ≤ p → (I : NativeRankInterval W out H t branch p p) →
      ∃ i : Fin I.expansion.count,
        ∃ R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r,
          R₀.ComplexityLE ((p + C) ^ C) ∧ R₀.realSubgroup s r = ⊥ ∧
          letI : FiniteDimensional ℚ
              (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) :=
            (productFinBasis (I.productModels i)).finiteDimensional_of_finite
          letI := moduleTopology ℝ (ℝ ⊗[ℚ]
            (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
          letI : IsTopologicalAddGroup (ℝ ⊗[ℚ]
              (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
            IsModuleTopology.isTopologicalAddGroup ℝ _
          letI : T2Space (ℝ ⊗[ℚ]
              (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
            realification_moduleTopology_t2 (productFinBasis (I.productModels i))
          ∃ T : (pi (I.productModels i)).Niltest (fun _ : Unit => 1),
            T.ComplexityLE ((p + C) ^ C) ∧
            (piRank (I.productModels i) (I.productRanks i R₀)).ComplexityLE ((p + C) ^ C) ∧
            T.orbit = NilpotentLieFiltration.piRealOrbit (fun k => (I.productModels i k).filtration)
              (fun k => (I.productTests i k).orbit) ∧
            (∀ n, T.eval (fun _ => n) =
              fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
                (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n *
                  ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).eval (fun _ => n)) ∧
            (∀ z ∈ (piRank (I.productModels i) (I.productRanks i R₀)).realSubgroup s r, ∀ x,
              T.observable (z • x) = CircleFourier.character
                ((realifyFunctional (piFrequency (I.productFrequencies i)) z.coord : ℝ) :
                  CircleFourier.Circle) * T.observable x) ∧
            Real.exp (-(2 * p)) ≤
              ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (I.start : ℤ)) (fun _ => I.length), T.eval x‖ := by
  obtain ⟨c, _, hlower⟩ := exists_rank_interval_raised_lower_term s hs
  obtain ⟨C, hC, hbudget⟩ := exists_rank_interval_product_budget c
  refine ⟨C, hC, ?_⟩
  intro r N _ b p W out H t branch hp hbp I
  obtain ⟨i, R₀, hR₀, hzero, hT₀, hcorr⟩ := hlower I
  let u := rankIntervalInputBudget c p
  obtain ⟨hu5, hup, huraise, hurank⟩ := rankIntervalInputBudget_bounds c hp
  have hu : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 5).trans hu5
  have hub : u ≤ productNiltestBudget u := by
    have hg := productNiltestBudget_geometry hu
    nlinarith [sq_nonneg u]
  have hcost : productNiltestBudget u ≤ (p + C) ^ C := hbudget p hp
  have hsmall : u ≤ (p + C) ^ C := hub.trans hcost
  have hb : 0 ≤ b := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hbu : b ≤ u := hbp.trans (by linarith)
  have hcard : (Fintype.card (Option (Fin 4)) : ℝ) ≤ u := by
    simpa using hu5
  have htests : ∀ k, (I.productTests i k).ComplexityLE u := by
    intro k
    cases k with
    | none => exact hT₀.mono huraise
    | some k => exact (W.fourPointFactors_complexity hb out (rankQuadrupleParameters t)
        (cyclicBranchOffset t.1 branch) k).mono (by linarith)
  have hranks : ∀ k, (I.productRanks i R₀ k).ComplexityLE u := by
    intro k
    cases k with
    | none => exact hR₀.mono R₀ hurank
    | some _ => exact W.complexity.mono W.rank hbu
  refine ⟨i, R₀, hR₀.mono R₀ (hurank.trans hsmall), hzero, ?_⟩
  let : FiniteDimensional ℚ
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) :=
    (productFinBasis (I.productModels i)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ]
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
    realification_moduleTopology_t2 (productFinBasis (I.productModels i))
  let T := piNiltest (I.productModels i) (I.productTests i) hu hcard htests
  have heval (n : ℤ) : T.eval (fun _ => n) =
      fourPointProduct (W.eval out t.2.1) (W.eval out (t.2.1 - t.1))
        (W.eval out t.2.2) (W.eval out (t.2.2 - t.1)) (cyclicBranchOffset t.1 branch) n *
          ((I.expansion.test i).raiseStep (Nat.sub_le s 1)).eval (fun _ => n) :=
    (piNiltest_eval (I.productModels i) (I.productTests i) hu hcard htests _).trans
      (I.productTests_eval i n)
  refine ⟨T, (piNiltest_complexity _ _ hu hcard htests).mono hcost,
    (piRank_complexity _ _ hu hcard hranks).mono (piRank (I.productModels i) (I.productRanks i R₀))
      ((productNiltestBudget_geometry hu).trans hcost), rfl, heval, ?_, ?_⟩
  · exact piNiltest_rank_vertical _ _ _ _ hu hcard htests (I.productTests_vertical hs i R₀)
  · rw [unitIntervalBox_expect]
    simpa only [heval, two_mul] using hcorr

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

noncomputable def productOrbit :
    (pi (I.productModels i)).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
  NilpotentLieFiltration.piRealOrbit (fun k => (I.productModels i k).filtration)
    (fun k => (I.productTests i k).orbit)

noncomputable def productSymbol {κ : Type*}
    (e : Basis κ ℚ (∀ k : Option (Fin 4),
      optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) (ω : κ → ℕ)
    (hF : ∀ j, (pi (I.productModels i)).filtration.layer j =
      Submodule.span ℚ (e '' {a | j ≤ ω a})) :
    (pi (I.productModels i)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1) :=
  (pi (I.productModels i)).filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)
    ⟨⟨(I.productOrbit i).log, (I.productOrbit i).property⟩⟩

variable [TopologicalSpace (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))]
  [T2Space (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))]

theorem productSymbol_eq {κ : Type*}
    (e : Basis κ ℚ (∀ k : Option (Fin 4),
      optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) (ω : κ → ℕ)
    (hF : ∀ j, (pi (I.productModels i)).filtration.layer j =
      Submodule.span ℚ (e '' {a | j ≤ ω a}))
    (T : (pi (I.productModels i)).Niltest (fun _ : Unit => 1)) (hT : T.orbit = I.productOrbit i) :
    T.symbol e ω hF = I.productSymbol i e ω hF := by
  unfold RationalFilteredNilmanifold.Niltest.symbol productSymbol
  apply congrArg ((pi (I.productModels i)).filtration.realPolynomialSymbolHom e ω hF (fun _ => 1))
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact congrArg (fun o : (pi (I.productModels i)).filtration.realification.PolynomialOrbit
    (fun _ : Unit => 1) => o.log) hT

end Erdos3.NativeRankInterval

end

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

def rankProjection :
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) →ₗ⁅ℚ⁆
      (Fin 4 → W.L) :=
  liePiMap (fun k : Fin 4 => liePiEval (R := ℚ)
    (M := optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L))
    (some ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)))

theorem rankProjection_frequency
    (x : ∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) :
    piFrequency (I.productFrequencies i) x =
      W.vertical.frequency (I.rankProjection i x 0) + W.vertical.frequency (I.rankProjection i x 1) -
        W.vertical.frequency (I.rankProjection i x 2) - W.vertical.frequency (I.rankProjection i x 3) := by
  rw [piFrequency_apply, Fintype.sum_option]
  simp only [Fin.sum_univ_succ]
  change 0 + (-W.vertical.frequency (x (some 0)) +
    (W.vertical.frequency (x (some 1)) + (W.vertical.frequency (x (some 2)) +
      (-W.vertical.frequency (x (some 3)) + 0)))) =
    W.vertical.frequency (x (some 1)) + W.vertical.frequency (x (some 2)) -
      W.vertical.frequency (x (some 0)) - W.vertical.frequency (x (some 3))
  ring

theorem rankProjection_mem_layer (d : ℕ)
    (x : ∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)
    (hx : x ∈ (pi (I.productModels i)).filtration.layer d) (k : Fin 4) :
    I.rankProjection i x k ∈ W.rank.filtration.layer d 1 := by
  have h := (NilpotentLieFiltration.mem_pi_layer (fun j => (I.productModels i j).filtration) d x).mp hx
    (some ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))
  change I.rankProjection i x k ∈ W.model.filtration.layer d at h
  rw [← W.rank.associated] at h
  change I.rankProjection i x k ∈ W.rank.filtration.layer d 0 at h
  rwa [W.rank.filtration.rank_zero_eq_one] at h

theorem rankProjection_mem_refiltered
    (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded) (d : ℕ)
    (x : ∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)
    (hx : x ∈ (pi (I.productModels i)).filtration.gradedRefiltrationLayer U d) (k : Fin 4) :
    I.rankProjection i x k ∈ W.rank.filtration.layer d 1 :=
  I.rankProjection_mem_layer i d x
    ((pi (I.productModels i)).filtration.gradedRefiltrationLayer_le U d hx) k

end Erdos3.NativeRankInterval

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_rank_interval_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool},
      0 ≤ p → b ≤ p → (I : NativeRankInterval W out H t branch p p) →
      Real.exp ((p + C) ^ C) ≤ (I.length : ℝ) →
      ∃ i : Fin I.expansion.count,
        ∃ R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r,
          R₀.ComplexityLE ((p + C) ^ C) ∧ R₀.realSubgroup s r = ⊥ ∧
          ∃ F : (piRank (I.productModels i) (I.productRanks i R₀)).AdaptedData,
            F.rank.ComplexityLE ((p + C) ^ C) ∧
            (∀ j k, rationalLogHeight ((pi (I.productModels i)).basis.repr (F.basis j) k) ≤
              (p + C) ^ C) ∧
            (∀ k j, rationalLogHeight (F.basis.repr ((pi (I.productModels i)).basis k) j) ≤
              (p + C) ^ C) ∧
            F.rank.ControlledRankBracketFactorization F.weight F.layers
              (piFrequency (I.productFrequencies i)) (fun _ : Unit => (I.length : ℝ))
              (I.productSymbol i F.basis F.weight F.layers) ((p + C) ^ C) := by
  obtain ⟨a, _, hproduct⟩ := exists_rank_interval_product s hs
  obtain ⟨c, _, hfactor⟩ := exists_rank_unadapted_factorization s hs
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C a) ^ a + 2 * X + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p W out H t branch hp hbp I hlarge
  let u := (p + a) ^ a + 2 * p + 1
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hQu : (p + a) ^ a ≤ u := by dsimp [u]; linarith
  have h2pu : 2 * p ≤ u := by dsimp [u]; linarith
  have hone : 1 ≤ u := by dsimp [u]; linarith
  have hsum : u + (u + c) ^ c ≤ (p + C) ^ C := by
    simpa [U, X, u, Polynomial.eval₂_pow] using hbudget p hp
  have hfactor0 : 0 ≤ (u + c) ^ c := by positivity
  have huC : u ≤ (p + C) ^ C := by linarith
  have hfactorC : (u + c) ^ c ≤ (p + C) ^ C := by linarith
  obtain ⟨i, R₀, hR₀, hzero, htest⟩ := hproduct hp hbp I
  let : FiniteDimensional ℚ
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k) :=
    (productFinBasis (I.productModels i)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ]
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :=
    realification_moduleTopology_t2 (productFinBasis (I.productModels i))
  obtain ⟨T, hT, hR, horbit, _, hvert, hbias⟩ := htest
  have hbiasu : Real.exp (-u) ≤
      ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (I.start : ℤ)) (fun _ => I.length), T.eval x‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg h2pu)).trans hbias
  obtain ⟨F, hFR, hforward, hback, hF⟩ := hfactor (pi (I.productModels i))
    (piRank (I.productModels i) (I.productRanks i R₀)) u hu (by simpa using hone)
    (hR.mono _ hQu) T (hT.mono hQu) (piFrequency (I.productFrequencies i)) hvert
    (fun _ : Unit => (I.start : ℤ)) (fun _ => I.length) (fun _ => I.length_pos)
    (fun _ => (Real.exp_le_exp.mpr hfactorC).trans hlarge) hbiasu
  have hsymbol := I.productSymbol_eq i F.basis F.weight F.layers T horbit
  rw [hsymbol] at hF
  refine ⟨i, R₀, hR₀.mono R₀ (hQu.trans huC), hzero, F, hFR.mono F.rank hfactorC,
    (fun j k => (hforward j k).trans hfactorC),
    (fun k j => (hback k j).trans hfactorC), ?_⟩
  exact DegreeRankStructure.ControlledRankBracketFactorization.mono F.rank F.weight F.layers
    hF hfactorC (fun _ => by exact_mod_cast I.length_pos)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankProductOrbitCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

theorem rankProjection_coefficient (α : Unit →₀ ℕ) (k : Fin 4) :
    (LinearMap.proj k).baseChange ℝ
        ((I.rankProjection i).toLinearMap.baseChange ℝ (coefficients (I.productOrbit i).log α)) =
      coefficients ((W.fourPointFactors out (rankQuadrupleParameters t)
        (cyclicBranchOffset t.1 branch) ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)).orbit).log α := by
  change realificationLieHom (liePiEval k)
    (realificationLieHom (I.rankProjection i) (coefficients (I.productOrbit i).log α)) = _
  have h := realification_liePiEval_liePiMap (M := fun _ : Fin 4 => W.L)
    (fun j : Fin 4 => (liePiEval (some ((![1, 2, 0, 3] : Fin 4 → Fin 4) j)) :
      (∀ a : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) a) →ₗ⁅ℚ⁆ W.L))
    (coefficients (I.productOrbit i).log α) k
  apply h.trans
  exact NilpotentLieFiltration.piRealOrbit_coefficient
    (fun j => (I.productModels i j).filtration) (fun j => (I.productTests i j).orbit)
    α (some ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))

theorem rankProjection_component_log (k : Fin 4) :
    VectorPolynomial.map
        ((realificationLieHom ((liePiEval k).comp (I.rankProjection i))).toLinearMap.restrictScalars ℚ)
        (I.productOrbit i).log =
      (W.fourPointFactors out (rankQuadrupleParameters t) (cyclicBranchOffset t.1 branch)
        ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)).orbit.log := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  change ((LinearMap.proj k).comp (I.rankProjection i).toLinearMap).baseChange ℝ
    (coefficients (I.productOrbit i).log α) = _
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  exact I.rankProjection_coefficient i α k

end Erdos3.NativeRankInterval

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankSparseFamilies
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_rank_sparse_family
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}
    (S : Finset (ZMod N)) (h₀ : ZMod N) (hh₀ : h₀ ∈ S)
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (v : κ → Fin 4 → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = J)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l) (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p) (hfour : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ p)
    (hcols : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (2 * (p + ((p + 2) ^ 3 + (p + 2) ^ 36))) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (β : ZMod N → ι → ℝ) (a b c d : ZMod N) (M : ℝ),
        2 * M ≤ Real.exp p →
        (∀ h ∈ S, ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
          ‖E‖ ≤ M / monomialScale T α ∧ Q ∈ realDenominatorGrid l ∧
          rankCoordinateTuple β (b - h, b, a) - E - Q ∈ realFourCoordinateSpan J) →
        (∀ h ∈ S, ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
          ‖E‖ ≤ M / monomialScale T α ∧ Q ∈ realDenominatorGrid l ∧
          rankCoordinateTuple β (c - d, h + (c - d), c) - E - Q ∈ realFourCoordinateSpan J) →
        ∀ h ∈ S, ∃ e₁₂ q₁₂ e₁₃ q₁₃ : ι → ℝ,
          ‖e₁₂‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) / monomialScale T α ∧
          ‖e₁₃‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) / monomialScale T α ∧
          q₁₂ ∈ realDenominatorGrid m ∧ q₁₃ ∈ realDenominatorGrid m ∧
          β h - β h₀ - e₁₂ - q₁₂ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 2}) ∧
          β h - β h₀ - e₁₃ - q₁₃ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 3}) := by
  have hselected (K : Finset (Fin 4)) : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (card_selected_four_le K)).trans hfour
  obtain ⟨m₁₂, hm₁₂, hmp₁₂, hlm₁₂, hsolve₁₂⟩ :=
    exists_anchored_sparse_family (η := S) J {1, 2} v hv hH hl hvH hp hfour
      (hselected _) hcols hHp hlp T hT
  obtain ⟨m₁₃, hm₁₃, hmp₁₃, _, hsolve₁₃⟩ :=
    exists_anchored_sparse_family (η := S) J {1, 3} v hv hH hl hvH hp hfour
      (hselected _) hcols hHp hlp T hT
  refine ⟨m₁₂ * m₁₃, Nat.mul_pos hm₁₂ hm₁₃, ?_,
    hlm₁₂.trans (dvd_mul_right m₁₂ m₁₃), ?_⟩
  · rw [Nat.cast_mul]
    calc
      (m₁₂ : ℝ) * m₁₃ ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) *
          Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) :=
        mul_le_mul hmp₁₂ hmp₁₃ (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro α hα β a b c d M hM hcorrect₁₂ hcorrect₁₃ h hh
    obtain ⟨e₁₂, q₁₂, he₁₂, hq₁₂, hrem₁₂⟩ := hsolve₁₂ α hα
      (fun h : S => rankCoordinateTuple β (b - h, b, a)) (fun h : S => β h)
      ⟨h₀, hh₀⟩ M hM (fun h i => rankCoordinateTuple_first12 β a b h i)
      (fun h j => rankCoordinateTuple_fixed12 β a b h h₀ j)
      (fun h => hcorrect₁₂ h h.property) ⟨h, hh⟩
    obtain ⟨e₁₃, q₁₃, he₁₃, hq₁₃, hrem₁₃⟩ := hsolve₁₃ α hα
      (fun h : S => rankCoordinateTuple β (c - d, h + (c - d), c)) (fun h : S => β h)
      ⟨h₀, hh₀⟩ M hM (fun h i => rankCoordinateTuple_first13 β c d h i)
      (fun h j => rankCoordinateTuple_fixed13 β c d h h₀ j)
      (fun h => hcorrect₁₃ h h.property) ⟨h, hh⟩
    exact ⟨e₁₂, q₁₂, e₁₃, q₁₃, he₁₂, he₁₃,
      realDenominatorGrid_subset_of_dvd hm₁₂ (dvd_mul_right m₁₂ m₁₃) hq₁₂,
      realDenominatorGrid_subset_of_dvd hm₁₃ (dvd_mul_left m₁₃ m₁₂) hq₁₃, hrem₁₂, hrem₁₃⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitProductOrbitFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct BigOperators

theorem piRealOrbit_normalized {ι σ : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}
    (g : ∀ i, (F i).realification.PolynomialOrbit w)
    (hg : ∀ i, (F i).realification.polynomialOrbitEval w 0 (g i) = 1) :
    (pi F).realification.polynomialOrbitEval w 0 (piRealOrbit F g) = 1 := by
  classical
  apply (realBCHPiEquiv F).injective
  funext i
  change NilpotentLieBCHGroup.realificationMap
    (hnil := (pi F).lowerCentralSeries_eq_bot) (hM := (F i).lowerCentralSeries_eq_bot)
    (liePiEval i) ((pi F).realification.polynomialOrbitEval w 0 (piRealOrbit F g)) = _
  rw [piRealOrbit_eval, hg]
  simp only [map_one, Pi.one_apply]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

variable {ι σ τ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s r : ℕ} {d : ι → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  {I : ι → Type*} [∀ i, Fintype (I i)] {w : σ → ℕ}
  (K : ∀ i, I i → (D i).Niltest w)

omit [Nonempty ι] [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))] in
theorem productObservable_unit
    (hunit : ∀ i x, ∑ j, ‖(K i j).observable x‖ ^ 2 = 1) (x : (pi D).Space) :
    ∑ j : ∀ i, I i, ‖productObservable D (fun i => K i (j i)) x‖ ^ 2 = 1 := by
  classical
  simp only [productObservable, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ i, ∑ j, ‖(K i j).observable (productProjection D i x)‖ ^ 2 :=
      (Fintype.prod_sum (fun i j => ‖(K i j).observable (productProjection D i x)‖ ^ 2)).symm
    _ = ∏ _i : ι, (1 : ℝ) := Finset.prod_congr rfl (fun i _ => hunit i (productProjection D i x))
    _ = 1 := by simp only [Finset.prod_const_one]

theorem exists_normalized_product_unit_family
    (R : ∀ i, (D i).DegreeRankStructure r) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hR : ∀ i, (R i).ComplexityLE p)
    (hKn : ∀ i j, (K i j).normBound ≤ 1)
    (hKc : ∀ i j, (K i j).ComplexityLE p)
    (hKu : ∀ i x, ∑ j, ‖(K i j).observable x‖ ^ 2 = 1)
    (a : τ → ∀ i, (D i).filtration.realification.PolynomialOrbit w)
    (ha0 : ∀ t i, (D i).filtration.realification.polynomialOrbitEval w 0 (a t i) = 1) :
    (piRank D R).ComplexityLE (productNiltestBudget p) ∧
    ∃ U : (∀ i, I i) → (pi D).Niltest w,
      (∀ j, (U j).normBound = 1) ∧
      (∀ j, (U j).ComplexityLE (productNiltestBudget p)) ∧
      (∀ x, ∑ j, ‖(U j).observable x‖ ^ 2 = 1) ∧
      (∀ t, (pi D).filtration.realification.polynomialOrbitEval w 0
        (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (a t)) = 1) ∧
      ∀ t j x, ((U j).withOrbit
        (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (a t))).eval x =
          ∏ i, ((K i (j i)).withOrbit (a t i)).eval x := by
  classical
  refine ⟨(piRank_complexity D R hp hι hR).mono _ (productNiltestBudget_geometry hp),
    (fun j => unitBoundedPiNiltest D (fun i => K i (j i)) hp hι
      (fun i => hKc i (j i)) (fun i => hKn i (j i))),
    (fun _ => rfl), (fun j => unitBoundedPiNiltest_complexity D _ hp hι _ _),
    (fun x => productObservable_unit D K hKu x),
    (fun t => NilpotentLieFiltration.piRealOrbit_normalized _ _ (ha0 t)), ?_⟩
  intro t j x
  change (∏ i, (K i (j i)).observable (productProjection D i
    (QuotientGroup.mk ((pi D).filtration.realification.polynomialOrbitEval w x
      (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (a t)))))) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [productProjection_mk]
  exact congrArg (fun g : (D i).RealGroup => (K i (j i)).observable (QuotientGroup.mk g))
    (NilpotentLieFiltration.piRealOrbit_eval (fun i => (D i).filtration) (a t) x i)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

