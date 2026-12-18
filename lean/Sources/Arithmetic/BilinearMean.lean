import AstraGPRestriction

/-! Normalized bilinear Cauchy-Schwarz with genuine arithmetic pair deletion.
All finite supports, including the empty support, are allowed. -/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP

variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J L d A : ℕ}
variable {P : ℕ} {n m : ℕ} {R : ℝ}

def amp (R : ℝ) (U : Finset ι) (l : ℤ) (n : ℕ)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (a : Vector ι) (B : List (Vector ι))
    (w : Vector ι → ℤ → ℂ) (f : ZMod P → ℂ) :=
  (U.card:ℝ)/R * ‖𝔼 x ∈ square l n, β x * (𝔼 i ∈ U, α i * oneSide a B w f x i)‖

theorem amp_cs (R : ℝ) (U : Finset ι) (l : ℤ) (hn : 0 < n)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (hα : ∀ i ∈ U, ‖α i‖ ≤ 1)
    (hβ : ∀ x ∈ square l n, ‖β x‖ ≤ 1)
    (a : Vector ι) (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ) (f : ZMod P → ℂ) :
    amp R U l n α β a B w f ^ 2 ≤
      proportion (U ×ˢ U) R * (𝔼 z ∈ U ×ˢ U, corr l n a B w f z) := by
  have h := bilinear_cs _ U (square_nonempty l hn) β α (oneSide a B w f) hβ hα
  rw [amp,mul_pow,div_pow,proportion,card_product,Nat.cast_mul,← sq,expect_product]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem Geometry.loss (g : Geometry U a B q J L d)
    (hA : 0 < A) (hR : 0 < R) (hu : (U.card:ℝ) ≤ R) :
    proportion ((U ×ˢ U) \ goodPairs U a B A) R ≤ badRows J A L B.length / R := by
  unfold proportion
  refine (div_le_div_of_nonneg_right
    ((g.bad hA).trans (mul_le_mul_of_nonneg_left hu (rows_nonneg _ _ _ _))) (sq_nonneg _)).trans ?_
  exact le_of_eq (by rw [sq,mul_div_mul_right _ _ hR.ne'])

def costError (n m H J A L b : ℕ) (R : ℝ) :=
  totalError n m H J (2*b+1) + 2^((2*b+1)+2)*(badRows J A L b/R)

theorem costError_nonneg (n m H J A L b : ℕ) (hR : 0 < R) :
    0 ≤ costError n m H J A L b R :=
  add_nonneg (shift_nonneg _ _ _ _ _) (mul_nonneg (by positivity)
    (div_nonneg (rows_nonneg _ _ _ _) hR.le))

theorem Geometry.amp_mixed [NeZero P] (g : Geometry U a B q J L d)
    (l : ℤ) (H : ℕ) (hm : J ≤ m) (hmn : m ≤ n) (hn : 0 < n) (hP : 2*J*n ≤ P)
    (hA : 0 < A) (hR : 0 < R) (hu : (U.card:ℝ) ≤ R)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (hα : ∀ i ∈ U, ‖α i‖ ≤ 1)
    (hβ : ∀ x ∈ square l n, ‖β x‖ ≤ 1)
    (w : Vector ι → ℤ → ℂ) (hw : ∀ b ∈ B, OneBound (w b))
    (f : ZMod P → ℂ) (hf : OneBound f) :
    (amp R U l n α β a B w f ^ 2)^ (2^((2*B.length+1)+2)) ≤
      pairLimit P J L A n m * (proportion (goodPairs U a B A) R *
        (𝔼 z ∈ goodPairs U a B A, mixedPair H a B f z)) +
          costError n m H J A L B.length R := by
  let T := goodPairs U a B A
  let s := 2*B.length+1
  have h := amp_cs R U l hn α β hα hβ a B w f
  have ht := good_sub U a B A
  have h1 := fun z (_ : z ∈ U ×ˢ U) => corr_le a B w f hw hf l hn z
  have h0 := (h.trans (trivial_proportion _ R _ h1)).trans
    (proportion_le (Subset.refl _) hR hu)
  have hl := h.trans ((restrict_proportion ht R _ h1).trans
    (add_le_add_right (g.loss hA hR hu) _))
  have hx := weighted_pow (sq_nonneg _) h0 (expect_nonneg (fun _ _ => norm_nonneg _))
    (proportion_nonneg _ _) (proportion_le ht hR hu)
    (div_nonneg (rows_nonneg _ _ _ _) hR.le) hl (s+2)
  refine hx.trans ?_
  unfold costError
  rw [← add_assoc]
  apply add_le_add_left
  by_cases hT : T.Nonempty
  · have hm' := mul_le_mul_of_nonneg_left
      (g.mean_mixed l H hm hmn hP w hw f hf hT) (proportion_nonneg T R)
    rw [mul_add,mul_left_comm (proportion T R)] at hm'
    refine hm'.trans (add_le_add_right ?_ _)
    exact mul_le_of_le_one_left (shift_nonneg _ _ _ _ _) (proportion_le ht hR hu)
  · have he : proportion (goodPairs U a B A) R = 0 := by
      change proportion T R = 0
      rw [not_nonempty_iff_eq_empty.mp hT,proportion,card_empty,Nat.cast_zero,zero_div]
    rw [he,zero_mul,zero_mul,mul_zero,zero_add]
    exact shift_nonneg _ _ _ _ _

end AstraMean.GP
#check AstraMean.GP.Geometry.amp_mixed
#print AstraMean.GP.amp
#print AstraMean.GP.costError
#print axioms AstraMean.GP.amp_cs
#print axioms AstraMean.GP.Geometry.loss
#print axioms AstraMean.GP.Geometry.amp_mixed
