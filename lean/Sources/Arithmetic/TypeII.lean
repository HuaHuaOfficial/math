import AstraBilinearMean
import AstraPairTerminal

/-! Finite Type II bound with Gowers control, the all-zero shift term,
divisor collisions, projection cost, boundary loss and exceptional pairs.
Every estimate in the bound is proved for the indicated finite sets.
-/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP

variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J L d A : ℕ}
variable {P : ℕ} [NeZero P] {n m : ℕ} {R : ℝ}

def typeIIdepth (b k : ℕ) := 1 + ((2*b+1)+2) + finalDepth k (2*b+1)

def typeIICost (n m H J A L d b k : ℕ) (R M : ℝ) (f : ZMod P → ℂ) :=
  pairLimit P J L A n m ^ (2^(finalDepth k (2*b+1))) *
    terminal (2*b+1) H (2*J^2*(2*H)) k (((2*b+1:ℕ):ℝ) * detFactor A L d / R) M f +
    2^(finalDepth k (2*b+1)) * costError n m H J A L b R

theorem Geometry.bilinear (g : Geometry U a B q J L d)
    (l : ℤ) (H k : ℕ) (hm : J ≤ m) (hmn : m ≤ n) (hn : 0 < n)
    (hP : 2*J*n ≤ P) (hX : 2 * (2*J^2*(2*H)) < P)
    (hA : 0 < A) (hR : 0 < R) (hu : (U.card:ℝ) ≤ R) {M : ℝ} (hM : 0 < M)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (hα : ∀ i ∈ U, ‖α i‖ ≤ 1)
    (hβ : ∀ x ∈ square l n, ‖β x‖ ≤ 1)
    (w : Vector ι → ℤ → ℂ) (hw : ∀ b ∈ B, OneBound (w b))
    (f : ZMod P → ℂ) (hf : OneBound f) :
    amp R U l n α β a B w f ^ (2^(typeIIdepth B.length k)) ≤
      typeIICost n m H J A L d B.length k R M f := by
  have h := amp_cs R U l hn α β hα hβ a B w f
  have h1 := fun z (_ : z ∈ U ×ˢ U) => corr_le a B w f hw hf l hn z
  have h0 := (h.trans (trivial_proportion _ R _ h1)).trans
    (proportion_le (Subset.refl _) hR hu)
  have h2 := g.amp_mixed l H hm hmn hn hP hA hR hu α β hα hβ w hw f hf
  have h3 := pow_two_le_error (pow_nonneg (sq_nonneg _) _)
    (pow_le_one₀ (sq_nonneg _) h0) (costError_nonneg _ _ _ _ _ _ _ hR) h2
    (finalDepth k (2*B.length+1))
  rw [typeIIdepth,pow_add,pow_mul,pow_add,pow_mul,pow_one]
  rw [mul_pow] at h3
  refine h3.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (g.mixed_terminal H k A hX hR hu hM f hf)
    (pow_nonneg (sq_nonneg _) _)

end AstraMean.GP
#check AstraMean.GP.Geometry.bilinear
#print AstraMean.GP.typeIIdepth
#print AstraMean.GP.typeIICost
#print AstraMean.GP.terminal
#print AstraMean.GP.slopeBudget
#print axioms AstraMean.GP.Geometry.bilinear
