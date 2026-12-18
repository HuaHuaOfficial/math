import AstraGoodPairs
import AstraShortToMixed

/-! Uniform projection cost on the retained pairs. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.GP

def projLimit (P J L A n : ℕ) : ℝ :=
  ((A:ℝ)+1)*P*L/((2*J+1)*(n:ℝ))

def pairLimit (P J L A n m : ℕ) : ℝ :=
  (projLimit P J L A n * projLimit P J L A m)^2

theorem proj_limit (P : ℕ) {a : ℤ × ℤ} {J L A n : ℕ}
    (hl : 2*J+1 ≤ L * height a) (ha : content a ≤ A) (hn : 0 < n) :
    projectionCost P a n ≤ projLimit P J L A n := by
  have h0 : 0 < height a := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hl; omega
  have h1 : 2*(J:ℝ)+1 ≤ L * (height a:ℝ) := by exact_mod_cast hl
  have h2 : (content a:ℝ)+1 ≤ (A:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right ha 1
  unfold projectionCost projLimit
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((A:ℝ)+1)*P*((L * (height a:ℝ))*n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J L d A : ℕ}

theorem Geometry.height (g : Geometry U a B q J L d) (i : ι) (hi : i ∈ U) :
    0 < AstraMean.height (a i) ∧ AstraMean.height (a i) ≤ J := by
  refine ⟨?_,(g.vector a (List.mem_cons_self ..)).1 i hi⟩
  have h := g.size i hi
  exact Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at h; omega

theorem Geometry.projection (g : Geometry U a B q J L d) (P : ℕ) {n m : ℕ}
    (hm : J ≤ m) (hmn : m ≤ n) {z : ι × ι} (hz : z ∈ goodPairs U a B A) :
    (projectionCost P (a z.1) n * projectionCost P (a z.1) m)^2 ≤
      pairLimit P J L A n m := by
  have hd := (mem_product.mp (good_regular _ _ _ _ hz)).1
  obtain ⟨hi,ha⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := g.height _ hi
  have h3 := h1.trans_le (h2.trans hm)
  have h4 := h3.trans_le hmn
  unfold pairLimit
  exact pow_le_pow_left₀ (by unfold projectionCost; positivity)
    (mul_le_mul (proj_limit P (g.size _ hi) ha h4)
      (proj_limit P (g.size _ hi) ha h3)
      (by unfold projectionCost; positivity) (by unfold projLimit; positivity)) _

end AstraMean.GP
#check AstraMean.GP.Geometry.projection
#print AstraMean.GP.projLimit
#print axioms AstraMean.GP.proj_limit
#print axioms AstraMean.GP.Geometry.projection
