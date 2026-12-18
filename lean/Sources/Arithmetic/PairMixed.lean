import AstraPairProjection
import AstraPairWeights

/-! From retained short-shift correlations to mixed moments. -/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP

variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J L d A : ℕ}
variable {P : ℕ} [NeZero P] {n m : ℕ}

def mixedPair (H : ℕ) (a : Vector ι) (B : List (Vector ι))
    (f : ZMod P → ℂ) (z : ι × ι) :=
  mixed (short H) 1 (((detList a B).map (fun d => d z)).map (dir P)) f

theorem Geometry.pair_mixed (g : Geometry U a B q J L d)
    (l : ℤ) (H : ℕ) (hm : J ≤ m) (hmn : m ≤ n) (hP : 2*J*n ≤ P)
    (w : Vector ι → ℤ → ℂ) (hw : ∀ b ∈ B, OneBound (w b))
    (f : ZMod P → ℂ) (hf : OneBound f) {z : ι × ι} (hz : z ∈ goodPairs U a B A) :
    corr l n a B w f z ^ (2^((2*B.length+1)+2)) ≤
      pairLimit P J L A n m * mixedPair H a B f z +
        totalError n m H J (2*B.length+1) := by
  have hs := good_sub U a B A hz
  obtain ⟨h0,h1⟩ := g.height _ (mem_product.mp hs).1
  have hd := short_to_mixed l n m H J (a z.1) h0 (h1.trans hm) hmn
    ((Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 h1)).trans hP)
    f hf (lines a B w f z) (lines_bound a B w f hw hf z)
      (lines_height a B w f z hs (fun b hb => (g.vector b hb).1))
  rw [lines_corr]
  rw [lines_length,detDirs,lines_det] at hd
  refine hd.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (g.projection P hm hmn hz) (mixed_nonneg _ _ _ _)

theorem Geometry.mean_mixed (g : Geometry U a B q J L d)
    (l : ℤ) (H : ℕ) (hm : J ≤ m) (hmn : m ≤ n) (hP : 2*J*n ≤ P)
    (w : Vector ι → ℤ → ℂ) (hw : ∀ b ∈ B, OneBound (w b))
    (f : ZMod P → ℂ) (hf : OneBound f) (ht : (goodPairs U a B A).Nonempty) :
    (𝔼 z ∈ goodPairs U a B A, corr l n a B w f z) ^ (2^((2*B.length+1)+2)) ≤
      pairLimit P J L A n m * (𝔼 z ∈ goodPairs U a B A, mixedPair H a B f z) +
        totalError n m H J (2*B.length+1) := by
  refine (avg_pow_two _ ht _ _).trans ?_
  rw [mul_expect,← expect_const ht (totalError n m H J (2*B.length+1)),
    ← expect_add_distrib]
  exact expect_le_expect (fun _ hz => g.pair_mixed l H hm hmn hP w hw f hf hz)

end AstraMean.GP
#check AstraMean.GP.Geometry.mean_mixed
#print axioms AstraMean.GP.Geometry.pair_mixed
#print axioms AstraMean.GP.Geometry.mean_mixed
