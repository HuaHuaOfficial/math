import AstraPhysical

/-! Exact behavior of the integer and physical moments under scaling.
The external clipping keeps inputs globally bounded. -/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace AstraMean.Lattice

def scaled (H : ℕ) (s : ℂ) (f : ℤ → ℂ) (n : ℤ) := s * clip H f n

theorem integer_scale (H r : ℕ) (s : ℂ) (f : ℤ → ℂ) :
    integerMoment H r (fun n => s*f n) = ‖s‖^(2^(r+1)) * integerMoment H r f := by
  induction r generalizing s f with
  | zero =>
    rw [integerMoment,integerMoment,← mul_sum,norm_mul,mul_pow]
    norm_num
  | succ r ih =>
    have h (a : ℤ) : delta a (fun n => s*f n) = fun n => (s*conj s)*delta a f n := by
      funext n
      simp only [Lattice.delta,map_mul]
      ring
    rw [integerMoment,integerMoment,mul_sum]
    refine sum_congr rfl ?_
    intro a _
    rw [h,ih,norm_mul,RCLike.norm_conj,← sq,← pow_mul,pow_succ' 2 (r+1)]

theorem clip_scaled (H : ℕ) (s : ℂ) (f : ℤ → ℂ) :
    clip H (scaled H s f) = scaled H s f := by
  funext n
  by_cases h : n.natAbs ≤ H <;> simp [scaled,clip,h]

theorem profile_scaled (D X r : ℕ) (s : ℂ) (f : ℤ → ℂ) :
    profileMoment D X r (scaled (2*D*X) s f) =
      ‖s‖^(2^(r+1)) * profileMoment D X r f := by
  rw [profileMoment,clip_scaled]
  unfold scaled
  rw [integer_scale,profileMoment,mul_div_assoc]

theorem profile_scaled_le (D X r : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) (f : ℤ → ℂ) :
    profileMoment D X r (scaled (2*D*X) s f) ≤ profileMoment D X r f := by
  rw [profile_scaled]
  exact mul_le_of_le_one_left (div_nonneg (integerMoment_nonneg ..) (by positivity))
    (pow_le_one₀ (norm_nonneg _) hs)

theorem scaled_bound {H : ℕ} {s : ℝ} (hs : 0 < s) (f : ℤ → ℂ)
    (hf : ∀ n : ℤ, n.natAbs ≤ H → ‖f n‖ ≤ s) :
    OneBound (scaled H (s:ℂ)⁻¹ f) := by
  intro n
  by_cases hn : n.natAbs ≤ H
  · rw [scaled,clip,ite_eq_left hn,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,
      inv_mul_eq_div]
    exact (div_le_one hs).mpr (hf n hn)
  · simp [scaled,clip,hn]

end AstraMean.Lattice
#check AstraMean.Lattice.profile_scaled_le
#print axioms AstraMean.Lattice.integer_scale
#print axioms AstraMean.Lattice.profile_scaled_le
#print axioms AstraMean.Lattice.scaled_bound
