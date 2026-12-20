import ReciprocalSums.IntegerRepresentation.Cone

/-! A single ray for every integer K.  No support element lies on an
integral slope, including the diagonal in the rescaled prime variables. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ReciprocalSums.IntegerRepresentation
open ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Count

theorem integer_gap {K : ℕ} {x y : ℝ}
    (hl : 87*y+5*x < 5*(K:ℝ)*y) (hr : 5*(K:ℝ)*y < 88*y+5*x) (a : ℤ) :
    2*y < 5*|x-(a:ℝ)*y| := by
  have hy : 0<y := by linarith
  have ho : (1:ℤ) ≤ |2*(K:ℤ)-2*a-35| := by
    have hn : 2*(K:ℤ)-2*a-35 ≠ 0 := by omega
    have ht : 0 < |2*(K:ℤ)-2*a-35| := abs_pos.mpr hn
    omega
  have ht : (1:ℝ) ≤ |2*(K:ℝ)-2*(a:ℝ)-35| := by exact_mod_cast ho
  have hprod := mul_le_mul_of_nonneg_right ht hy.le
  have hray : |2*(K:ℝ)*y-2*x-35*y| < y/5 := by
    rw [abs_lt]
    constructor <;> linarith
  have e : |2*(K:ℝ)-2*(a:ℝ)-35| * y ≤ |2*(K:ℝ)*y-2*x-35*y| + 2*|x-(a:ℝ)*y| := by
    calc
      _ = |(2*(K:ℝ)*y-2*x-35*y) + 2*(x-(a:ℝ)*y)| := by
        rw [show 2*(K:ℝ)*y-2*x-35*y + 2*(x-(a:ℝ)*y) =
          (2*(K:ℝ)-2*(a:ℝ)-35)*y by ring, abs_mul, abs_of_pos hy]
      _ ≤ _ := by simpa [abs_mul] using
        (abs_add_le (2*(K:ℝ)*y-2*x-35*y) (2*(x-(a:ℝ)*y)))
  linarith

theorem fixed_gap {K : ℕ} (hk : 32≤K) {x y : ℝ}
    (hi : Inside (center K) (radius K) x y) (a : ℤ) :
    2*y < 5*|x-(a:ℝ)*y| :=
  integer_gap (fixed_inside hk x y hi).1 (fixed_inside hk x y hi).2 a

theorem fixed_no_diagonal {K : ℕ} (hk : 32≤K) {x y : ℝ}
    (hi : Inside (center K) (radius K) x y) (A : ℕ) : x ≠ A*y := by
  have hp := fixed_gap hk hi (A:ℤ)
  have hy := ((fixed_strict hk).2 x y hi).1
  push_cast at hp
  intro he
  rw [he, sub_self, abs_zero] at hp
  linarith

end ReciprocalSums.IntegerRepresentation
