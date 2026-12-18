import AstraFibres

/-!
Finite replacement for the Fourier estimate in the integer-box reduction.
The projection and the auxiliary two-dimensional displacement use the same
integer vector. Both side lengths must dominate its height.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

variable {P : ℕ} [NeZero P]

def proj (P : ℕ) (a : ℤ × ℤ) : (ℤ × ℤ) →+ ZMod P where
  toFun z := ((dot a z : ℤ) : ZMod P)
  map_zero' := by simp [dot]
  map_add' z w := by simp [dot]; ring

theorem segment_gap {l z w : ℤ} {n : ℕ} (hz : z ∈ segment l n) (hw : w ∈ segment l n) :
    (z-w).natAbs < n := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hz
  obtain ⟨h3,h4⟩ := mem_Ico.mp hw
  omega

theorem dot_gap {l : ℤ} {a z w : ℤ × ℤ} {n : ℕ} (ha : 0 < height a)
    (hz : z ∈ square l n) (hw : w ∈ square l n) :
    (dot a z - dot a w).natAbs < 2 * height a * n := by
  obtain ⟨hz1,hz2⟩ := mem_product.mp hz
  obtain ⟨hw1,hw2⟩ := mem_product.mp hw
  have h1 := Nat.mul_lt_mul_of_pos_left (segment_gap hz1 hw1) ha
  have h2 := Nat.mul_lt_mul_of_pos_left (segment_gap hz2 hw2) ha
  have hu1 := (Nat.mul_le_mul_right _ (show a.1.natAbs ≤ height a from le_max_left _ _)).trans_lt h1
  have hu2 := (Nat.mul_le_mul_right _ (show a.2.natAbs ≤ height a from le_max_right _ _)).trans_lt h2
  rw [show dot a z - dot a w = a.1*(z.1-w.1)+a.2*(z.2-w.2) by unfold dot; ring]
  refine (Int.natAbs_add_le _ _).trans_lt ?_
  rw [Int.natAbs_mul,Int.natAbs_mul, two_mul,add_mul]
  exact Nat.add_lt_add hu1 hu2

omit [NeZero P] in
theorem proj_faithful {l : ℤ} {a z w : ℤ × ℤ} {n : ℕ} (ha : 0 < height a)
    (hP : 2 * height a * n ≤ P) (hz : z ∈ square l n) (hw : w ∈ square l n)
    (he : proj P a z = proj P a w) : dot a z = dot a w := by
  have h0 : ((dot a z - dot a w : ℤ) : ZMod P) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr he
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h0)
  rw [Int.natAbs_natCast] at hd
  by_contra hne
  have hpos : 0 < (dot a z - dot a w).natAbs := by omega
  exact (not_le_of_gt ((dot_gap ha hz hw).trans_le hP)) (Nat.le_of_dvd hpos hd)

def projectionCost (P : ℕ) (a : ℤ × ℤ) (n : ℕ) : ℝ :=
  ((content a:ℝ)+1)*P/((height a:ℝ)*n)

theorem square_mass (l : ℤ) (n : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hn : height a ≤ n) (hP : 2 * height a * n ≤ P) (t : ZMod P) :
    mass (square l n) (proj P a) t ≤ projectionCost P a n := by
  let : DecidableEq (ZMod P) := fun x y => Classical.propDecidable (x = y)
  let S := (square l n).filter fun z => proj P a z = t
  have hf : S.card * height a ≤ content a * n + height a := by
    refine fibre_scaled S a l n ha (filter_subset _ _) ?_
    intro z hz w hw
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨hw1,hw2⟩ := mem_filter.mp hw
    exact proj_faithful ha hP hz1 hw1 (hz2.trans hw2.symm)
  have hc : (S.card:ℝ) * height a ≤ ((content a:ℝ)+1)*n := by
    have hu : S.card * height a ≤ (content a+1)*n := by rw [add_mul,one_mul]; omega
    exact_mod_cast hu
  have hn0 : 0 < n := ha.trans_le hn
  unfold mass projectionCost
  rw [ZMod.card,square_card,Nat.cast_mul]
  change (S.card:ℝ) * P / ((n:ℝ)*n) ≤ ((content a:ℝ)+1)*P/((height a:ℝ)*n)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (P:ℝ) by positivity)]

/-- A plane projection estimate using no Fourier decomposition. -/
theorem projected_square (l : ℤ) (n m : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (f : ZMod P → ℂ) (hf : OneBound f) :
    ‖𝔼 x ∈ square l n, f (proj P a x)‖^4 ≤
      (projectionCost P a n * projectionCost P a m)^2 * gowers 1 f + 16*(m:ℝ)/n := by
  have hm0 := ha.trans_le hm
  have hn := hm.trans hmn
  have hn0 := ha.trans_le hn
  let M := square 0 m
  have hM := square_nonempty 0 hm0
  have hc := collision_le M hM (proj P a)
    (square_mass 0 m a ha hm ((Nat.mul_le_mul_left _ hmn).trans hP))
  have he (d : ℤ × ℤ) (hd : d ∈ M) :
      ‖(𝔼 x ∈ square l n, f (proj P a x)) -
        𝔼 x ∈ square l n, f (proj P a (x+d))‖ ≤ 4*(m:ℝ)/n := by
    obtain ⟨hd1,hd2⟩ := mem_product.mp hd
    obtain ⟨h1,h2⟩ := mem_Ico.mp hd1
    obtain ⟨h3,h4⟩ := mem_Ico.mp hd2
    refine (square_shift l n hn0 d (fun x => f (proj P a x)) (fun _ => hf _)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 2*(d.1.natAbs+d.2.natAbs) ≤ 4*m by omega)
  have h0 : 0 ≤ collision M (proj P a) := expect_nonneg fun _ _ => sq_nonneg _
  refine (projected_cs _ M (square_nonempty l hn0) hM (proj P a) f hf
    (square_mass l n a ha hn hP) (by positivity) he).trans ?_
  rw [mul_pow,mul_assoc _ _ (gowers 1 f)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hc 2) (gowers_nonneg 1 f)) (sq_nonneg _)
  · exact le_of_eq (by ring)

end AstraMean

#check AstraMean.square_mass
#check AstraMean.projected_square
#print axioms AstraMean.proj_faithful
#print axioms AstraMean.square_mass
#print axioms AstraMean.projected_square
