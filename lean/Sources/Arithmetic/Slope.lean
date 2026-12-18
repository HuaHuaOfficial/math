import AstraReturn
import AstraTypeI
import AstraDivisor

/-! At a nonzero slope the zero increment has mass exactly 1/(2H+1).
Every nonzero increment lifts to a divisible integer, with full
control of aliasing in the cyclic group. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law

def slopeLaw (P H : ℕ) (d : ℤ) : Law (ZMod P) :=
  sampled (short_nonempty H) (dir P d)

theorem slope_avg {P H : ℕ} (d : ℤ) (x : ZMod P) :
    (slopeLaw P H d).delta.atom x =
      𝔼 h ∈ short H, 𝔼 k ∈ short H,
        if dir P d k - dir P d h = x then (1:ℝ) else 0 := by
  rw [atom,avg_delta]
  unfold slopeLaw sampled avg
  refine expect_congr rfl fun j _ => expect_congr rfl fun k _ => ?_
  by_cases h : dir P d k - dir P d j = x <;> simp [h]

theorem slope_zero {P H : ℕ} (d : ℤ) (hd : d ≠ 0) (hP : d.natAbs * (2*H) < P) :
    (slopeLaw P H d).delta.atom 0 = 1/(2*(H:ℝ)+1) := by
  rw [slope_avg]
  refine Eq.trans ?_ (expect_const (short_nonempty H) (1/(2*(H:ℝ)+1)))
  refine expect_congr rfl fun h hh => ?_
  rw [expect_eq_sum_div_card]
  have he : (∑ k ∈ short H, if dir P d k - dir P d h = 0 then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem h hh]
    · simp
    · intro k hk hne
      exact ite_eq_right (fun hs => hne (dir_inj hd hP hk hh (sub_eq_zero.mp hs)))
  rw [he,short_card]
  push_cast
  rfl

theorem slope_one {P H : ℕ} (d : ℤ) (hd : d ≠ 0) (hP : d.natAbs * (2*H) < P)
    (x : ZMod P) : (slopeLaw P H d).delta.atom x ≤ 1/(2*(H:ℝ)+1) := by
  rw [slope_avg]
  refine expect_le (short_nonempty H) fun h hh => ?_
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,short_card]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le_one]
  refine card_le_one.mpr fun k hk j hj => ?_
  obtain ⟨hk,h1⟩ := mem_filter.mp hk
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  refine dir_inj hd hP hk hj ?_
  simpa using congrArg (fun z => z + dir P d h) (h1.trans h2.symm)

theorem int_inj_short {P X : ℕ} (hP : 2*X < P) :
    Set.InjOn (fun n : ℤ => (n:ZMod P)) (short X) := by
  intro x hx y hy h
  exact dir_inj (P := P) (d := 1) (by decide) (by simpa using hP) hx hy (by simpa [dir] using h)

theorem slope_represent {P H X : ℕ} (d : ℤ) (hX : d.natAbs * (2*H) ≤ X) (x : ZMod P)
    (hx : (slopeLaw P H d).delta.atom x ≠ 0) :
    ∃ n ∈ short X, (n : ZMod P) = x ∧ d.natAbs ∣ n.natAbs := by
  by_contra h
  apply hx
  rw [slope_avg]
  refine Eq.trans ?_ (expect_const_zero (short H))
  refine expect_congr rfl fun j hj => ?_
  refine Eq.trans ?_ (expect_const_zero (short H))
  refine expect_congr rfl fun k hk => ?_
  apply ite_eq_right
  intro he
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  have hh := (Nat.mul_le_mul_left d.natAbs (show (k-j).natAbs ≤ 2*H by omega)).trans hX
  rw [← Int.natAbs_mul] at hh
  apply h
  refine ⟨d*(k-j),mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
  · rw [mul_sub,Int.cast_sub]
    exact he
  · rw [Int.natAbs_mul]
    exact dvd_mul_right _ _

theorem slope_lift {P H X : ℕ} (d : ℤ) (hX : d.natAbs * (2*H) ≤ X) (hP : 2*X < P)
    {n : ℤ} (hn : n ∈ short X)
    (hx : (slopeLaw P H d).delta.atom (n:ZMod P) ≠ 0) :
    d.natAbs ∣ n.natAbs := by
  obtain ⟨m,hm,he,hd⟩ := slope_represent d hX _ hx
  rwa [int_inj_short hP hm hn he] at hd

end AstraMean.GP
#check AstraMean.GP.slope_zero
#check AstraMean.GP.slope_one
#check AstraMean.GP.slope_lift
#print axioms AstraMean.GP.slope_zero
#print axioms AstraMean.GP.slope_one
#print axioms AstraMean.GP.slope_lift
