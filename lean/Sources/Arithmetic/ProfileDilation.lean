import AstraComparisonLog

/-! Exact invariance under a fixed divisibility dilation, including both
the support clipping and the dimension-specific normalization. -/
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {H t D X : ℕ}

theorem dilate_one (f : ℤ → ℂ) : dilate 1 f = f := by
  funext n
  simp [dilate]

theorem clip_dilate (ht : 0 < t) (H : ℕ) (f : ℤ → ℂ) :
    clip (t*H) (dilate t f) = dilate t (clip H f) := by
  funext n
  by_cases hn : (t:ℤ) ∣ n
  · obtain ⟨x,rfl⟩ := hn
    rw [clip,dilate_mul ht,dilate_mul ht,clip,Int.natAbs_mul,Int.natAbs_natCast]
    simp only [show t*x.natAbs ≤ t*H ↔ x.natAbs ≤ H from
        ⟨fun h => Nat.le_of_mul_le_mul_left h ht,Nat.mul_le_mul_left _⟩]
  · simp [clip,dilate,hn]

theorem integer_dilate (ht : 0 < t) (H r : ℕ) (f : ℤ → ℂ) :
    integerMoment (t*H) r (clip (t*H) (dilate t f)) =
      integerMoment H r (clip H f) := by
  let P := 6*t*H+1
  have hp : 0 < P := Nat.succ_pos _
  let _ : NeZero P := ⟨hp.ne'⟩
  have hh : 6*1*(t*H) < P := by
    unfold P
    rw [mul_one,← mul_assoc]
    exact Nat.lt_succ_self _
  have he := (clip_confined (t*H) (dilate t f)).cycle_moment (by decide : 0 < 1) hh r
  have he' := (clip_confined H f).cycle_moment ht (show 6*t*H < P from Nat.lt_succ_self _) r
  rw [dilate_one,clip_dilate ht,he'] at he
  rw [clip_dilate ht]
  field_simp at he
  exact he.symm

theorem profile_dilate (ht : 0 < t) (D X r : ℕ) (f : ℤ → ℂ) :
    profileMoment (t*D) X r (dilate t f) = profileMoment D X r f := by
  rw [profileMoment,show 2*(t*D)*X = t*(2*D*X) by ring,integer_dilate ht,profileMoment]

theorem logBound.of_dilate (ht : 0 < t) {f : ℤ → ℂ} (hf : logBound D X f) :
    logBound D X (dilate t f) := by
  intro n hn
  by_cases h : (t:ℤ) ∣ n
  · obtain ⟨a,rfl⟩ := h
    rw [dilate_mul ht]
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hn
    exact hf a ((Nat.le_mul_of_pos_left _ ht).trans hn)
  · rw [dilate,ite_eq_right h,norm_zero]
    exact (norm_nonneg _).trans (hf 0 (by simp))

end AstraMean.Lattice
#check AstraMean.Lattice.profile_dilate
#print axioms AstraMean.Lattice.integer_dilate
#print axioms AstraMean.Lattice.profile_dilate
#print axioms AstraMean.Lattice.logBound.of_dilate
