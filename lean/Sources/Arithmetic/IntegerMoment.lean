import AstraCycleSupport

/-! Integer Gowers moments of functions supported on a finite interval.
The normalization of the cyclic average is exactly P^(r+2), for the
moment of order r+1. -/
open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace AstraMean.Lattice

def integerMoment (X : ℕ) : ℕ → (ℤ → ℂ) → ℝ
  | 0,f => ‖∑ x ∈ short X, f x‖^2
  | r+1,f => ∑ h ∈ short (2*X), integerMoment X r (delta h f)

theorem integerMoment_nonneg (X r : ℕ) (f : ℤ → ℂ) : 0 ≤ integerMoment X r f := by
  induction r generalizing f with
  | zero => exact sq_nonneg _
  | succ r ih => exact sum_nonneg (fun _ _ => ih _)

theorem zero_moment {G : Type*} [AddCommGroup G] [Fintype G] (r : ℕ) :
    gowers r (0 : G → ℂ) = 0 := by
  induction r with
  | zero => simp [gowers]
  | succ r ih =>
    have h (z : G) : (fun x => (0 : G → ℂ) x * conj ((0 : G → ℂ) (x+z))) = 0 := by
      funext x
      simp
    rw [gowers_succ]
    simp only [h,ih,expect_const_zero]

variable {P X t : ℕ} [NeZero P] {f : ℤ → ℂ}

omit [NeZero P] in
theorem cycle_dir_inj {Y : ℕ} (ht : 0 < t) (hP : 6*t*X < P) (hY : Y ≤ 2*X) :
    Set.InjOn (dir P (t:ℤ)) (short Y) := by
  apply dir_inj (Nat.cast_ne_zero.mpr ht.ne')
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt (by nlinarith [Nat.mul_le_mul_left t hY]) hP

theorem confined.cycle_sum (hf : confined X f) (ht : 0 < t) (hP : 6*t*X < P) :
    ∑ z : ZMod P, onCycle P (dilate t f) z = ∑ x ∈ short X, f x := by
  let F := onCycle P (dilate t f)
  calc
    _ = ∑ z ∈ (short X).image (dir P (t:ℤ)), F z := by
      symm
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      by_contra h
      obtain ⟨x,hx,_,he⟩ := hf.represent ht h
      exact hz (mem_image.mpr ⟨x,hx,he⟩)
    _ = _ := by
      rw [sum_image (cycle_dir_inj ht hP (by omega))]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      exact cycle_dir ht hP (by omega)

theorem confined.cycle_sum_delta (hf : confined X f) (ht : 0 < t) (hP : 6*t*X < P)
    (r : ℕ) :
    (∑ z : ZMod P, gowers r (delta z (onCycle P (dilate t f)))) =
      ∑ h ∈ short (2*X), gowers r (onCycle P (dilate t (delta h f))) := by
  let F := onCycle P (dilate t f)
  calc
    _ = ∑ z ∈ (short (2*X)).image (dir P (t:ℤ)), gowers r (delta z F) := by
      symm
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      rw [show delta z F = 0 from hf.outside ht hz,zero_moment]
    _ = _ := by
      rw [sum_image (cycle_dir_inj ht hP le_rfl)]
      exact sum_congr rfl fun h hh => congrArg (gowers r) (hf.cycle_delta ht hP hh)

theorem confined.cycle_moment (hf : confined X f) (ht : 0 < t) (hP : 6*t*X < P)
    (r : ℕ) :
    gowers r (onCycle P (dilate t f)) = integerMoment X r f / (P:ℝ)^(r+2) := by
  induction r generalizing f with
  | zero =>
    rw [gowers,Fintype.expect_eq_sum_div_card,ZMod.card,hf.cycle_sum ht hP,
      norm_div,Complex.norm_natCast,div_pow,integerMoment]
  | succ r ih =>
    rw [gowers_succ,Fintype.expect_eq_sum_div_card,ZMod.card,integerMoment]
    change (∑ z : ZMod P, gowers r (delta z (onCycle P (dilate t f)))) / (P:ℝ) = _
    rw [hf.cycle_sum_delta ht hP r]
    have he (h : ℤ) := ih (hf.diff_closed h)
    simp_rw [he]
    rw [← sum_div,show r+1+2 = (r+2)+1 by omega,pow_succ]
    ring

end AstraMean.Lattice
#check AstraMean.Lattice.confined.cycle_moment
#print AstraMean.Lattice.integerMoment
#print axioms AstraMean.Lattice.confined.cycle_sum
#print axioms AstraMean.Lattice.confined.cycle_sum_delta
#print axioms AstraMean.Lattice.confined.cycle_moment
