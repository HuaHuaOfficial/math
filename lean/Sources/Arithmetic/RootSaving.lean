import AstraResponses

/-! Saving an arbitrary logarithmic power after taking a high root. -/
open Filter
noncomputable section
namespace AstraMean.Lattice
open GP

theorem root_saving {C E L y : ℝ} {m r n A B : ℕ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hL : 1 ≤ L) (hCE : C + E ≤ L)
    (hn : 0 < n) (hm : A*n+1 ≤ m) (hB : m*r+m ≤ B)
    (hy : 0 ≤ y) (h : y ≤ 1 / L^B) :
    rootBound n (C * L^(m*r) * y + E/L^m) ≤ 1/L^A := by
  have h0 := zero_lt_one.trans_le hL
  have he : C * L^(m*r) * y + E/L^m ≤ (1/L^A)^n := by
    calc
      _ ≤ C * L^(m*r) * (1 / L^(m*r+m)) + E/L^m := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (h.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_right₀ hL hB))) (by positivity)) _
      _ = (C+E)/L^m := by
        rw [pow_add]
        field_simp
      _ ≤ L / L^(A*n+1) := div_le_div₀ (by positivity) hCE (by positivity)
        (pow_le_pow_right₀ hL hm)
      _ = _ := by rw [pow_succ,div_pow,one_pow,← pow_mul]; field_simp
  unfold rootBound
  rw [abs_of_nonneg (by positivity)]
  exact (Real.rpow_le_rpow (by positivity) he
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)).trans_eq (Real.pow_rpow_inv_natCast (by positivity) hn.ne')

theorem profile_nonneg (D X r : ℕ) (f : ℤ → ℂ) : 0 ≤ profileMoment D X r f :=
  div_nonneg (integerMoment_nonneg ..) (by positivity)

theorem typeIResponse_saving (D b : ℕ) {m A B : ℕ}
    (hm : A * 2^(2*(b+1)+2)+1 ≤ m) (hB : m*smallPower (b+1)+m ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ℤ → ℂ,
      profileMoment D X (1+(b+1)) f ≤ 1/(Real.log X)^B →
      typeIResponse D X b m f ≤ 1/(Real.log X)^A := by
  filter_upwards [log_eventually 1,log_eventually
    ((smallConstant (b+1) * 2^smallPower (b+1)) + smallError (b+1))] with X h1 h2
  intro f hf
  have h0 : 0 ≤ (2:ℝ)^(b+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact root_saving (by unfold smallConstant projectionConstant; positivity)
    (by unfold smallError; positivity) h1 h2 (by positivity) hm hB (profile_nonneg ..) hf

theorem typeIIResponse_saving (D b k L : ℕ) {m A B : ℕ}
    (hm : A * 2^typeIIdepth b k + 1 ≤ m) (hB : m*savingPower b k + m ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ℤ → ℂ,
      profileMoment D X (1+finalSize k (2*b+1)) f ≤ 1/(Real.log X)^B →
      typeIIResponse D X b m k L f ≤ 1/(Real.log X)^A := by
  filter_upwards [log_eventually 1,log_eventually
    ((savingConstant b k L * 2^savingPower b k) + lossConstant b k L 1)] with X h1 h2
  intro f hf
  exact root_saving (mul_nonneg (saving_nonneg ..) (by positivity))
    (loss_nonneg ..) h1 h2 (by positivity) hm hB (profile_nonneg ..) hf

end AstraMean.Lattice
#check AstraMean.Lattice.typeIResponse_saving
#check AstraMean.Lattice.typeIIResponse_saving
#print axioms AstraMean.Lattice.root_saving
#print axioms AstraMean.Lattice.typeIResponse_saving
#print axioms AstraMean.Lattice.typeIIResponse_saving
