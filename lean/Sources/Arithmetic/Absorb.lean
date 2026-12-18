import AstraRootSaving
import AstraLogBudget

/-! Explicit absorption of the entire combinatorial cost. -/
open Filter
noncomputable section
namespace AstraMean.Lattice
open GP

theorem absorb_response {L X U R : ℝ} {A r : ℕ} (hl : 2 ≤ L) (hr : 0 ≤ R)
    (hc : U ≤ X^2 * L^r) (hv : R ≤ 1/L^(A+r+1)) :
    U*R ≤ (X^2/L^A)/2 := by
  have h0 : 0 < L := by linarith
  calc
    _ ≤ (X^2 * L^r) * (1/L^(A+r+1)) := mul_le_mul hc hv hr (by positivity)
    _ = (X^2/L^A)/L := by rw [pow_succ L (A+r),pow_add L A r]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

open scoped NumberField
variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

theorem sieveResponse_saving (D b k A : ℕ) {m s B : ℕ}
    (hm : (A+4+1) * 2^typeIIdepth b k + 1 ≤ m)
    (hs : (A+(4*m+1)+1) * 2^(2*(b+1)+2) + 1 ≤ s)
    (hB : s*smallPower (b+1)+s ≤ B) (hB' : m*savingPower b k+m ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ (N u z : ℕ), 0 < N → N ≤ X^3 → 0 < u*z → u*z ≤ X^3 →
    ∀ f : ℤ → ℂ, profileMoment D X (1+(b+1)) f ≤ 1/(Real.log X)^B →
      profileMoment D X (1+finalSize k (2*b+1)) f ≤ 1/(Real.log X)^B →
      sieveResponse e D X N u z b m s k f ≤ (X:ℝ)^2/(Real.log X)^A := by
  filter_upwards [typeIResponse_saving D b hs hB,
    typeIIResponse_saving D b k (directionSlack e D) hm hB',
    log_eventually 2,log_eventually ((2:ℝ)*4^4*9),
    log_eventually (5*binaryConstant^3 * volumeConstant e D),eventually_ge_atTop 1]
    with X hI hII hl h1 h2 hx
  intro N u z hn hN hu hM f hf hf'
  have ha := absorb_response hl (rootBound_nonneg ..) (first_cost h1 hx m) (hI f hf)
  have hb := absorb_response hl (rootBound_nonneg ..)
    (second_cost (volumeConstant_pos e D).le (by linarith) h2 hn hN hu hM) (hII f hf')
  unfold sieveResponse
  rw [← mul_assoc _ _ (typeIResponse ..),← mul_assoc _ _ (typeIIResponse ..)]
  exact (add_le_add ha hb).trans_eq (add_halves _)

end AstraMean.Lattice
#check AstraMean.Lattice.sieveResponse_saving
#print axioms AstraMean.Lattice.absorb_response
#print axioms AstraMean.Lattice.sieveResponse_saving
