import AstraAbsorb
import AstraWindowSieve

/-! Quantitative comparison at a fixed power gap. The two integer Gowers
moments are of orders depending only on the number of forms and the gap.
All exponents, full ideal cutoffs and the semiprime window are chosen
before the actual box, weights or old twisting ideal are specified. -/
open Filter AstraBuchstab
open scoped NumberField
noncomputable section
namespace AstraMean.Lattice
open GP

def rounds (q : ℕ) := (4*q).log2+1

def responseIndex (b q : ℕ) := 1+finalSize (rounds q) (2*b+1)

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

theorem comparison_saving (hK : Module.finrank ℚ K = 2) (D T b A : ℕ)
    {q : ℕ} (hq : 7 ≤ q) :
    ∃ P : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < z ∧ z ≤ X ∧ X^(q-2) < z^q ∧
    ∀ (S : Finset (𝓞 K)) (c : Ideal (𝓞 K)) (_hc : c ≠ 0) (_hT : Ideal.absNorm c ≤ T)
      (p : Plane) (B : List Plane) (_hB : B.length = b) (_hp : p ≠ 0)
      (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
      (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, OneBound (w r))
      (f : ℤ → ℂ) (_hf : OneBound f)
      (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
      (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
      (_hl : ∀ x ∈ S, formWeight e p B w f x ≠ 0 →
        Ideal.absNorm c * X ≤ Ideal.absNorm (gen x)),
      profileMoment D X (1+(b+1)) f ≤ 1/(Real.log X)^P →
      profileMoment D X (responseIndex b q) f ≤ 1/(Real.log X)^P →
      ‖target (normCut e X) z (targetWeight S (formWeight e p B w f) c)‖ ≤
        (X:ℝ)^2/(Real.log X)^A := by
  let k := rounds q
  let m := largeExponent b k A
  let s := rowExponent b m A
  let P := momentExponent b k m s
  have hk : 4*q ≤ 2^k := Nat.lt_log2_self.le
  have hm : 2 ≤ m := by unfold m largeExponent; omega
  have hs : 2*m+1 ≤ s := by unfold s rowExponent; omega
  have hm1 : (A+4+1)*2^typeIIdepth b k + 1 ≤ m := by unfold m largeExponent; omega
  have hs1 : (A+(4*m+1)+1)*2^(2*(b+1)+2) + 1 ≤ s := by unfold s rowExponent; omega
  have h1 : s*smallPower (b+1)+s ≤ P := le_max_left _ _
  have h2 : m*savingPower b k+m ≤ P := le_max_right _ _
  refine ⟨P,?_⟩
  filter_upwards [window_sieve e hK D T hm hs hq hk,
    sieveResponse_saving e D b k A hm1 hs1 h1 h2,
    eventually_ge_atTop (normConstant e),eventually_ge_atTop 1] with X hwnd hsave hX hx
  obtain ⟨z,hu,huz,hzx,hpow,h⟩ := hwnd
  refine ⟨z,hu.trans_le huz,hzx,hpow,?_⟩
  intro S c hc hT p B hB hp hb hD w hw f hf hS hsupp hl hy hy'
  have hsum := h S c hc hT p B hp hb hD w hw f hf hS hsupp hl
  rw [hB] at hsum
  have hux : lowerCut m X*z ≤ X^3 := by
    refine (Nat.mul_le_mul (huz.trans hzx) hzx).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hx (by decide)
  exact hsum.trans (hsave _ _ _ ((show 0 < X from hx).trans_le (normCut_lower e)) (normCut_upper e hX)
    (Nat.mul_pos (by omega) (by omega)) hux f hy hy')

end AstraMean.Lattice
#check AstraMean.Lattice.comparison_saving
#print AstraMean.Lattice.responseIndex
#print axioms AstraMean.Lattice.comparison_saving
