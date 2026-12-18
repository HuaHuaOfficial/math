import AstraFiniteTypeI
import AstraDiagonalGap
import AstraUniformTypeII

/-! Uniform Type I estimate over all ideals with bounded product norm. -/
open Finset AstraBuchstab Filter
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open GP

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (e : ZBasis R)

theorem eventual_parameter (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop, D ≤ parameter m X := by
  filter_upwards [log_eventually 1,log_eventually D] with X h hD
  have he := (pow_le_pow_right₀ h hm).trans (parameter_lower m X)
  rw [pow_one] at he
  exact_mod_cast hD.trans he

theorem uniform_typeI (D : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset R} {c a : Ideal R} {N : ℕ}
    (p : Plane) (B : List Plane) (_hp : p ≠ 0)
    (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (_hf : OneBound f)
    (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    (_h : Cutoff S (formWeight e p B w f) c N) (_ha : a ≠ 0)
    (_hq : Ideal.absNorm (c*a) ≤ parameter m X),
    (‖rowTotal N (targetWeight S (formWeight e p B w f) c) a‖ / (2*(X:ℝ)+1)^2)^
        (2^(2*(B.length+1)+2)) ≤
      (smallConstant (B.length+1) * 2^smallPower (B.length+1)) *
        (Real.log X)^(m*smallPower (B.length+1)) *
        profileMoment D X (1+(B.length+1)) f +
      smallError (B.length+1) / (Real.log X)^m := by

  filter_upwards [log_eventually 1,eventual_diagonal_gap hm,
    eventual_parameter D (show 1 ≤ m by omega),eventually_ge_atTop 1] with X hl hg hz hx
  intro S c a N p B hp hb hD w hw f hf hS hs h ha hq
  have he := finite_typeI e p B hp hb hD w hw f hf hS hs h ha hx hz hq hg
  have hC : 0 ≤ smallConstant (B.length+1) := by
    unfold smallConstant projectionConstant
    positivity
  have hE : 0 ≤ smallError (B.length+1) := by
    have h0 : 0 ≤ (2:ℝ)^(B.length+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold smallError
    positivity
  exact he.trans (round_parameter hl m _ hC hE
    (div_nonneg (integerMoment_nonneg ..) (by positivity)))

end AstraMean.Lattice
#check AstraMean.Lattice.uniform_typeI
#print axioms AstraMean.Lattice.eventual_parameter
#print axioms AstraMean.Lattice.uniform_typeI
