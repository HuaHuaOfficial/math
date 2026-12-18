import AstraTargetScale

/-! The comparison with logarithmically bounded, unscaled factors on the
physical interval. Every factor is rescaled simultaneously and the
common power is removed from the actual output. -/
open Filter AstraBuchstab
open scoped NumberField
noncomputable section
namespace AstraMean.Lattice

def logBound (D X : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, n.natAbs ≤ 2*D*X → ‖f n‖ ≤ (Real.log X)^3

theorem logBound.scaled {D X : ℕ} (hl : 1 ≤ Real.log X) {f : ℤ → ℂ}
    (hf : logBound D X f) :
    OneBound (Lattice.scaled (2*D*X) (factorScale X) f) := by
  exact scaled_bound (s:=(Real.log X)^3) (pow_pos (by linarith) _) _ hf

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

theorem comparison_log_bound (hK : Module.finrank ℚ K = 2) (D T b A : ℕ)
    {q : ℕ} (hq : 7 ≤ q) :
    ∃ P : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < z ∧ z ≤ X ∧ X^(q-2) < z^q ∧
    ∀ (S : Finset (𝓞 K)) (c : Ideal (𝓞 K)) (_hc : c ≠ 0) (_hT : Ideal.absNorm c ≤ T)
      (p : Plane) (B : List Plane) (_hB : B.length = b) (_hp : p ≠ 0)
      (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
      (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, logBound D X (w r))
      (f : ℤ → ℂ) (_hf : logBound D X f)
      (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
      (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
      (_hl : ∀ x ∈ S, formWeight e p B w f x ≠ 0 →
        Ideal.absNorm c * X ≤ Ideal.absNorm (gen x)),
      profileMoment D X (1+(b+1)) f ≤ 1/(Real.log X)^P →
      profileMoment D X (responseIndex b q) f ≤ 1/(Real.log X)^P →
      ‖target (normCut e X) z (targetWeight S (formWeight e p B w f) c)‖ ≤
        (X:ℝ)^2/(Real.log X)^A := by
  obtain ⟨P,hP⟩ := comparison_saving e hK D T b (A+3*(b+1)) hq
  refine ⟨P,?_⟩
  filter_upwards [hP,log_eventually 1] with X hh hlog
  obtain ⟨z,hz1,hzx,hpow,h⟩ := hh
  refine ⟨z,hz1,hzx,hpow,?_⟩
  intro S c hc hT p B hB hp hb hD w hw f hf hS hs hl hy hy'
  let W := scaleFamily (2*D*X) (factorScale X) w
  let F := scaled (2*D*X) (factorScale X) f
  have he : formWeight e p B W F =
      fun x => factorScale X ^ (b+1) * formWeight e p B w f x := by
    rw [← hB]
    exact scaled_form e _ p B w f hD (fun x h => hS x (hs x h))
  have hn (x) (hx : formWeight e p B W F x ≠ 0) : formWeight e p B w f x ≠ 0 := by
    rw [he] at hx
    exact right_ne_zero_of_mul hx
  have hm (r : ℕ) : profileMoment D X r F ≤ profileMoment D X r f :=
    profile_scaled_le _ _ _ (factorScale_small _ hlog) f
  have ht := h S c hc hT p B hB hp hb hD W (fun r hr => (hw r hr).scaled hlog)
    F (hf.scaled hlog) hS (fun x hx => hs x (hn x hx))
    (fun x hxs hx => hl x hxs (hn x hx)) ((hm _).trans hy) ((hm _).trans hy')
  rw [he,target_scalar] at ht
  exact cancel_factorScale X A (b+1) hlog ht

end AstraMean.Lattice
#check AstraMean.Lattice.comparison_log_bound
#print axioms AstraMean.Lattice.logBound.scaled
#print axioms AstraMean.Lattice.comparison_log_bound
