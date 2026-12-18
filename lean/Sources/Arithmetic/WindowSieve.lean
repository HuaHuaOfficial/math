import AstraNormWindow

/-! The cutoff and the norm support conditions are consequences of the
physical box and of a lower bound on the norm of its nonzero weights. -/
open Filter AstraBuchstab
open scoped NumberField
noncomputable section
namespace AstraMean.Lattice
open GP

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

theorem window_sieve (hK : Module.finrank ℚ K = 2) (D T : ℕ)
    {m s q k : ℕ} (hm : 2 ≤ m) (hs' : 2*m+1 ≤ s) (hq : 7 ≤ q) (hk : 4*q ≤ 2^k) :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < lowerCut m X ∧ lowerCut m X ≤ z ∧ z ≤ X ∧ X^(q-2) < z^q ∧
    ∀ (S : Finset (𝓞 K)) (c : Ideal (𝓞 K)) (_hc : c ≠ 0) (_hT : Ideal.absNorm c ≤ T)
      (p : Plane) (B : List Plane) (_hp : p ≠ 0)
      (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
      (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, OneBound (w r))
      (f : ℤ → ℂ) (_hf : OneBound f)
      (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
      (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
      (_hl : ∀ x ∈ S, formWeight e p B w f x ≠ 0 →
        Ideal.absNorm c * X ≤ Ideal.absNorm (gen x)),
    ‖target (normCut e X) z (targetWeight S (formWeight e p B w f) c)‖ ≤
      sieveResponse e D X (normCut e X) (lowerCut m X) z B.length m s k f := by
  filter_upwards [integer_sieve e hK D hm (by omega : 2 ≤ s) (by omega : 0 < q) hk,
    eventual_window e hq m,parameter_norm T hs',eventually_ge_atTop 1]
    with X hi hz hT hX
  obtain ⟨z,hu,huz,hzx,hg,hpow,hcut⟩ := hz
  refine ⟨z,hu,huz,hzx,hpow,?_⟩
  intro S c hc hcT p B hp hb hD w hw f hf hS hs hl
  refine hi (normCut e X) (lowerCut m X) z hu huz (hzx.trans (normCut_lower e))
    le_rfl hg S c ((Nat.mul_le_mul_right _ hcT).trans hT)
    p B hp hb hD w hw f hf hS hs (height_cutoff e hX hc hS hl) ?_
  intro x hx hfx
  exact ⟨(Nat.mul_le_mul_left _ hzx).trans (hl x hx hfx),
    ((normCut_mem e (hS x hx)).trans_lt hcut).trans_le
      (Nat.le_mul_of_pos_left _ (norm_pos hc))⟩

end AstraMean.Lattice
#check AstraMean.Lattice.window_sieve
#print axioms AstraMean.Lattice.window_sieve
