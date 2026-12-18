import AstraRayLinear

/-!
# Uniqueness and change of precision of the tame action

At every level the signed character with a prescribed generator is unique.
No compatibility choices between levels are necessary.
-/
set_option autoImplicit false
noncomputable section
namespace AstraRay
open G5.AstraFrob G5.AstraOnePlace AstraSelmer AstraTame PowerSeries
open scoped Classical

variable {H : Subgroup GI} {s : H} {r n k : ℕ}
    {χ ψ : H →* Digit n}

theorem determined (ht : TestAt (relations H r) s)
    (hχ : Continuous χ) (hψ : Continuous ψ)
    (h₁ : ∀ x ∈ relations H r, χ x=1)
    (h₂ : ∀ x ∈ relations H r, ψ x=1) (hs : χ s=ψ s) : χ=ψ := by
  apply div_eq_one.mp
  apply ht.digit_zero
  · exact hχ.div' hψ
  · intro x hx
    rw [MonoidHom.div_apply,h₁ x hx,h₂ x hx,div_one]
  rw [MonoidHom.div_apply,hs,div_self']

theorem Signed.unique (hχ : Signed r s χ) (ht : TestAt (relations H r) s)
    (hψ : Signed r s ψ) : χ=ψ :=
  determined ht hχ.1 hψ.1 hχ.kills hψ.kills (hχ.2.1.trans hψ.2.1.symm)

def reduce (h : k ≤ n) : Digit n →* Digit k :=
  (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^k))).toAddMonoidHom.toMultiplicative

theorem Signed.restrict (hχ : Signed r s χ) (h : k ≤ n) :
    Signed r s ((reduce h).comp χ) := by
  refine ⟨(show Continuous (reduce h) from continuous_of_discreteTopology).comp hχ.1,?_,?_,?_⟩
  · rw [MonoidHom.comp_apply,hχ.2.1]
    exact congrArg Multiplicative.ofAdd (map_one (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^k))))
  · intro x hx
    rw [MonoidHom.comp_apply,hχ.2.2.1 x hx,map_one]
  intro u hu x y hy
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hχ.2.2.2 u hu x y hy,map_inv]

theorem Signed.coeff_eq (hχ : Signed r s χ) (ht : TestAt (relations H r) s)
    {φ : H →* Digit k} (hφ : Signed r s φ) (h : k ≤ n)
    {K : Type} [Field K] (ρ : Γ K →* H) (σ : Γ K) {j : ℕ} (hj : j<2^k) :
    coeff j (series (χ.comp ρ) σ)=coeff j (series (φ.comp ρ) σ) := by
  let π := ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^k))
  let x := ρ σ
  have hmod : (χ x).toAdd.val ≡ (φ x).toAdd.val [MOD 2^k] := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val (φ x).toAdd,
      ←map_natCast π,ZMod.natCast_zmod_val]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun ((hχ.restrict h).unique ht hφ) x)
  exact (twist_low hj _).trans ((congrArg (fun t => coeff j (twist t))
    (show (χ x).toAdd.val%(2^k)=(φ x).toAdd.val%(2^k) from hmod)).trans (twist_low hj _).symm)

theorem Signed.all_powers (hχ : Signed r s χ) (ht : TestAt (relations H r) s)
    (hψ : Continuous ψ) (hu : ∀ x ∈ relations H r, ψ x=1) :
    ∃ a : ℕ, ∀ x, ψ x=χ x^a := by
  obtain ⟨a,ha⟩ := digit_spans hχ.2.1 (ψ s)
  let π : Digit n →* Digit n := powMonoidHom a
  have hc : Continuous π := continuous_of_discreteTopology
  have he : ψ=π.comp χ := by
    apply determined ht hψ (hc.comp hχ.1) hu
    · intro x hx
      rw [MonoidHom.comp_apply,hχ.kills x hx,map_one]
    rw [map_pow] at ha
    exact ha.symm
  exact ⟨a,fun x => DFunLike.congr_fun he x⟩

end AstraRay
#print axioms AstraRay.Signed.unique
#print axioms AstraRay.Signed.coeff_eq
#print axioms AstraRay.Signed.all_powers
