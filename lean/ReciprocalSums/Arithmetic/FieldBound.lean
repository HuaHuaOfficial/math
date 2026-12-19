import ReciprocalSums.Arithmetic.RamUniversal
import ReciprocalSums.Arithmetic.FieldPrecision

/-!
# Finite scalar obstruction with independent fields of definition

The first two action coefficients factor through L/K, unramified away
from the split pair. The cocycle factors through M/K, with additional
ramification at two allowed. Neither field is required to contain the
comparison roots of unity.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer PowerSeries ReciprocalSums.Primary ReciprocalSums.Frobenius
open scoped Classical
variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field M] [NumberField M] [Algebra K M]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [hr : Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x α : 𝓞 K} {F : K →+* ℚ_[2]} {P c : Γ K → PS} {s : K →+* K}
    {S : Finset ℕ} {e : 𝓞 K →+* ZI} {τ : GI}

theorem field_bound {j : ℕ} {b : PS} (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt e δ α n S τ f x)
    (hp : ActTo (max 4 (j+3)) P) (hs : ExtendsBar (𝓞 K) s)
    (hsq : ∀ σ, digit 1 P (resGal s σ)=digit 1 P σ)
    (hne : ∃ σ, digit 1 P σ≠0)
    (hun : UnramifiedTame f L)
    (hpL : ∀ σ, ∀ i ≤ 2, coeff i (P (resGal (algebraMap K L) σ))=coeff i 1)
    (hc : CocTo (j+3) P c)
    (hb : ∀ σ, ∀ i ≤ j+1, coeff i (c (resGal F σ))=coeff i ((P (resGal F σ)-1)*b))
    (hM : UnramifiedAway f M) (hcM : FactorsTo (j+3) (algebraMap K M) c) :
    ∀ σ, X^(j+1) ∣ c σ-(P σ-1)*b := by
  have hp4 := act_lower hp (le_max_left _ _)
  obtain ⟨χ,hχ⟩ := cuts_exists (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:K)≠0)
  obtain ⟨G,hfg⟩ := conjugate_exists (𝓞 K) F
  obtain ⟨hlin,hdy⟩ := tame_digits_of_field hd hm hd7 hδ hw h.mod8 h.odd h.principal
    h.norm h.primary h.conjugate hfg h.two_root hp4 hs hsq hne hun hpL hχ
  refine field_precision ?_ (hdy F) (act_lower hp (le_max_right _ _)) hc hcM hb
  intro u hu hbu hP huM
  exact transverse_unramified hd hm hd7 hδ hw h.mod8 h.odd h.principal h.norm
    h.primary h.conjugate hfg hχ hp4 hu hlin (hdy F) (hdy G) hbu hM hP huM

end ReciprocalSums.TameSymbols
