import ReciprocalSums.Arithmetic.RamBasic
import ReciprocalSums.TameSymbols.Factor
import ReciprocalSums.QuadraticOrders.At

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

theorem residual_vanish (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt e δ α n S τ f x)
    (hp : ActTo 4 P) (hs : ExtendsBar (𝓞 K) s)
    (hsq : ∀ σ, digit 1 P (resGal s σ)=digit 1 P σ)
    (hne : ∃ σ, digit 1 P σ≠0)
    (hun : UnramifiedTame f L)
    (hpL : ∀ σ, ∀ i ≤ 2, coeff i (P (resGal (algebraMap K L) σ))=coeff i 1)
    (hc : CocTo 3 P c) (hb : LocalBoundary F P c)
    (hM : UnramifiedAway f M) (hcM : FactorsTo 2 (algebraMap K M) c) :
    ∀ σ, coeff 0 (c σ)=0 := by
  obtain ⟨χ,hχ⟩ := cuts_exists (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:K)≠0)
  obtain ⟨G,hfg⟩ := conjugate_exists (𝓞 K) F
  obtain ⟨hlin,hdy⟩ := tame_digits_of_field hd hm hd7 hδ hw h.mod8 h.odd h.principal
    h.norm h.primary h.conjugate hfg h.two_root hp hs hsq hne hun hpL hχ
  have hc2 := coc_lower hc (by decide : 2 ≤ 3)
  intro σ
  by_contra hσ
  apply hσ
  refine transverse_unramified hd hm hd7 hδ hw h.mod8 h.odd h.principal h.norm
    h.primary h.conjugate hfg hχ hp hc hlin (hdy F) (hdy G) hb hM ?_ ?_ σ
  · intro ρ
    rw [factor_action hp.1 hc2 hcM hσ ρ 2 le_rfl,coeff_one]
    simp
  exact fun ρ i hi => factor_zero hp.1 hc2 hcM ρ i (by omega)

end ReciprocalSums.TameSymbols
