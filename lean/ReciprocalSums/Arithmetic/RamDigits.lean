import ReciprocalSums.Arithmetic.RamStrict
import ReciprocalSums.TameSymbols.Linear
import ReciprocalSums.TameSymbols.Compare

/-!
# Rigidity of the first coefficient and both dyadic second coefficients

It suffices that the action have nontrivial, conjugation-invariant first
coefficient and that its first two coefficients factor through a finite
number field containing the r-th roots of unity and unramified away from
the two tame places. No dyadic character value is assumed.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [hr : Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x : 𝓞 K} {F G : K →+* ℚ_[2]} {P : Γ K → PS} {s : K →+* K}

theorem ram_digits (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:𝓞 K)∣x-1)
    (hns : ¬IsSquare (f (bar (𝓞 K) x))) (hfg : Conjugate (𝓞 K) F G)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a)
    (hp : ActTo 4 P) (hs : ExtendsBar (𝓞 K) s)
    (hsq : ∀ σ, digit 1 P (resGal s σ)=digit 1 P σ)
    (hne : ∃ σ, digit 1 P σ≠0)
    (hun : UnramifiedTame f L) (h2 : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hζL : ∃ z : L, IsPrimitiveRoot z r)
    (hpL : ∀ σ, ∀ i ∈ ({1,2}:Finset ℕ), digit i P (resGal (algebraMap K L) σ)=0)
    {χ : Quad K} (hχ : Cuts (r:K) χ) :
    (∀ σ, coeff 1 (P σ)=bits χ σ) ∧ ∀ H : K →+* ℚ_[2], DyadicAction P H := by
  have hp1 (σ : Γ L) := hpL σ 1 (by simp)
  have hs1 : SupportedBit f (digit 1 P) := unramified_support hun.away hp1
  have hv := ram_vanish hd hd7 hδ hw hn hx hu hns hun h2 (linear_char hp) hp1
  have hlin := linear_rational hd hm hd7 hδ hw hn hx hN hu hns hfg (linear_char hp)
    hs1 (fun σ _ => hv F σ) (fun σ _ => hv G σ) hs hsq hne hχ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω K) r
  obtain ⟨Q,hq,hq1,hq2,hfix⟩ := cyclotomic hr8 hζ hχ ha
  have he (σ : Γ K) : coeff 1 (P σ)=coeff 1 (Q σ) :=
    (hlin σ).trans (hq1 σ).symm
  have ht (σ : Γ L) : difference P Q (resGal (algebraMap K L) σ)=0 := by
    rw [difference,hpL σ 2 (by simp),digit,cyclotomic_vanish hζ hfix hζL σ,coeff_one]
    simp
  have hg := ram_vanish hd hd7 hδ hw hn hx hu hns hun h2 (difference_char hp hq he) ht
  exact ⟨hlin,fun H => ⟨hv H,fun σ => (sub_eq_zero.mp (hg H σ)).trans ((hq2 H).2 σ)⟩⟩

end ReciprocalSums.TameSymbols
