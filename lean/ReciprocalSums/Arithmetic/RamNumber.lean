import ReciprocalSums.Arithmetic.RamSupport
import ReciprocalSums.TameSymbols.Transverse

/-!
# Actual unramified number-field conditions imply scalar support
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open IsDedekindDomain NumberField ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {q : Γ K → ZMod 2}

theorem prime_even (v : HeightOneSpectrum (𝓞 K))
    (hun : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (u : Kˣ) (h : IsSquare (algebraMap K L (u:K))) :
    v.valuationOfNeZeroMod 2 (classMap K u)=1 := by
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨P,hP,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) v.asIdeal
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := ho
  exact valuation_square v w (hun.ramificationIdx_eq_one ho) u h

variable [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {r : ℕ} [Fact r.Prime]
    {f : 𝓞 K →+* ZMod r}

def UnramifiedAway (f : 𝓞 K →+* ZMod r)
    (L : Type) [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    v ∉ insert (place f) (insert (place (f.comp (bar (𝓞 K)))) (dyadicPlaces (𝓞 K))) →
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal

theorem unramified_support (hun : UnramifiedAway f L)
    (h : ∀ σ, q (resGal (algebraMap K L) σ)=0) : SupportedBit f q := by
  intro z hz
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Squares K) z
  have hs := restrict_square (algebraMap K L) u (fun σ => (hz _).symm.trans (h σ))
  exact fun v hv => prime_even v (hun v hv) u hs

end ReciprocalSums.TameSymbols
