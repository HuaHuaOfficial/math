import ReciprocalSums.Arithmetic.RamDigits
import ReciprocalSums.Arithmetic.RamConj
import ReciprocalSums.Arithmetic.RamTwo
import ReciprocalSums.Arithmetic.CycloSupport

/-!
# Low coefficients from a genuine finite field of definition

It suffices that the first two nonconstant coefficients factor through
an extension unramified off the split pair. The comparison roots of
unity and the absolute dyadic ramification condition are derived.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [hr : Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x : 𝓞 K} {F G : K →+* ℚ_[2]} {P : Γ K → PS} {s : K →+* K}

theorem tame_digits_of_field (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:𝓞 K)∣x-1)
    (hns : ¬IsSquare (f (bar (𝓞 K) x))) (hfg : Conjugate (𝓞 K) F G)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a)
    (hp : ActTo 4 P) (hs : ExtendsBar (𝓞 K) s)
    (hsq : ∀ σ, digit 1 P (resGal s σ)=digit 1 P σ)
    (hne : ∃ σ, digit 1 P σ≠0)
    (hun : UnramifiedTame f L)
    (hpL : ∀ σ, ∀ i ≤ 2, coeff i (P (resGal (algebraMap K L) σ))=coeff i 1)
    {χ : Quad K} (hχ : Cuts (r:K) χ) :
    (∀ σ, coeff 1 (P σ)=bits χ σ) ∧ ∀ H : K →+* ℚ_[2], DyadicAction P H := by
  let M := CyclotomicField r L
  have hm' : d%8=7 := by omega
  have hun' : UnramifiedTame f M := cyclo_tame hn hx hN hun
  have h2 := ram_two hd hm' hδ hw hr8 hun'
  have hz : ∃ z : M, IsPrimitiveRoot z r := ⟨_,IsCyclotomicExtension.zeta_spec r L M⟩
  refine ram_digits hd hm hd7 hδ hw hr8 hn hx hN hu hns hfg ha hp hs hsq hne hun' h2 hz ?_ hχ
  intro σ i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rw [digit,act_tower (act_lower hp (by decide : 2 ≤ 4)) hpL σ i (by omega),coeff_one]
  rw [ite_eq_right (by omega)]

end ReciprocalSums.TameSymbols
