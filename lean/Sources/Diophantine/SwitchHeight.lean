import DotsSwitchStrict
import DotsArithmeticFiber

/-! CP172. Recover D2 by square-switch data in the actual localizations
of the arithmetic coefficient ring. No local-global valuation theorem
or choice of a generator is postulated. -/
noncomputable section
namespace DotsCurve.Switch
open Horizontal
variable {A : Type*} [CommRing A]

def AtElement {p : A} (hp : Prime p) (L D p₀ : A) : Prop :=
  let _ := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let f := algebraMap A (Localization.AtPrime (Ideal.span {p}))
  Certificate (f L) (f D) (f p₀)

def AllHeights (L D p₀ : A) : Prop :=
  ∀ p : A, ∀ hp : Prime p, (Ideal.span {p}).height = 1 → AtElement hp L D p₀

theorem AtElement.emult [IsDomain A] {p L D p₀ : A} {hp : Prime p}
    (h : AtElement hp L D p₀) :
    emultiplicity p L ≤ emultiplicity p (D*p₀^2) := by
  let I := Ideal.span ({p} : Set A)
  let _ : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let f := algebraMap A (Localization.AtPrime I)
  have h' : Certificate (f L) (f D) (f p₀) := h
  have hd : f L ∣ f (D*p₀^2) := by rw [map_mul,map_pow]; exact h'.dvd
  obtain ⟨s,hs,he⟩ := (IsLocalization.toLocalizationMap I.primeCompl
    (Localization.AtPrime I)).map_dvd_map.mp hd
  have hn : ¬p ∣ s := fun h₁ => (Ideal.mem_primeCompl_iff.mp hs) (Ideal.mem_span_singleton.mpr h₁)
  have hle := emultiplicity_le_emultiplicity_of_dvd_right (a:=p) he
  rwa [emultiplicity_mul hp,emultiplicity_eq_zero.mpr hn,zero_add] at hle

theorem AllHeights.d2 [IsDomain A] [UniqueFactorizationMonoid A] {L D p₀ : A}
    (h : AllHeights L D p₀) (hL : L ≠ 0) (hD : D * p₀^2 ≠ 0) : D2 L D p₀ := by
  intro p hp hh
  have he := (h p hp hh).emult
  rwa [(FiniteMultiplicity.of_prime_left hp hL).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp hD).emultiplicity_eq_multiplicity,
    ENat.natCast_le_natCast,multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hD),
    multiplicity_pow hp] at he

end DotsCurve.Switch
#print axioms DotsCurve.Switch.AtElement.emult
#print axioms DotsCurve.Switch.AllHeights.d2