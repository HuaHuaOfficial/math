import DotsCharacterDVR

/-! CP159. Height-one arithmetic, before extending constants.
D2 is recorded with denominators cleared: v(L) ≤ v(D) + 2v(p₀).
In particular no integrality of L/D is smuggled into the statement. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A]

def D2 (L D p₀ : A) : Prop :=
  ∀ p : A, Prime p → (Ideal.span {p}).height = 1 →
    multiplicity p L ≤ multiplicity p D + 2 * multiplicity p p₀

theorem D2.dvd [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    {L D p₀ : A} (h : D2 L D p₀) (hL : L ≠ 0) : L ∣ D * p₀^2 := by
  by_cases h0 : D * p₀^2 = 0
  · rw [h0]
    exact dvd_zero _
  apply (UniqueFactorizationMonoid.dvd_iff_multiplicity_le hL h0).mpr
  intro p hp
  rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp h0),multiplicity_pow hp]
  exact h p hp (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit)

abbrev Fiber (O : Type*) [CommRing O] (n : ℕ) :=
  invertTwo (PowerSeries (RootRing O n))

theorem root_ne_two_zero {O : Type*} [CommRing O] [IsDomain O]
    (h : Irreducible (2:O)) (n : ℕ) : (2:RootRing O n) ≠ 0 := by
  intro hz
  apply h.ne_zero
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (shift_monic O n) (shift_pos O n)
  rw [map_ofNat,map_zero]
  exact hz

theorem fiber_arithmetic {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (h : Irreducible (2:O)) (n : ℕ) :
    IsDomain (Fiber O n) ∧ IsNoetherianRing (Fiber O n) ∧
      UniqueFactorizationMonoid (Fiber O n) := by
  obtain ⟨hd,hv,_⟩ := value_ring h n
  have h₂ : (2:PowerSeries (RootRing O n)) ≠ 0 := by
    intro hz
    apply root_ne_two_zero h n
    simpa only [map_ofNat,map_zero] using congrArg constantCoeff hz
  exact ⟨IsLocalization.Away.isDomain _ h₂,
    IsLocalization.isNoetherianRing (Submonoid.powers (2:PowerSeries (RootRing O n)))
      (Fiber O n) inferInstance, inferInstance⟩

theorem two_adic_irreducible : Irreducible (2:ℤ_[2]) := by
  simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)

abbrev ArithmeticFiber := Fiber ℤ_[2]

theorem arithmetic_dvd {n : ℕ} {L D p₀ : ArithmeticFiber n}
    (h : D2 L D p₀) (hL : L ≠ 0) : L ∣ D * p₀^2 := by
  obtain ⟨hd,hn,hu⟩ := fiber_arithmetic two_adic_irreducible n
  exact h.dvd hL

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.fiber_arithmetic
#print axioms DotsCurve.Horizontal.arithmetic_dvd