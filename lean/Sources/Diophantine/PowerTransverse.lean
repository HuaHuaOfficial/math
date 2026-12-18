import DotsHorizontalDivision

/-! CP143. Horizontal division over a genuine power-series ring.
R may already include tame formal variables. The hypothesis on the
constant coefficient is taken after residue reduction of R. -/
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {π : R}

theorem constant_map (ρ : R →+* S) (y : PowerSeries R) :
    constantCoeff (PowerSeries.map ρ y) = ρ (constantCoeff y) := by
  simpa only [coeff_zero_eq_constantCoeff] using coeff_map ρ 0 y

theorem lift_kernel (ρ : R →+* S) (hk : ∀ y, ρ y = 0 ↔ π ∣ y)
    (z : PowerSeries R) : PowerSeries.map ρ z = 0 ↔ C π ∣ z := by
  constructor
  · intro h
    have ha (n : ℕ) : ∃ y, coeff n z = π * y := by
      apply (hk _).mp
      rw [←coeff_map,h,map_zero]
    choose y hy using ha
    refine ⟨PowerSeries.mk y,PowerSeries.ext (fun n => ?_)⟩
    rw [coeff_C_mul,coeff_mk,hy]
  rintro ⟨y,rfl⟩
  rw [map_mul,map_C,(hk π).mpr (dvd_refl _),map_zero,zero_mul]

theorem lift_prime [IsDomain S] (ρ : R →+* S) (hk : ∀ y, ρ y = 0 ↔ π ∣ y)
    (hp : π ≠ 0) : Prime (C π) := by
  refine ⟨fun h => hp (C_injective (h.trans (map_zero C).symm)),?_,?_⟩
  · intro hu
    have he : PowerSeries.map ρ (C π) = 0 := (lift_kernel ρ hk _).mpr (dvd_refl _)
    exact (hu.map (PowerSeries.map ρ)).ne_zero he
  intro x y h
  rw [←lift_kernel ρ hk,map_mul,mul_eq_zero,lift_kernel ρ hk,lift_kernel ρ hk] at h
  exact h

theorem constant_residue (ρ : R →+* S) (hk : ∀ y, ρ y = 0 ↔ π ∣ y)
    (z : PowerSeries R) : ρ (constantCoeff z) = 0 ↔ belongs (C π) X z := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (hk _).mp h
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show constantCoeff (z-C π*C a) = 0 by
      rw [map_sub,map_mul,constantCoeff_C,constantCoeff_C,ha,sub_self])
    exact ⟨C a,b,by linear_combination hb⟩
  rintro ⟨a,b,he⟩
  rw [he,map_add,map_mul,map_mul,constantCoeff_C,constantCoeff_X,zero_mul,add_zero,
    map_mul,(hk π).mpr (dvd_refl _),zero_mul]

theorem power_transverse [IsDomain S] (ρ : R →+* S) (hk : ∀ y, ρ y = 0 ↔ π ∣ y)
    (hp : π ≠ 0) (ht : π ∣ 2) (he : ∃ e : ℕ, (2:R) ∣ π^e)
    {L : PowerSeries R} (hL : ρ (constantCoeff L) ≠ 0) :
    Transverse (C π) X L := by
  refine ⟨lift_prime ρ hk hp,?_,?_,?_,?_,?_⟩
  · simpa only [map_ofNat] using map_dvd C ht
  · obtain ⟨e,he⟩ := he
    exact ⟨e,by simpa only [map_ofNat,map_pow] using map_dvd C he⟩
  · rw [←lift_kernel ρ hk,map_X]
    exact X_ne_zero
  · intro h
    exact hL ((constant_residue ρ hk L).mpr (by obtain ⟨a,ha⟩ := h; exact ⟨a,0,by simp [ha]⟩))
  intro y hy
  rw [←constant_residue ρ hk,map_mul,map_mul] at hy
  exact (constant_residue ρ hk y).mp ((mul_eq_zero.mp hy).resolve_left hL)

theorem power_division [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain S]
    (ρ : R →+* S) (hk : ∀ y, ρ y = 0 ↔ π ∣ y)
    (hp : π ≠ 0) (ht : π ∣ 2) (he : ∃ e : ℕ, (2:R) ∣ π^e)
    {L B : PowerSeries R} (hL : ρ (constantCoeff L) ≠ 0)
    (hB : ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ, belongs (test X n) L (2^k*B)) :
    L ∣ B := by
  apply (power_transverse ρ hk hp ht he hL).divide _ hB
  change ¬ IsUnit (X : PowerSeries R)
  rw [isUnit_iff_constantCoeff,constantCoeff_X]
  exact not_isUnit_zero

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.lift_kernel
#print axioms DotsCurve.Horizontal.power_transverse
#print axioms DotsCurve.Horizontal.power_division
