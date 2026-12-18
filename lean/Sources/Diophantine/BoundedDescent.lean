import DotsTameTransfer

/-! CP160. Bounded divisibility descends across extension of constants.
Use one basis vector, not a splitting of the ring or a normalized
trace. This works for any nonzero free extension, without a rank bound. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

theorem bounded_dvd {a b : R} :
    bounded R a ∣ bounded R b ↔ ∃ k : ℕ, a ∣ 2^k*b := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (2:R) u
    have he : bounded R ((2:R)^n*b) = bounded R (a*y) := by
      change u * (bounded R 2)^n = bounded R y at hy
      rw [map_mul,map_pow,hu,mul_comm (bounded R 2 ^ n),mul_assoc,map_mul,hy]
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (2:R) he
    exact ⟨m+n,2^m*y,by rw [pow_add,mul_assoc,hm]; ring⟩
  rintro ⟨k,h⟩
  have hu : IsUnit (bounded R 2) := IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow k).dvd_mul_left.mp
  rw [←map_pow,←map_mul]
  exact map_dvd _ h

def extendBounded (f : R →+* S) : invertTwo R →+* invertTwo S :=
  IsLocalization.Away.lift (2:R)
    (g:=(bounded S).comp f)
    (by rw [RingHom.comp_apply,map_ofNat]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem extend_apply (f : R →+* S) (a : R) :
    extendBounded f (bounded _ a) = bounded _ (f a) := by
  exact IsLocalization.Away.lift_eq _ _ _

def extendSeries (f : R →+* S) : invertTwo (PowerSeries R) →+* invertTwo (PowerSeries S) :=
  extendBounded (PowerSeries.map f)

theorem extend_series_apply (f : R →+* S) (a : PowerSeries R) :
    extendSeries f (bounded _ a) = bounded _ (PowerSeries.map f a) :=
  extend_apply _ _

variable [Algebra R S]

def coordinate (f : S →ₗ[R] R) (g : PowerSeries S) : PowerSeries R :=
  PowerSeries.mk fun i => f (coeff i g)

theorem coordinate_mul (f : S →ₗ[R] R) (a : PowerSeries R) (b : PowerSeries S) :
    coordinate f (PowerSeries.map (algebraMap R S) a * b) = a * coordinate f b := by
  apply PowerSeries.ext
  intro n
  rw [coordinate,coeff_mk,coeff_mul,coeff_mul,map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [coeff_map,←Algebra.smul_def,map_smul,smul_eq_mul,coordinate,coeff_mk]

theorem coordinate_C (f : S →ₗ[R] R) {y : S} (hy : f y = 1) :
    coordinate f (C y) = 1 := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i = 0 <;> simp [coordinate,coeff_C,coeff_one,hi,hy]

theorem series_reflects_dvd [Nontrivial S] [Module.Free R S] {a b : PowerSeries R}
    (h : PowerSeries.map (algebraMap R S) a ∣ PowerSeries.map (algebraMap R S) b) :
    a ∣ b := by
  classical
  let e := Module.Free.chooseBasis R S
  obtain ⟨i⟩ := e.index_nonempty
  have hi : e.coord i (e i) = 1 := by simp [Module.Basis.coord_apply]
  obtain ⟨z,hz⟩ := h
  refine ⟨coordinate (e.coord i) (z*C (e i)),?_⟩
  rw [←coordinate_mul,←mul_assoc,←hz,coordinate_mul,coordinate_C _ hi,mul_one]

theorem bounded_reflects_dvd [Nontrivial S] [Module.Free R S] {a b : PowerSeries R}
    (h : extendSeries (algebraMap R S) (bounded _ a) ∣
        extendSeries (algebraMap R S) (bounded _ b)) :
    bounded _ a ∣ bounded _ b := by
  rw [extend_series_apply,extend_series_apply,bounded_dvd] at h
  obtain ⟨k,hk⟩ := h
  refine bounded_dvd.mpr ⟨k,series_reflects_dvd (S:=S) ?_⟩
  rwa [map_mul,map_pow,map_ofNat]

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.bounded_dvd
#print axioms DotsCurve.Horizontal.bounded_reflects_dvd