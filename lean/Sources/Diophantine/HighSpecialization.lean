import DotsSwitchCenter

/-! CP194. The high character test survives arbitrary specialization
of the *bounded* arithmetic fiber to a nonzero ring, in particular
at every DVR residue field above it. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

def rootToFiber (n : ℕ) : RootRing ℤ_[2] n →+* ArithmeticFiber n :=
  (bounded _).comp C

def coeffTo (π : ArithmeticFiber n →+* R) : ℤ_[2] →+* R :=
  (π.comp (rootToFiber n)).comp (AdjoinRoot.of (shift ℤ_[2] n))

def ζAt (π : ArithmeticFiber n →+* R) :=
  π (rootToFiber n (character ℤ_[2] n))

omit [Nontrivial R] in
theorem two_unit (π : ArithmeticFiber n →+* R) : IsUnit (2:R) := by
  have h : IsUnit (bounded _ (2:PowerSeries (RootRing ℤ_[2] n))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_ofNat] at h
  simpa only [map_ofNat] using h.map π

theorem coeffTo_injective (π : ArithmeticFiber n →+* R) : Function.Injective (coeffTo π) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  have h : IsUnit (coeffTo π a) := by
    rw [PadicInt.unitCoeff_spec hn,map_mul,map_pow,Nat.cast_ofNat,map_ofNat]
    exact ((PadicInt.unitCoeff hn).isUnit.map _).mul ((two_unit π).pow _)
  exact h.ne_zero ha

theorem charzero_fiber (π : ArithmeticFiber n →+* R) : CharZero R := by
  refine ⟨fun a b h => ?_⟩
  apply (Nat.cast_injective (R:=ℤ_[2]))
  apply coeffTo_injective π
  rwa [map_natCast,map_natCast]

theorem zeta_high (π : ArithmeticFiber n →+* R) {r : ℕ} (hr : r+2 ≤ n) :
    (ζAt π ^ (2^r))^4 ≠ 1 := by
  intro h
  have he : ζAt π ^ (2^n)=1 := by
    have hh : 2^n=(2^r*4)*2^(n-(r+2)) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,Nat.add_sub_of_le hr]
    rw [hh,pow_mul,pow_mul,h,one_pow]
  have hf : ζAt π ^ (2^n)= -1 := by
    rw [ζAt,←map_pow,←map_pow,half_period,map_neg,map_one,map_neg,map_one]
  have hn := (two_unit π).ne_zero
  exact hn (by linear_combination hf - he)

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.charzero_fiber
#print axioms DotsCurve.Horizontal.zeta_high