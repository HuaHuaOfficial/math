import DotsSwitchRatio

/-! CP166. Integrality is tested at one pair with nonzero numerator.
At a nonsurplus fiber no rational trivialization is needed: there
exists a test denominator that is a unit. -/
noncomputable section
namespace DotsCurve.Switch
open Matrix Center Module IsLocalRing

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

structure Datum (I R : Type*) [Fintype I] [CommRing R] where
  M : Matrix I I R
  y : I → R
  g : I → R
  hy : M *ᵥ y = 0
  hg : g ᵥ* M = 0
  hn : y ≠ 0

namespace Datum
variable (d : Datum I R)

def numerator (u ℓ : I → R) := (d.g ⬝ᵥ u) * (ℓ ⬝ᵥ d.y)
def denominator (u ℓ : I → R) := (d.M + vecMulVec u ℓ).det
def Integral : Prop := ∃ t : R, ∀ u ℓ, d.numerator u ℓ = t * d.denominator u ℓ

theorem Integral.test {d : Datum I R} (h : d.Integral) (u ℓ : I → R) :
    d.denominator u ℓ ∣ d.numerator u ℓ := by
  obtain ⟨t,ht⟩ := h
  rw [ht]
  exact dvd_mul_left _ _

variable [IsDomain R]

theorem integral_of_one {v k : I → R} (hne : d.denominator v k ≠ 0)
    (h : d.denominator v k ∣ d.numerator v k) : d.Integral := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t, fun u ℓ => mul_left_cancel₀ hne ?_⟩
  have he : d.denominator u ℓ * d.numerator v k = d.denominator v k * d.numerator u ℓ :=
    repair_ratio (singular_of_cycle d.hy d.hn) d.hy d.hg u v ℓ k
  rw [←he,ht]
  ring

theorem integral_of_test {v k : I → R} (hne : d.numerator v k ≠ 0)
    (h : d.denominator v k ∣ d.numerator v k) : d.Integral :=
  d.integral_of_one (ne_zero_of_dvd_ne_zero hne h) h

variable [IsLocalRing R]
def excess := finrank (ResidueField R) (Center.fiber d.M (residue R)).ker

theorem terminal (h : d.excess ≤ 1) : d.Integral := by
  obtain ⟨v,w,hvw⟩ := unit_repair h
  exact d.integral_of_one (v:=v) (k:=w) hvw.ne_zero hvw.dvd

end Datum
end DotsCurve.Switch
#print axioms DotsCurve.Switch.Datum.integral_of_test
#print axioms DotsCurve.Switch.Datum.terminal