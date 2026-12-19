import ReciprocalSums.TameSymbols.Radical
import ReciprocalSums.ScalarActions.Character

/-!
# The dyadic radical 5 and its cup obstruction

At the local field ℚ₂ the nonzero symbol (5,a) is simply the valuation
parity of a. The calculation uses the actual additive Hilbert symbol.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.Arithmetic.Scalar ReciprocalSums.HilbertSymbols
open scoped Classical

def fiveUnit : ℚ_[2]ˣ := Units.mk0 5 (by norm_num)
def urFive : Quad ℚ_[2] := character fiveUnit

theorem five_cut : Cuts (5:ℚ_[2]) urFive := cuts_character fiveUnit

theorem five_bits : ord (5:ℚ_[2])=0 ∧ eps 5=0 ∧ omg 5=1 := by
  have h : ‖((5:ℕ):ℚ_[2])‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have h' : ‖(5:ℚ_[2])‖=1 := by simpa using h
  have he : digit8 5=5 := by
    simpa using digit8_int 5 (by simpa using h')
  rw [ord_unit h',eps,omg,he]
  decide

theorem five_slot {z : Classes ℚ_[2]} (h : squareEquiv ℚ_[2] z=urFive) :
    bitMap z=slot 0 0 1 := by
  have he : z=classMap ℚ_[2] fiveUnit := (squareEquiv ℚ_[2]).injective h
  rw [he,bitMap_mk]
  change slot (ord (5:ℚ_[2])) (eps 5) (omg 5)=_
  rw [five_bits.1,five_bits.2.1,five_bits.2.2]

theorem five_H (a : ℚ_[2]) : H 5 a=ord a := by
  rw [H_two,Htwo,five_bits.1,five_bits.2.1,five_bits.2.2,zero_mul,zero_mul,zero_add,zero_add,mul_one]

theorem five_cup_odd {z : Classes ℚ_[2]} (ho : (bitMap z).toAdd.1=1) :
    ¬CupZero urFive (squareEquiv ℚ_[2] z) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Squares ℚ_[2]) z
  apply cup_obstruction five_cut (cuts_character u) (RingHom.id ℚ_[2])
  change H 5 (u:ℚ_[2])=1
  rw [five_H]
  exact ho

variable {K : Type} [Field K] [CharZero K]
theorem bits_restrict (F : K →+* ℚ_[2]) (z : Classes K) (σ : Γ ℚ_[2]) :
    ReciprocalSums.TameSymbols.bits (squareEquiv K z) (resGal F σ)=
      ReciprocalSums.TameSymbols.bits (squareEquiv ℚ_[2] (classPush F z)) σ := by
  rw [←restrict_class]
  rfl

end ReciprocalSums.TameSymbols
