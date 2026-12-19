import ReciprocalSums.TraceDivisibility.Read
import Mathlib.NumberTheory.Height.NumberField

/-! Using the actual two-power quotient transfer and Northcott over
the companion itself, obtain genuine finite generation by descent. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation Height WeierstrassCurve
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

theorem cut_mod (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Finite (ModTwo (fieldParam χ m)) := by
  obtain ⟨h₀,h₁,-,-,-,-,-,hf,-⟩ := s.gates
  let : Finite (ModTwo m) := finite_mod_two h₀.ne' h₁.ne
  have he := actualIso s h hd 1
  unfold MQ mult at he
  rw [pow_one] at he
  have he' : ModTwo m ≃+ ModTwo (fieldParam χ m) := he
  exact Finite.of_surjective _ he'.surjective

theorem cut_fg (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : AddGroup.FG (Points (fieldParam χ m)) := by
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  let : FiniteDimensional ℚ (cutField χ) :=
    Module.finite_of_finrank_pos (by rw [companion_degree hd];decide)
  let : NumberField (cutField χ) := {}
  let : (E (fieldParam χ m)).IsElliptic := elliptic hn hl
  let : Finite (ModTwo (fieldParam χ m)) := cut_mod s h hd
  have hi : (doubled (fieldParam χ m)).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨_C,hC⟩ := Affine.approx_parallelogram_law (E (fieldParam χ m))
  refine AddCommGroup.fg_of_descent' hi (fun P => ?_) hC
  rw [Affine.Point.naiveHeight_eq_logHeight]
  exact logHeight_nonneg _

end ReciprocalSums.TraceDivisibility
