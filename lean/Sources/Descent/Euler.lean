import ReceiverTame
import ReceiverDigit
import DotsResidualEuler

/-! CP155, now with *specified* arithmetic translations and an
independent proof of the constant term for the Eisenstein ratio.
This is not yet an elliptic-curve comparison theorem. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open NumberField PowerSeries DotsCurve.Horizontal
open scoped Classical

namespace Dyadic

/-- Index in the actual additive local line, i.e. the number of
cosets modulo all local multiples of b. -/
def index (b : ℤ_[2]) : ℕ :=
  Nat.card (ℤ_[2] ⧸ Ideal.span {b})

theorem index_exact {b : ℤ_[2]} (hb : b ≠ 0) : index b = 2^b.valuation := by
  have h : Ideal.span {b} = RingHom.ker (red b.valuation) := by
    rw [red,PadicInt.ker_toZModPow]
    nth_rewrite 1 [PadicInt.unitCoeff_spec hb]
    rw [Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hb).isUnit]
  let E := (Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective
    (red_onto b.valuation))
  rw [index,Nat.card_congr E.toEquiv,Nat.card_eq_fintype_card,ZMod.card]

end Dyadic

variable {k : Type} [Field k] [CharP k 2] (ρ : ℤ_[2] →+* k)
variable {L : Type} [Field L] [NumberField L] {p N q : ℕ} [Fact p.Prime] [Fact q.Prime]

def depleteBoth (ρ : ℤ_[2] →+* k) (N : ℕ) (b : ℕ → ℤ_[2])
    (F G : PowerSeries k) : PowerSeries k := F*G*measures ρ (tame N) b

namespace WithEis
variable {X : WithEis L p N q} {b : ℕ → ℤ_[2]}

theorem order_deplete (h : X.Marked b) {F G : PowerSeries k}
    (hf : constantCoeff F = ρ (-X.S.L)) (hg : constantCoeff G = ρ (-X.S.L)) :
    order (depleteBoth ρ N b F G) =
      ↑(∑ r ∈ tame N, 4 * Dyadic.index (b r) : ℕ) := by
  have hne : ∀ r ∈ tame N, b r ≠ 0 := by
    intro r hr
    obtain ⟨_,_,_,_,_,hr'⟩ := h r hr
    exact hr'
  have hu := (X.S.unit.neg.map ρ).ne_zero
  have hf' : order F=0 := by
    by_contra hh
    exact hu (hf.symm.trans (order_ne_zero_iff_constCoeff_eq_zero.mp hh))
  have hg' : order G=0 := by
    by_contra hh
    exact hu (hg.symm.trans (order_ne_zero_iff_constCoeff_eq_zero.mp hh))
  rw [depleteBoth,order_mul,order_mul,hf',hg',zero_add,zero_add,
    same_product ρ (fun _ hr => tame_odd hr), arithmetic_order ρ hne]
  congr 1
  exact Finset.sum_congr rfl fun r hr => by rw [Dyadic.index_exact (hne r hr)]

theorem concrete_ne (h : X.Marked b) :
    depleteBoth ρ N b (C (ρ (-X.S.L))) (C (ρ (-X.S.L))) ≠ 0 := by
  rw [← order_finite_iff_ne_zero,
    order_deplete ρ h (constantCoeff_C _) (constantCoeff_C _)]
  exact WithTop.coe_lt_top _

end WithEis
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.index_exact
#print axioms DotsCurve.Center.Receiver.CM.WithEis.order_deplete
#print axioms DotsCurve.Center.Receiver.CM.WithEis.concrete_ne