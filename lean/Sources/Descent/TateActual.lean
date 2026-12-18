import ReceiverTateLogTrace
import ReceiverFullMoment

/-! The logarithm used in the recovered discrete distributions really
is −log/48 at the chosen arithmetic place, with integral finite Fourier
values and exact odd total mass. This does not assert uniform boundedness
of the *inverse* Fourier coefficients. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
local notation "K₂" => ℂ_[2]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q n : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem actual_supported (σ : ℂ →+* K₂) (hd : 2∣N) (hm : p%8=7)
    (J : (Ideal A)⁰) (hi : Clean J.val 2) (ψ : AddChar (M (n+1)) K₂)
    {x : M (n+1)} (hx : ¬ IsUnit x) :
    distribution S o (eisLog σ) J.val ψ x = 0 :=
  supported S o _ hd hm J hi (eisLog_cancel σ) ψ hx

include hσ

theorem actual_integral (hd : 2∣N) (hm : p%8=7) (J : (Ideal A)⁰) (hi : Clean J.val 2)
    (ψ : AddChar (M n) K₂) (hp : ψ.IsPrimitive) (x : M n) :
    ‖integral ψ (distribution S o (eisLog σ) J.val ψ) x‖ ≤ 1 := by
  rw [distribution,recover_at ψ hp,Function.comp_apply,eisLog,norm_neg]
  exact Near.integral (table_close S o hσ hd hm J hi _ _)

theorem actual_mass (hd : 2∣N) (hm : p%8=7) (B : Reps A N q)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    (ψ : AddChar (M n) K₂) (hp : ψ.IsPrimitive) :
    (∑ c, ∑ x, distribution S o (eisLog σ) (B.rep c).val ψ x) = -incl S.L ∧
    ‖∑ c, ∑ x, distribution S o (eisLog σ) (B.rep c).val ψ x‖ = 1 := by
  simp_rw [center_mass S o _ _ ψ hp]
  rw [logTrace S o hσ hd hm B hu,norm_neg,incl_norm,PadicInt.isUnit_iff.mp S.unit]
  exact ⟨rfl,rfl⟩

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.actual_supported
#print axioms DotsCurve.Center.Receiver.CM.Tate.actual_integral
#print axioms DotsCurve.Center.Receiver.CM.Tate.actual_mass