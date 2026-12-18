import ReceiverTateNorm
import ReceiverLowering
import Mathlib.Data.Nat.Totient

/-! Descent from 2-adic representatives to the finite CM points. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n k : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2]) (I : Ideal A)

def lift (u : U n) : ℤ_[2]ˣ := (redU_onto (show 1≤n+2 by omega) u).choose

theorem lift_spec (u : U n) : redU (n+2) (lift u) = u :=
  (redU_onto (show 1≤n+2 by omega) u).choose_spec

def descendant (u : U n) (k : ℕ) := H o e I k (lift u)

theorem lift_sub (u : ℤ_[2]ˣ) (hk : k ≤ n+2) :
    descendant o e I (redU (n+2) u) k = H o e I k u :=
  H_eq o e I (congrArg Units.val (lift_spec (n:=n) (redU (n+2) u))) hk

theorem descendant_top (F : Fibre e o n) (u : U n) :
    descendant o e I u (n+2) = F.orbit I u := by
  unfold descendant
  rw [linked o e F,lift_spec]

theorem projected (u : U n) (hk : k ≤ n+1) :
    descendant o e I (flip n * u) k = descendant o e I u k := by
  obtain ⟨t,rfl⟩ := redU_onto (show 1 ≤ n+2 by omega) u
  rw [flip_spec,lift_sub o e I _ (by omega),lift_sub o e I _ (by omega)]
  exact H_step o e I t hk

def deltaF (u : U n) (k : ℕ) : ℂ :=
  Delta ((descendant o e I u k).map o.i.toAddMonoidHom)

def etaF (u : U n) : ℂ := E o e I n (lift u)

theorem deltaF_red (u : ℤ_[2]ˣ) (hk : k ≤ n+2) :
    deltaF o e I (redU (n+2) u) k = D o e I k u := by
  unfold deltaF;rw [lift_sub o e I _ hk];rfl

theorem etaF_red (u : ℤ_[2]ˣ) :
    etaF o e I (redU (n+2) u) = E o e I n u := by
  change (deltaF o e I (redU (n+2) u) (n+2)*_)^2*
    (deltaF o e I (redU (n+2) u) n*_)/
    (deltaF o e I (redU (n+2) u) (n+1)*_)^3 = _
  rw [deltaF_red o e I _ le_rfl,deltaF_red o e I _ (by omega),deltaF_red o e I _ (by omega)]
  rfl

theorem cardinal (n : ℕ) : Fintype.card (U n) = 2^(n+1) := by
  unfold U
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two (n+1)]
  simp

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem norm_finite (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) (u : U n) :
    etaF o e J.val u * etaF o e J.val (flip n * u) = 1 := by
  obtain ⟨t,rfl⟩ := redU_onto (show 1 ≤ n+2 by omega) u
  rw [flip_spec,etaF_red,etaF_red]
  exact norm o e hd J hi t.isUnit n

theorem ratio_finite (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) (u : U n) :
    etaF o e J.val u = -deltaF o e J.val u (n+2) / deltaF o e J.val (flip n*u) (n+2) := by
  obtain ⟨t,rfl⟩ := redU_onto (show 1 ≤ n+2 by omega) u
  rw [flip_spec,etaF_red,deltaF_red o e J.val _ le_rfl,deltaF_red o e J.val _ le_rfl]
  exact E_value o e hd J hi t.isUnit n

theorem all (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) (n : ℕ) :
    (∏ u : U n, etaF o e J.val u) = 1 := by
  let h := deltaF o e J.val (n:=n)
  have hn : ∀ u : U n, h u (n+2) ≠ 0 :=
    fun u => ne o e hd J hi (lift u).isUnit _
  have hm : (∏ u, h u (n+2)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u _ => hn u)
  have hr : (∏ u : U n, h (flip n*u) (n+2)) = ∏ u : U n, h u (n+2) :=
    Equiv.prod_comp (Equiv.mulLeft (flip n)) (fun u => h u (n+2))
  simp_rw [ratio_finite o e hd J hi,show ∀ u : U n, -deltaF o e J.val u (n+2) =
    (-1)*deltaF o e J.val u (n+2) from fun _ => neg_eq_neg_one_mul _]
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    cardinal,pow_succ 2 n,mul_comm _ 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  change (∏ u : U n, h u (n+2)) / (∏ u : U n, h (flip n*u) (n+2)) = 1
  rw [hr,div_self hm]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.all
#print axioms DotsCurve.Center.Receiver.CM.Tate.projected
#print axioms DotsCurve.Center.Receiver.CM.Tate.norm_finite
#print axioms DotsCurve.Center.Receiver.CM.Tate.ratio_finite