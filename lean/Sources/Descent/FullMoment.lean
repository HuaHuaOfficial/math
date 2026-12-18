import ReceiverTateMeasures
import ReceiverCMPrimitive

/-! The primitive identity for the full unit-supported distributions,
not just the primitive slots. The actual complex Tate table may be
tested by any logarithm. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
variable (θ : AddChar (M n) K) (ψ : AddChar (R n) K)

def sample (μ : R n → K) : K := ∑ x, invChar θ x * μ x

theorem test (hn : 0<n) (ht : θ.IsPrimitive) (μ : R n → K) :
    kernel θ ψ 1 * sample θ μ = sum θ (fun u => integral ψ μ u) := by
  unfold sample sum integral
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,← support θ ψ hn ht,kernel,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) (B : Reps A N q) (log : ℂ → K)
    (a : ClassGroup A → ℤ_[2])

def etaSum (d : Disk A n) := log (etaF o S.e (B.rep d.1).val d.2)

def etaMoment : K :=
  ∑ c, θ (red n (a c)) * sample θ (distribution S o log (B.rep c).val ψ)

theorem eta_test (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive) :
    kernel θ ψ 1 * etaMoment θ ψ S o B log a = trSum θ a (etaSum S o B log) := by
  unfold etaMoment trSum Disk
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_left_comm,test θ ψ hn ht,sum,Finset.mul_sum]
  simp only [etaSum,distribution,recover_at ψ hz,Function.comp_apply,primitive,
    coord,sub_eq_add_neg,AddChar.map_add_eq_mul,char,mul_assoc]

def fullMoment (σ : ℕ → Disk A n ≃ Disk A n) (u v : ℕ → K) : K :=
  orbital θ ψ a (sieve σ u v (etaSum S o B log) (tame N).toList)

theorem finite_euler (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive)
    {b : ℕ → ℤ_[2]} {σ : ℕ → Disk A n ≃ Disk A n}
    (hσ : ∀ r ∈ tame N, ∀ d, coord a (σ r d) = coord a d + red n (b r))
    (u v : ℕ → K) :
    fullMoment θ ψ S o B log a σ u v =
      Eulers θ N b u v * etaMoment θ ψ S o B log a := by
  apply mul_left_cancel₀ (gauss_ne θ ψ hn ht hz)
  rw [fullMoment,global_fourier θ ψ a hn ht hz,all_steps θ a _ u v _
      (b:=b) (fun r hr => hσ r (Finset.mem_toList.mp hr)),
    Finset.prod_map_toList,← eta_test θ ψ S o B log a hn ht hz,Eulers,mul_left_comm]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.test
#print axioms DotsCurve.Center.Receiver.CM.Tate.eta_test
#print axioms DotsCurve.Center.Receiver.CM.Tate.finite_euler