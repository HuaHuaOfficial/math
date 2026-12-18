import ReceiverChart

/-! The exact two-neighbour identity for the actual modular
discriminant, proved from its convergent analytic product. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open Function ModularForm
open UpperHalfPlane hiding I
open scoped Real

def P (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))
def part (q : ℂ) := ∏' n : ℕ, (1-q^(2*n+1))

theorem converges {q : ℂ} (hq : ‖q‖ < 1) (a : ℕ) :
    Multipliable fun n : ℕ => 1-q^(2*n+a+1) := by
  apply multipliable_one_add_of_summable (f:=fun n : ℕ => -q^(2*n+a+1))
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
    (i:=fun n : ℕ => 2*n+a+1) (by intro x y h;dsimp only at h;omega)
  simpa only [Function.comp_def,norm_neg,norm_pow] using hs

theorem split {q : ℂ} (hq : ‖q‖ < 1) : P q = part q * P (q^2) := by
  have h := tprod_even_mul_odd (f:=fun n : ℕ => 1-q^(n+1))
    (converges hq 0) (converges hq 1)
  unfold P part
  rw [← h]
  simp only [← pow_mul,Nat.mul_add,mul_one,show (2:ℕ)=1+1 from rfl,Nat.add_assoc]

theorem pair {q : ℂ} (hq : ‖q‖ < 1) : part q * part (-q) = part (q^2) := by
  have hn : ‖-q‖ < 1 := by simpa using hq
  unfold part
  rw [← (converges hq 0).tprod_mul (converges hn 0)]
  refine tprod_congr (fun n => ?_)
  have hodd : Odd (2*n+1) := ⟨n,rfl⟩
  rw [hodd.neg_pow,← pow_mul,mul_comm 2 (2*n+1),pow_mul]
  ring

theorem product {q : ℂ} (hq : ‖q‖ < 1) : P q * P (-q) * P ((q^2)^2) = P (q^2)^3 := by
  have hq₂ : ‖q^2‖ < 1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hn : ‖-q‖ < 1 := by simpa using hq
  calc
    _ = part q * part (-q) * P ((q^2)^2) * P (q^2)^2 := by
      rw [split hq,split hn,neg_sq];ring
    _ = _ := by rw [pair hq,← split hq₂];ring

local notation "Q" => Periodic.qParam 1
theorem as_prod (z : ℍ) : ModularForm.discriminant z = Q z * P (Q z)^24 := by
  rw [discriminant_eq_q_prod,P]
  exact congrArg (fun w => Q z*w) ((multipliableLocallyUniformlyOn_eta.multipliable z.2).tprod_pow 24)

theorem disc {z w u v : ℍ} (hw : (w:ℂ)=z+1/2)
    (hu : (u:ℂ)=2*z) (hv : (v:ℂ)=2*u) :
    ModularForm.discriminant z * ModularForm.discriminant w * ModularForm.discriminant v = -ModularForm.discriminant u^3 := by
  have tw (a b : ℍ) (h : (b:ℂ)=2*a) : Q b=Q a^2 := by
    unfold Periodic.qParam
    rw [h,← Complex.exp_nat_mul];congr 1;push_cast;ring
  have hw' : Q w= -Q z := by
    unfold Periodic.qParam
    rw [hw,Complex.ofReal_one,show 2*π*Complex.I*((z:ℂ)+1/2)/1 =
      2*π*Complex.I*(z:ℂ)/1+π*Complex.I by ring,
      Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  have hm : ‖Q z‖ < 1 := by simpa using norm_qParam_lt_one 1 z
  rw [as_prod,as_prod,as_prod,as_prod,tw u v hv,tw z u hu,hw']
  calc
    _ = -(Q z)^6 * (P (Q z)*P (-Q z)*P (((Q z)^2)^2))^24 := by ring
    _ = _ := by rw [product hm];ring

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.product
#print axioms DotsCurve.Center.Receiver.CM.Tate.disc