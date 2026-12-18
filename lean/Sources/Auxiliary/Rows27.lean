import Grid27
import Shift25
open Finset Filter AstraCramer CP19 CP21 CP21Port CP23 CP24 DotsLiterature AstraMean.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace CP27
set_option autoImplicit false
set_option maxHeartbeats 1400000


abbrev Plan (H V : ℕ) := (m : ℕ) → Grid (H/m) V
variable {H V : ℕ} (G : Plan H V) (U : ℕ) (w : ℕ → ℂ)

def legal := ∀ m ∈ Ioc U H, V < H/m → (G m).Fits

def projectRows (m : ℕ) := (G m).project (CP25.liftRows w m)

theorem admissible (hG : legal G U) (hw : ∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) :
    CP25.Rows H U V (projectRows G w) := by
  intro m hm h
  refine (G m).row _ (hG m hm h) ?_
  intro n hn
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le U) (mem_Ioc.mp hm).1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le V) (mem_Ioc.mp hn).1
  have hl := (Nat.le_div_iff_mul_le hm0).mp (mem_Ioc.mp hn).2
  exact hw _ (mem_Ioc.mpr ⟨Nat.mul_pos hm0 hn0,by rwa [Nat.mul_comm]⟩)

def fixedMain (H U V : ℕ) (w : ℕ → ℂ) := CP25.main H U V w (CP25.liftRows w)

/-- The numerator of the signed bound can be estimated before selecting any grid. -/
theorem independent :
    CP25.main H U V w (projectRows G w) = fixedMain H U V w := by
  unfold fixedMain CP25.main
  congr 1
  unfold CP25.restore
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_assoc,←Finset.mul_sum]
  exact congrArg (fun z : ℂ => (typeIICoefficient U m:ℂ) * z)
    ((G m).preserve (CP25.liftRows w m))

def remainder (G : Plan H V) (w : ℕ → ℂ) := CP25.rest w (projectRows G w)

theorem invariant (u : ℕ → ℂ) (hu : ∀ m, (G m).ConstantOn (CP25.liftRows u m)) :
    remainder G (w+u) = remainder G w := by
  funext m n
  have h := congrFun ((G m).shift (CP25.liftRows w m) _ (hu m)) n
  change (w+u) (m*n) - (G m).project (CP25.liftRows w m + CP25.liftRows u m) n =
    w (m*n) - (G m).project (CP25.liftRows w m) n
  rw [h]
  simp only [Pi.add_apply,CP25.liftRows]
  ring

def fluctuation (G : Plan H V) (U : ℕ) (w : ℕ → ℂ) :=
  ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (CP25.bound H U V j (remainder G w))

theorem price_eq :
    CP25.price H U V w (projectRows G w) = ‖fixedMain H U V w‖ + fluctuation G U w := by
  rw [CP25.price,independent]
  rfl

#print axioms admissible
#print axioms independent
#print axioms invariant
#print axioms price_eq
end CP27
