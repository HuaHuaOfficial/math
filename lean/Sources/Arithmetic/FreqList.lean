import AstraEnergyBudget

/-! Frequency of a list of slopes under uniform sampling of a nonempty
finite set. Slopes in different positions can coincide. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
variable {ι : Type}

def sample (T : Finset ι) (hT : T.Nonempty) : Law ↥T :=
  ⟨ι,T,hT,fun z => if h : z ∈ T then ⟨z,h⟩ else ⟨_,hT.choose_spec⟩⟩

theorem sample_avg (T : Finset ι) (hT : T.Nonempty) (F : ι → ℝ) :
    (sample T hT).avg (fun i => F i) = 𝔼 z ∈ T, F z := by
  unfold sample Law.avg
  refine expect_congr rfl fun x hx => ?_
  simp [hx]

def evalList (T : Finset ι) (D : List (ι → ℤ)) (i : ↥T) :=
  D.map (fun d => d i)

def fibreCost (T : Finset ι) (r : ℕ) (f : ι → ℤ) :=
  ((T.filter fun i => (f i).natAbs = r).card : ℝ)

theorem freq_eval (T : Finset ι) (hT : T.Nonempty) (D : List (ι → ℤ)) (r : ℕ) :
    freq (sample T hT) (evalList T D) r = cost (fibreCost T r) D / T.card := by
  induction D with
  | nil => simp [freq,total,cost,evalList]
  | cons d D ih =>
    let φ := fun z : ℤ => if z.natAbs = r then (1:ℝ) else 0
    change (sample T hT).avg (fun i => φ (d i) + cost φ (evalList T D i)) =
      (fibreCost T r d + cost (fibreCost T r) D) / T.card
    rw [Law.avg_add,add_div]
    refine congrArg₂ (· + ·) ?_ ih
    rw [sample_avg T hT (fun z => φ (d z)),expect_eq_sum_div_card]
    unfold φ fibreCost
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem cost_bound {X : Type*} (D : List X) (φ : X → ℝ) (C : ℝ)
    (h : ∀ f ∈ D, φ f ≤ C) : cost φ D ≤ D.length * C := by
  induction D with
  | nil => simp [cost]
  | cons f D ih =>
    have hu := add_le_add (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    change φ f + cost φ D ≤ _
    refine hu.trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem freq_eval_le (T : Finset ι) (hT : T.Nonempty) (D : List (ι → ℤ))
    {r : ℕ} {C : ℝ} (h : ∀ f ∈ D, fibreCost T r f ≤ C * tau r) :
    freq (sample T hT) (evalList T D) r ≤ (D.length * C / T.card) * tau r := by
  rw [freq_eval,div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (cost_bound D _ _ h) (by positivity)

end AstraMean.GP
#check AstraMean.GP.freq_eval_le
#print axioms AstraMean.GP.sample_avg
#print axioms AstraMean.GP.freq_eval
#print axioms AstraMean.GP.freq_eval_le
