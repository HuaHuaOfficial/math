import AstraLift
import AstraRecovery

/-!
An explicit finite-group concatenation inequality. There is a free
collision threshold D and a computable nonnegative residual depending
only on the original directions. The number of uniform directions and
all exponents are independent of the cardinality of the group.
-/
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {G : Type} [AddCommGroup G] [Fintype G]

def finalSize : ℕ → ℕ → ℕ
  | 0,s => s
  | k+1,s => finalSize k (width s 0)

def finalDepth : ℕ → ℕ → ℕ
  | 0,s => s
  | k+1,s => depth s 0 + finalDepth k (width s 0)

def finalScale : ℕ → ℕ → ℝ
  | 0,_ => 1
  | k+1,s => finalScale k (width s 0) * scale s ^ (2^k)

theorem finalScale_nonneg (k s : ℕ) : 0 ≤ finalScale k s := by
  induction k generalizing s with
  | zero => simp [finalScale]
  | succ k ih => exact mul_nonneg (ih _) (pow_nonneg (scale_nonneg _) _)

def recovery (s : ℕ) (D : ℝ) (f : G → ℂ) :=
  D^(2*(2^s-1)) * gowers (1+s) f

theorem concatenate_base (J : Law I) (s : ℕ) (A : I → List (Law G))
    (hA : Size A s) {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => augmented (A i) f))^(2^s) ≤
      recovery s D f + D⁻¹ * total J A score := by
  refine (J.jensen _ _).trans ?_
  have h (i : I) := aug_budget (A i) hD f hf
  unfold Size at hA
  simp_rw [hA] at h
  refine (J.mono h).trans (le_of_eq ?_)
  rw [avg_add,avg_const,avg_scale]
  rfl

theorem concatenate (J : Law I) (k s : ℕ) (A : I → List (Law G)) (hA : Size A s)
    {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => augmented (A i) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) D f +
        D⁻¹ * (finalScale k s * liftScore J A k score) := by
  induction k generalizing I s with
  | zero =>
    rw [finalSize,finalDepth,finalScale,one_mul,liftScore]
    exact concatenate_base J s A hA hD f hf
  | succ k ih =>
    have h0 := J.nonneg (f := fun i => augmented (A i) f) (fun i => aug_nonneg _ _)
    have h1 := aug_round J s A hA f hf
    have h2 := ih (treeLaw J s) _ (roundList s A) (round_size s A hA)
    rw [finalDepth,pow_add,pow_mul,finalSize,finalScale]
    refine (pow_le_pow_left₀ (pow_nonneg h0 _) h1 _).trans (h2.trans ?_)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lift_round J s A hA k score score_nonneg)
      (finalScale_nonneg _ _)

def sampled {U : Type} {H : Finset U} (h : H.Nonempty) (v : U → G) : Law G :=
  ⟨U,H,h,v⟩

theorem mixed_eq_augmented {U : Type} (H : Finset U) (h : H.Nonempty) (L : List (U → G))
    (f : G → ℂ) : mixed H 1 L f = augmented (L.map (sampled h)) f := by
  induction L generalizing f with
  | nil => rw [List.map_nil,augmented_nil]; rfl
  | cons v L ih =>
    rw [List.map_cons,augmented_cons,mixed]
    simp_rw [ih]
    rfl

theorem mixed_concatenate {U : Type} (H : Finset U) (h : H.Nonempty)
    (J : Law I) (k s : ℕ) (L : I → List (U → G)) (hl : ∀ i, (L i).length = s)
    {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => mixed H 1 (L i) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) D f +
        D⁻¹ * (finalScale k s * liftScore J (fun i => (L i).map (sampled h)) k score) := by
  simp_rw [mixed_eq_augmented H h]
  exact concatenate J k s _ (fun i => by simp [hl]) hD f hf

end AstraMean.GP
#check AstraMean.GP.concatenate
#check AstraMean.GP.mixed_concatenate
#print axioms AstraMean.GP.concatenate
#print axioms AstraMean.GP.mixed_concatenate
