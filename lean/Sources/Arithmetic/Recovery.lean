import AstraRoundCost

/-! Recovery of ordinary Gowers moments with an averaged collision
budget. Two independent uniform directions remain fixed throughout. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {G : Type} [AddCommGroup G] [Fintype G]

def augmented (L : List (Law G)) (f : G → ℂ) :=
  moment (L ++ [uniform G,uniform G]) f

def score (A : Law G) := collision A.support A.value

omit [AddCommGroup G] in
theorem score_nonneg (A : Law G) : 0 ≤ score A :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem uniform_one (f : G → ℂ) : moment [uniform G] f = gowers 0 f := by
  have ht (x : G) : (uniform G).avg (fun a => f (x+a)) = (uniform G).avg f := by
    simpa only [add_comm _ x] using Law.translate x f
  unfold moment
  rw [raw_single]
  simp_rw [ht,avg_const]
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rfl

theorem augmented_nil (f : G → ℂ) : augmented [] f = gowers 1 f := by
  unfold augmented
  rw [List.nil_append,moment_cons _ _ (List.cons_ne_nil _ _)]
  simp_rw [uniform_one]
  rfl

theorem augmented_cons (A : Law G) (L : List (Law G)) (f : G → ℂ) :
    augmented (A::L) f =
      A.avg (fun a => A.avg (fun b => augmented L (diff a b f))) := by
  unfold augmented
  rw [List.cons_append,moment_cons _ _ (by simp)]

theorem aug_nonneg (L : List (Law G)) (f : G → ℂ) : 0 ≤ augmented L f := norm_nonneg _

theorem aug_le_one (L : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    augmented L f ≤ 1 := by
  induction L generalizing f with
  | nil => rw [augmented_nil]; exact gowers_le_one _ hf
  | cons A L ih =>
    rw [augmented_cons]
    exact A.bounded fun a => A.bounded fun b => ih _ (hf.diff a b)

theorem aug_round {I : Type*} (J : Law I) (s : ℕ) (A : I → List (Law G))
    (hA : Size A s) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => augmented (A i) f))^(2^(depth s 0)) ≤
      (treeLaw J s).avg (fun x => augmented (roundList s A x) f) := by
  simpa only [test,augmented,roundList,List.append_nil] using
    round_aux J s 0 A (fun _ => []) hA (fun _ => rfl) [uniform G,uniform G] f hf

theorem aug_recover (L : List (Law G)) {D : ℝ} 
    (hd : ∀ A ∈ L, score A ≤ D) (f : G → ℂ) (hf : OneBound f) :
    augmented L f ^ (2^L.length) ≤
      D ^ (2*(2^L.length-1)) * gowers (1+L.length) f := by
  induction L generalizing f with
  | nil => simp [augmented_nil]
  | cons A L ih =>
    let C := fun a b => gowers (1+L.length) (diff a b f)
    let R := D ^ (2*(2^L.length-1))
    have ht : ∀ B ∈ L, score B ≤ D := fun B hB => hd B (List.mem_cons_of_mem _ hB)
    have hA := hd A (List.mem_cons_self ..)
    have hc : (A.avg (fun a => A.avg (fun b => C a b)))^2 ≤
        score A ^ 2 * gowers (1+L.length+1) f :=
      law_cs A.support A.value C (fun _ _ => gowers_nonneg _ _)
        (fun a b => gowers_le_one _ (hf.diff a b))
    have hp : augmented (A::L) f ^ (2^L.length) ≤
        R * A.avg (fun a => A.avg (fun b => C a b)) := by
      rw [augmented_cons]
      simp_rw [← Law.avg_scale]
      refine (A.jensen _ _).trans (A.mono fun a => ?_)
      exact (A.jensen _ _).trans (A.mono fun b => ih ht _ (hf.diff a b))
    have he : 2*(2^(L.length+1)-1) = 2*(2^L.length-1)*2+2 := by
      have hh : 0 < (2:ℕ)^L.length := by positivity
      rw [pow_succ]
      omega
    rw [List.length_cons,he,pow_add D,pow_mul D (2*(2^L.length-1)) 2,
      pow_succ (2:ℕ),pow_mul,Nat.add_succ]
    refine (pow_le_pow_left₀ (pow_nonneg (aug_nonneg _ _) _) hp 2).trans ?_
    rw [mul_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hc.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (score_nonneg A) hA 2)
      (gowers_nonneg _ _)

omit [AddCommGroup G] in
theorem score_mem (L : List (Law G)) (A : Law G) (ha : A ∈ L) : score A ≤ cost score L := by
  induction L with
  | nil => simp at ha
  | cons B L ih =>
    rw [show cost score (B::L) = score B + cost score L by simp [cost]]
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_add_of_nonneg_right (cost_nonneg score_nonneg L)
    · exact (ih h).trans (le_add_of_nonneg_left (score_nonneg _))

theorem aug_budget (L : List (Law G)) {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    augmented L f ^ (2^L.length) ≤
      D^(2*(2^L.length-1)) * gowers (1+L.length) f + D⁻¹ * cost score L := by
  rcases le_total (cost score L) D with h|h
  · have ht : ∀ A ∈ L, score A ≤ D := fun A hA => (score_mem L A hA).trans h
    exact (aug_recover L ht _ hf).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (cost_nonneg score_nonneg _)))
  · refine (pow_le_one₀ (aug_nonneg _ _) (aug_le_one _ _ hf)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (gowers_nonneg _ _)))
    exact (one_le_inv_mul₀ hD).mpr h

end AstraMean.GP
#check AstraMean.GP.aug_budget
#print axioms AstraMean.GP.aug_round
#print axioms AstraMean.GP.aug_recover
#print axioms AstraMean.GP.aug_budget
