import ReciprocalSums.Arithmetic.BoxShift

/-!
Iterated elimination with independent shift pairs.
Each discarded factor is invariant in its own direction. All derivatives
come with their actual multiplicative translates, and the sum of boundary
errors is tracked through the entire induction.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace ReciprocalSums.MeanValues

variable {V U : Type*} [AddCommGroup V]

def OneBound {X : Type*} (F : X → ℂ) : Prop := ∀ x, ‖F x‖ ≤ 1

theorem OneBound.mul {X : Type*} {a b : X → ℂ} (ha : OneBound a) (hb : OneBound b) :
    OneBound (fun x => a x * b x) := by
  intro x
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha x)).trans (hb x)

def diff (p q : V) (F : V → ℂ) (x : V) := F (x+p) * conj (F (x+q))

theorem OneBound.diff {F : V → ℂ} (hF : OneBound F) (p q : V) :
    OneBound (ReciprocalSums.MeanValues.diff p q F) := by
  intro x
  rw [ReciprocalSums.MeanValues.diff,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hF _)

/-- A product with one bounded factor invariant along each listed direction. -/
inductive Factored : List (U → V) → (V → ℂ) → Prop
  | nil : Factored [] (fun _ => 1)
  | cons {v : U → V} {L : List (U → V)} {a b : V → ℂ}
      (ha : OneBound a) (hi : ∀ x h, a (x+v h) = a x) (hb : Factored L b) :
      Factored (v::L) (fun x => a x * b x)

theorem Factored.oneBound {L : List (U → V)} {a : V → ℂ} (ha : Factored L a) :
    OneBound a := by
  induction ha with
  | nil => intro x; simp
  | cons h _ _ ih => exact h.mul ih

theorem Factored.diff {L : List (U → V)} {a : V → ℂ} (ha : Factored L a) (p q : V) :
    Factored L (ReciprocalSums.MeanValues.diff p q a) := by
  induction ha with
  | nil =>
    have he : ReciprocalSums.MeanValues.diff p q (fun _ => 1) = (fun _ => 1) := by
      funext x
      simp [ReciprocalSums.MeanValues.diff]
    rw [he]
    exact Factored.nil
  | @cons v L b c h hi _ ih =>
    have hs : ReciprocalSums.MeanValues.diff p q (fun x => b x * c x) =
        (fun x => ReciprocalSums.MeanValues.diff p q b x * ReciprocalSums.MeanValues.diff p q c x) := by
      funext x
      simp only [ReciprocalSums.MeanValues.diff,map_mul]
      ring
    rw [hs]
    refine Factored.cons (h.diff p q) ?_ ih
    intro x k
    simp only [ReciprocalSums.MeanValues.diff,add_right_comm x (v k) p,add_right_comm x (v k) q,hi]

def cubeMean (S : Finset V) (H : Finset U) : List (U → V) → (V → ℂ) → ℝ
  | [], F => ‖𝔼 x ∈ S, F x‖
  | v::L, F => 𝔼 h ∈ H, 𝔼 k ∈ H, cubeMean S H L (diff (v h) (v k) F)

def Stable (S : Finset V) (H : Finset U) (L : List (U → V)) (δ : ℝ) : Prop :=
  ∀ v ∈ L, ∀ h ∈ H, ∀ F : V → ℂ, OneBound F →
    ‖(𝔼 x ∈ S, F x) - 𝔼 x ∈ S, F (x + v h)‖ ≤ δ

theorem eliminate (S : Finset V) (H : Finset U) (hS : S.Nonempty) (hH : H.Nonempty)
    {L : List (U → V)} {a : V → ℂ} (ha : Factored L a)
    {δ : ℝ} (hd : 0 ≤ δ) (he : Stable S H L δ) {F : V → ℂ} (hF : OneBound F) :
    ‖𝔼 x ∈ S, a x * F x‖^(2^L.length) ≤
      cubeMean S H L F + 2*(2^L.length - 1)*δ := by
  induction L generalizing a F with
  | nil => cases ha; simp [cubeMean]
  | cons v L ih =>
    obtain ⟨b,c,hb,hi,hc,rfl⟩ : ∃ b c, OneBound b ∧ (∀ x h, b (x+v h) = b x) ∧
        Factored L c ∧ a = (fun x => b x * c x) := by
      cases ha with
      | cons hb hi hc => exact ⟨_,_,hb,hi,hc,rfl⟩
    let G : V → ℂ := fun x => c x * F x
    have hG : OneBound G := hc.oneBound.mul hF
    have hf := shift_cs S H hS hH v b G (fun x _ => hb x) (fun x _ => hG x)
      (fun x _ h _ => hi x h) hd
      (fun h hh => he v (List.mem_cons_self ..) h hh _ (hb.mul hG))
    have h1 := avg_le_one S hS _ (fun x _ => (hb.mul hG) x)
    let A := fun h k => ‖𝔼 x ∈ S, G (x + v h) * conj (G (x + v k))‖
    let D := fun h k => diff (v h) (v k) F
    let E := 2*((2:ℝ)^L.length - 1)*δ
    have hpow : (‖𝔼 x ∈ S, b x * G x‖^2)^(2^L.length) ≤
        (𝔼 h ∈ H, 𝔼 k ∈ H, A h k)^(2^L.length) + 2^L.length * (2*δ) :=
      pow_two_le_error (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h1) (by positivity)
        hf L.length
    have ht : Stable S H L δ := fun w hw => he w (List.mem_cons_of_mem _ hw)
    have hp (h k : U) : A h k ^ (2^L.length) ≤ cubeMean S H L (D h k) + E := by
      have heq : A h k = ‖𝔼 x ∈ S, diff (v h) (v k) c x * D h k x‖ := by
        unfold A
        congr 1
        refine expect_congr rfl fun x _ => ?_
        simp only [G,D,diff,map_mul]
        ring
      rw [heq]
      exact ih (hc.diff (v h) (v k)) ht (hF.diff (v h) (v k))
    have hj : (𝔼 h ∈ H, 𝔼 k ∈ H, A h k)^(2^L.length) ≤
        (𝔼 h ∈ H, 𝔼 k ∈ H, cubeMean S H L (D h k)) + E := by
      refine (avg_pow_two H hH _ L.length).trans ?_
      calc
        _ ≤ 𝔼 h ∈ H, 𝔼 k ∈ H, (cubeMean S H L (D h k) + E) :=
          expect_le_expect fun h _ => (avg_pow_two H hH (A h) L.length).trans
            (expect_le_expect fun k _ => hp h k)
        _ = _ := by simp_rw [expect_add_distrib,expect_const hH]
    simp only [List.length_cons,cubeMean,mul_assoc (b _) (c _) (F _)]
    rw [pow_succ' (2:ℕ),pow_mul,pow_succ (2:ℝ)]
    refine hpow.trans ?_
    change _ ≤ (𝔼 h ∈ H, 𝔼 k ∈ H, cubeMean S H L (D h k)) + _
    unfold E at hj
    linarith

end ReciprocalSums.MeanValues
