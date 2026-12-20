import ReciprocalSums.Analysis.VerticalCharacters.Prefix
open Finset ReciprocalSums.ReturnTimes
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- One denominator for a finite family, also when the family is empty. -/
theorem common {ι : Type*} [Fintype ι] {H k Q : ℕ} {X : ℝ}
    (hX : 0 ≤ X) (v : ι → ℝ) (hv : ∀ i, Close H k Q (v i) X) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^(Fintype.card ι) ∧
      ∀ i, ∃ a : ℤ, |(q:ℝ)*v i-a| ≤ (Q:ℝ)^(Fintype.card ι + 1)*X/(H:ℝ)^k := by
  classical
  unfold Close at hv
  choose d hd hdQ p hp using hv
  let q := ∏ i, d i
  have hq : 0 < q := prod_pos fun i _ => hd i
  have hbound : q ≤ Q^(Fintype.card ι) := by
    refine (Finset.prod_le_prod' (s:=univ) (fun i _ => hdQ i)).trans ?_
    simp
  refine ⟨q,hq,hbound,?_⟩
  intro i
  obtain ⟨t,ht⟩ : d i ∣ q := dvd_prod_of_mem _ (mem_univ i)
  have ht0 : t ≤ q := by rw [ht]; exact Nat.le_mul_of_pos_left _ (hd i)
  have ht1 : (t:ℝ) ≤ (Q:ℝ)^Fintype.card ι := by exact_mod_cast ht0.trans hbound
  refine ⟨(t:ℤ)*p i,?_⟩
  rw [ht,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (d i:ℝ),mul_assoc,←mul_sub,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul ht1 (hp i) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem common_pair {r H k Q : ℕ} {X : ℝ} (hx : 0 ≤ X) (α β : Fin r → ℝ)
    (h : ∀ i, Close H k Q (α i) X ∧ Close H k Q (β i) X) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
      ∀ i, ∀ v ∈ ({α i,β i} : Finset ℝ), ∃ a : ℤ,
        |(q:ℝ)*v-a| ≤ (Q:ℝ)^(r*2+1)*X/(H:ℝ)^k := by
  let v : Fin r × Bool → ℝ := fun z => if z.2 then α z.1 else β z.1
  have h1 : ∀ z, Close H k Q (v z) X := by
    intro z
    unfold v
    split
    · exact (h z.1).1
    · exact (h z.1).2
  obtain ⟨q,hq,hle,ha⟩ := common hx v h1
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hle ha
  refine ⟨q,hq,hle,?_⟩
  intro i x h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ha (i,true)
  · exact ha (i,false)

end ReciprocalSums.Analysis.Factorization
