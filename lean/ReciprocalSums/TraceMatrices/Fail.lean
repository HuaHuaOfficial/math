import ReciprocalSums.TraceMatrices.Cert

/-! A vanishing determinant always gives a low-degree relation, including repeated roots. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open Matrix

lemma front_coeff (v : Fin (r+1) → k) (i : Fin (r+1)) :
    (front v).coeff i.val = v i := by
  rw [front,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  have he : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
  simp [coeff_C_mul,coeff_X_pow,he]

lemma front_bound {v : Fin (r+1) → k} (hv : v ≠ 0) :
    front v ≠ 0 ∧ (front v).natDegree ≤ r ∧
      (v (Fin.last r) = 0 → (front v).natDegree < r) := by
  have hq : front v ≠ 0 := by
    intro he
    apply hv
    ext i
    rw [←front_coeff v i,he,coeff_zero]
    rfl
  have hb : (front v).natDegree ≤ r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [front,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    have he : n ≠ j.val := by omega
    simp [coeff_C_mul,coeff_X_pow,he]
  refine ⟨hq,hb,fun ht => lt_of_le_of_ne hb ?_⟩
  intro he
  have hx : (front v).coeff r ≠ 0 := ((congrArg (front v).coeff he).symm.trans_ne (leadingCoeff_ne_zero.mpr hq))
  exact hx ((front_top v).trans ht)

lemma failed_row (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    {L : Fin (r+1) → k} (hd : (minor r f B L).det=0) :
    ∃ v : Fin (r+1) → k, v ≠ 0 ∧
      ((minor r f B L) *ᵥ v) 0 = 0 ∧ (transfer f B v).natDegree ≤ r+1 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v,hv,by rw [he];rfl, transfer_trim hf hf' v ?_⟩
  intro i
  rw [←trim_rows _ _ L,he]
  rfl

def obstruction (m : k) (r : ℕ) (P Q : k[X]) : Prop :=
  Q.natDegree < r ∨ ∃ a : k, (cubic m).eval a = 0 ∧ P.eval a = 0

theorem failure (hf : f.natDegree = 2*r+2) (hf' : f.Monic) (h : ¬ Checks m r f B) :
    ∃ P Q : k[X], P.natDegree ≤ r+1 ∧ Q ≠ 0 ∧ Q.natDegree ≤ r ∧
      f ∣ B*Q-P ∧ obstruction m r P Q := by
  suffices ∃ v : Fin (r+1) → k, v ≠ 0 ∧ (transfer f B v).natDegree ≤ r+1 ∧
      (v (Fin.last r)=0 ∨ ∃ a : k, (cubic m).eval a=0 ∧ (transfer f B v).eval a=0) by
    obtain ⟨v,hv,hp,hv'⟩ := this
    obtain ⟨hq,hb,ht⟩ := front_bound hv
    exact ⟨_,_,hp,hq,hb,transfer_congr f B v,hv'.imp_left ht⟩
  by_cases hu : upper r f B=0
  · obtain ⟨v,hv,he,hp⟩ := failed_row hf hf' hu
    exact ⟨v,hv,hp,Or.inl ((top_first f B v).symm.trans he)⟩
  have hx : ∃ a : k, (cubic m).eval a = 0 ∧ test r f B a = 0 := by
    by_contra! hh
    exact h ⟨hu,hh 0 (by simp),hh 1 (by simp),hh m (by simp)⟩
  obtain ⟨a,ha,hd⟩ := hx
  obtain ⟨v,hv,he,hp⟩ := failed_row hf hf' hd
  exact ⟨v,hv,hp,Or.inr ⟨a,ha,(eval_first f B v a).symm.trans he⟩⟩

end ReciprocalSums.TraceMatrices
