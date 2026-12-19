import ReciprocalSums.Analysis.Recurrence.Recurrence
import ReciprocalSums.Analysis.Recurrence.Dense
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

open ReciprocalSums.StrictRecurrence

/-- A scalar relation on the *same* set of pairs. The constant term need not be zero. -/
def Relation (B : Pairs) (k : ℕ) (α β c ε : ℝ) : Prop :=
  ∀ z ∈ B, ∃ m : ℤ,
    |α*(z.1:ℝ)^k + β*(z.2:ℝ)^k + c - m| ≤ ε

theorem fibre_right {H j k : ℕ} {θ α β c ε : ℝ} {B : Pairs}
    (hk : 0 < k) (ht : 0 < θ) (hM : Many H j θ B)
    (hn : rate k (denom θ) ≤ H/2^j)
    (he : 0 ≤ ε) (hs : (rate k (denom θ):ℝ)*ε ≤ 1)
    (hr : Relation B k α β c ε) :
    Close (H/2^j) k (rate k (denom θ)) β ε := by
  obtain ⟨S,_,_,⟨a,ha⟩,hf⟩ := hM
  obtain ⟨_,A,hA,hd,_,hp⟩ := hf a ha
  let P : ℝ[X] := C (α*(a.toNat:ℝ)^k + c) + C β * X^k
  have hdeg : P.natDegree ≤ k := by
    unfold P
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_mul_le).trans (by simp)))
  have htop : P.coeff k = β := by
    unfold P
    rw [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    simp [hk.ne',Ne.symm hk.ne']
  have hD : 0 < denom θ := Nat.ceil_pos.mpr (by positivity)
  have hn' : near A P ε := by
    intro b hb
    obtain ⟨m,hm⟩ := hr _ (hp _ hb).2
    have hb0 : 0 ≤ b := by have h := (mem_Icc.mp (hA hb)).1; omega
    have heq : (b.toNat:ℝ) = (b:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hb0)
    change |α*(a.toNat:ℝ)^k + β*(b.toNat:ℝ)^k + c - (m:ℝ)| ≤ ε at hm
    rw [heq] at hm
    refine ⟨m,?_⟩
    simp only [P,eval_add,eval_C,eval_mul,eval_pow,eval_X]
    rwa [add_right_comm]
  exact htop ▸ recurrence k hD hn hA hd hdeg he hs hn'

theorem both {H j k : ℕ} {θ α β c ε : ℝ} {B : Pairs}
    (hk : 0 < k) (ht : 0 < θ) (hM : Many H j θ B ∧ Many H j θ (swapped B))
    (hn : rate k (denom θ) ≤ H/2^j)
    (he : 0 ≤ ε) (hs : (rate k (denom θ):ℝ)*ε ≤ 1)
    (hr : Relation B k α β c ε) :
    Close (H/2^j) k (rate k (denom θ)) α ε ∧
    Close (H/2^j) k (rate k (denom θ)) β ε := by
  refine ⟨fibre_right (α:=β) (c:=c) hk ht hM.2 hn he hs ?_,fibre_right hk ht hM.1 hn he hs hr⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  simpa only [Prod.fst_swap,Prod.snd_swap,add_comm (β * (x.2:ℝ)^k)] using hr x hx
end ReciprocalSums.ReturnTimes
