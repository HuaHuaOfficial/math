import ReciprocalSums.TraceMatrices.Linear

/-! Polynomial coordinates of the null vector; the top order is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def basis (f B : k[X]) (j : ℕ) : k[X] := (B * X^j) %ₘ f

def front (v : Fin (r+1) → k) : k[X] := ∑ i, C (v i) * X^i.val

def transfer (f B : k[X]) (v : Fin (r+1) → k) : k[X] :=
  ∑ i, C (v i) * basis f B i.val

lemma transfer_congr (f B : k[X]) (v : Fin (r+1) → k) :
    f ∣ B * front v - transfer f B v := by
  rw [front,transfer,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i _ => ?_)
  refine ⟨C (v i) * ((B * X^i.val) /ₘ f),?_⟩
  calc
    _ = C (v i) * (B * X^i.val - basis f B i.val) := by ring
    _ = _ := by
      have hx : B * X^i.val - basis f B i.val = f * ((B * X^i.val) /ₘ f) := by
        rw [sub_eq_iff_eq_add',basis]
        exact (modByMonic_add_div _ _).symm
      rw [hx]
      ring

lemma front_top (v : Fin (r+1) → k) :
    (front v).coeff r = v (Fin.last r) := by
  rw [front,finsetSum_coeff,Finset.sum_eq_single_of_mem (Fin.last r) (Finset.mem_univ _)]
  · simp
  intro i _ hi
  have he : i.val ≠ r := fun h => hi (Fin.ext h)
  simp [coeff_C_mul,coeff_X_pow,Ne.symm he]

lemma front_degree {v : Fin (r+1) → k} (h : v (Fin.last r) ≠ 0) :
    (front v).natDegree = r ∧ front v ≠ 0 := by
  have hq : (front v).coeff r ≠ 0 := by rw [front_top]; exact h
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hq), ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [front,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    have he : j.val ≠ i := by omega
    simp [coeff_C_mul,coeff_X_pow,Ne.symm he]
  intro he
  simp [he] at hq

lemma transfer_trim (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (v : Fin (r+1) → k) (h : ∀ i : Fin r, (transfer f B v).coeff (r+2+i.val) = 0) :
    (transfer f B v).natDegree ≤ r+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hl : n < 2*r+2
  · let i : Fin r := ⟨n-(r+2),by omega⟩
    have he : n = r+2+i.val := by dsimp [i]; omega
    rw [he]
    exact h i
  have hf1 : f ≠ 1 := by
    intro h1
    rw [h1,natDegree_one] at hf
    omega
  rw [transfer,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul]
  have ht : (basis f B j.val).natDegree < n :=
    lt_of_lt_of_le (natDegree_modByMonic_lt _ hf' hf1) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt ht,mul_zero]

end ReciprocalSums.TraceMatrices
