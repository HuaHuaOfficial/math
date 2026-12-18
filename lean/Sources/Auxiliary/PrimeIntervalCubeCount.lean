import PrimeIntervalCubeEquiv

noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsIntervalCube

variable (I : Type*) [DecidableEq I] [Fintype I]

def gridCube (N : ℕ) :
    Fin (N/2) × (I → Fin (N/(2*Fintype.card I)+1)) → IntCube I (N:ℤ) := by
  intro q
  refine ⟨((q.1.val:ℤ)+1,fun i => (q.2 i).val),?_⟩
  intro S
  let r := Fintype.card I
  let b := N/(2*r)
  have ha : q.1.val+1≤N/2 := q.1.isLt
  have hb (i : I) : (q.2 i).val ≤ b := Nat.lt_succ_iff.mp (q.2 i).isLt
  have hsum : (∑ i∈S, (q.2 i).val) ≤ r*b := by
    calc
      _ ≤ ∑ i∈S,b := sum_le_sum fun i _ => hb i
      _ = S.card*b := by simp
      _ ≤ r*b := Nat.mul_le_mul_right _ (card_le_univ S)
  have h2a : 2*(N/2) ≤ N := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self N 2
  have h2b : 2*(r*b) ≤ N := by
    dsimp [b]
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.div_mul_le_self N (2*r)
  have ht : q.1.val+1+(∑ i∈S, (q.2 i).val) ≤ N := by omega
  have ht' : ((q.1.val+1+(∑ i∈S, (q.2 i).val):ℕ):ℤ) ≤ (N:ℤ) := by exact_mod_cast ht
  change 1 ≤ (q.1.val:ℤ)+1+∑ i∈S, ((q.2 i).val:ℤ) ∧
    (q.1.val:ℤ)+1+∑ i∈S, ((q.2 i).val:ℤ) ≤ (N:ℤ)
  constructor
  · have hnon : 0 ≤ ∑ i∈S, ((q.2 i).val:ℤ) :=
      sum_nonneg fun i _ => Int.natCast_nonneg _
    have hq : 0 ≤ (q.1.val:ℤ) := Int.natCast_nonneg _
    omega
  · push_cast at ht'
    exact ht'

omit [DecidableEq I] in
theorem gridCube_injective (N : ℕ) : Function.Injective (gridCube I N) := by
  intro q q' h
  apply Prod.ext
  · apply Fin.ext
    have hh := congrArg (fun z : IntCube I (N:ℤ) => z.val.1) h
    change (q.1.val:ℤ)+1 = (q'.1.val:ℤ)+1 at hh
    omega
  · funext i
    apply Fin.ext
    have hh := congrArg (fun z : IntCube I (N:ℤ) => z.val.2 i) h
    change ((q.2 i).val:ℤ) = ((q'.2 i).val:ℤ) at hh
    exact_mod_cast hh

/-- An explicit nonempty box of positive starting vertices and nonnegative
increments. Counts all admissible interval cubes outside this injection too. -/
theorem intervalCube_card_lower (N : ℕ) :
    (N/2) * (N/(2*Fintype.card I)+1)^(Fintype.card I) ≤ Nat.card (IntCube I (N:ℤ)) := by
  let M := 2*N+1
  let _ : NeZero M := ⟨by simp [M]⟩
  have hm : 2*(N:ℤ)<(M:ℤ) := by dsimp [M]; omega
  let e : IntCube I (N:ℤ) ≃ CyclicCube I (N:ℤ) M := cubeEquiv hm
  let _ : Finite (CyclicCube I (N:ℤ) M) := by
    unfold CyclicCube
    infer_instance
  let _ : Finite (IntCube I (N:ℤ)) := Finite.of_injective e e.injective
  have h := Nat.card_le_card_of_injective _ (gridCube_injective I N)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using h

#print axioms gridCube_injective
#print axioms intervalCube_card_lower

/-- The support normalization can lose only a constant depending on the
order when embedding in the canonical carrier of size 4N+1. -/
theorem cyclic_normalization_cost {N : ℕ} (hN : 2≤N) (hr : 0<Fintype.card I) :
    (4*N+1)^(Fintype.card I+1)
      ≤ (15*(10*Fintype.card I)^Fintype.card I)*Nat.card (IntCube I (N:ℤ)) := by
  let r := Fintype.card I
  let A := N/2
  let B := N/(2*r)+1
  have hA : N≤3*A := by
    have hg := Nat.div_add_mod N 2
    have hm := Nat.mod_lt N (by decide : 0<2)
    dsimp [A]
    omega
  have hB : N≤(2*r)*B := by
    have hp : 0<2*r := Nat.mul_pos (by decide) hr
    have hg := Nat.div_add_mod N (2*r)
    have hm := Nat.mod_lt N hp
    dsimp [B]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hM : 4*N+1≤5*N := by omega
  have hMA : 4*N+1≤15*A := by omega
  have hMB : 4*N+1≤(10*r)*B := by
    calc
      _ ≤ 5*N := hM
      _ ≤ 5*((2*r)*B) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  have hcard : A*B^r ≤ Nat.card (IntCube I (N:ℤ)) :=
    intervalCube_card_lower I N
  change (4*N+1)^(r+1) ≤ (15*(10*r)^r)*Nat.card (IntCube I (N:ℤ))
  calc
    _ = (4*N+1) * (4*N+1)^r := pow_succ' _ _
    _ ≤ (15*A)*((10*r)*B)^r := Nat.mul_le_mul hMA (Nat.pow_le_pow_left hMB _)
    _ = (15*(10*r)^r)*(A*B^r) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

#print axioms cyclic_normalization_cost
end DotsIntervalCube
