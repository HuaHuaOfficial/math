import PrimeIntervalCube

noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsIntervalCube
variable (I : Type*) [DecidableEq I]

def IntCube (N : ℤ) :=
  {p : ℤ × (I → ℤ) // ∀ S : Finset I, 1 ≤ p.1 + ∑ i∈S, p.2 i ∧ p.1 + ∑ i∈S, p.2 i ≤ N}

def CyclicCube (N : ℤ) (M : ℕ) :=
  {p : ZMod M × (I→ZMod M) // ∀ S : Finset I,
    ∃ z : ℤ, 1 ≤ z ∧ z ≤ N ∧ (z : ZMod M) = p.1 + ∑ i∈S, p.2 i}

variable {I} {N : ℤ} {M : ℕ}
def wrap (p : IntCube I N) : CyclicCube I N M := by
  refine ⟨((p.val.1:ZMod M),fun i => (p.val.2 i:ZMod M)),?_⟩
  intro S
  refine ⟨p.val.1+∑ i∈S,p.val.2 i,(p.property S).1,(p.property S).2,?_⟩
  push_cast
  rfl

def representative (p : CyclicCube I N M) (S : Finset I) : ℤ :=
  Classical.choose (p.property S)

omit [DecidableEq I] in
theorem representative_mem (p : CyclicCube I N M) (S : Finset I) :
    1 ≤ representative p S ∧ representative p S ≤ N :=
  ⟨(Classical.choose_spec (p.property S)).1,(Classical.choose_spec (p.property S)).2.1⟩

omit [DecidableEq I] in
theorem representative_cast (p : CyclicCube I N M) (S : Finset I) :
    ((representative p S : ℤ): ZMod M) = p.val.1 + ∑ i∈S, p.val.2 i :=
  (Classical.choose_spec (p.property S)).2.2

def unwrap (hM : 2*N < (M:ℤ)) (p : CyclicCube I N M) : IntCube I N := by
  refine ⟨(representative p ∅, fun i => representative p {i} - representative p ∅),?_⟩
  intro S
  have h := cube_lift hM (representative p)
    (fun s => ⟨by have := (representative_mem p s).1; omega,(representative_mem p s).2⟩)
    p.val.1 p.val.2 (representative_cast p) S
  change 1 ≤ representative p ∅ + ∑ i ∈ S, (representative p {i} - representative p ∅) ∧
    representative p ∅ + ∑ i ∈ S, (representative p {i} - representative p ∅) ≤ N
  rw [← h]
  exact representative_mem p S

omit [DecidableEq I] in
theorem representative_wrap (hM : 2*N < (M:ℤ)) (p : IntCube I N) (S : Finset I) :
    representative (wrap (M:=M) p) S = p.val.1 + ∑ i ∈ S, p.val.2 i := by
  have ha := representative_mem (wrap (M:=M) p) S
  have hb := p.property S
  have hn : 0≤N := by omega
  apply centered_cast_injective hM
  · omega
  · omega
  · rw [representative_cast (wrap (M:=M) p)]
    change (p.val.1:ZMod M) + ∑ i ∈ S, (p.val.2 i:ZMod M) = _
    push_cast
    rfl

def cubeEquiv (hM : 2*N < (M:ℤ)) : IntCube I N ≃ CyclicCube I N M where
  toFun := wrap
  invFun := unwrap hM
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change representative (wrap (M:=M) p) ∅ = p.val.1
      simpa using representative_wrap hM p (∅ : Finset I)
    · funext i
      change representative (wrap (M:=M) p) {i} - representative (wrap (M:=M) p) ∅ = p.val.2 i
      rw [representative_wrap hM p,representative_wrap hM p,sum_singleton,sum_empty,add_zero]
      ring
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change ((representative p ∅:ℤ):ZMod M) = p.val.1
      simpa using representative_cast p (∅ : Finset I)
    · funext i
      change ((representative p {i}-representative p ∅:ℤ):ZMod M) = p.val.2 i
      push_cast
      rw [representative_cast p, representative_cast p, sum_singleton,sum_empty,add_zero]
      ring

theorem intervalCube_card (hM : 2*N < (M:ℤ)) :
    Nat.card (IntCube I N) = Nat.card (CyclicCube I N M) :=
  Nat.card_congr (cubeEquiv hM)

#print axioms cubeEquiv
#print axioms intervalCube_card

section Weighted
variable [Fintype I]

def weightedIntCube (f : ℤ→ℂ) (p : IntCube I N) : ℂ :=
  ∏ S ∈ (univ : Finset I).powerset,
    if Even S.card then f (p.val.1 + ∑ i ∈ S, p.val.2 i)
    else star (f (p.val.1 + ∑ i ∈ S, p.val.2 i))

def weightedCyclicCube (f : ZMod M → ℂ) (p : CyclicCube I N M) : ℂ :=
  ∏ S ∈ (univ : Finset I).powerset,
    if Even S.card then f (p.val.1 + ∑ i ∈ S, p.val.2 i)
    else star (f (p.val.1 + ∑ i ∈ S, p.val.2 i))

omit [DecidableEq I] in
theorem weighted_wrap (f : ℤ→ℂ) (g : ZMod M→ℂ)
    (hfg : ∀ z : ℤ, 1≤z → z≤N → g (z:ZMod M) = f z)
    (p : IntCube I N) :
    weightedIntCube f p = weightedCyclicCube g (wrap p) := by
  unfold weightedIntCube weightedCyclicCube
  apply prod_congr rfl
  intro S _
  have he := (hfg (p.val.1 + ∑ i ∈ S, p.val.2 i) (p.property S).1 (p.property S).2).symm
  push_cast at he
  change (if Even S.card then f (p.val.1 + ∑ i ∈ S, p.val.2 i)
      else star (f (p.val.1 + ∑ i ∈ S, p.val.2 i))) =
    (if Even S.card then g ((p.val.1 : ZMod M) + ∑ i ∈ S, (p.val.2 i : ZMod M))
      else star (g ((p.val.1 : ZMod M) + ∑ i ∈ S, (p.val.2 i : ZMod M))))
  rw [he]

theorem weighted_interval_sum [Fintype (IntCube I N)] [Fintype (CyclicCube I N M)]
    (hM : 2*N < (M:ℤ)) (f : ℤ→ℂ) (g : ZMod M→ℂ)
    (hfg : ∀ z : ℤ, 1≤z → z≤N → g (z:ZMod M) = f z) :
    (∑ p : IntCube I N, weightedIntCube f p) =
      (∑ p : CyclicCube I N M, weightedCyclicCube g p) := by
  apply Fintype.sum_equiv (cubeEquiv hM)
  exact weighted_wrap f g hfg

#print axioms weighted_interval_sum
end Weighted
end DotsIntervalCube
