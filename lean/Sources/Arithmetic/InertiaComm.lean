import AstraInertiaRoots

/-! Uniform fixed-action facts for the commutator of a subgroup
    of the absolute Galois group. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement
variable {x : ZI} {L : Subgroup GI}

theorem comm_fix (h : ∀ a ∈ L, ∀ b ∈ L, a • (b • x) = b • (a • x)) :
    ⁅L,L⁆ ≤ stabilizer GI x := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rw [mem_stabilizer_iff,commutatorElement_def,mul_smul,mul_smul,mul_smul,
    h _ (L.inv_mem ha) _ (L.inv_mem hb),smul_inv_smul,smul_inv_smul]

theorem comm_fix_root (h : L ≤ stabilizer GI (x^2)) :
    ⁅L,L⁆ ≤ stabilizer GI x := by
  have e (a : GI) (ha : a ∈ L) : a • x=x ∨ a • x= -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← i_pow]
    exact h ha
  apply comm_fix
  intro a ha b hb
  rcases e a ha with h₁|h₁ <;> rcases e b hb with h₂|h₂ <;>
    simp only [h₁,h₂,smul_neg]

theorem comm_fix_unity {n : ℕ} (hn : 0<n) (hx : x^n=1) :
    ⁅L,L⁆ ≤ stabilizer GI x := by
  have ho : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hx⟩
  have : NeZero (orderOf x) := ⟨(orderOf_pos_iff.mpr ho).ne'⟩
  have p (a : GI) : ∃ i : ℕ, i<orderOf x ∧ x^i=a • x :=
    (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one (by
      rw [←i_pow,pow_orderOf_eq_one,smul_one])
  apply comm_fix
  intro a _ b _
  obtain ⟨i,_,hi⟩ := p a
  obtain ⟨j,_,hj⟩ := p b
  rw [← hi,← hj,i_pow,i_pow,← hi,← hj,← pow_mul,← pow_mul,mul_comm]

theorem comm_inside (L : Subgroup GI) : ⁅L,L⁆ ≤ L := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rw [commutatorElement_def]
  exact L.mul_mem (L.mul_mem (L.mul_mem ha hb) (L.inv_mem ha)) (L.inv_mem hb)

end G5.AstraFrob
#print axioms G5.AstraFrob.comm_fix_root
#print axioms G5.AstraFrob.comm_fix_unity

