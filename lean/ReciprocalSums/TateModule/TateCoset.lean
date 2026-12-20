import ReciprocalSums.TateModule.TateTrace

/-! Determinant-one elements and trace on a prescribed coset. -/
set_option autoImplicit false
namespace ReciprocalSums.TateModule
open Matrix
open scoped commutatorElement
variable {k G : Type*} [Field k] [Group G]

theorem trace_two (A B C : Two k) (ha : A.det=1) (hi : A*B=1) :
    (C*A).trace + (C*B).trace = A.trace*C.trace := by
  have he : A.adjugate=B := by
    calc
      _ = A.adjugate*(A*B) := by rw [hi,mul_one]
      _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul,ha,one_smul,one_mul]
  have hk : A+B=A.trace • (1 : Two k) := by
    rw [← he,Matrix.adjugate_fin_two,two_trace]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
  rw [← Matrix.trace_add,← mul_add,hk,mul_smul_comm,mul_one,Matrix.trace_smul,smul_eq_mul]

theorem comm_id {N : Type*} [Monoid N] (ρ : G →* N) (g h : G)
    (hc : ρ g*ρ h=ρ h*ρ g) : ρ ⁅g,h⁆=1 := by
  rw [commutatorElement_def,map_mul,map_mul,map_mul,hc,mul_assoc (ρ h) (ρ g),
    ← map_mul ρ g g⁻¹,mul_inv_cancel,map_one,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem det_derived (ρ : G →* Two k) (H : Subgroup G) {g : G} (hg : g ∈ ⁅H,H⁆) :
    (ρ g).det=1 := by
  let d : G →* k := {
    toFun := fun x => (ρ x).det
    map_one' := by rw [map_one,Matrix.det_one]
    map_mul' := by intro x y;rw [map_mul,Matrix.det_mul] }
  have h : ⁅H,H⁆ ≤ d.ker :=
    Subgroup.commutator_le.mpr (fun a _ b _ => comm_id d a b (mul_comm _ _))
  exact h hg

theorem unipotent_closure (ρ : G →* Two k) (H : Subgroup G)
    (hd : ∀ g ∈ H, (ρ g).det=1) (ht : ∀ g ∈ H, (ρ g).trace=2) :
    ⁅H,H⁆ ≤ ρ.ker := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  apply MonoidHom.mem_ker.mpr
  apply comm_id
  apply unipotents_commute _ _ (hd _ ha) (hd _ hb) (ht _ ha) (ht _ hb)
  rw [← map_mul]
  exact ht _ (H.mul_mem ha hb)

theorem varies [CharZero k] (ρ : G →* Two k)
    (h : ∀ n, ∃ g ∈ Subgroup.derivedSeries G n, ρ g≠1)
    (n : ℕ) (C : Two k) :
    ∃ g ∈ Subgroup.derivedSeries G (n+1), (ρ g).det=1 ∧ (C*ρ g).trace≠2 := by
  let H := Subgroup.derivedSeries G (n+1)
  have hd : ∀ g ∈ H, (ρ g).det=1 := fun _ hg => det_derived ρ _ hg
  by_contra! hn
  have ht : ∀ g ∈ H, (C*ρ g).trace=2 := fun g hg => hn g hg (hd g hg)
  have hc := ht 1 H.one_mem
  rw [map_one,mul_one] at hc
  have hh : ∀ g ∈ H, (ρ g).trace=2 := by
    intro g hg
    have e := trace_two (ρ g) (ρ g⁻¹) C (hd g hg)
      (by rw [← map_mul,mul_inv_cancel,map_one])
    rw [ht g hg,ht _ (H.inv_mem hg),hc] at e
    linear_combination -e/2
  obtain ⟨z,hz,he⟩ := h (n+1+1)
  exact he (unipotent_closure ρ H hd hh hz)

end ReciprocalSums.TateModule
