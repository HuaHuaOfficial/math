import ReciprocalSums.TateModule.TatePreserve

/-! Removing any prescribed determinant in the fixed-action test.
    The case of determinant -1 uses the involution argument. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix
open scoped commutatorElement
variable {k G : Type*} [Field k] [Group G]

theorem fixed_vector_trace (A : Two k) (ha : (A-1).det=0) :
    A.trace=1+A.det := by
  rw [Matrix.det_fin_two] at ha
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 2)≠1),
    Matrix.one_apply_ne (by decide : (1:Fin 2)≠0)] at ha
  rw [two_trace,Matrix.det_fin_two]
  linear_combination -ha

theorem involutive (A : Two k) (ha : (A-1).det=0) (hd : A.det= -1) :
    A*A=1 := by
  have ht := fixed_vector_trace A ha
  rw [hd,add_neg_cancel,two_trace] at ht
  rw [Matrix.det_fin_two] at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination A 0 0*ht-hd
  · linear_combination A 0 1*ht
  · linear_combination A 1 0*ht
  · linear_combination A 1 1*ht-hd

theorem involutive_coset (ρ : G →* Two k) (H : Subgroup G) (C : Two k)
    (hc : ∀ g ∈ H, (C*ρ g)*(C*ρ g)=1) :
    ⁅H,H⁆ ≤ ρ.ker := by
  have hi := hc 1 H.one_mem
  rw [map_one,mul_one] at hi
  have hinv (g : G) (hg : g ∈ H) : C*ρ g*C=ρ g⁻¹ := by
    calc
      _ = C*ρ g*C*(ρ g*ρ g⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← mul_assoc,mul_assoc (C*ρ g) C,hc g hg,one_mul]
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  apply MonoidHom.mem_ker.mpr
  apply comm_id
  calc
    _ = (C*ρ a⁻¹*C)*(C*ρ b⁻¹*C) := by
      rw [hinv _ (H.inv_mem ha),hinv _ (H.inv_mem hb),inv_inv,inv_inv]
    _ = C*ρ (a⁻¹*b⁻¹)*C := by
      rw [map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc C C,hi,one_mul]
    _ = _ := by rw [hinv _ (H.mul_mem (H.inv_mem ha) (H.inv_mem hb)),_root_.mul_inv_rev,
                    inv_inv,inv_inv,map_mul]

theorem avoid_one (ρ : G →* Two k)
    (h : ∀ n, ∃ g ∈ Subgroup.derivedSeries G n, ρ g≠1)
    (n : ℕ) (C : Two k) :
    ∃ g ∈ Subgroup.derivedSeries G (n+1), (ρ g).det=1 ∧ (C*ρ g-1).det≠0 := by
  let H := Subgroup.derivedSeries G (n+1)
  have hd : ∀ g ∈ H, (ρ g).det=1 := fun _ hg => det_derived ρ _ hg
  by_contra! hn
  have hf : ∀ g ∈ H, (C*ρ g-1).det=0 := fun g hg => hn g hg (hd g hg)
  obtain ⟨z,hz,he⟩ := h (n+1+1)
  by_cases hC : C.det= -1
  · have hi : ∀ g ∈ H, C*ρ g*(C*ρ g)=1 :=
      fun g hg => involutive _ (hf g hg) (by rw [Matrix.det_mul,hC,hd g hg,mul_one])
    exact he (involutive_coset ρ H C hi hz)
  have ht : ∀ g ∈ H, (C*ρ g).trace=1+C.det := by
    intro g hg
    rw [fixed_vector_trace _ (hf g hg),Matrix.det_mul,hd g hg,mul_one]
  have hc := ht 1 H.one_mem
  rw [map_one,mul_one] at hc
  have hh : ∀ g ∈ H, (ρ g).trace=2 := by
    intro g hg
    have e := trace_two (ρ g) (ρ g⁻¹) C (hd g hg)
      (by rw [← map_mul,mul_inv_cancel,map_one])
    rw [ht g hg,ht _ (H.inv_mem hg),hc] at e
    apply mul_right_cancel₀ (show 1+C.det≠0 from fun he => hC (eq_neg_of_add_eq_zero_right he))
    rw [← e,two_mul]
  exact he (unipotent_closure ρ H hd hh hz)

end ReciprocalSums.TateModule
