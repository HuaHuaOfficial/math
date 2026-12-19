import ReciprocalSums.TateModule.TateDigits

/-! The quadratic root permutation makes every geometric matrix
    an involution modulo two. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)

include h in
theorem J_fix_two (σ : Γ ℚ) (P : ReciprocalSums.SelmerCompanions.Geom m (-1)) (hp : P+P=0) :
    ReciprocalSums.SelmerCompanions.act m (-1) (σ^2) P=P := by
  have hm := emb_zero h.gates.1.ne'
  have hl := emb_one h.gates.2.1.ne
  have hd : ι ℚ (-1)≠0 := by rw [map_neg,map_one];norm_num
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ m) (by decide : 0<2)
  have he : (σ^2) r=r := by
    have e : (σ r)^2=r^2 := by rw [← map_pow,hr];exact σ.commutes m
    rw [sq,AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h'|h'
    · rw [h',h']
    rw [h',map_neg,h',neg_neg]
  rw [sq,AlgEquiv.mul_apply] at he
  rcases ReciprocalSums.SelmerCompanions.two_cases hm hl hd hr P hp with rfl|rfl|rfl|rfl
  · rfl
  · rw [ReciprocalSums.SelmerCompanions.T₀,ReciprocalSums.SelmerCompanions.act_some,Affine.Point.some.injEq]
    exact ⟨map_zero _,map_zero _⟩
  · rw [ReciprocalSums.SelmerCompanions.T,ReciprocalSums.SelmerCompanions.act_some,Affine.Point.some.injEq]
    simp [ReciprocalSums.SelmerCompanions.root,he]
  · rw [ReciprocalSums.SelmerCompanions.T,ReciprocalSums.SelmerCompanions.act_some,Affine.Point.some.injEq]
    simp [ReciprocalSums.SelmerCompanions.root,he]

theorem J_mod_two (σ : Γ ℚ) : digitMat 1 (J_matrix h σ)^2=1 := by
  rw [← map_pow,← map_pow]
  have e : digitMat 1 (J_matrix h (σ^2))=digitMat 1 (J_matrix h 1) := by
    apply J_equal
    · rw [ReciprocalSums.SelmerCompanions.act_one];exact J_fix_two h σ _ (J_axes h).span.p2
    rw [ReciprocalSums.SelmerCompanions.act_one];exact J_fix_two h σ _ (J_axes h).span.q2
  rw [e,map_one,map_one]

theorem trace_zero_mod_two (A : Two (ZMod 2)) (ha : A^2=1) : A.trace=0 := by
  have h₀ := congrArg (fun B : Two (ZMod 2) => B 0 0) ha
  have h₁ := congrArg (fun B : Two (ZMod 2) => B 1 1) ha
  simp only [sq,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at h₀ h₁
  have he : A 0 0 = A 1 1 := by
    have hh : A 0 0 ^ 2=A 1 1 ^ 2 := by linear_combination h₀-h₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h'|h'
    · exact h'
    have ht : (2:ZMod 2)=0 := by decide
    linear_combination h' - A 1 1*ht
  rw [two_trace,he,← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem J_trace_two (σ : Γ ℚ) : digits 1 (J_matrix h σ).trace=0 := by
  have e := trace_zero_mod_two (digitMat 1 (J_matrix h σ)) (J_mod_two h σ)
  rw [two_trace] at e
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,map_add]
  exact e

end ReciprocalSums.TateModule
