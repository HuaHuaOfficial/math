import DotsTateReal

/-! CP197. The actual conjugation has trace zero on the *same*
integral Tate basis. Its two distinct signs are already detected
on fourth torsion; this needs no identification of a determinant. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraTate G5.AstraShear
open scoped Classical
variable {χ : Quad ℚ} {p K : ℕ} {ε m : ℚ} {τ : Γ ℚ}

theorem trace_zero {A : T} (hs : A^2=1) (h : Layer 1 A diag₀) :
    A.trace=0 := by
  have hd : A 0 0 ≠ A 1 1 := by
    obtain ⟨X,rfl,hX⟩ := h
    intro he
    simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,pow_one,
      add_right_inj] at he
    have hx := mul_left_cancel₀ (by norm_num : (2:ℤ_[2]) ≠ 0) he
    have hz : red X 0 0 = red X 1 1 := congrArg PadicInt.toZMod hx
    rw [hX] at hz
    norm_num [diag₀] at hz
  have h0 := congrArg (fun X : T => X 0 0) hs
  have h1 := congrArg (fun X : T => X 1 1) hs
  simp only [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at h0 h1
  rw [Matrix.trace_fin_two]
  apply (mul_eq_zero.mp (show (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 from
    by linear_combination h0 - h1)).resolve_left (sub_ne_zero.mpr hd)

theorem RealConj.axes (hτ : RealConj τ) (h : Sample K ε m) :
    ∃ U : Axes (Geom m), Three U ∧ (action U τ).trace = 0 := by
  obtain ⟨P,Q,σ,ν,hP,hQ,hσ,hσ',hν,hν'⟩ := sample_four h
  obtain ⟨dP,dQ⟩ := hτ.four h hP hQ
  obtain ⟨X,hX,hX'⟩ := chosen_second (sample_frame h) hP
  obtain ⟨Y,hY,hY'⟩ := chosen_second (sample_frame h).swap hQ
  let U : Axes (Geom m) := ⟨X,Y,by rw [hX,hY]; exact sample_frame h⟩
  refine ⟨U,?_,trace_zero (by rw [←map_pow,hτ.order,map_one]) ?_⟩
  · simp only [Three,U,hX,hY,hX',hY']
    exact ⟨⟨τ,dP,dQ⟩,⟨ν,hν,hν'⟩,⟨σ,hσ,hσ'⟩⟩
  · have hp : U.P.point 2+U.P.point 2 = U.P.point 1 := U.P.step 1
    have dP' : act m τ (U.P.point 2) = U.P.point 2 + U.P.point 1 := by
      simpa only [U,hX,hX'] using dP
    have dQ' : act m τ (U.Q.point 2) = U.Q.point 2 := by
      simpa only [U,hY'] using dQ
    apply desc_two (a:=3) (b:=0) (c:=0) (d:=1) (matrix_spec U (rho m) τ)
    · change act m τ _ = _
      rw [dP',←hp,combine,zero_smul,add_zero]
      abel
    · change act m τ _ = _
      simpa [combine] using dQ'
    · refine ⟨!![1,0;0,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,diag₀,RingHom.mapMatrix_apply,smul_eq_mul]

structure RealBase (m : ℚ) (U : Axes (Geom m)) (χ : Quad ℚ) (τ : Γ ℚ)
    : Prop extends Base m U χ τ where
  real : RealConj τ
  trace : (action U τ).trace=0

theorem real_base_exists (s : Sample K ε m) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ),
      CompanionData B m p χ ∧ RealBase m U χ τ := by
  obtain ⟨τ,hτ⟩ := real_exists
  obtain ⟨U,hu,tr⟩ := hτ.axes s
  obtain ⟨T,hT⟩ := overCut_pure s hu
  obtain ⟨p,hp,χ,hχ⟩ := actual_quadratic_data s (max B T)
  have hb := lt_of_le_of_lt (le_max_left B T) hχ.1
  have ht := lt_of_le_of_lt (le_max_right B T) hχ.1
  obtain ⟨hl,hf⟩ := hT p ht hp.out χ hχ.2.2.2.2.1
  refine ⟨p,hp,χ,U,τ,?_,⟨hτ.order,hτ.outside hp.out.pos hχ.2.2.2.2.1,hl,hf⟩,hτ,tr⟩
  exact ⟨hb,hχ.2.1,hχ.2.2.1,fun q _ hq => hχ.2.2.2.1 q (le_trans hq (le_max_left B T)),
    hχ.2.2.2.2⟩

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.trace_zero
#print axioms DotsCurve.TateImage.real_base_exists