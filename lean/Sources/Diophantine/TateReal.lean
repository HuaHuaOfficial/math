import DotsActualSetting

/-! CP196. One actual complex conjugation works simultaneously for
the quadratic cut, geometric fourth torsion and all dyadic roots
of unity. This is stronger than just an element outside the cut. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraTate G5.AstraShear
open scoped Classical ComplexConjugate
variable {χ : Quad ℚ} {p K : ℕ} {ε m : ℚ} {τ : Γ ℚ}

def RealConj (τ : Γ ℚ) : Prop :=
  ∃ e : Ω ℚ →ₐ[ℚ] ℂ, ∀ z : Ω ℚ, e (τ z) = conj (e z)

theorem real_exists : ∃ τ : Γ ℚ, RealConj τ := by
  let e : Ω ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra (Ω ℚ) ℂ := e.toAlgebra
  let τ := (Complex.conjAe.restrictScalars ℚ).restrictNormal (Ω ℚ)
  have he (z : Ω ℚ) : e (τ z)=conj (e z) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) (Ω ℚ) z
  exact ⟨τ,e,he⟩

theorem RealConj.order (hτ : RealConj τ) : τ^2=1 := by
  obtain ⟨e,he⟩ := hτ
  apply AlgEquiv.ext
  intro z
  apply e.injective
  change e ((τ^2) z) = e ((1 : Γ ℚ) z)
  rw [pow_two,AlgEquiv.mul_apply,he,he]
  simp

theorem RealConj.neg (hτ : RealConj τ) {x : ℚ} {z : Ω ℚ}
    (hx : x < 0) (hz : z^2=ι ℚ x) : τ z = -z := by
  apply (quadratic_sign hz τ).resolve_left
  intro h
  obtain ⟨e,he⟩ := hτ
  have hc : conj (e z)=e z := by rw [←he,h]
  have hs : ((Complex.normSq (e z) : ℝ):ℂ) = ((x:ℝ):ℂ) := by
    rw [←Complex.mul_conj,hc,←pow_two,←map_pow,hz,e.commutes]
    simp
  have hf := Complex.normSq_nonneg (e z)
  rw [Complex.ofReal_inj.mp hs] at hf
  exact (not_le_of_gt (by exact_mod_cast hx : (x:ℝ)<0)) hf

theorem RealConj.pos (hτ : RealConj τ) {x : ℚ} {z : Ω ℚ}
    (hx : 0 < x) (hz : z^2=ι ℚ x) : τ z = z := by
  apply (quadratic_sign hz τ).resolve_right
  intro h
  obtain ⟨e,he⟩ := hτ
  have hc : conj (e z) = -e z := by rw [←he,h,map_neg]
  have hs : ((Complex.normSq (e z) : ℝ):ℂ) = ((- (x:ℝ)):ℂ) := by
    rw [←Complex.mul_conj,hc,mul_neg,←pow_two,←map_pow,hz,e.commutes]
    simp
  have hf := Complex.normSq_nonneg (e z)
  rw [Complex.ofReal_inj.mp hs] at hf
  exact (not_le_of_gt (neg_neg_of_pos (by exact_mod_cast hx : (0:ℝ)<x))) hf

theorem RealConj.outside (hτ : RealConj τ) (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ) :
    χ τ = -1 := by
  obtain ⟨e,he⟩ := hτ
  apply (Int.units_eq_one_or (χ τ)).resolve_left
  intro h
  obtain ⟨r,_,hr,hr'⟩ := hχ
  have ht : conj (e r) = e r := by rw [←he,hr',h,AstraSelmer.sign_one,one_mul]
  have hs : ((Complex.normSq (e r) : ℝ):ℂ) = ((-(p:ℝ)):ℂ) := by
    rw [←Complex.mul_conj,ht,←pow_two,←map_pow,hr,e.commutes]
    simp
  have hf := Complex.normSq_nonneg (e r)
  rw [Complex.ofReal_inj.mp hs] at hf
  exact (not_le_of_gt (neg_neg_of_pos (by exact_mod_cast hp : (0:ℝ)<p))) hf

theorem RealConj.inv_root (hτ : RealConj τ) {n : ℕ} {z : Ω ℚ} (hn : n≠0)
    (hz : z^n=1) : τ z*z=1 := by
  obtain ⟨e,he⟩ := hτ
  have hc := Complex.norm_eq_one_of_pow_eq_one
    (show (e z)^n=1 by rw [←map_pow,hz,map_one]) hn
  apply e.injective
  change e (τ z*z)=e 1
  rw [map_mul,map_one,he,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
  simp

theorem RealConj.four (hτ : RealConj τ) (h : Sample K ε m) {P Q : Geom m}
    (hP : P+P=axis0 h) (hQ : Q+Q=axis1 h) :
    act m τ P=P+axis0 h ∧ act m τ Q=Q := by
  have hm := h.gates.1.ne'
  have hl := h.gates.2.1.ne
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [hP] at hr hi
  rw [hQ] at hu hs
  have hr' : (roots P).1 ^ 2 = ι ℚ m := by simpa [axis0,T₀,adjusted] using hr
  have hi' : (roots P).2 ^ 2 = ι ℚ (-1) := by simpa [axis0,T₀,adjusted] using hi
  have hu' : (roots Q).1 ^ 2 = 1 := by simpa [axis1,T₁,adjusted] using hu
  have hs' : (roots Q).2 ^ 2 = ι ℚ (1-m) := by simpa [axis1,T₁,adjusted] using hs
  have hσr := hτ.pos h.gates.1 hr'
  have hσs := hτ.pos (sub_pos.mpr h.gates.2.1) hs'
  have hσi := hτ.neg (by norm_num) hi'
  have hP2 : P+P+(P+P)=0 := by rw [hP]; exact t0_double _ _
  have hQ2 : Q+Q+(Q+Q)=0 := by rw [hQ]; exact t1_double _ _
  have hp := geom_fixed_of_two hm hl _ hP2 τ
  have hq := geom_fixed_of_two hm hl _ hQ2 τ
  have hu0 : τ (roots Q).1 = (roots Q).1 := by
    rcases sq_eq_one_iff.mp hu' with e|e <;> simp [e]
  refine ⟨?_,?_⟩
  · have he := (roots_action_iff hm hl P τ hp 1 (-1)).mpr
      ⟨by simpa using hσr,by simpa using hσi⟩
    simpa [geomTor,axis0] using he
  · have he := (roots_action_iff hm hl Q τ hq 1 1).mpr
      ⟨by simpa using hu0,by simpa using hσs⟩
    simpa [geomTor] using he

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.real_exists
#print axioms DotsCurve.TateImage.RealConj.four
#print axioms DotsCurve.TateImage.RealConj.inv_root