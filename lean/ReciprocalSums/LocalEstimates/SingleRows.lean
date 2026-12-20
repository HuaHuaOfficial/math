import ReciprocalSums.HigherOrderEstimates.Fix

/-! Type I: the original one-dimensional dilation shell, not a manufactured
product shell.  Lock and approximate every defining row of W, including
dependent families; no restriction to one horizontal functional. -/

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization ReciprocalSums.Diophantine.High Filter
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.LocalEstimates.Single
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)

abbrev dilHom (F : NilpotentLieFiltration L s) (a : ℕ) : Sym F →* Sym F :=
  F.realPolynomialSymbolDilationHom (fun _ : Unit => 1) (a:ℚ)

theorem dil_coeff (a k : ℕ) (X : Sym F) :
    coefficients (poly F b w hf (dilHom F a X)) (atGrade k) =
      (a:ℝ)^k • coefficients (poly F b w hf X) (atGrade k) := by
  unfold poly dilHom
  rw [F.realPolynomialSymbolDilationHom_coord,
      F.realGradedSymbolPolynomial_dilation_coefficient]
  simp [atGrade,Finsupp.weight_single]

theorem dil_good (a : ℕ) {X : Sym F} {k : ℕ} (h : Good F b w hf W k X) :
    Good F b w hf W k (dilHom F a X) := by
  intro i hi
  rw [← ReciprocalSums.Analysis.Factorization.grade_eq,dil_coeff,ReciprocalSums.Analysis.Factorization.grade_eq]
  exact (realificationLieSubalgebra W).smul_mem _ (h i hi)

theorem unit_price (m d k : ℕ) (Z Q A : ℝ) :
    (m:ℝ)*((Fintype.card (Fin d):ℝ)*
        (Real.exp Z / monomialScale (fun _ : Unit => A) (atGrade k) * Q)) =
      budget m d Z Q / A^k := by
  simp [monomialScale,atGrade,Finsupp.prod_single_index,budget]
  ring

/-- At real scale A=H/M a strict grade-one bound locks all lower grades.
The scale need not be an integer or a dyadic power. -/
theorem near {m k r : ℕ} {A Z Q : ℝ}
    {χ : Fin r → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hm : 0 < m) (hA : 1 ≤ A) (hQ : 0 ≤ Q)
    (hr : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ Q)
    (hsmall : budget m d Z Q / A < 1)
    {X : Sym F} (hx : Good F b w hf W k X)
    (hfac : F.SymbolFactorizationIn b w hf (fun _ : Unit => A) X Z m W) (i : Fin r) :
    ∃ a : ℤ, |(m:ℝ)*realifyFunctional (χ i)
      (coefficients (poly F b w hf X) (atGrade k)) - a| ≤ budget m d Z Q / A^k := by
  obtain ⟨E,P,R,rfl,hE,hR,hP⟩ := hfac
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hT : ∀ _ : Unit, 0 < A := fun _ => hA'
  have lock (j : ℕ) (hj : j ≤ k) : Good F b w hf W j E ∧ Good F b w hf W j R := by
    induction j with
    | zero =>
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _),fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨he,hr'⟩ := ih (by omega)
      by_cases hj' : 1 ≤ j
      · apply advance F b w hf W hs hr hT hm E P R he hr' hE hR hP
        · rw [ReciprocalSums.Analysis.Factorization.grade_eq]
          exact hx j hj
        · rw [unit_price]
          exact lt_of_le_of_lt (div_le_div_of_nonneg_left
            (by unfold budget; positivity) hA' (le_self_pow₀ hA (by omega))) hsmall
      have h0 : ∀ i, w i < j+1 → F.associatedGradedBasis b w hf i ∈ W := by
        intro t ht
        have hw := F.adaptedBasis_weight_pos b w hf t
        omega
      exact ⟨initial F b w hf W h0 E,initial F b w hf W h0 R⟩
  obtain ⟨he,hr'⟩ := lock k le_rfl
  rw [← unit_price]
  exact near_row F b w hf W (χ i) (fun x hx => (hr.2.2.1 x).mp hx i)
    hs (hr.2.1 i) hT E P R he hr' hE hR hP

theorem common_rows {m k r H M D : ℕ} {Z Q : ℝ} {S : Finset ℕ}
    {χ : Fin r → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 0 < m) (hM : 0 < M) (hD : 0 < D)
    (hA : 1 ≤ (H:ℝ)/M) (hQ : 0 ≤ Q)
    (hr : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ Q)
    (hS : S ⊆ Ioc 0 M) (hd : M ≤ D*S.card)
    (hsmall : budget m d Z Q / ((H:ℝ)/M) < 1)
    (ht : (rate k D:ℝ)*(budget m d Z Q/((H:ℝ)/M)^k) ≤ 1)
    {X : Sym F} (hx : Good F b w hf W k X)
    (hfac : ∀ a ∈ S, F.SymbolFactorizationIn b w hf
      (fun _ : Unit => (H:ℝ)/M) (dilHom F a X) Z m W) :
    let U := budget m d Z Q
    let V := (rate k D)^k
    ∃ q : ℕ, 0 < q ∧ q ≤ V^r ∧ ∀ i, ∃ z : ℤ,
      |((q*m:ℕ):ℝ)*realifyFunctional (χ i)
        (coefficients (poly F b w hf X) (atGrade k)) - z| ≤
        (V:ℝ)^(r+1)*U/(H:ℝ)^k := by
  intro U V
  have hH : 0 < H := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    norm_num [h0] at hA
  let v := fun i => (m:ℝ)*realifyFunctional (χ i)
    (coefficients (poly F b w hf X) (atGrade k))
  have hu : 0 ≤ U := by unfold U budget; positivity
  have hcl : ∀ i, Close H k V (v i) U := by
    intro i
    apply recoverI hk hD hM hH hS hd hu ht
    intro a ha
    obtain ⟨t,he⟩ := near F b w hf W hs hm hA hQ hr hsmall
      (dil_good F b w hf W a hx) (hfac a ha) i
    rw [dil_coeff,map_smul,smul_eq_mul,mul_comm ((a:ℝ)^k),←mul_assoc] at he
    exact ⟨t,he⟩
  obtain ⟨q,hq,hq',hh⟩ := ReciprocalSums.Analysis.Factorization.common hu v hcl
  simp only [Fintype.card_fin] at hq' hh
  refine ⟨q,hq,hq',?_⟩
  intro i
  rw [Nat.cast_mul,mul_assoc]
  exact hh i

theorem projected_row {κ V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : Basis κ ℚ V) (u : κ → ℕ) (k : ℕ) (ψ : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional (ψ.comp (basisGradeProjection a u k)) x =
      realifyFunctional ψ (basisGradeProjection (a.baseChange ℝ) u k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [ReciprocalSums.Diophantine.High.proj_tmul,realifyFunctional_tmul,realifyFunctional_tmul,LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Restrict all row functionals to the current grade. A bounded section
of their image repairs the summed error, without full rank. -/
theorem repair {k l r : ℕ} {Z M H : ℝ} {χ : Fin r → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hH : 0 < H) (hl : 0 < l) (hM : 0 ≤ M)
    (hrows : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ (height Z d))
    (X : Sym F) (hX : Good F b w hf W k X)
    (hclose : ∀ i, ∃ z : ℤ, |(l:ℝ)*realifyFunctional (χ i)
      (coefficients (poly F b w hf X) (atGrade k)) - z| ≤ M/H^k) :
    let p := price Z d d r l
    ∃ (m : ℕ) (E R : Sym F),
      0 < m ∧ (m:ℝ) ≤ Real.exp ((p+2)^36) ∧ l ∣ m ∧
      F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => H)
        (Real.exp ((p+2)^18) * (M/l)) E ∧
      F.SymbolRationalGrid b w hf (fun _ => 1) m R ∧
      Good F b w hf W (k+1) (E⁻¹*X*R⁻¹) := by
  intro p
  let a := F.associatedGradedBasis b w hf
  let f := fun i => (χ i).comp (basisGradeProjection a w k)
  have hdim : ((r*2+d:ℕ):ℝ) ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hlog : Real.log l ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hdim
  have hin : (Fintype.card (Fin r):ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (by omega : r ≤ r*2+d)).trans hdim
  have hout : (Fintype.card (Fin d):ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hdim
  have hlp : (l:ℝ) ≤ Real.exp p := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < l)).mp hlog
  have hblock : ∀ i j, w j ≠ k → f i (a j) = 0 := by
    intro i j hj
    unfold f
    rw [LinearMap.comp_apply,proj_basis,ite_eq_right hj,map_zero]
  have hf' : ∀ i j, rationalLogHeight (f i (a j)) ≤ p := by
    intro i j
    by_cases hj : w j = k
    · unfold f
      rw [LinearMap.comp_apply,proj_basis,ite_eq_left hj]
      have h0 : (0:ℝ) ≤ (max Z (d:ℝ)+2)^8 := by positivity
      have hs' : (max Z (d:ℝ)+2)^8 ≤ p :=
        (le_power_budget h0 (by decide : 1 ≤ 4)).trans (le_max_left _ _)
      obtain ⟨z,hz,hz'⟩ := hrows.2.1 i j
      unfold a
      rw [hz,rationalLogHeight_le_iff,Rat.num_intCast,Rat.den_intCast,Nat.cast_one]
      exact ⟨hz'.trans (Real.exp_le_exp.mpr hs'),Real.one_le_exp hp⟩
    · rw [hblock i j hj]
      simpa [rationalLogHeight] using hp
  let v := coefficients (poly F b w hf X) (atGrade k)
  have hc : ∀ i, ∃ z : ℤ, |(l:ℝ)*realifyFunctional (f i) v-z| ≤ M/H^k := by
    intro i
    unfold f v
    rw [projected_row,ReciprocalSums.Analysis.Factorization.grade_eq,ReciprocalSums.Analysis.Factorization.proj_id]
    simpa only [ReciprocalSums.Analysis.Factorization.grade_eq] using hclose i
  obtain ⟨m,e,r',hm,hmp,hlm,hsupp,he,hr,hzero⟩ :=
    whole_vectors a w k f hblock hp hin hout hf' hl hlp hM hH v hc
  let E : Sym F := ⟨e⟩
  let R : Sym F := ⟨r'⟩
  have pe : Pure F b w hf k E := fun j hj => (hsupp j hj).1
  have pr : Pure F b w hf k R := fun j hj => (hsupp j hj).2
  refine ⟨m,E,R,hm,hmp,hlm,slow_of_coords F b w hf E he,
    grid_of_coords F b w hf R hr,corrected_good F b w hf W hs X E R hX pe pr ?_⟩
  apply (hrows.2.2.2 _).mpr
  intro i
  have ha := hzero i
  unfold f v a at ha
  rw [projected_row,ReciprocalSums.Analysis.Factorization.grade_eq] at ha
  simp only [map_sub,ReciprocalSums.Analysis.Factorization.proj_id] at ha ⊢
  exact ha

end ReciprocalSums.LocalEstimates.Single
end
