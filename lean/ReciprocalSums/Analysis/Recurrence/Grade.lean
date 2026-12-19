import ReciprocalSums.Analysis.Recurrence.Separate
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι V : Type*} [Fintype ι] [LieRing V] [LieAlgebra ℚ V]

def Horizontal (b : Basis ι ℚ V) (w : ι → ℕ) (W : LieSubalgebra ℚ V) (k : ℕ)
    (χ : V →ₗ[ℚ] ℚ) : Prop :=
  (∃ t, w t = k ∧ χ (b t) ≠ 0) ∧
  (∀ i, w i < k → b i ∈ W) ∧
  (∀ x, χ (basisGradeProjection b w k x) = χ x) ∧
  (∀ x ∈ W, χ x = 0) ∧ (∀ x y : V, χ ⁅x,y⁆ = 0)

omit [Fintype ι] in
theorem proj_basis (b : Basis ι ℚ V) (w : ι → ℕ) (k : ℕ) (i : ι) :
    basisGradeProjection b w k (b i) = if w i = k then b i else 0 := by
  classical
  apply b.repr.injective
  ext j
  by_cases hj : i = j
  · subst j
    split <;> simp_all
  · split <;> simp [hj]

theorem extract (b : Basis ι ℚ V) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hg : BasisHomogeneousBrackets b w)
    (W : LieSubalgebra ℚ V) (hW : BasisGradedSubmodule b w W.toSubmodule)
    (u : ι → V) (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {p : ℝ} (hp : (Fintype.card ι : ℝ) ≤ p)
    (hheight : ∀ i j, rationalLogHeight (b.repr (u i) j) ≤ p)
    (hne : ∃ x : V, x ∉ W) :
    ∃ (k : ℕ) (χ : V →ₗ[ℚ] ℚ), 0 < k ∧ Horizontal b w W k χ ∧
      ∀ i, rationalLogHeight (χ (b i)) ≤ (p+2)^7 := by
  classical
  let S := univ.filter (fun i => b i ∉ W)
  have hs : S.Nonempty := by
    by_contra h
    obtain ⟨x,hx⟩ := hne
    apply hx
    rw [←b.sum_repr x]
    refine W.toSubmodule.sum_mem fun i _ => W.toSubmodule.smul_mem _ ?_
    exact by_contra fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨t,ht,hmin⟩ := S.exists_min_image w hs
  have hlow (i : ι) (hi : w i < w t) : b i ∈ W := by
    by_contra h
    exact hi.not_ge (hmin i (mem_filter.mpr ⟨mem_univ i,h⟩))
  obtain ⟨φ,hφ,hkill,hht⟩ := separate b W.toSubmodule u hu hp hheight (mem_filter.mp ht).2
  let χ := φ.comp (basisGradeProjection b w (w t))
  have hkill' (x : V) (hx : x ∈ W) : χ x = 0 := hkill _ (hW _ x hx)
  have hbr (i j : ι) : χ ⁅b i,b j⁆ = 0 := by
    by_cases h : w t = w i + w j
    · exact hkill' _ (W.lie_mem (hlow i (by have := hw j; omega)) (hlow j (by have := hw i; omega)))
    · have hz : basisGradeProjection b w (w t) ⁅b i,b j⁆ = 0 := by
        apply b.repr.injective
        ext k
        simp only [basisGradeProjection_repr,map_zero,Finsupp.zero_apply]
        split
        · rename_i he
          exact hg i j k (he ▸ h)
        · rfl
      simp [χ,hz]
  refine ⟨w t,χ,hw t,⟨⟨t,rfl,by simpa [χ,proj_basis] using hφ⟩,hlow,?_,hkill',?_⟩,?_⟩
  · intro x
    unfold χ
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    apply congrArg φ
    apply b.repr.injective
    ext i
    by_cases he : w i = w t <;> simp [he]
  · intro x y
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [sum_lie_sum,smul_lie,lie_smul,map_sum,map_smul,hbr,smul_zero,sum_const_zero]
  · intro i
    simp only [χ,LinearMap.comp_apply,proj_basis]
    split
    · exact hht i
    · rw [map_zero]
      have h0 := (Nat.cast_nonneg _).trans hp
      simpa [rationalLogHeight] using (show (0:ℝ) ≤ (p+2)^7 by positivity)

end ReciprocalSums.JointRecurrence
