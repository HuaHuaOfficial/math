import ReciprocalSums.Analysis.Factorization.Sync
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem separate {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (W : Submodule ℚ V) (u : ι → V)
    (hu : Submodule.span ℚ (Set.range u) = W)
    {p : ℝ} (hp : (Fintype.card ι : ℝ) ≤ p)
    (hheight : ∀ i j, rationalLogHeight (b.repr (u i) j) ≤ p)
    {t : ι} (ht : b t ∉ W) :
    ∃ χ : V →ₗ[ℚ] ℚ, χ (b t) ≠ 0 ∧ (∀ x ∈ W, χ x = 0) ∧
      ∀ i, rationalLogHeight (χ (b i)) ≤ (p+2)^7 := by
  classical
  let A : Matrix ι ι ℚ := Matrix.of fun i j => b.repr (u i) j
  let H := ⌊Real.exp p⌋₊
  have hp0 := (Nat.cast_nonneg _).trans hp
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp hp0)
  have hA (i j) : RationalHeightLE (A i j) H := by
    obtain ⟨hx,hy⟩ := (rationalLogHeight_le_iff _ _).mp (hheight i j)
    exact ⟨Nat.le_floor hx,Nat.le_floor hy⟩
  obtain ⟨c,hc⟩ := exists_rational_kernel_basis_exp_height A hH hA hp0 hp
    (Nat.floor_le (Real.exp_pos _).le)
  have hev (z : ι → ℚ) (i : ι) :
      (A.mulVecLin z) i = (b.constr ℚ z : V →ₗ[ℚ] ℚ) (u i) := by
    rw [Basis.constr_apply_fintype]
    simp only [A,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
      Basis.equivFun_apply,smul_eq_mul]
  have hex : ∃ k, (c k : ι → ℚ) t ≠ 0 := by
    by_contra! h
    apply ht
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp ?_
    intro φ hφ
    let z := fun i => φ (b i)
    have hz : (b.constr ℚ z : V →ₗ[ℚ] ℚ) = φ := by
      apply b.ext
      intro i
      simp [z]
    have hker : z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext i
      rw [hev,hz]
      exact ((W.mem_dualAnnihilator φ).mp hφ) (u i) (by rw [←hu]; exact Submodule.subset_span (Set.mem_range_self i))
    let v : LinearMap.ker A.mulVecLin := ⟨z,hker⟩
    let ℓ : LinearMap.ker A.mulVecLin →ₗ[ℚ] ℚ :=
      (LinearMap.proj t).comp (LinearMap.ker A.mulVecLin).subtype
    have hℓ : ℓ = 0 := by
      apply c.ext
      intro i
      exact h i
    exact show ℓ v = 0 from by rw [hℓ]; rfl
  obtain ⟨k,hk⟩ := hex
  let z : ι → ℚ := c k
  refine ⟨b.constr ℚ z,by simpa [z] using hk,?_,?_⟩
  · intro x hx
    change x ∈ LinearMap.ker (b.constr ℚ z : V →ₗ[ℚ] ℚ)
    apply (show W ≤ LinearMap.ker (b.constr ℚ z : V →ₗ[ℚ] ℚ) from ?_) hx
    rw [←hu, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,←hev]
    exact congrFun (LinearMap.mem_ker.mp (c k).property) i
  · intro i
    rw [Basis.constr_basis]
    exact (rationalLogHeight_le_iff _ _).mpr (hc k i)
end ReciprocalSums.JointRecurrence
