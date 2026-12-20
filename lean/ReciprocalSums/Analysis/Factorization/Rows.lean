import ReciprocalSums.Analysis.VerticalCharacters.Prefix
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

def Rows (b : Basis ι ℚ V) (W : Submodule ℚ V) {n : ℕ} (χ : Fin n → V →ₗ[ℚ] ℚ)
    (Q : ℝ) : Prop :=
  n ≤ Fintype.card ι ∧
  (∀ t i, ∃ z : ℤ, χ t (b i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q) ∧
  (∀ x, x ∈ W ↔ ∀ t, χ t x = 0) ∧
  (∀ x, x ∈ W.baseChange ℝ ↔ ∀ t, realifyFunctional (χ t) x = 0)

/-- Clear denominators without changing the rational kernel. -/
theorem int_row (b : Basis ι ℚ V) (χ : V →ₗ[ℚ] ℚ) {B : ℝ}
    (hht : ∀ i, rationalLogHeight (χ (b i)) ≤ B) :
    ∃ ψ : V →ₗ[ℚ] ℚ, (∀ x, ψ x = 0 ↔ χ x = 0) ∧
      ∀ i, ∃ z : ℤ, ψ (b i) = (z:ℚ) ∧
        (z.natAbs:ℝ) ≤ Real.exp (((Fintype.card ι:ℝ)+1)*B) := by
  classical
  let q := fun i => χ (b i)
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := prod_pos fun i _ => Rat.den_pos _
  have hd : (D:ℝ) ≤ Real.exp ((Fintype.card ι:ℝ)*B) := by
    unfold D
    rw [Nat.cast_prod,Real.exp_nat_mul]
    refine le_trans (b:=∏ _i : ι, Real.exp B) (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hht i)).2)) ?_
    simp
  refine ⟨(D:ℚ) • χ,?_,?_⟩
  · intro x
    change (D:ℚ)*χ x = 0 ↔ _
    exact mul_eq_zero.trans (or_iff_right (by positivity))
  · intro i
    obtain ⟨m,hm⟩ : (q i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    have hm' : (m:ℝ) ≤ (D:ℝ) := by exact_mod_cast
      (show m ≤ D from hm.symm ▸ Nat.le_mul_of_pos_left m (q i).den_pos)
    refine ⟨(m:ℤ)*(q i).num,?_,?_⟩
    · change (D:ℚ)*q i = _
      have he : ((q i).den:ℚ) * q i = ((q i).num:ℚ) := by
        rw [mul_comm,← eq_div_iff (by exact_mod_cast (q i).den_ne_zero)]
        exact (Rat.num_div_den _).symm
      rw [hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm ((q i).den:ℚ),mul_assoc,he]
    · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,add_mul,one_mul,Real.exp_add]
      exact mul_le_mul (hm'.trans hd) ((rationalLogHeight_le_iff _ _).mp (hht i)).1
        (by positivity) (by positivity)

/-- One bounded family separates W, over both base fields. -/
theorem rows (b : Basis ι ℚ V) (W : Submodule ℚ V) (u : ι → V)
    (hu : Submodule.span ℚ (Set.range u) = W)
    {p : ℝ} (hp : (Fintype.card ι : ℝ) ≤ p)
    (hheight : ∀ i j, rationalLogHeight (b.repr (u i) j) ≤ p) :
    ∃ (n : ℕ) (χ : Fin n → V →ₗ[ℚ] ℚ), Rows b W χ (Real.exp ((p+2)^8)) := by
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
  let n := finrank ℚ (LinearMap.ker A.mulVecLin)
  let φ : Fin n → V →ₗ[ℚ] ℚ := fun i => b.constr ℚ (c i : ι → ℚ)
  have hht : ∀ i j, rationalLogHeight (φ i (b j)) ≤ (p+2)^7 := by
    intro i j
    unfold φ
    rw [Basis.constr_basis]
    exact (rationalLogHeight_le_iff _ _).mpr (hc i j)
  choose χ hker hbd using fun i => int_row b (φ i) (hht i)
  have hs : ∀ x, x ∈ W ↔ ∀ t, χ t x = 0 := by
    intro x
    constructor
    · intro hx t
      apply (hker t x).mpr
      have hle : W ≤ LinearMap.ker (φ t) := by
        rw [←hu, Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker]
        unfold φ
        rw [←hev]
        exact congrFun (LinearMap.mem_ker.mp (c t).property) i
      exact hle hx
    · intro h
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
      intro f hf
      let z := fun i => f (b i)
      have hz : (b.constr ℚ z : V →ₗ[ℚ] ℚ) = f := by apply b.ext; intro i; simp [z]
      have hz0 : z ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        rw [hev,hz]
        exact ((W.mem_dualAnnihilator f).mp hf) (u i)
          (by rw [←hu]; exact Submodule.subset_span (Set.mem_range_self i))
      let g : LinearMap.ker A.mulVecLin →ₗ[ℚ] ℚ :=
        (LinearMap.applyₗ x : (V →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ).comp ((b.constr ℚ).toLinearMap.comp
          (LinearMap.ker A.mulVecLin).subtype)
      have hg : g = 0 := by
        apply c.ext
        intro i
        exact (hker i x).mp (h i)
      rw [←hz]
      exact show g ⟨z,hz0⟩ = 0 from by rw [hg]; rfl
  refine ⟨n,χ,?_,?_,hs,?_⟩
  · simpa [n] using (LinearMap.ker A.mulVecLin).finrank_le
  · intro i j
    obtain ⟨z,hz,hb⟩ := hbd i j
    refine ⟨z,hz,hb.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [show (p+2)^8 = (p+2)*(p+2)^7 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have heq : W = ⨅ i, LinearMap.ker (χ i) := by
      ext x
      rw [hs,Submodule.mem_iInf]
      rfl
    intro x
    rw [heq,real_baseChange_iInf,Submodule.mem_iInf]
    exact forall_congr' fun i => mem_realified_frequency_kernel_iff _ _

end ReciprocalSums.Analysis.Factorization
