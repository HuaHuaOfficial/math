import ReciprocalSums.Analysis.Factorization.Ready

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800

/-!
Use a section of the image, not a right inverse. The two rounded vectors do
not need separately to belong to the image of A: only their sum does. Thus
rank-deficient rows cost no extra separation or compatibility hypothesis.
-/

theorem whole_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℕ) (k : ℕ) (A : Matrix ι κ ℚ)
    (hblock : ∀ i j, w j ≠ k → A i j = 0)
    {p M X : ℝ} {l : ℕ} (hp : 0 ≤ p)
    (hi : (Fintype.card ι : ℝ) ≤ p) (hj : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, rationalLogHeight (A i j) ≤ p)
    (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) (hM : 0 ≤ M) (hX : 0 < X)
    (v : κ → ℝ)
    (hclose : ∀ i, ∃ z : ℤ,
      |(l:ℝ)*((fun i j => (A i j : ℝ)) *ᵥ v) i-z| ≤ M/X^k) :
    ∃ (m : ℕ) (e r : κ → ℝ),
      0 < m ∧ (m:ℝ) ≤ Real.exp ((p+2)^36) ∧ l ∣ m ∧
      (∀ j, w j ≠ k → e j = 0 ∧ r j = 0) ∧
      (∀ j, |e j| ≤ Real.exp ((p+2)^18) * (M/l) / X^(w j)) ∧
      r ∈ realDenominatorGrid m ∧
      (fun i j => (A i j : ℝ)) *ᵥ (v-e-r) = 0 := by
  let H := ⌊Real.exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp hp)
  have hHp : (H:ℝ) ≤ Real.exp p := Nat.floor_le (Real.exp_pos _).le
  have ha (i j) : RationalHeightLE (A i j) H := by
    obtain ⟨u,v⟩ := (rationalLogHeight_le_iff _ _).mp (hA i j)
    exact ⟨Nat.le_floor u,Nat.le_floor v⟩
  obtain ⟨S,hS,hSb,hSH⟩ := exists_bounded_block_image_section
    (fun _ : ι => k) w A (fun i j h => hblock i j (Ne.symm h)) hH ha
  let A' : Matrix ι κ ℝ := Matrix.of fun i j => (A i j : ℝ)
  let S' : Matrix κ ι ℝ := Matrix.of fun i j => (S i j : ℝ)
  choose z hz using hclose
  let b : ι → ℝ := fun i => (z i:ℝ) / l
  let a := A' *ᵥ v - b
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hb : b ∈ realDenominatorGrid l := by
    refine ⟨z,funext fun i => ?_⟩
    change (z i:ℝ) = (l:ℝ)*((z i:ℝ)/l)
    rw [mul_div_cancel₀ _ hlr.ne']
  have haa : ∀ i, |a i| ≤ (M/l) / X^k := by
    intro i
    have he : a i = ((l:ℝ)*(A' *ᵥ v) i - z i) / l := by
      change (A' *ᵥ v) i - (z i:ℝ)/l = _
      field_simp
    rw [he,abs_div,abs_of_pos hlr,div_right_comm M]
    exact div_le_div_of_nonneg_right (hz i) hlr.le
  refine ⟨matrixDenominator S*l,S' *ᵥ a,S' *ᵥ b,
    Nat.mul_pos (matrixDenominator_pos S) hl,
    real_image_section_denominator_bound S H l hSH hp hi hj hHp hlp,
    ⟨matrixDenominator S,Nat.mul_comm _ _⟩,?_,?_,real_matrix_denominator_grid S l b hb,?_⟩
  · intro j hw
    have hz' (x : ι → ℝ) : (S' *ᵥ x) j = 0 := by
      change ∑ i, (S j i:ℝ)*x i = 0
      exact sum_eq_zero fun i _ => by rw [hSb j i hw,Rat.cast_zero,zero_mul]
    exact ⟨hz' a,hz' b⟩
  · exact real_image_section_weighted_bound (fun _ : ι => k) w S H hSb hSH hp hi hj hHp
      (fun j => X^j) (fun _ => by positivity) (by positivity : 0 ≤ M/(l:ℝ)) a haa
  · have hsum : a+b = A' *ᵥ v := sub_add_cancel _ _
    have hem : A' *ᵥ (S' *ᵥ (a+b)) = a+b :=
      real_matrix_image_section_apply A S hS (a+b) ⟨v, hsum.symm⟩
    change A' *ᵥ (v - S' *ᵥ a - S' *ᵥ b) = 0
    rw [sub_sub,← Matrix.mulVec_add,Matrix.mulVec_sub,hem,hsum,sub_self]

theorem row_value {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℚ V]
    (b : Basis κ ℚ V) (f : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    ∑ j, (f (b j):ℝ)*(b.baseChange ℝ).equivFun x j = realifyFunctional f x := by
  conv_rhs => rw [← (b.baseChange ℝ).sum_repr x]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Basis.baseChange_apply,realifyFunctional_tmul,
    one_mul,smul_eq_mul,Basis.equivFun_apply,mul_comm]

theorem whole_vectors {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis κ ℚ V) (w : κ → ℕ) (k : ℕ) (f : ι → V →ₗ[ℚ] ℚ)
    (hblock : ∀ i j, w j ≠ k → f i (b j) = 0)
    {p M X : ℝ} {l : ℕ} (hp : 0 ≤ p)
    (hi : (Fintype.card ι : ℝ) ≤ p) (hj : (Fintype.card κ : ℝ) ≤ p)
    (hf : ∀ i j, rationalLogHeight (f i (b j)) ≤ p)
    (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) (hM : 0 ≤ M) (hX : 0 < X)
    (v : ℝ ⊗[ℚ] V)
    (hclose : ∀ i, ∃ z : ℤ, |(l:ℝ)*realifyFunctional (f i) v-z| ≤ M/X^k) :
    ∃ (m : ℕ) (E R : ℝ ⊗[ℚ] V),
      0 < m ∧ (m:ℝ) ≤ Real.exp ((p+2)^36) ∧ l ∣ m ∧
      (∀ j, w j ≠ k → (b.baseChange ℝ).repr E j = 0 ∧ (b.baseChange ℝ).repr R j = 0) ∧
      (∀ j, |(b.baseChange ℝ).repr E j| ≤ Real.exp ((p+2)^18) * (M/l) / X^(w j)) ∧
      (b.baseChange ℝ).equivFun R ∈ realDenominatorGrid m ∧
      ∀ i, realifyFunctional (f i) (v-E-R) = 0 := by
  let A : Matrix ι κ ℚ := Matrix.of fun i j => f i (b j)
  let J := (b.baseChange ℝ).equivFun
  have he (x : ℝ ⊗[ℚ] V) (i : ι) :
      ((fun i j => (A i j : ℝ)) *ᵥ (J x)) i = realifyFunctional (f i) x :=
    row_value b (f i) x
  obtain ⟨m,e,r,hm,hmp,hlm,hs,he',hr,ha⟩ :=
    whole_rows w k A hblock hp hi hj hf hl hlp hM hX (J v)
      (fun i => by rw [he]; exact hclose i)
  refine ⟨m,J.symm e,J.symm r,hm,hmp,hlm,?_,?_,?_,?_⟩
  · intro j hj'
    change J (J.symm e) j = 0 ∧ J (J.symm r) j = 0
    rw [J.apply_symm_apply,J.apply_symm_apply]
    exact hs j hj'
  · intro j
    change |J (J.symm e) j| ≤ _
    rw [J.apply_symm_apply]
    exact he' j
  · change J (J.symm r) ∈ _
    rw [J.apply_symm_apply]
    exact hr
  · intro i
    rw [←he, map_sub, map_sub, J.apply_symm_apply, J.apply_symm_apply, ha]
    rfl

end ReciprocalSums.Diophantine.High
