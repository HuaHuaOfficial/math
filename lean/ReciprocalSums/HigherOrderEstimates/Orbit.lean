import ReciprocalSums.Analysis.Factorization.Ready

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 4800


variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

abbrev orig (T : Test D) :
    (D.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group :=
  ⟨⟨T.orbit.log,T.orbit.property⟩⟩

/-- The two outer factors live in the *original* model coordinates.
The bound on the left factor is on real times, not just integer samples. -/
def Outer {H p : ℝ} {η : L →ₗ[ℚ] ℚ}
    {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group}
    (R : NativePolynomialOrbitFactors D g η (fun _ => H) p) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp p ∧
    D.filtration.PolynomialRationalGrid D.basis (fun _ : Unit => 1) m R.rational ∧
    D.filtration.PolynomialSlowBound D.basis (fun _ : Unit => 1) (fun _ => H) (Real.exp p) R.slow ∧
    ∀ z : Unit → ℝ, (∀ i, |z i| ≤ H) →
      ∀ i, |(D.basis.baseChange ℝ).repr
        (D.filtration.adaptedPolynomialRealValueHom (fun _ : Unit => 1) z R.slow).coord i| ≤
          Real.exp p

theorem orig_height (D : RationalFilteredNilmanifold L s d) {p : ℝ} (hp : 0 ≤ p)
    (i j : Fin d) : rationalLogHeight (D.basis.repr (D.basis i) j) ≤ p := by
  have hu := Real.one_le_exp hp
  rw [Basis.repr_self,Finsupp.single_apply,rationalLogHeight_le_iff]
  split <;> norm_num [hu, (Real.exp_pos p).le]

/-- From a true controlled symbol (either Grade I or Grade II), recover the
original orbit including its actual lattice constant; use the same m for all
times.  The stage parameter is independent of the ambient dimension. -/
theorem orbit_factors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} (T : Test D) (w : Fin d → ℕ)
      (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (η : L →ₗ[ℚ] ℚ) {H p : ℝ}, 1 ≤ p → D.GeometryComplexityLE p →
      Real.exp ((p+C)^C) ≤ H →
      D.filtration.ControlledSymbolFactorization D.basis w hf η
        (fun _ : Unit => H) (T.symbol D.basis w hf) p →
      ∃ R : NativePolynomialOrbitFactors D (orig T) η (fun _ => H) ((p+C)^C), Outer R := by
  obtain ⟨a,ha,hfactor⟩ := exists_native_polynomial_orbit_factors.{0,0} s
  obtain ⟨b,_,hcoeff⟩ := exists_native_orbit_coefficient_control.{0,0}
  let K := (s+1) * (Fintype.card Unit + 1)^s
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (Y + (Y + Polynomial.C b)^b + Polynomial.C K)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T w hf η H p hp hG hH hsym
  have hd : d = finrank ℚ L := by
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  subst d
  let y := (p+a)^a
  let u := (y+b)^b
  let v := (p+C)^C
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpy : p ≤ y := (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans
    (le_self_pow₀ (by linarith) (by omega))
  have hy : 0 ≤ y := hp0.trans hpy
  have hu : 0 ≤ u := by unfold u; positivity
  have htotal : y + u + (K : ℝ) ≤ v := by
    simpa [Y,v,u,y,Polynomial.eval₂_pow] using hcost p hp0
  have hyv : y ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have huv : u ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hcard : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨R⟩ := hfactor D D.basis w hf hp0 hG hcard (orig_height D hp0)
    (orig T) η (fun _ => H) (fun _ => (Real.exp_le_exp.mpr hyv).trans hH) hsym
  obtain ⟨m,hm,hmb,hgrid,hslow⟩ := hcoeff R hy (GeometryComplexityLE.mono D hG hpy)
    (fun _ => hHp)
  refine ⟨R.mono hyv (fun _ => hHp), m,hm,hmb.trans (Real.exp_le_exp.mpr huv),hgrid,
    D.filtration.polynomialSlowBound_mono D.basis _ _ (fun _ => hHp)
      (Real.exp_le_exp.mpr huv) R.slow hslow,?_⟩
  intro z hz i
  have hs := D.filtration.polynomialSlowBound_value D.basis (fun _ : Unit => 1)
    (fun _ => Nat.zero_lt_one) (fun _ => H) (fun _ => hHp) (Real.exp_nonneg _) R.slow hslow z hz i
  have hK : ((s:ℝ)+1) * ((Fintype.card Unit:ℝ)+1)^s = K := by
    unfold K; push_cast <;> rfl
  rw [hK] at hs
  have hKexp : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K:ℝ)]
  apply hs.trans
  calc
    _ ≤ Real.exp K * Real.exp u := mul_le_mul_of_nonneg_right hKexp (Real.exp_nonneg _)
    _ = Real.exp ((K:ℝ) + u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)

end ReciprocalSums.Diophantine.High
end
