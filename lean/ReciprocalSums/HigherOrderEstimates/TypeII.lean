import ReciprocalSums.HigherOrderEstimates.Walk

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.ReturnTimes ReciprocalSums.StrictRecurrence ReciprocalSums.Analysis.Factorization Filter
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 4800


/-- Pay the marked product-basis bracket cost just once. -/
theorem basis_envelope (R A c : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop,
      let Z := envelope R A c H
      let T := envelope R A t H
      0 ≤ Z ∧ Z ≤ T ∧ (((Z+2)+2)^2+4)^11 ≤ T := by
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  obtain ⟨t,_,ht⟩ := exists_natPolynomial_eval_budget (Y + (((Y+2)+2)^2+4)^11)
  refine ⟨t,?_⟩
  filter_upwards [scale_bounds R A t] with H h
  intro Z T
  have hs : 0 ≤ testScale R A H := le_trans (by norm_num) h.1
  have hz : 0 ≤ Z := by unfold Z envelope; positivity
  have hcost : Z + (((Z+2)+2)^2+4)^11 ≤ T := by
    simpa [Y,Z,T,envelope,Polynomial.eval₂_pow] using ht (testScale R A H) hs
  exact ⟨hz,(le_add_of_nonneg_right (by positivity)).trans hcost,
    (le_add_of_nonneg_left hz).trans hcost⟩

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    {D : RationalFilteredNilmanifold L s d}
    {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L))

theorem pair_brackets {Z B : ℝ} (hG : D.GeometryComplexityLE Z)
    (hB : B ≤ Z)
    (hb : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B) :
    ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ (((Z+2)+2)^2+4)^11 := by
  have hz := (Nat.cast_nonneg _).trans hG.1
  have ht : (Fintype.card (Fin 2):ℝ) ≤ Z+2 := by rw [Fintype.card_fin]; push_cast; linarith
  let D' := RationalFilteredNilmanifold.pi (fun _ : Fin 2 => D)
  have hg : D'.GeometryComplexityLE (((Z+2)+2)^2) :=
    pi_geometry (fun _ : Fin 2 => D) (by positivity) ht
      (fun _ => GeometryComplexityLE.mono D hG (by linarith))
  exact (basis_geometry_of_forward_height D' c (by positivity) hg
    (fun i j => (hb i j).trans (by nlinarith))).2.2


/-- Unconditional high-grade Type II cancellation. The sole complexity
input is the original model geometry and the synchronized log budget and
dimension. The exponent t is fixed before H, the model and its witnesses. -/
theorem typeII_controlled (R A c₀ : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ), ∀ p B : ℝ, s ≤ R →
    D.GeometryComplexityLE (envelope R A c₀ H) → B ≤ envelope R A c₀ H →
    (finrank ℚ (Fin 2 → L):ℝ) ≤ envelope R A c₀ H → GradeII T η p H B →
    D.filtration.ControlledSymbolFactorization D.basis ω hω η
      (fun _ : Unit => (H:ℝ)) (T.symbol D.basis ω hω) (envelope R A t H) := by
  obtain ⟨C,_,hC⟩ := uniform_room R
  obtain ⟨b,hb⟩ := basis_envelope R A c₀
  obtain ⟨u,hu,hsched⟩ := ReciprocalSums.LocalEstimates.schedule R A b C R
  refine ⟨u R,?_⟩
  filter_upwards [hb,hsched,ReciprocalSums.LocalEstimates.typeII_keep R A c₀,eventually_gt_atTop (0:ℕ)] with H
    hbase hstage hraw hH
  intro V _ _ s d _ _ _ _ D T ω hω η p B hsR hG hB hn hg
  let n := finrank ℚ (Fin 2 → V)
  let Y := fun i => envelope R A (u i) H
  obtain ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hv,hbas,_,hW,_,htop,hrows,hfac,hdens,
    hkeep,_⟩ := hraw T ω hω η p B hsR hB hn hg
  obtain ⟨_,hpos,_⟩ := hkeep
  have hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j) := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := hpos z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2⟩,
      mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩⟩
  have hY : envelope R A c₀ H ≤ Y 0 := by unfold Y; rw [hu]; exact hbase.2.1
  have hbc : ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ Y 0 := by
    intro i j k
    unfold Y
    rw [hu]
    exact (pair_brackets c hG hB hbas i j k).trans hbase.2.2
  have hbr : ∀ i j k, rationalLogHeight (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ≤ Y 0 :=
    fun i j k => (hG.2.2.1 i j k).trans hY
  have hn' : (Fintype.card (Fin n):ℝ) ≤ Y 0 := by rw [Fintype.card_fin]; exact hn.trans hY
  have hrow : Rows ((pairF D).associatedGradedBasis c w hf) W.toSubmodule χ
      (height B (Fintype.card (Fin n))) := by rw [Fintype.card_fin]; exact hrows
  have hstart := carry_start ω hω c w hf T hH hfac
  obtain ⟨hspan,m',X',hm0,hm1,_,hgood,hcarry⟩ := walk ω hω c w hf (Y := Y) (C := C)
    (N := R) (hC s hsR) hH (hk.trans hks) hsR hm hm' hj hv (hB.trans hY)
    (hG.1.trans hY) hn' hbas hbr hbc hrow hS hdens hstart hstage
  have hdone := carry_finish ω hω c w hf (η := η) hH hm0 hm1 hbas hrow hW htop hcarry hgood
  simpa only [max_eq_left hspan] using hdone

end ReciprocalSums.Diophantine.High
