import ReciprocalSums.HigherOrderEstimates.Carry
import ReciprocalSums.HigherOrderEstimates.Span
import ReciprocalSums.HigherOrderEstimates.Recover

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.ReturnTimes ReciprocalSums.StrictRecurrence ReciprocalSums.Analysis.Factorization
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4800


theorem MulRoom.mono {s C D : ℕ} (h : MulRoom s C) (hC : 2 ≤ C) (hCD : C ≤ D) :
    MulRoom s D := by
  intro ι L _ _ _ F b w hf p hp hcard hbr l hl hlp
  obtain ⟨m,hm,hmp,hlm,hg,hs⟩ := h F b w hf p hp hcard hbr l hl hlp
  have he : Real.exp (logBound C p) ≤ Real.exp (logBound D p) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono (zero_le_one.trans hp) (by omega) hCD)
  exact ⟨m,hm,hmp.trans he,hlm,hg,fun T hT A B hA hB =>
    F.symbolSlowBound_mono b w hf (fun _ => 1) T hT he _ (hs T hT A B hA hB)⟩

theorem uniform_room (R : ℕ) : ∃ C, 2 ≤ C ∧ ∀ s ≤ R, MulRoom s C := by
  choose c hc hr using mul_room
  let C := (Iic R).sup c
  have hle (s) (hs : s ≤ R) : c s ≤ C := le_sup (f := c) (mem_Iic.mpr hs)
  exact ⟨C,(hc 0).trans (hle 0 (Nat.zero_le _)),fun s hs =>
    MulRoom.mono (s := s) (C := c s) (D := C) (@hr s) (hc s) (hle s hs)⟩

theorem good_last {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    {X : Sym F} (h : Good F b w hf W (s+1) X) :
    X.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b w hf (fun _ : Unit => 1) W) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b w hf _ W _).mpr
  intro α
  let i := Finsupp.weight (fun _ => 1) α
  have ha : α = atGrade i := (unitMonomial_weight α).symm
  rw [ha]
  change coefficients (poly F b w hf X) (atGrade i) ∈ _
  rw [ReciprocalSums.Analysis.Factorization.grade_eq]
  by_cases hi : i ≤ s
  · exact h i (by omega)
  · let a := (F.associatedGradedBasis b w hf).baseChange ℝ
    have hz : basisGradeProjection a w i X.coord = 0 := by
      apply a.repr.injective
      ext j
      have hj := F.adaptedBasis_weight_le_step b w hf j
      rw [basisGradeProjection_repr,ite_eq_right (by omega),map_zero,Finsupp.zero_apply]
    rw [hz]
    exact (realificationLieSubalgebra W).zero_mem

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


omit [Fintype ι] in
theorem carry_mono {S : Pairs} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {H j m : ℕ} {B B' : ℝ} {X₀ X : Sym D.filtration}
    (hH : 0 < H) (hBB : B ≤ B')
    (h : Carry w hf c ν hc S W H j X₀ X B m) : Carry w hf c ν hc S W H j X₀ X B' m := by
  obtain ⟨⟨A,R,hAR,hA,hR⟩,hz⟩ := h
  refine ⟨⟨A,R,hAR,?_,hR⟩,?_⟩
  · exact D.filtration.symbolSlowBound_mono D.basis w hf (fun _ => 1)
      (fun _ : Unit => (H:ℝ)) (fun _ => by positivity) (Real.exp_le_exp.mpr hBB) A hA
  · intro z h
    obtain ⟨G,P,U,hGPU,hG,hU,hP⟩ := hz z h
    exact ⟨G,P,U,hGPU,(pairF D).symbolSlowBound_mono c ν hc (fun _ => 1)
      (fun _ : Unit => (2:ℝ)^j) (fun _ => by positivity) (Real.exp_le_exp.mpr hBB) G hG,hU,hP⟩

theorem carry_start [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {S : Pairs} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {H j m : ℕ} {B : ℝ} (T : Test D)
    (hH : 0 < H) (h : ∀ z ∈ S, (pairF D).SymbolFactorizationIn c ν hc (fun _ : Unit => (2:ℝ)^j)
      (pairX T c ν hc z) B m W) :
    Carry w hf c ν hc S W H j (T.symbol D.basis w hf) (T.symbol D.basis w hf) B m := by
  refine ⟨⟨1,1,by simp,?_,?_⟩,?_⟩
  · exact D.filtration.symbolSlowBound_one D.basis w hf (fun _ => 1)
      (fun _ : Unit => (H:ℝ)) (fun _ => by positivity) (Real.exp_pos _).le
  · exact D.filtration.symbolRationalGrid_one D.basis w hf (fun _ : Unit => 1) m
  · intro z hz
    rw [← pairX_eq w hf c ν hc]
    exact h z hz

theorem carry_finish {S : Pairs} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {H j m r : ℕ} {B P : ℝ} {X₀ X : Sym D.filtration}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {η : L →ₗ[ℚ] ℚ}
    (hH : 0 < H) (hm : 0 < m) (hmp : (m:ℝ) ≤ Real.exp P)
    (hbas : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (hrows : Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height B (Fintype.card ι)))
    (hW : BasisGradedSubmodule ((pairF D).associatedGradedBasis c ν hc) ν W.toSubmodule)
    (htop : ∀ x ∈ W, basisGradeProjection ((pairF D).associatedGradedBasis c ν hc) ν s x = x →
      (pairF D).gradedFrequency c ν hc (piFrequency (L := fun _ : Fin 2 => L) ![η,-η]) x = 0)
    (h : Carry w hf c ν hc S W H j X₀ X P m)
    (hx : Good D.filtration D.basis w hf (pull D W) (s+1) X) :
    let J := max P (spanCost B (Fintype.card ι) r)
    D.filtration.ControlledSymbolFactorization D.basis w hf η (fun _ : Unit => (H:ℝ)) X₀ J := by
  intro J
  obtain ⟨u,hu,huh⟩ := pull_span w hf c ν hc hbas hrows
  obtain ⟨A,R,hAR,hA,hR⟩ := (carry_mono w hf c ν hc hH (show P ≤ J from le_max_left _ _) h).1
  exact ⟨m,A,X,R,pull D W,u,hm,hmp.trans (Real.exp_le_exp.mpr (le_max_left _ _)),
    hAR,hA,hR,hu,pull_graded w hf c ν hc W hW,
    fun i j => (huh i j).trans (le_max_right _ _),pull_top w hf c ν hc W η htop,
    good_last D.filtration D.basis w hf (pull D W) hx⟩

end ReciprocalSums.Diophantine.High
