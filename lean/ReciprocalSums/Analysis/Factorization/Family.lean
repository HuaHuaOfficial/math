import ReciprocalSums.Analysis.Factorization.First
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5400

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem gradeII_rows (T : Test D) (η : L →ₗ[ℚ] ℚ) {p B : ℝ} {H : ℕ}
    (hg : GradeII T η p H B) :
    let n := finrank ℚ (Fin 2 → L)
    ∃ (j k m : ℕ) (S : Pairs) (c : Basis (Fin n) ℚ (Fin 2 → L)) (w : Fin n → ℕ)
      (hf : ∀ i, (pairF D).layer i = Submodule.span ℚ (c '' {a | i ≤ w a}))
      (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
      (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
      (r : ℕ) (χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      H.sqrt.sqrt + 1 < 2^(j+1) ∧ H.sqrt.sqrt < H/2^j ∧
      (∀ x y, rationalLogHeight ((productFinBasis (fun _ : Fin 2 => D)).repr (c x) y) ≤ B) ∧
      Horizontal ((pairF D).associatedGradedBasis c w hf) w W k ψ ∧
      BasisGradedSubmodule ((pairF D).associatedGradedBasis c w hf) w W.toSubmodule ∧
      (∃ u : Fin n → (pairF D).AssociatedGraded, Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
        ∀ i l, rationalLogHeight (((pairF D).associatedGradedBasis c w hf).repr (u i) l) ≤ B) ∧
      (∀ x ∈ W, basisGradeProjection ((pairF D).associatedGradedBasis c w hf) w s x = x →
        (pairF D).gradedFrequency c w hf (piFrequency (L := fun _ : Fin 2 => L) ![η,-η]) x = 0) ∧
      Rows ((pairF D).associatedGradedBasis c w hf) W.toSubmodule χ (height B n) ∧
      (∀ z ∈ S, (pairF D).SymbolFactorizationIn c w hf (fun _ : Unit => (2:ℝ)^j)
        (pairX T c w hf z) B m W) ∧
      ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ) ∧
      let X := budget m n B (height B n)
      let Q := rate k ⌈Real.exp B⌉₊
      ∀ i : Fin r,
      let α := m * amplitude T c w hf (χ i) (atGrade k) 0
      let β := m * amplitude T c w hf (χ i) (atGrade k) 1
      Relation S k α β 0 (X/(2:ℝ)^(j*k)) ∧
      (Q ≤ H/2^j → (Q:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1 →
       Close H k Q α (2^k*X) ∧ Close H k Q β (2^k*X)) := by
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  intro n
  obtain ⟨j,S,c,w,hf,m,W,u,_,hj,hn,hs,hd,he,hm,hm',hu,hgW,hht,htop,hc,hx⟩ := hg
  obtain ⟨k,ψ,hk,hks,hh,_,_⟩ := hc
  let b := (pairF D).associatedGradedBasis c w hf
  obtain ⟨r,χ,hrows⟩ := rows b W.toSubmodule u hu
    (show (Fintype.card (Fin n):ℝ) ≤ max B (n:ℝ) by rw [Fintype.card_fin]; exact le_max_right _ _)
    (fun x y => (hht x y).trans (le_max_left _ _))
  have hfac : ∀ z ∈ S, (pairF D).SymbolFactorizationIn c w hf (fun _ : Unit => (2:ℝ)^j)
        (pairX T c w hf z) B m W := by
    intro z hz
    obtain ⟨U,_,_,ho,_,hu⟩ := hx z hz
    have heq : U.symbol c w hf = pairX T c w hf z := by
      apply NilpotentLieBCHGroup.ext
      change (pairF D).realSymbolOfPolynomial c w hf (fun _ => 1) U.orbit.log =
        (pairF D).realSymbolOfPolynomial c w hf (fun _ => 1) (pairLog T z.1 z.2)
      rw [ho]
      rfl
    rw [← heq]
    exact hu
  refine ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,⟨u,hu,hht⟩,htop,hrows,hfac,hd,?_⟩
  intro X Q i α β
  have hrel : Relation S k α β 0 (X/(2:ℝ)^(j*k)) := by
    intro z hz
    obtain ⟨a,ha⟩ := at_first (pairF D) c w hf W (hk.trans hks) hh.2.1 hrows
      (fun _ => by positivity : ∀ _ : Unit, 0 < (2:ℝ)^j) (hfac z hz) i
    erw [hdil T c w hf (χ i) (atGrade k) z] at ha
    refine ⟨a,?_⟩
    have hmon : monomialScale (fun _ : Unit => (2:ℝ)^j) (atGrade k) = (2:ℝ)^(j*k) := by
      simp [monomialScale,atGrade,Finsupp.prod_single_index,pow_mul]
    have hwt : Finsupp.weight (fun _ => 1) (atGrade k) = k := by
      simp [atGrade,Finsupp.weight_single]
    rw [hmon,hwt] at ha
    simp only [X,α,β,n,budget,height,Fintype.card_fin] at ha ⊢
    convert ha using 2 <;> ring
  refine ⟨hrel,?_⟩
  intro hN ht
  have hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j) := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := hs z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2⟩,
      mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩⟩
  have hx0 : 0 ≤ X := by unfold X budget height; positivity
  obtain ⟨h1,h2⟩ := square_return hk (Nat.ceil_pos.mpr (by positivity)) hN hS
    (square_size hd) (by positivity) ht hrel
  exact ⟨original_scale (Nat.zero_lt_of_lt hn) hx0 h1, original_scale (Nat.zero_lt_of_lt hn) hx0 h2⟩

end ReciprocalSums.Analysis.Factorization
