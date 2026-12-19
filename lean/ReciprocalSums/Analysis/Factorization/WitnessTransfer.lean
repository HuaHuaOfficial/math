import ReciprocalSums.Analysis.Factorization.Ready

/-! Witness-preserving Type II interface. This combines the preceding factorization lemmas. We open GradeII once, not a second
time after picking the common denominator. This retains the same
shell, ordered off-diagonal pairs, genuine product tests, frequency,
factorizations and all first-layer rows. No new analytic premise. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset Filter
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.LocalEstimates
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 5400
set_option linter.style.haveILetI false

/-- Scale an error on either original factor to its actual pair shell. -/
theorem dil_error {a j H k : ℕ} {e X : ℝ} (hH : 0 < H)
    (ha : a ≤ H/2^j) (he : |e| ≤ X/(H:ℝ)^k) :
    |(a:ℝ)^k * e| ≤ X / (2:ℝ)^(j*k) := by
  have hmul : (a:ℝ)*(2:ℝ)^j ≤ H := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mp ha
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)^k),le_div_iff₀ (by positivity)]
  calc
    (a:ℝ)^k * |e| * (2:ℝ)^(j*k) = ((a:ℝ)*(2:ℝ)^j)^k * |e| := by
      rw [pow_mul,mul_pow]
      ring
    _ ≤ (H:ℝ)^k * |e| := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hmul _) (abs_nonneg _)
    _ ≤ X := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp he

section
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

/-- The remaining GradeII fields that must not be recovered by a fresh choice. -/
def Retained (T : Test D) (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H j m : ℕ) (S : Pairs)
    (c : Basis (Fin (finrank ℚ (Fin 2 → L))) ℚ (Fin 2 → L))
    (w : Fin (finrank ℚ (Fin 2 → L)) → ℕ)
    (hf : ∀ i, (pairF D).layer i = Submodule.span ℚ (c '' {a | i ≤ w a}))
    (W : LieSubalgebra ℚ (pairF D).AssociatedGraded) : Prop :=
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  let V := H.sqrt.sqrt
  j ≤ Nat.log 2 H ∧
    (∀ ab ∈ S, ab.1 ∈ Ioc V (H/2^j) ∧ ab.2 ∈ Ioc V (H/2^j) ∧ ab.1 ≠ ab.2) ∧
    ∀ ab ∈ S, ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
      (∀ x, U.eval x = ∏ t, (pairTest T ab.1 ab.2 t).eval x) ∧
      U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
        (fun i => (pairTest T ab.1 ab.2 i).orbit) ∧
      Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
      (pi ds).filtration.SymbolFactorizationIn c w hf
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c w hf) B m W

end

/-- Same hypotheses as ReciprocalSums.Analysis.Factorization.typeII. The extra Retained field follows
    immediately after the lower bound for the cardinality of S. -/
theorem typeII_keep (R A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ), ∀ p B : ℝ, s ≤ R → B ≤ envelope R A C H →
    (finrank ℚ (Fin 2 → L):ℝ) ≤ envelope R A C H → GradeII T η p H B →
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
      Retained T η p B H j m S c w hf W ∧
      let X := budget m n B (height B n)
      let Q := rate k ⌈Real.exp B⌉₊
      let α := fun i => m * amplitude T c w hf (χ i) (atGrade k) 0
      let β := fun i => m * amplitude T c w hf (χ i) (atGrade k) 1
      (∃ (i : Fin r) (t : Fin 2) (l : Fin d), ω l = k ∧
        ReciprocalSums.FactorizationKernel.slice ω hω c w hf (χ i) k t (D.filtration.associatedGradedBasis D.basis ω hω l) ≠ 0) ∧
      (∀ i, Relation S k (α i) (β i) 0 (X/(2:ℝ)^(j*k))) ∧
      (∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
          ∀ i, ∀ v ∈ ({α i, β i} : Finset ℝ), ∃ a : ℤ,
            |(q:ℝ)*v-a| ≤ (Q:ℝ)^(r*2+1)*(2^k*X)/(H:ℝ)^k) := by
  filter_upwards [eventual_room R A C] with H h
  intro L _ _ s d _ _ _ _ D T ω hω η p B hsR hB hn' hg n

  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  obtain ⟨j,S,c,w,hf,m,W,u,hjlog,hj,hn,hs,hd,he,hm,hm',hu,hgW,hht,htop,hc,hx⟩ := hg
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
  refine ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,⟨u,hu,hht⟩,htop,hrows,hfac,hd,⟨hjlog,hs,hx⟩,?_⟩

  intro X Q α β
  have hD : ⌈Real.exp B⌉₊ ≤ ⌈2*Real.exp B⌉₊ := Nat.ceil_mono (by linarith [Real.exp_pos B])
  obtain ⟨hN,ht⟩ := (h.2 k hk (hks.trans hsR) B n m _ hB hn' hm' hD).2 j hj hn

  have hrel (i : Fin r) : Relation S k (α i) (β i) 0 (X/(2:ℝ)^(j*k)) := by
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

  refine ⟨?_,hrel,?_⟩
  · obtain ⟨l,hl,hψ⟩ := hh.1
    have hex : ∃ i, χ i ((pairF D).associatedGradedBasis c w hf l) ≠ 0 := by
      by_contra! hall
      exact hψ (hh.2.2.2.1 _ ((hrows.2.2.1 _).mpr hall))
    obtain ⟨i,hi⟩ := hex
    exact ⟨i, ReciprocalSums.FactorizationKernel.nondegenerate ω hω c w hf (χ i) k ⟨l,hl,hi⟩⟩

  refine common_pair (H:=H) (k:=k) (Q:=Q) (X:=2^k*X)
    (by unfold X budget height; positivity) α β ?_
  intro i
  have hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j) := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := hs z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2⟩,
      mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩⟩
  have hx0 : 0 ≤ X := by unfold X budget height; positivity
  obtain ⟨h1,h2⟩ := square_return hk (Nat.ceil_pos.mpr (by positivity)) hN hS
    (square_size hd) (by positivity) ht (hrel i)
  exact ⟨original_scale (Nat.zero_lt_of_lt hn) hx0 h1, original_scale (Nat.zero_lt_of_lt hn) hx0 h2⟩

end ReciprocalSums.LocalEstimates
end
