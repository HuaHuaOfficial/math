import ReciprocalSums.Analysis.Factorization.Exception
open ReciprocalSums.Analysis.CorrelationEstimates
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.SynchronizedFactors
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-! ### Synchronized dense Type-I and Type-II factorization predicates -/

section SyncDefs
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {k d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L k d}

/- The fixed-basis transfer below is adapted from the synchronized factorization lemma.
The actual orbit and product frequency follow the same witness through each transfer. -/
/-- Dense subset of distinct off-diagonal Type-II pairs `(a, b)` in a single dyadic
shell `j` all sharing a single fixed adapted basis `(c, ν, hC)` of `D × D`, a single
denominator `m`, and a single graded rational Lie subalgebra `W` killing `(η, -η)` on
grade `k`, at the single uniform scale `2^j`. -/
def LockedTypeII (T : Test D) (η : L →ₗ[ℚ] ℚ) (p : ℝ) (H : ℕ) (B : ℝ) : Prop :=
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  let V := H.sqrt.sqrt
  ∃ (j : ℕ) (S : Finset (ℕ × ℕ))
    (c : Basis (Fin (finrank ℚ (Fin 2 → L))) ℚ (Fin 2 → L))
    (ν : Fin (finrank ℚ (Fin 2 → L)) → ℕ)
    (hC : ∀ l, (pi ds).filtration.layer l = Submodule.span ℚ (c '' {i | l ≤ ν i}))
    (m : ℕ)
    (W : LieSubalgebra ℚ (pi ds).filtration.AssociatedGraded)
    (u : Fin (finrank ℚ (Fin 2 → L)) → (pi ds).filtration.AssociatedGraded),
    j ≤ Nat.log 2 H ∧
    V + 1 < 2 ^ (j + 1) ∧
    V < H / 2 ^ j ∧
    (∀ ab ∈ S, ab.1 ∈ Ioc V (H / 2 ^ j) ∧ ab.2 ∈ Ioc V (H / 2 ^ j) ∧ ab.1 ≠ ab.2) ∧
    ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-B) ≤ (S.card : ℝ) ∧
    (∀ x y, rationalLogHeight ((pi ds).basis.repr (c x) y) ≤ B) ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp B ∧
    Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
    BasisGradedSubmodule ((pi ds).filtration.associatedGradedBasis c ν hC) ν W.toSubmodule ∧
    (∀ x y, rationalLogHeight (((pi ds).filtration.associatedGradedBasis c ν hC).repr (u x) y) ≤ B) ∧
    (∀ x ∈ W, basisGradeProjection ((pi ds).filtration.associatedGradedBasis c ν hC) ν k x = x →
      (pi ds).filtration.gradedFrequency c ν hC (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) x = 0) ∧
    ∀ ab ∈ S, ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
      (∀ x, U.eval x = ∏ t, (pairTest T ab.1 ab.2 t).eval x) ∧
      U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
        (fun i => (pairTest T ab.1 ab.2 i).orbit) ∧
      Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
      (pi ds).filtration.SymbolFactorizationIn c ν hC
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) B m W

theorem LockedTypeII.mono {T : Test D} {η : L →ₗ[ℚ] ℚ} {p : ℝ} {H : ℕ} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (h : LockedTypeII T η p H B₁) : LockedTypeII T η p H B₂ := by
  obtain ⟨j, S, c, ν, hC, m, W, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨j, S, c, ν, hC, m, W, u, h1, h2, h3, h4, ?_,
    fun x y => (h6 x y).trans hB, h7, h8.trans (Real.exp_le_exp.mpr hB), h9, h10,
    fun x y => (h11 x y).trans hB, h12, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hB))
      (sq_nonneg _)) h5
  · intro ab hab
    obtain ⟨U, hU1, hU2, hOrbit, hVert, hU3⟩ := h13 ab hab
    exact ⟨U, hU1, hU2, hOrbit, hVert, NilpotentLieFiltration.SymbolFactorizationIn.mono
      (pi (fun _ : Fin 2 => D)).filtration c ν hC hU3 hB (fun _ => pow_pos (by norm_num) _)⟩

end SyncDefs

set_option maxRecDepth 2000 in
theorem sync_locked (k : ℕ) (hk2 : 2 ≤ k) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L k d}
      (T : Test D) (η : L →ₗ[ℚ] ℚ) {Lv : ℝ} {H j : ℕ},
      1 ≤ H → 0 ≤ Lv → T.ComplexityLE Lv →
      j ≤ Nat.log 2 H → H.sqrt.sqrt + 1 < 2 ^ (j + 1) → H.sqrt.sqrt < H / 2 ^ j →
      ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lv) <
        ((((Ioc H.sqrt.sqrt (H / 2 ^ j)) ×ˢ (Ioc H.sqrt.sqrt (H / 2 ^ j))).filter
          fun ab => StrictTypeIIExcept T η (2 * Lv + 2)
            ((2 * Lv + 2 + strictStepIIexp k hk2) ^ strictStepIIexp k hk2) H H.sqrt.sqrt j ab.1 ab.2).card : ℝ) →
      LockedTypeII T η (2 * Lv + 2) H ((Lv + K) ^ K) := by
  let cII := strictStepIIexp k hk2
  obtain ⟨cP, _, hprodB⟩ := exists_productNiltestBudget_bound
  obtain ⟨cB, hcB, hfixB⟩ := exists_fixed_adapted_symbol_factorization_basis.{0} k
  let X : Polynomial ℕ := Polynomial.X
  let Pp : Polynomial ℕ := 2 * X + 2
  let Ppb : Polynomial ℕ := (Pp + Polynomial.C cP) ^ cP
  let PBII : Polynomial ℕ := (Pp + Polynomial.C cII) ^ cII
  let Pq1 : Polynomial ℕ := Ppb + PBII + Polynomial.C k * Pp + 2 * X + 1
  let Pti : Polynomial ℕ := ((Ppb + 3) ^ 5 + Pq1 + 1 + 2) ^ 4 + Pq1 + 1
  let Pq2 : Polynomial ℕ := (Pti + Polynomial.C cB) ^ cB + Ppb + 2 * X + 2
  let Ptot : Polynomial ℕ := (Pq2 + 2) ^ 5 + Pq2 + 2 * X + 1
  obtain ⟨K, hK, cap⟩ := exists_natPolynomial_eval_budget Ptot
  refine ⟨K, hK, ?_⟩
  intro L _ _ d _ _ _ _ D T η Lv H j hH1 hLv0 hT hj_le hsmall hne_t hcard
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  let V := H.sqrt.sqrt
  let p := 2 * Lv + 2
  let BII := (p + (cII : ℝ)) ^ cII
  let S := ((Ioc V (H / 2 ^ j)) ×ˢ (Ioc V (H / 2 ^ j))).filter
    fun ab => StrictTypeIIExcept T η p BII H V j ab.1 ab.2
  have hS_ne : S.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lv) := by positivity
    exact_mod_cast hpos.trans hcard
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp2 : 2 ≤ p := by dsimp [p]; linarith
  have h2le : (Fintype.card (Fin 2) : ℝ) ≤ p := by simpa using hp2
  obtain ⟨ab0, hab0⟩ := hS_ne
  obtain ⟨_, _, _, _, _, _, U0, hU0, _, _⟩ := (mem_filter.mp hab0).2
  have hpb0 : 0 ≤ productNiltestBudget p := hU0.1.1.trans' (Nat.cast_nonneg _) |> fun h => h
  have hpb_le : productNiltestBudget p ≤ (p + (cP : ℝ)) ^ cP := hprodB p hp0
  let pb : ℝ := (p + (cP : ℝ)) ^ cP
  let q1 : ℝ := pb + BII + (k : ℝ) * p + 2 * Lv + 1
  let ti : ℝ := ((pb + 3) ^ 5 + q1 + 1 + 2) ^ 4 + q1 + 1
  let q2 : ℝ := (ti + (cB : ℝ)) ^ cB + pb + 2 * Lv + 2
  let B : ℝ := (Lv + (K : ℝ)) ^ K
  have hpb_nn : 0 ≤ pb := by dsimp [pb]; positivity
  have hPgeom : (pi ds).GeometryComplexityLE pb :=
    ⟨hU0.1.1.trans hpb_le, hU0.1.2.1.trans (Real.exp_le_exp.mpr hpb_le),
      fun i j l => (hU0.1.2.2.1 i j l).trans hpb_le,
      fun i j l => (hU0.1.2.2.2 i j l).trans hpb_le⟩
  have hBII_le_q1 : BII ≤ q1 := by
    dsimp [q1]
    have : 0 ≤ pb + (k : ℝ) * p + 2 * Lv + 1 := by positivity
    linarith
  have hBIIk_le_q1 : BII + (k : ℝ) * p ≤ q1 := by
    dsimp [q1]
    have : 0 ≤ pb + 2 * Lv + 1 := by positivity
    linarith
  have hpb_le_q1 : pb ≤ q1 := by
    dsimp [q1]
    have : 0 ≤ BII + (k : ℝ) * p + 2 * Lv + 1 := by positivity
    linarith
  have h1_le_q1 : (Fintype.card Unit : ℝ) ≤ q1 := by
    simp only [Fintype.card_unique, Nat.cast_one]
    dsimp [q1]
    have : 0 ≤ pb + BII + (k : ℝ) * p + 2 * Lv := by positivity
    linarith
  have hti_eq : fixedAdaptedSymbolTransferInput pb q1 = ti := rfl
  have hti_le_q2 : (fixedAdaptedSymbolTransferInput pb q1 + (cB : ℝ)) ^ cB ≤ q2 := by
    rw [hti_eq]; dsimp [q2]
    have : 0 ≤ pb + 2 * Lv + 2 := by positivity
    linarith
  have hq2_nn : 0 ≤ q2 := by dsimp [q2, ti]; positivity
  have hpb1_le_q2 : pb + 1 ≤ q2 := by
    dsimp [q2]
    have : 0 ≤ (ti + (cB : ℝ)) ^ cB + 2 * Lv + 1 := by positivity
    linarith
  have hdim_eq : finrank ℚ (Fin 2 → L) = 2 * d := by
    letI : FiniteDimensional ℚ L := Module.Finite.of_basis D.basis
    rw [Module.finrank_pi_fintype, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_eq_card_basis D.basis, Fintype.card_fin]
  have hdim_le_q2 : (finrank ℚ (Fin 2 → L) : ℝ) ≤ q2 := by
    rw [hdim_eq]; push_cast
    have hdL : (d : ℝ) ≤ Lv := hT.1.1
    dsimp [q2]
    have : 0 ≤ (ti + (cB : ℝ)) ^ cB + pb + 2 := by positivity
    linarith
  have hcap : (q2 + 2) ^ 5 + q2 + 2 * Lv + 1 ≤ B := by
    have h := cap Lv hLv0
    simp only [Ptot, Pq2, Pti, Pq1, PBII, Ppb, Pp, X, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_natCast, eq_natCast] at h
    exact h
  have hq2_le_B : q2 ≤ B := by
    have : 0 ≤ (q2 + 2) ^ 5 := by positivity
    linarith
  obtain ⟨c, ν, _, hC, _, _, hc_ht, _, _, _, _, _, _, htransfer⟩ := hfixB (pi ds) hpb_nn hPgeom
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hfac_q2 : ∀ ab ∈ S, ∃ (m : ℕ)
      (W : LieSubalgebra ℚ (pi ds).filtration.AssociatedGraded)
      (u : Fin (finrank ℚ (Fin 2 → L)) → (pi ds).filtration.AssociatedGraded),
      0 < m ∧ (m : ℝ) ≤ Real.exp q2 ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi ds).filtration.associatedGradedBasis c ν hC) ν W.toSubmodule ∧
      (∀ x y, rationalLogHeight (((pi ds).filtration.associatedGradedBasis c ν hC).repr (u x) y) ≤ q2) ∧
      (∀ x ∈ W, basisGradeProjection ((pi ds).filtration.associatedGradedBasis c ν hC) ν k x = x →
        (pi ds).filtration.gradedFrequency c ν hC
          (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) x = 0) ∧
      ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
        (∀ x, U.eval x = ∏ t, (pairTest T ab.1 ab.2 t).eval x) ∧
        U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
          (fun i => (pairTest T ab.1 ab.2 i).orbit) ∧
        Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
        (pi ds).filtration.SymbolFactorizationIn c ν hC
          (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) q2 m W := by
    intro ab hab
    obtain ⟨_, hlen_lo, e, ω', hf', he', U, hUcomp, hUeval, hOrbit, hVert, hUfac⟩ := (mem_filter.mp hab).2
    have hratio : Real.exp (-p) * (2 ^ j : ℝ) ≤ (len H V j ab.1 ab.2 : ℝ) := by
      rwa [mul_comm]
    have hlen_pos : 0 < (len H V j ab.1 ab.2 : ℝ) := lt_of_lt_of_le (by positivity) hratio
    have hresc0 := NilpotentLieFiltration.ControlledSymbolFactorization.rescale
      (pi ds).filtration e ω' hf' hUfac (fun _ => hlen_pos) (fun _ => h2j_pos) hp0 (fun _ => hratio)
    have hresc := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi ds).filtration e ω' hf' hresc0 hBIIk_le_q1 (fun _ => h2j_pos)
    have htr0 := htransfer hpb_le_q1 h1_le_q1 e ω' hf' (fun x y => (he' x y).trans hBII_le_q1)
      (fun _ => (2 ^ j : ℝ)) (fun _ => h2j_pos)
      (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) (U.symbol e ω' hf') hresc
    have htr := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi ds).filtration c ν hC htr0 hti_le_q2 (fun _ => h2j_pos)
    obtain ⟨g, hg⟩ := (pi ds).filtration.nativePolynomialOrbit_surjective
      (fun _ : Unit => 1) c ν hC U.orbit
    have hsym : U.symbol e ω' hf' = U.symbol c ν hC := by
      rw [U.symbol_of_native e ω' hf' g hg, U.symbol_of_native c ν hC g hg]
      exact ((pi ds).filtration.native_symbol_basis_independent e ω' hf' c ν hC (fun _ => 1) g).symm
    rw [hsym] at htr
    obtain ⟨m, W, u, hm0, hmQ, hu, hW, hlog, hηW, hfin⟩ :=
      NilpotentLieFiltration.ControlledSymbolFactorization.exists_in (pi ds).filtration c ν hC htr
    exact ⟨m, W, u, hm0, hmQ, hu, hW, hlog, hηW, U, hUcomp, hUeval, hOrbit, hVert, hfin⟩
  let mOf : ℕ × ℕ → ℕ := fun ab => if h : ab ∈ S then (hfac_q2 ab h).choose else 1
  let WOf : ℕ × ℕ → LieSubalgebra ℚ (pi ds).filtration.AssociatedGraded := fun ab =>
    if h : ab ∈ S then (hfac_q2 ab h).choose_spec.choose else ⊥
  obtain ⟨ab1, hab1S, T', hT'S, _, hsame, hT'card⟩ :=
    exists_common_fast_subalgebra_and_denominator
      ((pi ds).filtration.associatedGradedBasis c ν hC) S ⟨ab0, hab0⟩ WOf mOf
      (finrank ℚ (Fin 2 → L)) hq2_nn hdim_le_q2
      (by simpa [Fintype.card_fin] using hdim_le_q2)
      (fun ab hab => by
        obtain ⟨u, _, _, hu, _, hlog, _, _⟩ := (hfac_q2 ab hab).choose_spec.choose_spec
        exact ⟨u, by dsimp only [WOf]; rw [dite_eq_left hab]; exact hu, hlog⟩)
      (fun ab hab => by
        obtain ⟨_, hm0, hmQ, _, _, _, _, _⟩ := (hfac_q2 ab hab).choose_spec.choose_spec
        exact ⟨by dsimp only [mOf]; rw [dite_eq_left hab]; exact hm0,
               by dsimp only [mOf]; rw [dite_eq_left hab]; exact hmQ⟩)
  let m1 : ℕ := (hfac_q2 ab1 hab1S).choose
  let W1 : LieSubalgebra ℚ (pi ds).filtration.AssociatedGraded :=
    (hfac_q2 ab1 hab1S).choose_spec.choose
  obtain ⟨u1, hm1, hmQ1, hu1, hW1, hlog1, hη1, _⟩ := (hfac_q2 ab1 hab1S).choose_spec.choose_spec
  have hfin_all : ∀ ab ∈ T', ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
      (∀ x, U.eval x = ∏ t, (pairTest T ab.1 ab.2 t).eval x) ∧
      U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
        (fun i => (pairTest T ab.1 ab.2 i).orbit) ∧
      Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
      (pi ds).filtration.SymbolFactorizationIn c ν hC
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) B m1 W1 := by
    intro ab hab
    obtain ⟨_, _, _, _, _, _, _, U, hUcomp, hUeval, hOrbit, hVert, hfin⟩ :=
      (hfac_q2 ab (hT'S hab)).choose_spec.choose_spec
    have hW_eq : (hfac_q2 ab (hT'S hab)).choose_spec.choose = W1 := by
      have hs := (hsame ab hab).1
      dsimp only [WOf] at hs
      rwa [dite_eq_left (hT'S hab), dite_eq_left hab1S] at hs
    have hm_eq : (hfac_q2 ab (hT'S hab)).choose = m1 := by
      have hs := (hsame ab hab).2
      dsimp only [mOf] at hs
      rwa [dite_eq_left (hT'S hab), dite_eq_left hab1S] at hs
    rw [hW_eq, hm_eq] at hfin
    exact ⟨U, hUcomp, hUeval, hOrbit, hVert, NilpotentLieFiltration.SymbolFactorizationIn.mono
      (pi ds).filtration c ν hC hfin hq2_le_B (fun _ => h2j_pos)⟩
  refine ⟨j, T', c, ν, hC, m1, W1, u1, hj_le, hsmall, hne_t, ?_, ?_,
    fun x y => ((hc_ht x y).trans hpb1_le_q2).trans hq2_le_B,
    hm1, hmQ1.trans (Real.exp_le_exp.mpr hq2_le_B), hu1, hW1,
    fun x y => (hlog1 x y).trans hq2_le_B, hη1, hfin_all⟩
  · intro ab hab
    have hmem := mem_filter.mp (hT'S hab)
    have hprod := mem_product.mp hmem.1
    exact ⟨hprod.1, hprod.2, hmem.2.1⟩
  · calc
      ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-B)
        ≤ ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-((q2 + 2) ^ 5 + q2 + 2 * Lv)) := by
          gcongr; linarith
      _ = Real.exp (-((q2 + 2) ^ 5 + q2)) * (((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lv)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-((q2 + 2) ^ 5 + q2)) * (S.card : ℝ) := by gcongr
      _ ≤ (T'.card : ℝ) := hT'card

/-! ### Final synchronized target and assembly to `G = 5` -/

/-- Uniform synchronization polynomial exponent across all steps `2 ≤ k ≤ r`. -/
def lockedExp (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  max (Nat.find (sync_typeI k hk)) (Nat.find (sync_locked k hk))

theorem lockedExp_ge (k : ℕ) (hk : 2 ≤ k) : 2 ≤ lockedExp k hk :=
  le_trans (Nat.find_spec (sync_typeI k hk)).1 (le_max_left _ _)

/-- Strictly reduced final analytic target: a step-`k` (`2 ≤ k ≤ r`) oscillating
niltest with strictly nonzero top vertical frequency, exhibiting either a dense
synchronized Type-I factorization or a dense synchronized off-diagonal Type-II
factorization (single `(m, W)`, single uniform scale, single fixed adapted basis,
polynomial complexity/density budget `(L + K)^K`). -/
def LockedRemaining : Prop :=
  let C := fun r => exponent r (reducedVertical r)
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (k : ℕ) (hk2 : 2 ≤ k), k ≤ r →
      ∀ (g : ZMod (6 * H + 1) → ℂ)
        (M : NativeCyclicModel k (6 * H + 1) (loss r A (C r) H) g)
        (ω : Fin M.dim → ℕ)
        (hf : ∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i}))
        (η : M.L →ₗ[ℚ] ℚ),
        (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ loss r A (C r) H) →
        Vert M.test η →
        (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup k →
          z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
        (∃ x ∈ M.model.filtration.layer k, η x ≠ 0) →
        Oscillates H (loss r A (C r) H) g →
        (let B := (loss r A (C r) H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2
         SyncTypeI M.test ω hf η H B ∨ LockedTypeII M.test η (2 * loss r A (C r) H + 2) H B) →
        ‖pair H (against g)‖ < cost r A (C r) H / 2

theorem locked_to_genuine (h : LockedRemaining) : LockedGenuine := by
  intro r hr A
  let C := exponent r (reducedVertical r)
  filter_upwards [h r hr A, log_eventually 3, eventually_ge_atTop 2] with H hrem hlog3 hH2
  intro k hk2 hkr g M ω hf η hη hv hint hne ho hdense
  have hLv0 : 0 ≤ loss r A C H := by
    have : (M.dim : ℝ) ≤ loss r A C H := M.complexity.1.1
    exact (Nat.cast_nonneg _).trans this
  have hlog_exp : 3 * Real.log H ≤ Real.exp (loss r A C H + 2) := by
    have hbudget_ge : Real.log (Real.log H) ≤ budgetP r A H := by
      unfold budgetP price
      have he : 1 ≤ expense r := expense_one r
      have hl : 1 ≤ Real.log H := by linarith
      refine le_add_of_nonneg_of_le (by norm_num) (Real.log_le_log (by linarith) ?_)
      have h1 : Real.log H ≤ Real.log H ^ (A + 2 ^ (r + 1)) :=
        le_self_pow₀ hl (by positivity)
      have h2 : 1 ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) := one_le_pow₀ (one_le_pow₀ hl)
      have h3 : Real.log H ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) * Real.log H ^ (A + 2 ^ (r + 1)) := by
        calc
          Real.log H = 1 * Real.log H := (one_mul _).symm
          _ ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) * Real.log H ^ (A + 2 ^ (r + 1)) :=
            mul_le_mul h2 h1 (by linarith) (by positivity)
      nlinarith
    have hloss_ge : Real.log (Real.log H) ≤ loss r A C H := by
      unfold ReciprocalSums.Analysis.InverseTheorem.loss
      have hC1 : 1 ≤ C := by
        dsimp [C, exponent]
        obtain ⟨D, hD, hinv⟩ := reducedVertical_inverse r (ReciprocalSums.Analysis.BilinearSums.need_pos hr)
        have hex : ∃ c, 2 ≤ c ∧ Inverse r c (reducedVertical r) := ⟨D, hD, hinv⟩
        rw [dite_eq_left hex]
        have := (Nat.find_spec hex).1
        omega
      have hlog_nn : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by linarith : 1 ≤ Real.log H)
      have h1 : 1 ≤ budgetP r A H + (C : ℝ) := by
        linarith [(show (1 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC1)]
      exact (by linarith : Real.log (Real.log H) ≤ budgetP r A H + (C : ℝ)).trans
        (le_self_pow₀ h1 (by omega))
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    calc
      3 * Real.log H = Real.log H * 3 := by ring
      _ ≤ Real.exp (loss r A C H) * Real.exp 2 := by
        gcongr
        have := Real.exp_le_exp.mpr hloss_ge
        rwa [Real.exp_log (by linarith)] at this
  exact hrem k hk2 hkr g M ω hf η hη hv hint hne ho <| by
    rcases hdense with hd1 | hd2
    · obtain ⟨_, hs1⟩ := Nat.find_spec (sync_typeI k hk2)
      let K1 := Nat.find (sync_typeI k hk2)
      have hK1_le : (K1 : ℝ) ≤ (lockedExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hB_le : (loss r A C H + (K1 : ℝ)) ^ K1 ≤
          (loss r A C H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2 := by
        have hK1_2 : (2 : ℝ) ≤ (K1 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeI k hk2)).1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
      exact Or.inl (SyncTypeI.mono (by omega) hB_le
        (hs1 M.test ω hf η (by omega) hLv0 hlog_exp M.complexity hd1))
    · obtain ⟨j, hj, hsm, hne_j, hcard⟩ := hd2
      obtain ⟨_, hs2⟩ := Nat.find_spec (sync_locked k hk2)
      let K2 := Nat.find (sync_locked k hk2)
      have hK2_le : (K2 : ℝ) ≤ (lockedExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have hB_le : (loss r A C H + (K2 : ℝ)) ^ K2 ≤
          (loss r A C H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2 := by
        have hK2_2 : (2 : ℝ) ≤ (K2 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_locked k hk2)).1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
      exact Or.inr (LockedTypeII.mono hB_le
        (hs2 M.test η (by omega) hLv0 M.complexity
          (Nat.lt_succ_iff.mp (mem_range.mp hj)) hsm hne_j hcard))

end ReciprocalSums.SynchronizedFactors
