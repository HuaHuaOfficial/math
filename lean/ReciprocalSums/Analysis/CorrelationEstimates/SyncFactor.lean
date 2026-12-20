import ReciprocalSums.Analysis.CorrelationEstimates.Exception
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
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

/-- Dense dyadic subset of Type-I dilates `a ∈ [2^i, 2^(i+1)) ∩ [1, √H]` all sharing
a single denominator `m` and a single graded rational Lie subalgebra `W` on which
the top vertical frequency `η` vanishes, at the single uniform scale `H / 2^(i+1)`. -/
def SyncTypeI (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (H : ℕ) (B : ℝ) : Prop :=
  ∃ (i : ℕ) (S : Finset ℕ) (m : ℕ)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (u : Fin d → D.filtration.AssociatedGraded),
    i ≤ Nat.log 2 H.sqrt ∧
    S ⊆ Ioc 0 H.sqrt ∧
    (∀ a ∈ S, 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)) ∧
    (2 ^ i : ℝ) * Real.exp (-B) ≤ (S.card : ℝ) ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp B ∧
    Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hf) ω W.toSubmodule ∧
    (∀ x y, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hf).repr (u x) y) ≤ B) ∧
    (∀ x ∈ W, basisGradeProjection (D.filtration.associatedGradedBasis D.basis ω hf) ω k x = x →
      D.filtration.gradedFrequency D.basis ω hf η x = 0) ∧
    ∀ a ∈ S, D.filtration.SymbolFactorizationIn D.basis ω hf
      (fun _ : Unit => (H : ℝ) / (2 ^ (i + 1) : ℝ)) ((dil T a).symbol D.basis ω hf) B m W

/-- Dense subset of distinct off-diagonal Type-II pairs `(a, b)` in a single dyadic
shell `j` all sharing a single fixed adapted basis `(c, ν, hC)` of `D × D`, a single
denominator `m`, and a single graded rational Lie subalgebra `W` killing `(η, -η)` on
grade `k`, at the single uniform scale `2^j`. -/
def SyncTypeII (T : Test D) (η : L →ₗ[ℚ] ℚ) (p : ℝ) (H : ℕ) (B : ℝ) : Prop :=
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
      (pi ds).filtration.SymbolFactorizationIn c ν hC
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) B m W

theorem SyncTypeI.mono {T : Test D} {ω : Fin d → ℕ}
    {hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})}
    {η : L →ₗ[ℚ] ℚ} {H : ℕ} {B₁ B₂ : ℝ} (hH : 0 < H) (hB : B₁ ≤ B₂)
    (h : SyncTypeI T ω hf η H B₁) : SyncTypeI T ω hf η H B₂ := by
  obtain ⟨i, S, m, W, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨i, S, m, W, u, h1, h2, h3, ?_, h5, h6.trans (Real.exp_le_exp.mpr hB), h7, h8,
    fun x y => (h9 x y).trans hB, h10, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hB))
      (pow_nonneg (by norm_num) _)) h4
  · exact fun a ha => NilpotentLieFiltration.SymbolFactorizationIn.mono
      D.filtration D.basis ω hf (h11 a ha) hB
      (fun _ => div_pos (Nat.cast_pos.mpr hH) (pow_pos (by norm_num) _))

theorem SyncTypeII.mono {T : Test D} {η : L →ₗ[ℚ] ℚ} {p : ℝ} {H : ℕ} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (h : SyncTypeII T η p H B₁) : SyncTypeII T η p H B₂ := by
  obtain ⟨j, S, c, ν, hC, m, W, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨j, S, c, ν, hC, m, W, u, h1, h2, h3, h4, ?_,
    fun x y => (h6 x y).trans hB, h7, h8.trans (Real.exp_le_exp.mpr hB), h9, h10,
    fun x y => (h11 x y).trans hB, h12, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hB))
      (sq_nonneg _)) h5
  · intro ab hab
    obtain ⟨U, hU1, hU2, hU3⟩ := h13 ab hab
    exact ⟨U, hU1, hU2, NilpotentLieFiltration.SymbolFactorizationIn.mono
      (pi (fun _ : Fin 2 => D)).filtration c ν hC hU3 hB (fun _ => pow_pos (by norm_num) _)⟩

end SyncDefs

/-! ### Dyadic pigeonhole and synchronization for Type I -/

private theorem dyadic_pigeonhole {M : ℕ} (_hM : 1 ≤ M) (P : ℕ → Prop) {δ : ℝ} (_hδ : 0 < δ)
    (hsum : δ < ∑ a ∈ (Ioc 0 M).filter P, (1 : ℝ) / (a : ℝ)) :
    ∃ i ≤ Nat.log 2 M,
      let S := (Ioc 0 M).filter fun a => P a ∧ 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)
      (2 ^ i : ℝ) * δ / ((Nat.log 2 M + 1 : ℕ) : ℝ) < (S.card : ℝ) := by
  let Rng := range (Nat.log 2 M + 1)
  let block : ℕ → Finset ℕ := fun i =>
    (Ioc 0 M).filter fun a => P a ∧ 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)
  have hcover : (Ioc 0 M).filter P ⊆ Rng.biUnion block := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    obtain ⟨ha0, haM⟩ := mem_Ioc.mp haI
    refine mem_biUnion.mpr ⟨Nat.log 2 a, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right haM)), ?_⟩
    exact mem_filter.mpr ⟨haI, haP, Nat.pow_log_le_self 2 ha0.ne',
      Nat.lt_pow_succ_log_self (by norm_num) a⟩
  have hle1 : (∑ a ∈ (Ioc 0 M).filter P, (1 : ℝ) / (a : ℝ)) ≤
      ∑ i ∈ Rng, ∑ a ∈ block i, (1 : ℝ) / (a : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity).trans ?_
    have hbi : ∀ s : Finset ℕ, (∑ a ∈ s.biUnion block, (1 : ℝ) / (a : ℝ)) ≤
        ∑ i ∈ s, ∑ a ∈ block i, (1 : ℝ) / (a : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [biUnion_insert, sum_insert hx]
        have hu := Finset.sum_union_inter (s₁ := block x) (s₂ := s.biUnion block)
          (f := fun a : ℕ => (1 : ℝ) / (a : ℝ))
        have hi : 0 ≤ ∑ a ∈ block x ∩ s.biUnion block, (1 : ℝ) / (a : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        linarith
    exact hbi Rng
  have hle2 : ∀ i ∈ Rng, (∑ a ∈ block i, (1 : ℝ) / (a : ℝ)) ≤ ((block i).card : ℝ) / (2 ^ i : ℝ) := by
    intro i _
    calc
      _ ≤ ∑ _a ∈ block i, (1 : ℝ) / (2 ^ i : ℝ) := by
        refine sum_le_sum fun a ha => ?_
        have h2a : (2 ^ i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_filter.mp ha).2.2.1
        exact one_div_le_one_div_of_le (by positivity) h2a
      _ = ((block i).card : ℝ) / (2 ^ i : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hlt_sum : (∑ _i ∈ Rng, δ / ((Nat.log 2 M + 1 : ℕ) : ℝ)) <
      ∑ i ∈ Rng, ((block i).card : ℝ) / (2 ^ i : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Nat.log 2 M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlhs : (∑ _i ∈ Rng, δ / ((Nat.log 2 M + 1 : ℕ) : ℝ)) = δ := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    rw [hlhs]
    exact hsum.trans_le (hle1.trans (sum_le_sum hle2))
  obtain ⟨i, hiR, hi_lt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
  refine ⟨i, Nat.lt_succ_iff.mp (mem_range.mp hiR), ?_⟩
  have h2pos : (0 : ℝ) < (2 ^ i : ℝ) := by positivity
  rw [lt_div_iff₀ h2pos] at hi_lt
  linarith [show δ / ((Nat.log 2 M + 1 : ℕ) : ℝ) * (2 ^ i : ℝ) =
    (2 ^ i : ℝ) * δ / ((Nat.log 2 M + 1 : ℕ) : ℝ) by ring]

theorem sync_typeI (k : ℕ) (hk2 : 2 ≤ k) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L k d}
      (T : Test D) (ω : Fin d → ℕ)
      (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (η : L →ₗ[ℚ] ℚ) {Lv : ℝ} {H : ℕ},
      1 ≤ H → 0 ≤ Lv → 3 * Real.log H ≤ Real.exp (Lv + 2) →
      T.ComplexityLE Lv →
      Real.exp (-Lv) <
        ∑ a ∈ (Ioc 0 H.sqrt).filter (TypeIExcept T ω hf η (2 * Lv + 2)
          ((2 * Lv + 2 + stepIexp k hk2) ^ stepIexp k hk2) H), (1 : ℝ) / (a : ℝ) →
      SyncTypeI T ω hf η H ((Lv + K) ^ K) := by
  let cI := stepIexp k hk2
  let X : Polynomial ℕ := Polynomial.X
  let Pp : Polynomial ℕ := 2 * X + 2
  let PBI : Polynomial ℕ := (Pp + Polynomial.C cI) ^ cI
  let PQ : Polynomial ℕ := PBI + Polynomial.C k * Pp + X + 1
  let Ptot : Polynomial ℕ := (PQ + 2) ^ 5 + PQ + 2 * X + 3
  obtain ⟨K, hK, cap⟩ := exists_natPolynomial_eval_budget Ptot
  refine ⟨K, hK, ?_⟩
  intro L _ _ d _ _ _ _ D T ω hf η Lv H hH1 hLv0 hlog_exp hT hsum
  let p := 2 * Lv + 2
  let BI := (p + (cI : ℝ)) ^ cI
  let Q := BI + (k : ℝ) * p + Lv + 1
  let B := (Lv + (K : ℝ)) ^ K
  have hQ0 : 0 ≤ Q := by dsimp [Q, BI, p]; positivity
  have hBI_le_Q : BI + (k : ℝ) * p ≤ Q := by dsimp [Q]; linarith
  have hcap : (Q + 2) ^ 5 + Q + 2 * Lv + 3 ≤ B := by
    have h := cap Lv hLv0
    simp only [Ptot, PQ, PBI, Pp, X, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_natCast, eq_natCast] at h
    exact h
  have hQ_le_B : Q ≤ B := by
    have : 0 ≤ (Q + 2) ^ 5 := by positivity
    linarith
  have hd_le_Q : (d : ℝ) ≤ Q := by
    have hdL : (d : ℝ) ≤ Lv := hT.1.1
    dsimp [Q, BI, p]
    have : 0 ≤ (2 * Lv + 2 + (cI : ℝ)) ^ cI + (k : ℝ) * (2 * Lv + 2) := by positivity
    linarith
  have hsq1 : 1 ≤ H.sqrt := Nat.le_sqrt.mpr (by simpa using hH1)
  obtain ⟨i, hi_le, hcard⟩ := dyadic_pigeonhole hsq1 (TypeIExcept T ω hf η p BI H) (Real.exp_pos _) hsum
  let S := (Ioc 0 H.sqrt).filter fun a =>
    TypeIExcept T ω hf η p BI H a ∧ 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)
  change (2 ^ i : ℝ) * Real.exp (-Lv) / ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ) < (S.card : ℝ) at hcard
  have hS_ne : S.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (2 ^ i : ℝ) * Real.exp (-Lv) / ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ) := by positivity
    exact_mod_cast hpos.trans hcard
  let Ti : ℝ := (H : ℝ) / (2 ^ (i + 1) : ℝ)
  have hTi_pos : 0 < Ti := by dsimp [Ti]; positivity
  have hfac_Q : ∀ a ∈ S, ∃ (m : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (u : Fin d → D.filtration.AssociatedGraded),
      0 < m ∧ (m : ℝ) ≤ Real.exp Q ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hf) ω W.toSubmodule ∧
      (∀ x y, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hf).repr (u x) y) ≤ Q) ∧
      (∀ x ∈ W, basisGradeProjection (D.filtration.associatedGradedBasis D.basis ω hf) ω k x = x →
        D.filtration.gradedFrequency D.basis ω hf η x = 0) ∧
      D.filtration.SymbolFactorizationIn D.basis ω hf (fun _ : Unit => Ti)
        ((dil T a).symbol D.basis ω hf) Q m W := by
    intro a ha
    obtain ⟨h_a, hh_lo, _, hfac⟩ := (mem_filter.mp ha).2.1
    have ha_lt : a < 2 ^ (i + 1) := (mem_filter.mp ha).2.2.2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      exact_mod_cast (show 0 < a by have := (mem_filter.mp ha).2.2.1; omega)
    have hratio : Real.exp (-p) * Ti ≤ (h_a : ℝ) := by
      refine le_trans ?_ hh_lo
      rw [mul_comm]
      have hdiv : Ti ≤ (H : ℝ) / (a : ℝ) := by
        dsimp [Ti]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos (by exact_mod_cast ha_lt.le)
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    have hh_pos : 0 < (h_a : ℝ) := lt_of_lt_of_le (by positivity) hratio
    have hresc := NilpotentLieFiltration.ControlledSymbolFactorization.rescale
      D.filtration D.basis ω hf hfac (fun _ => hh_pos) (fun _ => hTi_pos)
      (by dsimp [p]; linarith) (fun _ => hratio)
    have hmono := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration D.basis ω hf hresc hBI_le_Q (fun _ => hTi_pos)
    exact NilpotentLieFiltration.ControlledSymbolFactorization.exists_in
      D.filtration D.basis ω hf hmono
  let mOf : ℕ → ℕ := fun a => if h : a ∈ S then (hfac_Q a h).choose else 1
  let WOf : ℕ → LieSubalgebra ℚ D.filtration.AssociatedGraded := fun a =>
    if h : a ∈ S then (hfac_Q a h).choose_spec.choose else ⊥
  obtain ⟨a0, ha0S, T', hT'S, ha0T', hsame, hT'card⟩ :=
    exists_common_fast_subalgebra_and_denominator
      (D.filtration.associatedGradedBasis D.basis ω hf) S hS_ne WOf mOf d hQ0 hd_le_Q
      (by simpa [Fintype.card_fin] using hd_le_Q)
      (fun a ha => by
        obtain ⟨u, _, _, hu, _, hlog, _, _⟩ := (hfac_Q a ha).choose_spec.choose_spec
        exact ⟨u, by dsimp only [WOf]; rw [dite_eq_left ha]; exact hu, hlog⟩)
      (fun a ha => by
        obtain ⟨_, hm0, hmQ, _, _, _, _, _⟩ := (hfac_Q a ha).choose_spec.choose_spec
        exact ⟨by dsimp only [mOf]; rw [dite_eq_left ha]; exact hm0,
               by dsimp only [mOf]; rw [dite_eq_left ha]; exact hmQ⟩)
  obtain ⟨u0, hm0, hmQ, hu0, hW0, hlog0, hη0, _⟩ := (hfac_Q a0 ha0S).choose_spec.choose_spec
  refine ⟨i, T', mOf a0, WOf a0, u0, hi_le,
    hT'S.trans (filter_subset _ _),
    fun a ha => (mem_filter.mp (hT'S ha)).2.2,
    ?_,
    by dsimp only [mOf]; rw [dite_eq_left ha0S]; exact hm0,
    by dsimp only [mOf]; rw [dite_eq_left ha0S]; exact hmQ.trans (Real.exp_le_exp.mpr hQ_le_B),
    by dsimp only [WOf]; rw [dite_eq_left ha0S]; exact hu0,
    by dsimp only [WOf]; rw [dite_eq_left ha0S]; exact hW0,
    fun x y => (hlog0 x y).trans hQ_le_B,
    by dsimp only [WOf]; rw [dite_eq_left ha0S]; exact hη0,
    fun a ha => ?_⟩
  · have hcnt : ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ) ≤ Real.exp (Lv + 2) := by
      have hmono : Nat.log 2 H.sqrt ≤ Nat.log 2 H := Nat.log_mono_right (Nat.sqrt_le_self _)
      have h2l : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlg := Real.log_le_log (by positivity) h2l
      rw [Real.log_pow] at hlg
      have ht : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog_ge : 1 ≤ Real.exp (Lv + 2) := Real.one_le_exp (by linarith)
      have hlog1 : 1 ≤ Real.log H ∨ Real.log H < 1 := le_or_gt 1 (Real.log H)
      rcases hlog1 with hl1 | hl1
      · have : ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ) ≤ 3 * Real.log H := by
          have : (Nat.log 2 H.sqrt : ℝ) ≤ (Nat.log 2 H : ℝ) := Nat.cast_le.mpr hmono
          push_cast; nlinarith
        exact this.trans hlog_exp
      · have hH2 : H < 3 := by
          by_contra h3'
          push Not at h3'
          have h1 : Real.exp 1 < (H : ℝ) := by
            linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ (H : ℝ) by exact_mod_cast h3')]
          have h2 := Real.log_lt_log (Real.exp_pos 1) h1
          rw [Real.log_exp] at h2
          linarith
        have hsq_eq : H.sqrt = 1 :=
          Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by omega)) (Nat.sqrt_lt'.mpr (by omega))
        rw [hsq_eq]
        norm_num
        linarith
    have hS_lo : (2 ^ i : ℝ) * Real.exp (-(2 * Lv + 2)) ≤ (S.card : ℝ) := by
      have h1 : (2 ^ i : ℝ) * Real.exp (-(2 * Lv + 2)) ≤
          (2 ^ i : ℝ) * Real.exp (-Lv) / ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
        calc
          (2 ^ i : ℝ) * Real.exp (-(2 * Lv + 2)) * ((Nat.log 2 H.sqrt + 1 : ℕ) : ℝ)
            ≤ (2 ^ i : ℝ) * Real.exp (-(2 * Lv + 2)) * Real.exp (Lv + 2) := by gcongr
          _ = (2 ^ i : ℝ) * (Real.exp (-(2 * Lv + 2)) * Real.exp (Lv + 2)) := by ring
          _ = (2 ^ i : ℝ) * Real.exp (-Lv) := by rw [← Real.exp_add]; congr 2; ring
      exact h1.trans hcard.le
    calc
      (2 ^ i : ℝ) * Real.exp (-B)
        ≤ (2 ^ i : ℝ) * Real.exp (-((Q + 2) ^ 5 + Q + (2 * Lv + 2))) := by
          gcongr; linarith
      _ = Real.exp (-((Q + 2) ^ 5 + Q)) * ((2 ^ i : ℝ) * Real.exp (-(2 * Lv + 2))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-((Q + 2) ^ 5 + Q)) * (S.card : ℝ) := by gcongr
      _ ≤ (T'.card : ℝ) := hT'card
  · obtain ⟨_, _, _, _, _, _, _, hfin⟩ := (hfac_Q a (hT'S ha)).choose_spec.choose_spec
    have hW_eq : (hfac_Q a (hT'S ha)).choose_spec.choose = WOf a0 := by
      have hs := (hsame a ha).1
      dsimp only [WOf] at hs
      rwa [dite_eq_left (hT'S ha)] at hs
    have hm_eq : (hfac_Q a (hT'S ha)).choose = mOf a0 := by
      have hs := (hsame a ha).2
      dsimp only [mOf] at hs
      rwa [dite_eq_left (hT'S ha)] at hs
    rw [hW_eq, hm_eq] at hfin
    exact NilpotentLieFiltration.SymbolFactorizationIn.mono
      D.filtration D.basis ω hf hfin hQ_le_B (fun _ => hTi_pos)

/-! ### Fixed-basis transfer and synchronization for Type II -/

set_option maxRecDepth 2000 in
theorem sync_typeII (k : ℕ) (hk2 : 2 ≤ k) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L k d}
      (T : Test D) (η : L →ₗ[ℚ] ℚ) {Lv : ℝ} {H j : ℕ},
      1 ≤ H → 0 ≤ Lv → T.ComplexityLE Lv →
      j ≤ Nat.log 2 H → H.sqrt.sqrt + 1 < 2 ^ (j + 1) → H.sqrt.sqrt < H / 2 ^ j →
      ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lv) <
        ((((Ioc H.sqrt.sqrt (H / 2 ^ j)) ×ˢ (Ioc H.sqrt.sqrt (H / 2 ^ j))).filter
          fun ab => TypeIIExcept T η (2 * Lv + 2)
            ((2 * Lv + 2 + stepIIexp k hk2) ^ stepIIexp k hk2) H H.sqrt.sqrt j ab.1 ab.2).card : ℝ) →
      SyncTypeII T η (2 * Lv + 2) H ((Lv + K) ^ K) := by
  let cII := stepIIexp k hk2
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
    fun ab => TypeIIExcept T η p BII H V j ab.1 ab.2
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
        (pi ds).filtration.SymbolFactorizationIn c ν hC
          (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) q2 m W := by
    intro ab hab
    obtain ⟨_, hlen_lo, e, ω', hf', he', U, hUcomp, hUeval, hUfac⟩ := (mem_filter.mp hab).2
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
    exact ⟨m, W, u, hm0, hmQ, hu, hW, hlog, hηW, U, hUcomp, hUeval, hfin⟩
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
      (pi ds).filtration.SymbolFactorizationIn c ν hC
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) B m1 W1 := by
    intro ab hab
    obtain ⟨_, _, _, _, _, _, _, U, hUcomp, hUeval, hfin⟩ :=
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
    exact ⟨U, hUcomp, hUeval, NilpotentLieFiltration.SymbolFactorizationIn.mono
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
def syncExp (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  max (Nat.find (sync_typeI k hk)) (Nat.find (sync_typeII k hk))

theorem syncExp_ge (k : ℕ) (hk : 2 ≤ k) : 2 ≤ syncExp k hk :=
  le_trans (Nat.find_spec (sync_typeI k hk)).1 (le_max_left _ _)

/-- Strictly reduced final analytic target: a step-`k` (`2 ≤ k ≤ r`) oscillating
niltest with strictly nonzero top vertical frequency, exhibiting either a dense
synchronized Type-I factorization or a dense synchronized off-diagonal Type-II
factorization (single `(m, W)`, single uniform scale, single fixed adapted basis,
polynomial complexity/density budget `(L + K)^K`). -/
def SyncRemaining : Prop :=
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
        (let B := (loss r A (C r) H + (syncExp k hk2 : ℝ)) ^ syncExp k hk2
         SyncTypeI M.test ω hf η H B ∨ SyncTypeII M.test η (2 * loss r A (C r) H + 2) H B) →
        ‖pair H (against g)‖ < cost r A (C r) H / 2

theorem full_sync_remaining (ct : G5.CTSk.Corollary13ii) (h : SyncRemaining) :
    ReciprocalSums.IntegerRepresentation.Full := by
  apply full_genuine_remaining ct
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
      have hK1_le : (K1 : ℝ) ≤ (syncExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hB_le : (loss r A C H + (K1 : ℝ)) ^ K1 ≤
          (loss r A C H + (syncExp k hk2 : ℝ)) ^ syncExp k hk2 := by
        have hK1_2 : (2 : ℝ) ≤ (K1 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeI k hk2)).1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
      exact Or.inl (SyncTypeI.mono (by omega) hB_le
        (hs1 M.test ω hf η (by omega) hLv0 hlog_exp M.complexity hd1))
    · obtain ⟨j, hj, hsm, hne_j, hcard⟩ := hd2
      obtain ⟨_, hs2⟩ := Nat.find_spec (sync_typeII k hk2)
      let K2 := Nat.find (sync_typeII k hk2)
      have hK2_le : (K2 : ℝ) ≤ (syncExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have hB_le : (loss r A C H + (K2 : ℝ)) ^ K2 ≤
          (loss r A C H + (syncExp k hk2 : ℝ)) ^ syncExp k hk2 := by
        have hK2_2 : (2 : ℝ) ≤ (K2 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeII k hk2)).1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
      exact Or.inr (SyncTypeII.mono hB_le
        (hs2 M.test η (by omega) hLv0 M.complexity
          (Nat.lt_succ_iff.mp (mem_range.mp hj)) hsm hne_j hcard))

end ReciprocalSums.Analysis.CorrelationEstimates
