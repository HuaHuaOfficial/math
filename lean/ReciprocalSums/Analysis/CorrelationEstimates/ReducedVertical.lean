import ReciprocalSums.Analysis.ShortIntervals.Scale
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.ShortIntervals
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 2800000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-- A step-`k` vertical cyclic niltest with an adapted basis, lattice-integral
top vertical frequency `η`, and strictly nonzero restriction of `η` to `layer k`. -/
def NonzeroTop (k N : ℕ) [NeZero N] (p : ℝ) (g : ZMod N → ℂ) : Prop :=
  ∃ M : NativeCyclicModel k N p g, ∃ (ω : Fin M.dim → ℕ) (η : M.L →ₗ[ℚ] ℚ),
    (∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i})) ∧
    (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ p) ∧
    (∀ z ∈ M.model.filtration.realification.subgroup k, ∀ x,
      M.test.observable (z • x) = CircleFourier.character
        ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * M.test.observable x) ∧
    (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup k →
      z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) ∧
    (∃ x ∈ M.model.filtration.layer k, η x ≠ 0)

theorem NonzeroTop.mono {k N : ℕ} [NeZero N] {p q : ℝ} {g : ZMod N → ℂ}
    (hpq : p ≤ q) (h : NonzeroTop k N p g) : NonzeroTop k N q g := by
  obtain ⟨M, ω, η, hF, hη, hv, hint, hne⟩ := h
  refine ⟨⟨M.L, M.dim, M.model, M.test, M.norm, M.complexity.mono hpq, M.eval⟩,
    ω, η, hF, fun i => (hη i).trans hpq, hv, hint, hne⟩

/-- Step-reduced vertical family: either a unit-bounded constant, or a genuine
nonzero-top-frequency vertical niltest of step `1 ≤ k ≤ r`. -/
def reducedVertical (r : ℕ) : Family := fun N _ p =>
  {g | (∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x, g x = c) ∨
       (∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ NonzeroTop k N p g)}

theorem reducedVertical_bounded (r : ℕ) : ReciprocalSums.Analysis.BilinearSums.Bounded (reducedVertical r) := by
  intro N _ p g hg x
  rcases hg with ⟨c, hc, rfl_eq⟩ | ⟨k, _, _, M, _⟩
  · simpa [rfl_eq x] using hc
  · exact nativeCyclicFunctions_norm ⟨M⟩ x

private theorem stepZero_const {N : ℕ} [NeZero N] {p : ℝ} {g : ZMod N → ℂ}
    (M : NativeCyclicModel 0 N p g) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x, g x = c := by
  refine ⟨g 0, nativeCyclicFunctions_norm ⟨M⟩ 0, fun x => ?_⟩
  rw [M.eval x, M.eval 0, Niltest.evalCyclic, Niltest.evalCyclic, Niltest.eval, Niltest.eval]
  have hbot : M.model.filtration.realification.subgroup 1 = ⊥ :=
    M.model.filtration.realification.subgroup_terminal
  have htop : M.model.filtration.realification.subgroup 1 = ⊤ :=
    M.model.filtration.realification.subgroup_one
  have eq_one : ∀ z : M.model.RealGroup, z = 1 := fun z =>
    Subgroup.mem_bot.mp (hbot ▸ htop ▸ Subgroup.mem_top z)
  congr 2
  exact (eq_one _).trans (eq_one _).symm

private theorem topInvariant_of_layer_zero {L : Type} [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (T : Test D) (η : L →ₗ[ℚ] ℚ)
    (hv : Vert T η)
    (hzero : ∀ x ∈ D.filtration.layer (s + 1), η x = 0) :
    ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = T.observable x := by
  intro z hz x
  have hmem : z.coord ∈ (D.filtration.layer (s + 1)).baseChange ℝ := hz
  have hval : realifyFunctional η z.coord = 0 := by
    rw [realifyFunctional_eq_on_submodule (D.filtration.layer (s + 1)) η 0 hzero z.coord hmem,
      realifyFunctional_zero]
  rw [hv z hz x, hval, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

/-- Recursively reduce a step-`k` cyclic niltest correlation either to a constant
or to a step-`j` (`1 ≤ j ≤ k`) niltest with strictly nonzero top vertical frequency. -/
theorem reduce_model_step (k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ g : ZMod N → ℂ, NativeCyclicModel k N p g →
      Real.exp (-p) ≤ ‖𝔼 x, f x * star (g x)‖ →
      ∃ h ∈ reducedVertical k N ((p + C) ^ C),
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x, f x * star (h x)‖ := by
  induction k with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro N _ p hp f _ g M hcorr
    have hle : p ≤ (p + 2) ^ 2 := by nlinarith
    exact ⟨g, Or.inl (stepZero_const M),
      (Real.exp_le_exp.mpr (neg_le_neg hle)).trans hcorr⟩
  | succ k ih =>
    obtain ⟨cI, _, hih⟩ := ih
    obtain ⟨b, _, rebase⟩ := exists_controlled_adapted_rebase.{0}
    obtain ⟨cV, _, v⟩ := exists_common_vertical_correlators.{0, 0}
    obtain ⟨cQ, hcQ, htopInv⟩ := exists_topInvariant_niltest_budget.{0, 0} k
    let X : Polynomial ℕ := Polynomial.X
    let P1 : Polynomial ℕ := (X + Polynomial.C b) ^ b
    let P2 : Polynomial ℕ := (P1 + Polynomial.C cV) ^ cV
    let P3 : Polynomial ℕ := (P2 + 3) ^ 11
    let P4 : Polynomial ℕ := (P3 + Polynomial.C cQ) ^ cQ
    let P5 : Polynomial ℕ := (P4 + Polynomial.C cI) ^ cI
    obtain ⟨C, hC, cap⟩ := exists_natPolynomial_eval_budget (P2 + P5)
    refine ⟨C, hC, ?_⟩
    intro N _ p hp f hf g M hcorr
    have hp0 : 0 ≤ p := by linarith
    obtain ⟨F, Hh, hHh, hle1, _, hT, _⟩ := rebase M.model hp0 M.complexity.1
    let T := F.rebaseNiltest Hh hHh M.test
    let q := (p + b) ^ b
    have hq0 : 0 ≤ q := hp0.trans hle1
    have hcorr1 : Real.exp (-q) ≤ ‖𝔼 x, f x * star (T.evalCyclic N (fun _ => x))‖ := by
      have hgg : g = fun x => T.evalCyclic N (fun _ => x) := funext M.eval
      rw [hgg] at hcorr
      exact (Real.exp_le_exp.mpr (neg_le_neg hle1)).trans hcorr
    obtain ⟨J, S, η, _, hne, _, hη, hS, _, hver, hint, hbig⟩ :=
      v F.model (fun _ : Unit => T) Finset.univ Finset.univ_nonempty hq0
        (fun _ _ => hT M.test M.complexity) (fun _ _ => M.norm) (fun _ _ => rfl)
        (fun _ => f) (fun _ _ => hf) (fun _ _ => hcorr1)
    obtain ⟨j, hj⟩ := hne
    let r2 := (q + cV) ^ cV
    have hr2_0 : 0 ≤ r2 := by dsimp [r2]; positivity
    let w : ZMod N → ℂ := fun x => (S j).evalCyclic N (fun _ => x)
    have hbudget : r2 + ((((r2 + 3) ^ 11 + cQ) ^ cQ + cI) ^ cI) ≤ (p + C) ^ C := by
      simpa [P1, P2, P3, P4, P5, X, q, r2, Polynomial.eval₂_pow] using cap p hp0
    have hr2_le : r2 ≤ (p + C) ^ C := by
      have : 0 ≤ ((((r2 + 3) ^ 11 + cQ) ^ cQ + cI) ^ cI) := by positivity
      linarith
    by_cases hnz : ∃ x ∈ F.model.filtration.layer (k + 1), η x ≠ 0
    · let A : NativeCyclicModel (k + 1) N ((p + C) ^ C) w :=
        { L := M.L, dim := Module.finrank ℚ M.L, model := F.model, test := S j,
          norm := (hS j).2.1, complexity := (hS j).2.2.mono hr2_le, eval := fun _ => rfl }
      refine ⟨w, Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl,
        A, F.weight, η, F.model_layers, fun i => (hη i).trans hr2_le, hver j, hint, hnz⟩,
        (Real.exp_le_exp.mpr (neg_le_neg hr2_le)).trans (hbig j hj)⟩
    · push Not at hnz
      have hinv := topInvariant_of_layer_zero F.model (S j) η (hver j) hnz
      obtain ⟨n, _, Q, hQF, hQL, hQgeom, hQmap, _, _⟩ :=
        F.model.exists_controlled_top_quotient hr2_0 (hS j).2.2.1
      let _ : TopologicalSpace (ℝ ⊗[ℚ] (M.L ⧸ F.model.filtration.layerIdeal (k + 1))) :=
        moduleTopology ℝ _
      let _ : IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.L ⧸ F.model.filtration.layerIdeal (k + 1))) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      let _ : ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.L ⧸ F.model.filtration.layerIdeal (k + 1))) :=
        inferInstance
      let _ : T2Space (ℝ ⊗[ℚ] (M.L ⧸ F.model.filtration.layerIdeal (k + 1))) :=
        realification_moduleTopology_t2 Q.basis
      let r3 := (r2 + 3) ^ 11
      have hr2_r3 : r2 ≤ r3 := by
        dsimp [r3]
        have h1 : r2 + 3 ≥ 1 := by linarith
        calc r2 ≤ (r2 + 3) ^ 1 := by rw [pow_one]; linarith
          _ ≤ (r2 + 3) ^ 11 := pow_le_pow_right₀ h1 (by decide)
      have hr5_r3 : (r2 + 3) ^ 5 ≤ r3 :=
        pow_le_pow_right₀ (by linarith) (by decide)
      have hr3_0 : 0 ≤ r3 := hr2_0.trans hr2_r3
      obtain ⟨S', _, hS'norm, hS'comp, hS'eval⟩ :=
        htopInv F.model Q hQF hQL (S j) r3 hr3_0 ((hS j).2.2.mono hr2_r3) hQgeom
          (fun i l => (hQmap l i).trans hr5_r3) hinv
      let r4 := (r3 + cQ) ^ cQ
      have hr4_ge2 : 2 ≤ r4 := by
        have hr3_ge2 : 2 ≤ r3 := by
          dsimp [r3]
          calc (2 : ℝ) ≤ (3 : ℝ) ^ 1 := by norm_num
            _ ≤ (r2 + 3) ^ 1 := by linarith
            _ ≤ (r2 + 3) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
        dsimp [r4]
        calc (2 : ℝ) ≤ r3 + cQ := by linarith [Nat.cast_nonneg (α := ℝ) cQ]
          _ ≤ (r3 + cQ) ^ 1 := by simp
          _ ≤ (r3 + cQ) ^ cQ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) cQ])
                (by omega : 1 ≤ cQ)
      let M' : NativeCyclicModel k N r4 w :=
        { L := M.L ⧸ F.model.filtration.layerIdeal (k + 1)
          dim := n
          model := Q
          test := S'
          norm := hS'norm.le.trans (hS j).2.1
          complexity := hS'comp
          eval := fun x => by simp only [w, Niltest.evalCyclic, hS'eval] }
      have hr2_r4 : r2 ≤ r4 := by
        have h34 : r3 ≤ r4 := by
          dsimp [r4]
          calc r3 ≤ r3 + cQ := by linarith [Nat.cast_nonneg (α := ℝ) cQ]
            _ = (r3 + cQ) ^ 1 := (pow_one _).symm
            _ ≤ (r3 + cQ) ^ cQ := pow_le_pow_right₀
                  (by linarith [hr3_0, (show (2 : ℝ) ≤ cQ by exact_mod_cast hcQ)])
                  (by omega : 1 ≤ cQ)
        exact hr2_r3.trans h34
      obtain ⟨h, hh, hhcorr⟩ := hih hr4_ge2 f hf w M'
        ((Real.exp_le_exp.mpr (neg_le_neg hr2_r4)).trans (hbig j hj))
      have hr5_le : (r4 + cI) ^ cI ≤ (p + C) ^ C := by
        dsimp only [r4, r3]
        linarith
      refine ⟨h, ?_, (Real.exp_le_exp.mpr (neg_le_neg hr5_le)).trans hhcorr⟩
      rcases hh with hc | ⟨m, hm1, hmk, hnt⟩
      · exact Or.inl hc
      · exact Or.inr ⟨m, hm1, Nat.le_succ_of_le hmk, hnt.mono hr5_le⟩

/-- Cyclic Gowers inverse theorem landing in the step-reduced family of
constants and strictly nonzero-top-frequency vertical niltests. -/
theorem reducedVertical_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ D : ℕ, 2 ≤ D ∧ Inverse s D (reducedVertical s) := by
  obtain ⟨a, ha, hI⟩ := exists_cyclicNativeInverse_positive s hs
  obtain ⟨b, _, hR⟩ := reduce_model_step s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, hD, cap⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hu
  obtain ⟨g, ⟨M⟩, hg⟩ := hI hp f hf hu
  let q := (p + a) ^ a
  have hq2 : 2 ≤ q := by
    dsimp [q]
    have ha1 : 1 ≤ a := by omega
    calc (2 : ℝ) ≤ p + a := by linarith [Nat.cast_nonneg (α := ℝ) a]
      _ = (p + a) ^ 1 := (pow_one _).symm
      _ ≤ (p + a) ^ a := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) ha1
  obtain ⟨h, hh, hhcorr⟩ := hR hq2 f hf g M hg
  have hcost : (q + b) ^ b ≤ (p + D) ^ D := by
    simpa [q, X, Polynomial.eval₂_pow] using cap p (by linarith)
  refine ⟨h, ?_, (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hhcorr⟩
  rcases hh with hc | ⟨m, hm1, hms, hnt⟩
  · exact Or.inl hc
  · exact Or.inr ⟨m, hm1, hms, hnt.mono hcost⟩

end ReciprocalSums.Analysis.CorrelationEstimates
