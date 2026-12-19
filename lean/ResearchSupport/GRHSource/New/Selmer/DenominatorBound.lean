import ResearchSupport.GRHSource.New.Selmer.TrianglePrimes
import ResearchSupport.GRHSource.New.Patching.OnePrimeTie
import ResearchSupport.GRHSource.New.Selmer.HeckeString
import ResearchSupport.GRHSource.New.Selmer.RibetElement
import ResearchSupport.GRHSource.New.Selmer.BaseLevelOfLabel

/-! Denominator of projection to lifts, without the even part. For a twist with short Selmer groups,
the ℓ-adic denominator of the projection to theta lifts, read by pairing integral forms with ones
orthogonal to non-lifts resembling lifts, is bounded by local losses, class number, level and odd
classes, while the even classes, where Vandiver's conjecture lives, cost nothing. Ribet-type bounds,
Taylor–Wiles primes in the residually reducible case and the mass formula case are known. Related
work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2,
2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2, 2026;
Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.

This file: Denominator of projection to theta lifts bounded without the even classes. -/


open Polynomial Fintype Module Filter Isotypic Real LinearMap LevelPlaces.LevelForm Submodule IsApt
  NeZero PadicInt Units
attribute [-simp] map_eq_zero nsmul_eq_mul Pi.smul_apply

private lemma denominatorConductor_le_gapSq {P} (D : Data P) :
    D.cycloConductor ≤ D.h₂ ^ 2 :=
  D.nat_le_of_hasLogBound (e := by
    clear * - D
    try simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
      (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1, D.scale.2.2.2.2])

private lemma denominator_t_le_rt {P} (D : Data P) : D.t ≤ D.r * D.t := by
  have hr : 1 ≤ D.r := Nat.succ_le_of_lt (D.k_pos.trans_le D.k_le_r)
  simpa only [one_mul] using Nat.mul_le_mul_right D.t hr

private lemma denominator_cyclo_add_t_lt_gap {P} (D : Data P) :
    D.cycloConductor + D.t < D.h₂ :=
  D.nat_lt_of_hasLogBound (e := by
    clear * - D
    try simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      ← max_add_add_left, ← max_add_add_right, max_lt_iff, max_self, add_zero, zero_add]
    repeat' apply And.intro
    all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
      (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1, D.scale.2.2.2.2])

private lemma denominator_numInfPlaces_ge_four {P} (D : Data P) : 4 ≤ D.f :=
  D.nat_le_of_hasLogBound (e := by
    clear * - D
    try simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      ← max_add_add_left, ← max_add_add_right, max_lt_iff, max_self, add_zero, zero_add]
    repeat' apply And.intro
    all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
      (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1, D.scale.2.2.2.2])

/-- There are h ≤ v_ℓ(`Data.chosenGroupOrder`), with h = 0 unless ℓ ≤ h₂², and γ in the Galois group
of E such that
cyc(γ)^a − 1 divides ℓ^h in ℤ_ℓ for all 0 < a < t. -/
lemma exists_cycChar_pow_sub_one_dvd {P} (D : Data P) ℓ [ThePrime ℓ] : ∃ h ≤ padicValNat ℓ
  D.chosenGroupOrder, (ℓ ≤ D.h₂ ^ 2 ∨ h = 0) ∧ ∃ γ : AbsGal D, ∀ a ∈ Set.Ioo 0 D.t, (cycChar Ω ℓ γ ^
  a).1 - 1 ∣ ℓ ^ h := if l : D.h₂ ^ 2 < ℓ then IsCyclic.exists_ofOrder_eq_natCard.elim fun b hb ↦
  (exists_inertia_cycChar_eq (valuation_comap_intQpBar_lt_one
  (IsAlgClosed.lift (R := ℚ)).1) (ZMod.val_coe_unit_coprime b).symm).elim fun γ i ↦ ⟨0, bot_le,
  .inr rfl, {γ with commutes' x := D.algebraMap_mem_cycloField x ⟨γ, cycCharMod_of_mem_inertiaGroup
  i.1 ((Nat.coprime_of_lt_prime out ((denominatorConductor_le_gapSq D).trans_lt l) Fact.out).valuation_eq_one
  (valuation_comap_intQpBar_lt_one _))⟩}, fun a h ↦ (IsUnit.of_map toZMod _ (by
    erw [val_pow_eq_pow_val, i.2]
    simpa using pow_ne_one_of_lt_orderOf h.1.ne' (by grind [orderOf_units, Nat.card_units,
      Nat.card_zmod, Nat.le_self_pow]))).dvd⟩ else (exists_chosen_notMem_placesDividing D ℓ).elim
  fun v ⟨i, _, hw, hi⟩ ↦ ⟨_, le_rfl, by lia, (v.isPlaceOver_placeOver.exists_isFrob _).imp
  fun φ hφ a ha ↦ by simpa [hφ.cycChar_eq ℓ (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2
  hw.2), hi, pos, valuation, Nat.padicValNat_def] using
    (g_pow_sub_one_dvd_chosenGroupOrder D (i := i) (d := a) ⟨ha.1,
      ha.2.le.trans (denominator_t_le_rt D)⟩).natCast.trans (unitCoeff_spec (p := ℓ) out).dvd⟩

private lemma denominatorRegular {ℓ} [ThePrime ℓ] {G I : Type} [Group G] [Finite I]
    {n : Type} [Fintype n] (γ a : G) (y : intQpBar ℓ)
    (A : I → G → Matrix n n (PadicAlgCl ℓ))
    (hA : ∀ i, ¬ ∀ g, (A i g).charpoly.IsRoot 1) (j : ℕ) (t : Set I) :
    ∃ θ : G →₀ ℕ, ∀ x ∈ t, ((ribetNormaliser γ a y (ℓ ^ j) θ).linearCombination
      (intQpBar ℓ) fun g ↦ A x g - 1).det ≠ 0 := by
  classical
  exact t.toFinite.induction_on _
    (by simp) @fun a _ _ f ⟨θ, h⟩ ↦ (not_forall.1 (hA a)).elim fun g k ↦ ((f.insert _).eventually_all.2
    fun z m ↦ ((mul_right_injective₀ (neg_ne_zero.2 (ne (ℓ ^ j : PadicAlgCl ℓ)))).comp
    Nat.cast_injective).tendsto_cofinite.eventually (eventually_cofinite_not_isRoot (mt Polynomial.ext_iff.1
    fun e ↦ m.elim (k <| ((Matrix.eval_charpoly ..).trans (coeff_det_X_add_C_card ..).symm).trans <|
    · ▸ e _) (h z · (coeff_det_X_add_C_zero (_ - A z g) _ ▸ e 0))))).exists.imp' (θ + .single g
    ·) (by simp_rw [IsRoot.def, eval_det]; intro; convert id
           simp [ribetNormaliser, X_mul,
             ← Matrix.smul_eq_mul_diagonal, -Finsupp.smul_single]; module)

private lemma denominatorPoly {ℓ} [ThePrime ℓ] {I : Type} [Finite I]
    (a : I → PadicAlgCl ℓ) (ha : ∀ x, a x ≠ 0) :
    ∃ p : (intQpBar ℓ)[X], p.coeff 0 ≠ 0 ∧ aeval a p = 0 := by
  have halg : IsAlgebraic (intQpBar ℓ) a :=
    (IsFractionRing.isAlgebraic_iff (intQpBar ℓ) (PadicAlgCl ℓ) (I → PadicAlgCl ℓ)).2 (.of_finite ..)
  have hunit : IsUnit a := Pi.isUnit_iff.2 (fun x ↦ (ha x).isUnit)
  exact halg.exists_coeff_ne_zero_and_aeval_eq_zero hunit.mem_nonZeroDivisors

private lemma denominatorScalarNeighborhood {P} {D : Data P} {ℓ} [ThePrime ℓ]
    {r : Type} [Fintype r] (R : GalRep ℓ D.E r)
    (ψ : AbsGal D →* PadicAlgCl ℓ) (hR : Continuous (fun g ↦ (R g).1))
    (hψ : Continuous ψ) (γ : AbsGal D) (y : PadicAlgCl ℓ)
    (hRγ : (R γ).1 = y • 1) (hψγ : ψ γ = 1) (ν : ℕ) (g : AbsGal D)
    (hy : ∀ j ∈ Set.Icc 1 (4 * Fintype.card r + 2), ‖(y ^ ℓ ^ ν) ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ᶠ φ in nhds ((γ ^ i) ^ ℓ ^ ν * g), 1 ≤ ‖(ψ φ • (R φ).1).charpoly.eval 1‖ := by
  refine exists_eventually_no_eigenvalue_one
    (T := fun φ ↦ ψ φ • (R φ).1) (hψ.smul hR) (fun i : ℕ ↦ (γ ^ i) ^ ℓ ^ ν * g)
    (y := y ^ ℓ ^ ν) (A := ψ g • (R g).1) ?_ hy
  intro i
  simp [hψγ, hRγ, _root_.smul_pow, smul_comm (ψ g), pow_right_comm y] <;> rfl

private lemma denominatorHeckeKer {ℓ} [ThePrime ℓ] [PadicIso ℓ]
    {P} {D : Data P} {r n : Type} [Fintype r] [Fintype n] [Nonempty n]
    {O : AuxPair D.E r n} {x : Isotypic (stdSpace D.E n) (O.κ, O.detExp)} {v : O.FormV}
    (a : v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0)
    (h : ∀ g, (normalisedRep O x.galRep g).1.charpoly.IsRoot 1)
    {w : FinPlace D.E} (hv : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    (hℓ : ↑ℓ ∉ w.1)
    (he : v.toSmoothForm ∈ eigenformsAt (stdSpace D.E n) (O.κ, O.detExp) w
      (x.heckeEigenvalues w)) : v ∈ (O.heckePolyOnForms hv hS (O.testValue w)).ker := by
  choose z t e u using hasHeckePolyAt_of_mem_eigenformsAt he hv
  let X : ℂ := O.a.frobValue r w * w.q ^ (O.rankDiff - 1)
  have hq : (w.q : ℂ) ≠ 0 := by exact_mod_cast w.q_bounds.2.1
  have hq' : 0 < (w.q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero w.q_bounds.2.1
  have hs : (Real.sqrt (w.q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos.2 hq').ne')
  have hx : X ≠ 0 := by
    dsimp only [X, AutChar.frobValue, HeckeChar.atUnif]
    exact mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) (pow_ne_zero _ hs)) (pow_ne_zero _ hq)
  have hr₀ := isRoot_hecke_string (i := O.rankDiff - 1) a.1 a.2 h hℓ ⟨z, t, e, u⟩
    (Nat.sub_lt (Nat.sub_pos_of_lt O.rank_lt) Nat.zero_lt_one)
  have hr : (heckePoly w.q (Fintype.card n) t).eval X = 0 := by
    simpa only [Polynomial.IsRoot, e, X] using hr₀
  rw [eval_heckePoly (n := n) w t hx] at hr
  have hval : heckePolyEval n w t X⁻¹ = 0 := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx)
  rw [LinearMap.mem_ker, O.heckePolyOnForms_eq_smul _ _ (isSphericalWith_of_heckeSplit z u)]
  change heckePolyEval n w t X⁻¹ • v = 0
  rw [hval, zero_smul]

private lemma denominatorNonzeroIsotypic {P} {D : Data P} {r n : Type}
    [Fintype r] [Fintype n] {O : AuxPair D.E r n}
    (T : Module.End ℂ O.FormV) (v : O.FormV) (hv : T v ≠ 0)
    (hInv : ∀ w hw hS X,
      span ℂ {v} ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule) :
    ∃ x : Isotypic (stdSpace D.E n) (O.κ, O.detExp),
      v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0 := by
  by_contra H
  refine hv ((LinearMap.mem_ker (f := T)).1 ?_)
  exact le_of_isotypic_mem hInv (by simpa [mem_span_singleton] using fun x _ m a b ↦
    (H ⟨x, (smul_mem_iff _ a).1 m, b⟩).elim) (mem_span_singleton_self v)

private lemma denominatorCoeffNorm {P} {D : Data P} {ℓ} [ThePrime ℓ]
    {n : Type} [Fintype n] (R : GalRep ℓ D.E n) (hR : Continuous R)
    (g : AbsGal D) (i : ℕ) : ‖(R g).1.charpoly.coeff i‖ ≤ 1 := by
  simp [(eventually_exists_isLatticeIn (r := R) hR).exists.choose_spec.choose_spec.charpoly_eq_map]

private lemma denominatorCharpolySum {P} {D : Data P} {ℓ} [ThePrime ℓ]
    {n r : Type} [Fintype n] [Fintype r] (N : GalRep ℓ D.E n) (R : GalRep ℓ D.E r)
    (ψ χ : AbsGal D →* PadicAlgCl ℓ) (t : ℕ)
    (h : ∀ g, (N g).1.trace = ψ g * (R g).1.trace + ∑ e ∈ Finset.range t, χ g ^ e)
    (g : AbsGal D) : (N g).1.charpoly =
      (ψ g • (R g).1).charpoly * ∏ e ∈ Finset.range t, (X - C (χ g ^ e)) := by
  refine charpoly_eq_mul_of_trace_pow_add (N g).1 (Finset.range t) (fun e ↦ χ g ^ e) ?_
  intro d
  simpa [_root_.smul_pow, pow_right_comm] using h (g ^ d)

private lemma denominatorSubalgebraClose {ℓ} [ThePrime ℓ] [PadicIso ℓ] {I : Type}
    (S : Subalgebra EllAdicIntegers (I → PadicAlgCl ℓ)) (x y : I)
    (hc : ∀ u : S, u.1 x = 0 → ‖u.1 y‖ < 1) (f : I → PadicAlgCl ℓ)
    (hf : f ∈ S) (h0 : ‖f x‖ ≤ 1) : ‖f x - f y‖ < 1 := by
  let t : EllAdicIntegers := ⟨f x, h0⟩
  let u : S := ⟨algebraMap EllAdicIntegers (I → PadicAlgCl ℓ) t - f,
    sub_mem (algebraMap_mem S t) hf⟩
  have hu : u.1 x = 0 := sub_self _
  exact hc u hu

private lemma denominatorFrobeniusWindow {P} {D : Data P} {ℓ} [ThePrime ℓ]
    (γ : AbsGal D) (hγ : cycChar Ω ℓ γ = 1)
    {W : Set (FrobeniusDatum D.E)} (hW : W ∈ mostFrobenii D.E)
    {p : AbsGal D → Prop}
    (hp : ∀ (ν : ℕ) (g : AbsGal D), ∃ i : ℕ,
      ∀ᶠ φ in nhds ((γ ^ i) ^ ℓ ^ ν * g), p φ) :
    ∀ (ν : ℕ) (g : AbsGal D), ∃ δ, cycChar Ω ℓ δ = 1 ∧
      {w | w ∈ W ∧ p w.frob} ∈ mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g) := by
  intro ν g
  obtain ⟨i, hi⟩ := hp ν g
  exact ⟨γ ^ i, by simp [hγ], inter_mem_inf hW (preimage_mem_comap hi)⟩

private lemma denominatorTupleSupport {P} {D : Data P} {r n : Type}
    [Fintype r] [Fintype n] {O : AuxPair D.E r n}
    {c b : ∀ i, (ResField (O.chosenPlace i))[X]} {v : O.FormV}
    (hm : v ∈ (tupleProj O b).range) (hn : tupleProj O c v ≠ 0) :
    v ∈ (tupleProj O c).range := by
  have h : c = b := by_contra (hn <| tupleProj_eq_self_of_mem_range hm ▸
    by simp [← End.mul_apply, ← map_mul, tupleIdem_orthogonal.ortho ·])
  exact h ▸ hm

private lemma denominatorGhostLe {P} {D : Data P} {r n : Type}
    [Fintype r] [Fintype n] {O : AuxPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i, (ResField (O.chosenPlace i))[X]} (hc : IsApt O c ϑ)
    {Z : Submodule ℂ O.FormV}
    (hT : ∀ w hw hS X, Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    {w : FinPlace D.E} (hv : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    {N : Submodule ℂ O.FormV}
    (hker : ∀ (x : Isotypic (stdSpace D.E n) (O.κ, O.detExp)) (v : O.FormV),
      v ∈ (tupleProj O c).range ⊓ Zᗮ → v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0 →
        v ∉ N → v ∈ (O.heckePolyOnForms hv hS (O.testValue w)).ker) :
    let U := (tupleProj O c).range ⊓ Zᗮ
    U ⊓ (U ⊓ (O.heckePolyOnForms hv hS (O.testValue w)).ker)ᗮ ≤ N := by
  dsimp only
  refine le_of_isotypic_mem (Z :=
    (tupleProj O c).range ⊓ Zᗮ ⊓
      (((tupleProj O c).range ⊓ Zᗮ) ⊓ (O.heckePolyOnForms hv hS (O.testValue w)).ker)ᗮ) ?_ ?_
  · iterate 2 intros; apply_rules only [Sublattice.inf_mem, orthogonal_mem_invtSubmodule_hecke,
      IsApt.range_tupleProj_mem_invtSubmodule, hT]
    intro
    simp +contextual [O.heckePolyOnForms_comm hv]
  · intro x v r a
    by_contra H
    exact inner_self_ne_zero.2 (ne_zero_of_map a.2) (r.2 v ⟨r.1, hker x v r.1 a H⟩)

/-- Let Q be auxiliary, the avatar ψ of ϑ⁻¹ anticyclotomic, Σ_Q v(ψ(γ) − 1) ≤ cr for tame generators
γ, β = `rowBudget`. A cut spanned by lifts whose rows T have Sel_M(Tψ) of length ≤ (10fr + 1)cr,
M = ⌊D.r·β⌋ + 1, has denominator ≤ rβ log ℓ.

Denominator of projection to lifts, without the even part. -/
theorem denominatorLe_rowBudget {P} {D : Data P} {ℓ} [ThePrime ℓ] (ι : PadicIso ℓ) (ϑ :
  D.Twist) (hq : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (crudeUnit ℓ D)) {r n} [Fintype r]
  [Fintype n] {O : AuxPair _ r n} {E Z} (hw : Z ≤ span ℂ {y ∈ Z | (∃ c, y ∈ (tupleProj O c).range ∧
  IsApt O c ϑ ∧ (tupleProj O c).range ≤ range (O.groupAlgAction E)) ∧ ∃ z, O.Lifts y z ∧ ∃ R, ∃ V :
  AuxPair _ r n, HasRow V z R ∧ O.μ = V.μ * ϑ.toAutChar ∧ ∃ γ s, SelmerLengthLe ϑ.invAvatar R ϑ.Q
  (⌊D.r * rowBudget D ℓ⌋₊ + 1) γ s}) : DenominatorLe ιℓ O E Z (rowBudget D ℓ * log ℓ) := by
  let A : Set O.FormV := {y ∈ Z | (∃ c, y ∈ (tupleProj O c).range ∧
    IsApt O c ϑ ∧ (tupleProj O c).range ≤ range (O.groupAlgAction E)) ∧ ∃ z, O.Lifts y z ∧
    ∃ R, ∃ V : AuxPair _ r n, HasRow V z R ∧ O.μ = V.μ * ϑ.toAutChar ∧ ∃ γ s,
      SelmerLengthLe ϑ.invAvatar R ϑ.Q (⌊D.r * rowBudget D ℓ⌋₊ + 1) γ s}
  have hZ : span ℂ A = Z := span_eq_of_le Z (fun _ hy ↦ hy.1) hw
  intro d hd
  subst d
  intro Ξ Ξ' hl hΞ
  refine norm_gram_det_le_of_operators (x := fun b ↦ Z.starProjection (Ξ' b))
    (γ := (Fintype.card r : ℝ) * (rowBudget D ℓ * Real.log ℓ))
    hZ toSmoothForm (innerₛₗ ℂ ∘ Ξ) (by simp) (D.chosenGroupOrder ^ 3) ?_
  intro _ m₀ o
  have T {S} (k : S ⊆ A) w h s X : span ℂ S ∈ (O.heckePolyOnForms h s X).invtSubmodule :=
    span_le.2 fun y m ↦ (O.heckePolyOnForms_eq_smul h s ((k m).2.2.choose_spec.1 w h s)
    X).symm.subst (smul_mem _ _ (subset_span m))
  have hT := hZ ▸ T le_rfl
  let N (x : Isotypic (stdSpace _ n) (O.κ, O.detExp)) := normalisedRep O x.galRep
  let 𝓧 (x : Isotypic ..) := ∃ v ∈ A, v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0
  choose c m₁ hc le using m₀.2.1
  -- a lift has another label, or it has the label `c` and lies in an isotypic space
  have z {v : O.FormV} (m : v ∈ A) : tupleProj O c v = 0 ∨
      v ∈ (tupleProj O c).range ∧ ∃ x : Isotypic (stdSpace D.E n) (O.κ, O.detExp),
        v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0 := by
    refine or_iff_not_imp_left.2 fun h ↦ ⟨?_, ?_⟩
    · obtain ⟨b, hb⟩ := m.2.1
      exact denominatorTupleSupport hb.1 h
    · exact denominatorNonzeroIsotypic (tupleProj O c) v h (T (by simpa))
  choose x₀ m₂ using ((z m₀).resolve_left ((tupleProj_eq_self_of_mem_range m₁).trans_ne o)).2
  have h𝓧 : 𝓧 x₀ := ⟨_, m₀, m₂⟩
  have := card_pos_iff.1 O.rank_lt.pos
  choose! _ R hR hL γ₀ y₀ hS₀ using fun {x} (m : 𝓧 x) ↦ (m.elim fun _ k ↦ k.1.2.2.elim fun _ L ↦
    L.2.elim fun R V ↦ V.elim fun _ e ↦ e.1.1.imp fun _ r ↦ ⟨R, r, e.1.2 e.2.1 L.1 (k.2.elim
    isEigenform) (k.2.elim attached_galRep), e.2.2⟩ : ∃ τ R, IsRow D O.rankDiff τ R ∧ _ ∧ _)
  choose γ hγ y h₀ hy using (hR h𝓧).exists_scalar_inertia
  choose _ B sp j co using exists_baseLevel hc hq.1
  have cp (x : B.Eigensystem ![]) g i : ‖(N x g).1.charpoly.coeff i‖ ≤ 1 :=
    denominatorCoeffNorm (N x) (co _ _ (by simp) _ x.2).1.continuous g i
  choose h hh hℓ g₁ hC using exists_cycChar_pow_sub_one_dvd D ℓ
  -- a generic normaliser is regular on the finitely many `N x` that have a regular `N x g - 1`
  let s := {x : B.Eigensystem ![] | ∀ g, (N x g).1.charpoly.IsRoot 1}
  have W := denominatorRegular (ℓ := ℓ) (@γ₀ x₀) g₁⁻¹ (@y₀ x₀)
    (fun (x : ↥sᶜ) g ↦ (N x g).1) (fun x ↦ x.2)
  let m₀ : ℕ := ⌊D.r * rowBudget D ℓ⌋₊ + 1
  let kNorm : ℕ := m₀ + D.h₂ * h
  choose θ z' hθ hz' using (W kNorm .univ).imp fun θ h ↦
    denominatorPoly (ℓ := ℓ) _ (fun x : ↥sᶜ ↦ h x ⟨⟩)
  rw [aeval_pi_apply, funext_iff] at hz'
  have hψγ : (ϑ.invAvatar : AbsGal D →* PadicAlgCl ℓ) γ = 1 :=
    hq.2.1.eq_one_of_mem_inertiaAbove γ (hγ.imp (by clear * - hq; grind [IsAuxTwist]))
  let I := {x : B.Eigensystem ![] // (∀ g k,
    ‖((N x g).1.charpoly.coeff - (N x₀ g).1.charpoly.coeff) k‖ < 1) ∧ x ∈ s}
  have hFrob := (eventually_mostFrobenii ((eventually_notMem_star_notMem ℓ (badPlaces D ℓ)).and
    (B.eventually_isOffLevel (L := ![])))).and <| .all fun x : I ↦ x.1.2.elim fun f m ↦
    eventually_heckePoly_eq_string_mul (x := x.1.1) m.1.1 m.2 x.2.2 (cp _)
  have hWin ν g := denominatorScalarNeighborhood
    (@R x₀) ϑ.invAvatar (continuous_val.comp (hR h𝓧).continuous)
    hq.2.1.isLocallyConstant.continuous γ y h₀ hψγ ν g (hy ν)
  have hγ₁ : cycChar Ω ℓ γ = 1 :=
    cycChar_eq_one_of_mem_inertiaAbove (hγ.imp fun _ ↦ .imp_left (·.2))
  have hTriangle := denominatorFrobeniusWindow γ hγ₁ hFrob hWin
  choose J _ _ ty hP using exists_isPrimeTriangle O.rankDiff D.algebraMap_mem_cycloField
    (lt_of_le_of_lt (Nat.add_le_add_left hc.rank_le.2 D.cycloConductor)
      (denominator_cyclo_add_t_lt_gap D)) (by grw [hc.rank_le.2]; exact hC) hℓ
    (denominator_numInfPlaces_ge_four D) hTriangle
  -- `ν` beats the constant that `exists_diagOp_mem_ellIntegralForms` names below
  choose! ν hν using @ENNReal.exists_nat_gt _
  have w (a : EllAdicIntegers) : a.1 = algebraMap _ _ a := rfl
  choose Q tri q s₅ using hP _ ν.succ_pos
  let a := ((coeHom _).comp (chiOneInv O)).codRestrict (intQpBar ℓ) (norm_eq_one_of_continuous (by
    fun_prop) · |>.le)
  have hpoly (g : AbsGal D) := denominatorCharpolySum (N x₀) (@R x₀)
    ϑ.invAvatar (cycInv ℓ D.E (PadicAlgCl ℓ)) O.rankDiff (hL h𝓧) g
  choose e s he using fun k x ↦
    (q k).2 x _ (s₅ k) (congr(‖_ - ($(hpoly (Q.frobData k).frob)).coeff _‖).ge.trans_lt <| x.2.1 _ ·)
  let ξ {J L x v} m (a : _ ∧ _) : B.Eigensystem (J := J) L := ⟨x, _,
    ⟨a.1, B.formsOfLevel_base_le _ (sp v m)⟩, a.2⟩
  let 𝓧Q : Set (B.Eigensystem Q.w) := {x | 𝓧 x.1}
  let piQ : 𝓧Q := ⟨ξ m₁ m₂, h𝓧⟩
  let bQ (x : B.Eigensystem Q.w) : PadicAlgCl ℓ :=
    ((ribetNormaliser (@γ₀ x₀) g₁⁻¹ (@y₀ x₀) (ℓ ^ kNorm) θ).linearCombination
      (intQpBar ℓ) fun g ↦ (N x.1 g).1 - 1).det
  let eQ (k : J) : EllAdicIntegers[X] := ∏ x : I, e k x
  have hN (x : Isotypic (stdSpace D.E n) (O.κ, O.detExp)) (g : AbsGal D) :
      (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).1 := rfl
  have hA (k : J) : a (Q.frobData k).isPlaceOver.tameGenerator = 1 :=
    Subtype.ext ((chiOneInv_spec (Q.frobData k).isPlaceOver (tri.isNewPlaces k).1 0
      (inv_mem (Q.frobData k).isPlaceOver.tameGenerator.2)).trans (pow_zero _))
  have hEval (k : J) : (eQ k).eval 1 = 1 :=
    (eval_prod ..).trans (Finset.prod_eq_one fun i _ ↦ he k i)
  have hString (k : J) (x : B.Eigensystem Q.w) (m : x.1 ∈ B.Eigensystem ![])
      (h₀ : aeval (bQ x) z' ≠ 0)
      (h₁ : ∀ u : B.heckeAlgebra Q.w, u.1 x = 0 → ‖u.1 piQ.1‖ < 1) :
      HasRootString (x.1.heckePolyAt (Q.w k)) ((eQ k).map (algebraMap EllAdicIntegers ℂ))
        (Q.w k).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData k).frob))⁻¹ O.rankDiff := by
    let x' : I := ⟨⟨x.1, m⟩, fun g i ↦
      denominatorSubalgebraClose (B.heckeAlgebra Q.w) x piQ.1 h₁
        (fun y ↦ (N y g).1.charpoly.coeff i)
        (B.charpoly_mem_heckeAlgebra (a := a) hN g i) (cp ⟨x.1, m⟩ g i),
      by_contra (h₀ <| hz' ⟨_, ·⟩)⟩
    have hdvd : (e k x').map (algebraMap EllAdicIntegers ℂ) ∣
        (eQ k).map (algebraMap EllAdicIntegers ℂ) :=
      Polynomial.map_dvd _ (Finset.univ.dvd_prod_of_mem _ (Finset.mem_univ x'))
    exact (s k x').imp fun _ ↦ .imp_right (·.trans hdvd)
  have diag := B.exists_diagOp_mem_ellIntegralForms Q (q · |>.1.2) (a := a) (N := N)
    (m := (D.chosenGroupOrder : PadicAlgCl ℓ) ^ 3)
    (γ := ((Fintype.card r : NNReal) * rowBudget D ℓ : NNReal)) hN hA bQ z' 𝓧Q piQ eQ hc.odd.2.pos.ne'
  obtain ⟨s, h⟩ := diag hString
    (dvd_iff_ellVal_le.2 <|
      (hν (by simp [ellVal, ne, w, map_ofNat]; exact (hθ <| Subtype.ext ·))).le.trans <| by simp [w])
    (fun S _ hS ↦ ribet_columns hc hq hh tri S (co _ _ (q · |>.1.1.1) _ ·.2)
      (m₀ := m₀) .refl (fun x ↦ ⟨hR x.2, hS₀ x.2⟩) (hL ·.2) hS hEval piQ θ)
  let' E s := B.diagOp (L := Q.w) s ∘ₗ toSmoothForm
  have key s {y v} m a : (E s ∘ₗ tupleProj O c) v = _ := congr(E
    s $(IsApt.tupleProj_eq_self_of_mem_range m)).trans (B.diagOp_apply s (@ξ _ _ y v m a) a.1)
  refine ⟨_, fun v m ↦ (z m).elim (⟨0, by simp [·]⟩) fun k ↦ ⟨_, key _ k.1 k.2.choose_spec⟩,
    fun l e ↦ smul_left_injective ℂ m₂.2 (key s m₁ m₂ ▸ e) ▸ ?_, fun a b w m e ↦ ?_⟩
  convert ellVal_le_iff.1 h.1 using 1 <;> simp [rpow_def_of_pos, pos] <;> ring
  have : _ • _ • w.toSmoothForm ∈ BaseLevel.ellIntegralForms := e ▸ h.2 _ (sp _ ⟨_, rfl⟩) _ (j _
    fun _ h ↦ by simpa using! (weylGauge_le_one_iff (ι := _) _ h).1 ((hΞ b).1 _)) _ (sp _ ⟨_, rfl⟩)
    (fun s k ↦ (hw.trans (sInf_le fun v m ↦ (z m).elim (by simp [·]) fun r ↦ r.2.elim fun _ a ↦ by
    simpa [k (ξ r.1 a) ⟨v, m, a⟩] using key s r.1 a) : _ ≤ (E s ∘ₗ _).ker) (by simp))
    fun s k ↦ (E s ∘ₗ _).sub_mem_ker_iff.1 (show tupleProj O c (Ξ' b - Z.starProjection (Ξ' b)) ∈ (E s).ker by
    -- a weak lift that is orthogonal to the cut and to the impostors at `w` is an impostor
    choose w ok hv hS using ((B.eventually_isOffLevel (L := ![])).and_frequently
      (frequently_isSplit_notMem_places O)).exists
    refine denominatorGhostLe hc hT hv hS (N := (E s).ker) (fun x v r a H ↦ ?_) ⟨⟨⟨_, rfl⟩,
      isSymmetric_tupleProj.orthogonalComplement_mem_invtSubmodule (hw.trans (sInf_le fun v m ↦
      (z m).elim (by simp [·]) (by simp [tupleProj_eq_self_of_mem_range ·.1, m.1])))
      (Submodule.sub_starProjection_mem_orthogonal (K := Z) (Ξ' b))⟩,
      fun _ a ↦ by rw [← isSymmetric_tupleProj, tupleProj_eq_self_of_mem_range a.1.1,
      sub_mem ((hΞ b).2 _ _ _) (orthogonal_le inf_le_right (by simp)) _ ⟨⟨le a.1.1, a.2⟩, a.1.2⟩]⟩
    let y {J L} := @ξ J L x v r.1 a
    exact denominatorHeckeKer (x := x) (v := v) a
      (by_contra fun h ↦ H <| by simp [E, B.diagOp_apply s y a.1,
        k y (hz' ⟨y, h⟩)]) hv hS ok.2.2.1 (ok.2.2.2 _ y.2 ⟨a.1, sp _ r.1⟩))
  simpa [nsmul_eq_mul, ← PadicComplex.norm_extends ℓ D.chosenGroupOrder, inner_smul_right_eq_smul,
    field] using (Ξ a).norm_inner_le_one (D.chosenGroupOrder • D.chosenGroupOrder • w) ⟨(algebraMap
    ..).comp ιℓ.toRingHom⟩ (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_Kf) (hl a _)
    (weylGauge_le_one_of_integralAbove (ι := _) _ (by simpa using! this · ·))

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
