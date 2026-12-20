import ResearchSupport.GRHSource.New.Seesaw.MovedVacuumComb
import ResearchSupport.GRHSource.New.Forms.AuxiliaryPair
import ResearchSupport.GRHSource.New.Exchange.CrudeModularData

/-! Crude denominators and conjugate bounds for theta jets. For theta kernels between definite
unitary groups given by jets of finite sums of translates of the standard theta function, one
non-zero constant makes the values integral away from the denominators of the data and all
conjugates obey a Cauchy-type bound, and this bounds lifts, crude rows and test forms. Algebraicity
and integrality of jets of CM theta functions are known, and the crude clearing of denominators with
a Cauchy bound on conjugates is a standard computation, up to the explicit constants. Related work:
Bannai–Kobayashi, Algebraic theta functions and Eisenstein–Kronecker numbers, 2010; Kings–Sprang,
Eisenstein–Kronecker classes and integrality of critical values, 2019; Katz, p-adic L-functions for
CM fields, 1978.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Cauchy-type bounds for all conjugates of theta jets and Schur jets. Regular parameters
come from weights; bounds for rows and boxes. Integrality and conjugate bounds for theta kernels of
definite pairs; rational automorphy law. Point forms with prescribed residue datum: pairing, and
theta descent as a kernel. Kernel as a vector, the free level, and one class sum at that level. -/
seal Finset.univ Finset.sum Finset.prod

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space

variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)

/-- If at every τ in Φ one has |n| ≤ |n'| and κ_τ(h) = 0 for |n| < h < |n'|, then ∑_τ
∑_{0≤i<|n|} ∑_{i<h<|n'|} κ_τ(h) equals the number of boxes ∑_τ ∑_{h<|n'|} h·κ_τ(h). -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ} [Fintype n] [Fintype n'] [Fintype Φ] {κ} (h :
  FitsRanks n n' κ) : ∑ x :
  Φ × Fin (card n), diagramWeight (rankAt n') κ (x.1, x.2) = boxes κ (card n') := by
  simp [sum_prod_type, diagramWeight_apply]; congr!; rw [sum_comm' (s' := ({i | ↑i < ·}))]
  congr!; simp [Fin.card_filter_val_lt]; repeat grind

lemma Parameters.exists_algEquiv_norm_eq (σ : ℂ ≃+* ℂ) : ∃ σ' : Gal(ℂ/P.K), ∀ z, ‖σ z‖ = ‖σ' z‖ :=
  (mk_eq_iff.1 (by
  subsingleton) : .domRestrict σ P.K = _ ∨ _).elim (⟨.ofRingEquiv <| RingHom.congr_fun ·, by tauto⟩)
  (⟨{ σ.trans starRingAut with commutes' := RingHom.congr_fun · }, by simp⟩)

private lemma Parameters.norm_jet_scalar_fixed {s n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
  [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (H :
  IsAdmissibleComb (finHeisOp _ · (intVacuum _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ} {c}
  g h : let u := log (‖σ c‖ ^ 2 / P.bigOmega s)
  let M L w := B * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)
  let F := jetSeries _ (c * P.jetScale s)
    (pairWeil (stdSpace (P.E s) n) (stdSpace _ n') a b ((1, g), 1, h) f)
  (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R → ‖σ (eval z Q)‖
    ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) := by
  obtain ⟨⟨r, hr, ⟨⟩⟩, υ, hA⟩ := H, P.exists_algEquiv_norm_eq σ
  intro u M F
  simp_intro Q L w A hY H [F, M, ↓hA, -card_prod, Finsupp.sum, ω_ϱ, mulVec_finVec, finHeisOp, smul_smul,
    ↓pairWeil_apply, AutChar.HasWeight.norm_map_eq_one, _root_.funext_iff]
  choose t _ _ Λ _ _ l₁ _ l₃ _ using
    exists_semilinear_isJetConjugate ((stdSpace (P.E s) n).hom (stdSpace _ n')) disjoint_bot_left υ
  grw [← hr.3 ⟨⟩ υ, Finsupp.sum, sum_mul, sum_mul, norm_sum_le, add_right_comm]; gcongr
  erw [G.onHom_fin, norm_mul, (?_ : Q.bind₁ _ = bind₁ _ (Q.aeval (c • X))),
    ← jet_jetSeries_eq_theta, map_jet
    υ.toRingHom, l₁, jet_rename (Equiv.prodCongr _ 1).toEmbedding ((renameEquiv ..).right_inv _),
    jet_jetSeries_eq_theta, theta_integrated, integral_smul_measure]
  simp only [exp_add, exp_nat_mul]
  grw [norm_smul, norm_integral_le_of_norm_le
    (.const_mul (.of_integral_ne_zero ((HasGaussianIntegral.integral_exp_eq (t :=
    (2 * L + 2)⁻¹) (by bound)).trans_ne (by positivity)))
      (A * exp (P.c * ((P.N₁ s : ℝ) * (Fintype.card (n' × n) : ℝ) + 1) ^ 2 + w)))
      (.of_forall fun y ↦ ?_)]
  simp (disch := positivity) [↓HasGaussianIntegral.integral_exp_eq, -card_prod, mul_pow,
    field, stdLattice.semichar, ↓integral_const_mul, exp_log]
  try solve | simp only [Real.exp_add, mul_assoc, le_refl]
  grw [polyVector_apply, norm_mul₃_le, l₃, (H (c • υ.symm ∘ (t • star y) ∘ (placePerm ..).prodCongr
    1) ((∑ i, ‖y i‖ ^ 2) / (2 * L + 2)) (by grw [← le_exp_log]; simp [mul_pow, ← mul_sum, field, *,
    -Equiv.prodCongr_apply, Equiv.sum_comp _ (‖y ·‖ ^ 2)])).trans_eq' (congrArg _ ?_)]
  simp [realVac, star_dot_self_eq_sum, mul_assoc, sq, ← exp_add]; congr! 2; field
  any_goals rw [Q.as_sum]; simp [monomial_eq, ← C_mul', mul_assoc, holCoord_eq]
  repeat apply_rules [rho_finVec_mem_finitePart, omega_mem_finitePart, Submodule.smul_mem,
    vacElem_mem_finitePart]

private lemma sqrt_weighted_factorial_majorant {ι : Type} [Fintype ι]
    (N : ℕ) (ρ : ι → ℕ → NNReal) (d : ι → ℕ → ℕ) (L : ℕ+) (u R : ℝ)
    (mass : (∑ t, ∑ j ∈ Finset.range N, (ρ t j : ℝ)) ≤
      Real.exp u * (2 * (L : ℝ) + 2) * R) :
    Real.sqrt (∏ t, ∏ j ∈ Finset.range N, (ρ t j : ℝ) ^ d t j) ≤
      Real.exp ((∑ t, ∑ j ∈ Finset.range N,
        ((d t j : ℝ) / (L : ℝ) + Real.log (d t j).factorial + (d t j : ℝ) * u)) / 2 +
        (L : ℝ) * R) := by
  let v : ℝ := u + (L : ℝ)⁻¹
  let a (t : ι) (j : ℕ) := (d t j : ℝ) / (L : ℝ) +
    Real.log (d t j).factorial + (d t j : ℝ) * u
  let w (t : ι) (j : ℕ) := Real.log (d t j).factorial + (d t j : ℝ) * v +
    (ρ t j : ℝ) / Real.exp v
  have hL : 0 < (L : ℝ) := by positivity
  have hR : 0 ≤ R := by
    have hs0 : 0 ≤ ∑ t, ∑ j ∈ Finset.range N, (ρ t j : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h0 : 0 ≤ Real.exp u * (2 * (L : ℝ) + 2) * R := hs0.trans mass
    by_contra! hneg
    have hpos : 0 < Real.exp u * (2 * (L : ℝ) + 2) := mul_pos (Real.exp_pos _) (by positivity)
    exact (not_lt_of_ge h0) (mul_neg_of_pos_of_neg hpos hneg)
  have hs : (∑ t, ∑ j ∈ Finset.range N, (ρ t j : ℝ) / Real.exp v) ≤
      2 * (L : ℝ) * R := by
    simp_rw [← Finset.sum_div]
    calc
      _ ≤ (Real.exp u * (2 * (L : ℝ) + 2) * R) / Real.exp v :=
        div_le_div_of_nonneg_right mass (Real.exp_pos _).le
      _ = (2 * (L : ℝ) + 2) * R / Real.exp ((L : ℝ)⁻¹) := by
        dsimp [v]
        rw [Real.exp_add]
        field_simp [Real.exp_ne_zero] <;> ring
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).2 <| calc
        _ = (2 * (L : ℝ) * R) * ((L : ℝ)⁻¹ + 1) := by
          field_simp [hL.ne'] <;> ring
        _ ≤ (2 * (L : ℝ) * R) * Real.exp ((L : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hw (t : ι) (j : ℕ) : w t j = a t j + (ρ t j : ℝ) / Real.exp v := by
    dsimp [w, a, v]
    simp only [div_eq_mul_inv]
    ring
  have hprod : (∏ t, ∏ j ∈ Finset.range N, (ρ t j : ℝ) ^ d t j) ≤
      ∏ t, ∏ j ∈ Finset.range N, Real.exp (w t j) := by
    apply Finset.prod_le_prod₀
    · intro t ht
      exact Finset.prod_nonneg fun j hj ↦ by positivity
    · intro t ht
      exact Finset.prod_le_prod₀ (fun j hj ↦ by positivity)
        (fun j hj ↦ pow_le_exp_log_factorial_add (d t j) (ρ t j) v)
  calc
    _ ≤ Real.sqrt (∏ t, ∏ j ∈ Finset.range N, Real.exp (w t j)) :=
      Real.sqrt_le_sqrt hprod
    _ = Real.exp ((∑ t, ∑ j ∈ Finset.range N, w t j) / 2) := by
      rw [Real.exp_half]
      simp only [← Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr <| by
      have hsumw : (∑ t, ∑ j ∈ Finset.range N, w t j) =
          (∑ t, ∑ j ∈ Finset.range N, a t j) +
          (∑ t, ∑ j ∈ Finset.range N, (ρ t j : ℝ) / Real.exp v) := by
        simp only [hw, Finset.sum_add_distrib]
      rw [hsumw]
      change ((∑ t, ∑ j ∈ Finset.range N, a t j) +
        (∑ t, ∑ j ∈ Finset.range N, (ρ t j : ℝ) / Real.exp v)) / 2 ≤
        (∑ t, ∑ j ∈ Finset.range N, a t j) / 2 + (L : ℝ) * R
      nlinarith only [hs]

private lemma norm_jet_vector {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
    (F : MvPowerSeries ((NumberField.InfinitePlace E) × n' × n) ℂ) (σ : ℂ ≃+* ℂ) (u : ℝ) (M : ℝ → ℝ → ℝ)
    (scalar : ∀ (Q : MvPolynomial ((NumberField.InfinitePlace E) × n' × n) ℂ) (L : ℕ) w {A}, 0 ≤ A →
      (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R →
       ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A)
    (L : ℕ+) {κ : (NumberField.InfinitePlace E) → ℕ → ℕ} {eb e : (NumberField.InfinitePlace E) → ℤ} (U : IsLiftWeight n n' κ eb e)
    (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ F *ᵥ ξ))) ≤ M L ((∑ τ, ∑ i ∈ Finset.range (card n),
      (diagramWeight (rankAt n') κ (τ, i) / L + log (diagramWeight (rankAt n') κ (τ, i)).factorial +
      diagramWeight (rankAt n') κ (τ, i) * u)) / 2) * √(weylNormSq (σ ∘ ξ)) := by
  apply sqrt_weylNormSq_le_of_dual σ
  intro y k
  have hjet : y ⬝ᵥ (schurJet κ F *ᵥ ξ) = jet ℂ (schurCoeffPoly y ξ) F := by
    with_unfolding_all exact dotProduct_schurJet_mulVec (κ := κ) y ξ F
  erw [hjet]
  refine scalar _ _ _ (Real.sqrt_nonneg _) ?_
  intro z R m
  let Z₀ (τ : NumberField.InfinitePlace E) : Matrix n' n ℂ := Matrix.of (z ⟨τ, ·, ·⟩)
  let Z (τ : NumberField.InfinitePlace E) : Matrix n' n ℂ := (Z₀ τ).map σ
  let ξσ : WeylIndex n κ → ℂ := σ ∘ ξ
  have hmapMul : σ ∘ (schur κ Z₀ *ᵥ ξ) = (schur κ Z₀).map σ *ᵥ ξσ := by
    exact funext (f := σ ∘ _) (σ.toRingHom.map_mulVec _ _)
  have hmapSchur : (schur κ Z₀).map σ = schur κ Z := (schur_map U.1 Z₀ σ.toRingHom).symm
  have hvσ : σ ∘ (schur κ Z₀ *ᵥ ξ) = schur κ Z *ᵥ ξσ := hmapMul.trans (congrArg (· *ᵥ ξσ) hmapSchur)
  obtain ⟨ρ, hmass, hnorm⟩ := weylNormSq_schur_le U.1 Z
  let d (τ : NumberField.InfinitePlace E) (i : ℕ) := diagramWeight (rankAt n') κ (τ, i)
  let pr : ℝ := ∏ τ, ∏ i ∈ Finset.range (Fintype.card n), (ρ τ i : ℝ) ^ d τ i
  have hpr : 0 ≤ pr := by
    dsimp [pr]
    exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hv : weylNormSq (schur κ Z *ᵥ ξσ) ≤ pr * weylNormSq ξσ := by
    simpa [pr, d, rankAt] using hnorm ξσ
  have hmass' : (∑ τ, ∑ i ∈ Finset.range (Fintype.card n), (ρ τ i : ℝ)) ≤
      Real.exp u * (2 * (L : ℝ) + 2) * R := by
    calc
      _ ≤ ∑ τ, ∑ a, ∑ b, ‖Z τ a b‖ ^ 2 :=
        Finset.sum_le_sum fun τ _ ↦ by simpa [rankAt] using hmass τ
      _ = ∑ i, ‖σ (z i)‖ ^ 2 := by
        simp [Z, Z₀, Fintype.sum_prod_type]
      _ ≤ _ := m
  have hf := sqrt_weighted_factorial_majorant (Fintype.card n) ρ d L u R hmass'
  calc
    _ = ‖σ (y ⬝ᵥ (schur κ Z₀ *ᵥ ξ))‖ := by rw [eval_schurCoeffPoly U]
    _ ≤ Real.sqrt (weylNormSq (σ ∘ (schur κ Z₀ *ᵥ ξ))) := k _
    _ = Real.sqrt (weylNormSq (schur κ Z *ᵥ ξσ)) := by rw [hvσ]
    _ ≤ Real.sqrt (pr * weylNormSq ξσ) := Real.sqrt_le_sqrt hv
    _ = Real.sqrt pr * Real.sqrt (weylNormSq ξσ) := Real.sqrt_mul hpr _
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)

/-- Crude bounds for σ-conjugates of jets of ω(g,h)f, g, h finite, f a combination of translated
vacua of size B: at most B_L·A·e^w along Q if |σQ(z)| ≤ A·e^{w+LR} on balls of squared radius
(2L+2)R·e^u, u = log(|σc|²/Ω); likewise an operator bound for `schurJet`.

Crude denominators and conjugate bounds for theta jets. -/
lemma Parameters.norm_jet_le_of_isAdmissibleComb {s n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
  [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (H :
  IsAdmissibleComb (finHeisOp _ · (intVacuum _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ} {c}
  g h : let u := log (‖σ c‖ ^ 2 / P.bigOmega s)
  let M L w := B * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)
  let F := jetSeries _ (c * P.jetScale s)
    (pairWeil (stdSpace (P.E s) n) (stdSpace _ n') a b ((1, g), 1, h) f)
  (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R → ‖σ (eval z Q)‖
    ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) ∧ ∀ (L : ℕ+) {κ e}, IsLiftWeight n n' κ eb
    e → ∀ ξ, √(weylNormSq (σ ∘ (schurJet κ F *ᵥ ξ))) ≤ M L ((∑ τ, ∑ i ∈ Finset.range (card n),
    (diagramWeight (rankAt n') κ (τ, i) / L + log (diagramWeight (rankAt n') κ (τ, i)).factorial +
    diagramWeight (rankAt n') κ (τ, i) * u)) / 2) * √(weylNormSq (σ ∘ ξ)) := by
  intro u M F
  have scalar := P.norm_jet_scalar_fixed (s := s) (n := n) (n' := n') (ea := ea) (eb := eb) (a := a) (b := b)
    (ψ := ψ) (ψ' := ψ') (σ := σ) (c := c) H g h
  exact ⟨scalar, fun L _ _ U ξ ↦ norm_jet_vector (E := P.E s) F σ u M scalar L U ξ⟩

attribute [local grind] HasGap hcParameter diagramWeight_apply

lemma boxes_le_of_isHCParam {e : N → ℤ} {l : N → L → ℤ} {κ} [Nonempty L] (h :
  IsHCParam κ e l) {β : ℕ} (hβ : ∀ w i, |l w i| ≤ β) : boxes κ (card L) ≤ card N * card L * β ∧ ∀ w,
  (e w).natAbs ≤ β := by grw [← FitsRanks.refl.sum_diagramWeight_eq_boxes,
  sum_le_card_nsmul _ _ β] <;> simp <;> intro w <;> grind [h.exists_decrPosition_eq w
  (Nat.sub_one_lt (by simp)), h.exists_decrPosition_eq w, card_pos_iff, Ioo_eq_empty]

lemma exists_isHCParam_of_le {Φ n : Type} [Fintype Φ] [Fintype n] {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e :
  Φ → ℤ} {c : ℝ} {l : Φ → n → ℤ} (hc : ∀ w, (toHCParam s (l w)).HasGap c) (hg : ∀ w i, e w ≤
  l w i / 2 + card n /
  2) : ∃ f, IsHCParam f (fun w ↦ e w + f w (card n)) l ∧ ∀ᵉ (w) (k > card n), f w k = κ w k := by
  choose! f _ p _ using fun w ↦ (induction_on_min_value (l w) · (by aesop) fun a S _ _ ih g f
    _ ↦ (ih (l w a / 2 + 1) (Function.update f (#S + 1) (l w a / 2 - g).toNat) (by grind)).imp
    (by simp; grind [Ioc_self, sum_Ioc_succ_top]) : ∀ S g f, (∀ i ∈ S, g ≤ l .. / 2) → ∃ κ,
    (∀ k > #S, κ k = f k) ∧ ∀ i ∈ S, ∃ p < #S, l .. / 2 + p + 1 = g +
    ↑(#S + (Ioc p #S).sum κ)) univ (e w - card n / 2) (κ w) (by grind)
  use f, fun w ↦ ⟨?_, (⟨p w ·, ?_⟩)⟩ <;> grind [Ioo_insert_right]

/-- If every l_w satisfies `HasGap` (in particular has distinct entries ≡ n − 1 mod 2), then l
is twice the Harish-Chandra parameter of some weight (κ,e). -/
lemma exists_isHCParam_of_hasGap {s : L → ℤˣ} {c : ℝ} {l : N → L → ℤ} (hc : ∀ w,
  (toHCParam s (l w)).HasGap c) :
  ∃ κ e, IsHCParam κ e l := by grind [exists_isHCParam_of_le 0 hc fun _ ↦ Finite.ciInf_le _]

/-- For characters a, b of weights e, e′ and rational γ ∈ U(I_L), γ′ ∈ U(I_N), left translating
the finite arguments of the theta kernel by γ, γ′ multiplies it by ∏_τ Φ_τ(det
γ′)^{−e_τ}Φ_τ(det γ)^{e′_τ} and substitutes (γ′⁻¹, γ) into the polynomial Q. -/
lemma modKernel_embFin_mul [WeilData E]
    {a b e e' ψ ψ'} (ha : a.HasWeight e ψ) (hb : b.HasWeight e' ψ') 𝔪 Ψ Q γ
  γ' g h : modKernelI (stdSpace ..) a b 𝔪 Ψ Q (1, (stdSpace E L).embFin γ * g)
  ((stdSpace E N).embFin γ' * h) = (∏ τ, Φ τ γ'.1.1.det ^ (-e τ) * Φ τ γ.1.1.det ^ e' τ) *
  modKernelI (stdSpace ..) a b 𝔪 Ψ (twoSidedSubst (γ'⁻¹.1.1.map <| Φ ·) (γ.1.1.map <| Φ ·) Q) (1, g)
  h := by erw [modKernelI, modKernel, pairTheta, ← (pairThetaKer ..).4 ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩,
  pairWeil_integrated_all, realPairWeil_polyVector, mul_one] <;> simp [↓stdSpace_ratEmbed_apply,
  embFin, modKernel, modDatum, pairTheta, ← map_det, ← mapMatrix_apply]

lemma sum_mem_integralAbove γ g {p γ' g'} (h : (stdSpace E L).embFin γ * g ∈ integralAbove L p)
  (h' : stdEmbFin γ' * g' ∈ integralAbove N p) : stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne
  (g, g') ∈ integralAbove _ p := have := stdSpace_embFin (U.blockSumOne (γ, γ'))
  by simp_all +contextual [mem_localLevel, Gf.atPlace, mem_intGL, Matrix.mul_apply, Matrix.map_apply, U.sum, ← map_inv]

variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)


private lemma member_scale {P : Parameters} (D : Data P) : (1000 : ℝ) ≤ D.logX := by
  linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma member_omega_pos {P : Parameters} (D : Data P) : 0 < P.bigOmega D.s :=
  (Real.exp_pos _).trans_le (inferInstance : D.HasLogLower (P.bigOmega D.s) (-13 * D.logX)).out

private lemma member_g_large {P : Parameters} (D : Data P) : (3 : ℝ) ≤ D.gProd := by
  have hb : (1 : ℝ) ≤ D.logB := by
    linarith only [member_scale D, D.scale.2.2.1, D.scale.2.2.2.1]
  exact (show (3 : ℝ) ≤ Real.exp (20 * D.logB) from
    by linarith only [hb, Real.add_one_le_exp (20 * D.logB)]).trans
    (inferInstance : D.HasLogLower D.gProd (20 * D.logB)).out

private lemma member_jet_radius {P : Parameters} (D : Data P) :
    (((D.gProd : ℝ) ^ 2 * (P.d : ℝ)) ^ 2 / P.bigOmega D.s) *
      (2 * (D.gProd : ℝ) + 2) ≤ (D.gProd : ℝ) ^ 8 := by
  have hx := member_scale D
  have hG := member_g_large D
  have hpc : P.c ≤ Real.exp D.logX := by
    linarith only [hx, D.scale.1, D.scale.2.1, Real.add_one_le_exp D.logX]
  have hd : (P.d : ℝ) ≤ Real.exp D.logX := (Data.c_ge (P := P)).2.2.1.trans hpc
  have hlow : Real.exp (-13 * D.logX) ≤ P.bigOmega D.s :=
    (inferInstance : D.HasLogLower (P.bigOmega D.s) (-13 * D.logX)).out
  have hdiv : (P.d : ℝ) ^ 2 / P.bigOmega D.s ≤ (D.gProd : ℝ) := by
    refine ((div_le_iff₀ (member_omega_pos D)).2 ?_ : (P.d : ℝ) ^ 2 / P.bigOmega D.s ≤
      Real.exp (15 * D.logX)).trans ?_
    · calc
        _ ≤ Real.exp D.logX ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
        _ = Real.exp (15 * D.logX) * Real.exp (-13 * D.logX) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    · exact (Real.exp_le_exp.mpr (by
        linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])).trans
        (inferInstance : D.HasLogLower D.gProd (20 * D.logB)).out
  have h2 : 2 * (D.gProd : ℝ) + 2 ≤ (D.gProd : ℝ) ^ 2 :=
    by nlinarith only [hG, sq_nonneg ((D.gProd : ℝ) - 3)]
  calc
    _ = ((D.gProd : ℝ) ^ 4 * ((P.d : ℝ) ^ 2 / P.bigOmega D.s)) * (2 * (D.gProd : ℝ) + 2) := by
      simp only [div_eq_mul_inv]; ring
    _ ≤ ((D.gProd : ℝ) ^ 4 * (D.gProd : ℝ)) * ((D.gProd : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) h2 (by positivity) (by positivity)
    _ = (D.gProd : ℝ) ^ 7 * 1 := by ring
    _ ≤ (D.gProd : ℝ) ^ 7 * (D.gProd : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG]) (by positivity)
    _ = _ := by ring

private lemma member_jet_counts {P : Parameters} (D : Data P) :
    (2 * (D.f : ℝ) * (40 * (D.k : ℝ)) * (40 * (D.k : ℝ))) * (2 * Real.log (D.gProd : ℝ)) +
      ((40 * (D.k : ℝ)) * (40 * (D.k : ℝ))) * (2 * (D.f : ℝ) * (2 * Real.log (D.gProd : ℝ))) +
      (|P.c| * ((P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (40 * (D.k : ℝ)) * (40 * (D.k : ℝ)) + 1) ^ 2 +
        ((D.f : ℝ) * (40 * (D.k : ℝ)) * (40 * (D.k : ℝ))) *
          Real.log (2 * (D.gProd : ℝ) + 2)) ≤ D.x₁ := by
  have hx := member_scale D
  have hy : (1000 : ℝ) ≤ D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : 0 < D.logB := by linarith only [hy, D.scale.2.2.2.1]
  have hg := member_g_large D
  have g1 : (1 : ℝ) ≤ (D.gProd : ℝ) := by linarith only [hg]
  have hlog_non : 0 ≤ Real.log (D.gProd : ℝ) := Real.log_nonneg g1
  have hlog2_non : 0 ≤ Real.log (2 * (D.gProd : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [hg])
  have hk : (D.k : ℝ) ≤ Real.exp (5 * D.logX + 3) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out
  have hf : (D.f : ℝ) ≤ Real.exp (12 * D.logX) :=
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.f (11 * D.logX + (D.logB.log / 5 + P.c))).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1]))
  have ht : (towerDeg D.s : ℝ) ≤ Real.exp (12 * D.logX) :=
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper (towerDeg D.s) (11 * D.logX + D.logB.log / 5)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.1]))
  have hpc : (P.c : ℝ) ≤ Real.exp D.logX := by
    linarith only [hx, D.scale.1, D.scale.2.1, Real.add_one_le_exp D.logX]
  have hpc0 : 0 ≤ (P.c : ℝ) := by linarith only [(Data.c_ge (P := P)).1]
  have h2 : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  let R : ℝ := 40 * (D.k : ℝ)
  let F : ℝ := (D.f : ℝ) * R * R
  let A : ℝ := (P.N₀ : ℝ) * (towerDeg D.s : ℝ) * R * R + 1
  have hr : R ≤ Real.exp (6 * D.logX) := calc
    _ ≤ Real.exp (D.logX / 2) * Real.exp (5 * D.logX + 3) :=
      mul_le_mul (by linarith only [hx, Real.add_one_le_exp (D.logX / 2)]) hk (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
  have hF : F ≤ Real.exp (24 * D.logX) := calc
    _ ≤ Real.exp (12 * D.logX) * Real.exp (6 * D.logX) * Real.exp (6 * D.logX) :=
      mul_le_mul (mul_le_mul hf hr (by positivity) (Real.exp_pos _).le) hr (by positivity) (by positivity)
    _ = _ := by repeat rw [← Real.exp_add]; congr 1; ring
  have hF2 : 2 * F ≤ Real.exp (25 * D.logX) := calc
    _ ≤ Real.exp D.logX * Real.exp (24 * D.logX) :=
      mul_le_mul h2 hF (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hA : A ≤ Real.exp (26 * D.logX) := calc
    _ ≤ Real.exp D.logX * Real.exp (12 * D.logX) * Real.exp (6 * D.logX) *
          Real.exp (6 * D.logX) + 1 := by
      simpa only [A, add_comm (1 : ℝ)] using add_le_add_right
        (mul_le_mul (mul_le_mul (mul_le_mul ((Data.c_ge (P := P)).2.1.trans hpc) ht
          (Nat.cast_nonneg _) (Real.exp_pos _).le) hr (by positivity) (by positivity))
          hr (by positivity) (by positivity)) 1
    _ = Real.exp (25 * D.logX) + 1 := by
      repeat rw [← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ 2 * Real.exp (25 * D.logX) := by linarith only [hx, Real.add_one_le_exp (25 * D.logX)]
    _ ≤ Real.exp D.logX * Real.exp (25 * D.logX) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbigB : D.logB ≤ Real.exp (D.logX₁ / 6) := by
    rw [← Real.exp_log hb]
    exact Real.exp_le_exp.mpr (by linarith only [D.scale.2.1, D.scale.2.2.1, hx])
  have hgLog : Real.log (D.gProd : ℝ) ≤ 22 * D.logB :=
    (Real.log_le_iff_le_exp (by linarith only [hg])).2
      ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.gProd (22 * D.logB)).out)
  have h44 : 44 * D.logB ≤ Real.exp (D.logX₁ / 5) := calc
    _ ≤ Real.exp (D.logX₁ / 30) * Real.exp (D.logX₁ / 6) :=
      mul_le_mul (by linarith only [hy, D.scale.2.2.1, hx, Real.add_one_le_exp (D.logX₁ / 30)]) hbigB
        hb.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hLg : 2 * Real.log (D.gProd : ℝ) ≤ Real.exp (D.logX₁ / 5) :=
    (show 2 * Real.log (D.gProd : ℝ) ≤ 44 * D.logB from by linarith only [hgLog]).trans h44
  have hLg' : Real.log (2 * (D.gProd : ℝ) + 2) ≤ Real.exp (D.logX₁ / 5) := by
    have hs : 2 * (D.gProd : ℝ) + 2 ≤ (D.gProd : ℝ) ^ 2 :=
      by nlinarith only [hg, sq_nonneg ((D.gProd : ℝ) - 3)]
    have h := Real.log_le_log (show 0 < 2 * (D.gProd : ℝ) + 2 from by positivity) hs
    rw [Real.log_pow] at h
    norm_num at h
    exact h.trans hLg
  have t1 : 2 * F * (2 * Real.log (D.gProd : ℝ)) ≤ Real.exp (D.logX₁ / 2) := calc
    _ ≤ Real.exp (25 * D.logX) * Real.exp (D.logX₁ / 5) :=
      mul_le_mul hF2 hLg (by linarith only [hlog_non]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1])
  have t3 : |P.c| * A ^ 2 ≤ Real.exp (D.logX₁ / 2) := calc
    _ ≤ Real.exp D.logX * Real.exp (26 * D.logX) ^ (2 : ℕ) :=
      mul_le_mul (by simpa only [abs_of_nonneg hpc0] using hpc)
        (pow_le_pow_left₀ (by positivity) hA 2) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num; linarith only [hx, D.scale.2.2.1])
  have t4 : F * Real.log (2 * (D.gProd : ℝ) + 2) ≤ Real.exp (D.logX₁ / 2) := calc
    _ ≤ Real.exp (24 * D.logX) * Real.exp (D.logX₁ / 5) :=
      mul_le_mul hF hLg' hlog2_non (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1])
  change (2 * (D.f : ℝ) * R * R) * (2 * Real.log (D.gProd : ℝ)) +
    (R * R) * (2 * (D.f : ℝ) * (2 * Real.log (D.gProd : ℝ))) +
    (|P.c| * A ^ 2 + F * Real.log (2 * (D.gProd : ℝ) + 2)) ≤ D.x₁
  calc
    _ = 2 * (2 * F * (2 * Real.log (D.gProd : ℝ))) + (|P.c| * A ^ 2 + F * Real.log (2 * (D.gProd : ℝ) + 2)) := by
      dsimp [F]; ring
    _ ≤ 4 * Real.exp (D.logX₁ / 2) := by linarith only [t1, t3, t4]
    _ ≤ Real.exp (D.logX₁ / 2) * Real.exp (D.logX₁ / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hy, Real.add_one_le_exp (D.logX₁ / 2)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


/-- For each d some c ≠ 0 serves all kernels θ of definite pairs with Q homogeneous of degree d, qg²
∈ 𝔪, Ψ integral off q: c·θ is p-integral for p ∤ q, Q and points integral at p; for q = 1, ranks ≤
40k, d ≤ g, |σ(c·θ)| ≤ exp(x₁)MB if M bounds all conjugates of Ψ and B bounds σQ on entries ≤ g⁴.

Crude denominators and conjugate bounds for theta jets. -/
lemma exists_modKernel_integral_bound {P} (D : Data P) d : ∃ c ≠ 0, ∀ {a b ea eb ψ ψ'} 𝔪 q Ψ,
  a.HasWeight ea ψ → b.HasWeight eb ψ' → ↑(q * D.gProd ^ 2) ∈ 𝔪.ideal →
  (∀ x, Ψ x ∈ integralAway q) → ∀ Q g h, (∀ c ≠ (0 : ℂ), Q.aeval (c • X ·) = c ^ d • Q) →
  let v := c * modKernelI (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h; (∀ p [Fact p.Prime] [PadicPlace p],
  p.Coprime q → g ∈ integralAbove L p → h ∈ integralAbove N p → Q ∈ (MvPolynomial.map
  embValRing.subtype).range → ‖ιₚ v‖ ≤ 1) ∧ (card L ≤ 40 * D.k → card N ≤ 40 * D.k → d ≤ D.gProd →
  q = 1 → ∀ (σ : ℂ ≃+* ℂ) (M : ℕ) B, (∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) → (∀ z, (∀ i, ‖σ (z i)‖ ≤
  D.gProd ^ 4) → ‖σ (Q.eval z)‖ ≤ B) → ‖σ v‖ ≤ exp D.x₁ * M * B) := by
  repeat constructor
  swap; introv ha hb hk hΨ hQ v; rw [← (?_ : _ = v)]
  use fun p _ _ hp hg hh ⟨_, k⟩ ↦ norm_jet_jetSeries_le_one ?_
    (pairWeil_mem_standardData ha hb (smul_vacuumDatum_mem_standardData hk hΨ hp) hg hh) k
  rintro l n hd rfl σ M B hM hB; have := (norm_nonneg _).trans (hB 0 (by simp))
  grw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    (P.norm_jet_le_of_isAdmissibleComb (isAdmissibleComb_vacuumDatum M
    hM) g h).1 Q d 0 this fun z R e ↦ by simpa [exp_nat_mul, field, mul_comm B, ↓hQ] using (
    comp_aeval_apply (σ.symm (exp R)⁻¹ • X ·) (aeval z) Q ▸ hB _ fun i ↦ le_of_sq_le_sq (by
      simp [field]; grw [(single_le_sum (by simp) (mem_univ i)).trans e, mul_comm]; gcongr
      nlinarith [add_one_le_exp R]; grw [hd]
      have hp := member_omega_pos D
      have hg : (0 : ℝ) < D.gProd := by linarith only [member_g_large D]
      have hdpos : (0 : ℝ) < P.d := by exact_mod_cast (show 0 < P.d by have := P.lt_d; omega)
      have ha0 : 0 ≤ (((D.gProd : ℝ) ^ 2 * (P.d : ℝ)) ^ 2 / P.bigOmega D.s) := by positivity
      simpa [exp_log_eq_abs, ne, hp.ne', norm_mul, abs_of_nonneg ha0] using member_jet_radius D)
      (by simp) :)]
  simp [mul_right_comm _ (M : ℝ), ← mul_assoc]
  grw [@card_eq_nat_card 𝔪.ResRing, 𝔪.card_resRing_le hk one_le, ← le_exp_of_log_le]
  simp [ne, log_mul]; norm_cast; grw [le_abs_self P.c, hd, l, n]
  push_cast
  exact member_jet_counts D
  swap; simp [↓hQ, ne, ← pairWeil_integrated_fin, ← mul_assoc]; rfl
  all_goals simp [ne]

attribute [-simp] Sum.elim_inl Sum.elim_inr

include hY in
lemma exists_reduceAt_mul_incl_eq : ∃ k, ↑k ∈ Gf.supportedOn n O.places ∧
  (∀ i, (Kf.reduceAt _ k).1 * inclMatrix _ O.incl = Y i) ∧ ∀ i,
  (Kf.reduceAt (O.placeAt (.inr i)) k).1ᵀ * inclMatrix _ e = inclMatrix _ O.incl := by
  choose A a using (exists_GL_mul_inclMatrix O.incl <| hY ·)
  choose B b using (exists_GL_mul_inclMatrix e <| inclMatrix_mulVecLin_injective O.incl <|
    ResField <| O.twistPlace ·)
  peel exists_reduceFamily_eq (Sum.rec A (transposeGL <| B ·))
  simp_all [_root_.funext_iff, Kf.reduceFamily]; tauto

/-- The point form: v ↦ `deltaForm` of v at hk, for a chosen k in K₀ with columns `O.incl` equal to
Y at M and rows e equal to the rows `O.incl` of 1 at Q. -/
noncomputable def pointForm : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm _ _ _ (h * (exists_reduceAt_mul_incl_eq hY e).choose)

lemma inner_pointForm φ v : inner ℂ (pointForm h hY e v) φ =
  gramForm v (φ (h * (exists_reduceAt_mul_incl_eq hY e).choose)) := by
  simp_rw [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum]
  apply classSum_deltaForm (φ · |> gramForm.flip |>.toAddMonoidHom)
  simp [↓levelSpace_smoothFormRep_apply φ.2, gramForm_conjWeylRep, ← mul_assoc, Complex.conj_mul',
    -MonoidHom.coe_comp, weightRep_apply, (LevelPlaces.isOfFinOrder_level_char _).norm_eq_one]

set_option backward.isDefEq.respectTransparency false in
lemma theta_pointForm [WeilData E]
    v g : O.θ (pointForm h hY e v) g = conj (modKernel O.W (stdSpace ..) O.a O.b
  (O.levelModulus 2) (fun T ↦ if ∀ i, T.map (levelResidueAt _) = Y i then ∏ i,
  O.ψ _ ((T.map (levelResidueAt (.inr i))).submatrix e _root_.id).det else 0)
  (O.harmonicPoly (star v)) g h) := (classSum_deltaForm (O.conjKernel g · |>.toAddMonoidHom)
  (O.conjKernel_equivariant · · ..)).trans ((congrArg star (modKernel_mul_Kf_right ..)).trans (by
  have ⟨s, t⟩ := (exists_reduceAt_mul_incl_eq hY e).choose_spec.2
  set A := Exists.choose _; simp [← map_inv]
  simp [AuxPair.resDetDatum, s, ← inclMatrix_transpose_mul, ← t,
    inv_mul_eq_iff_eq_mul_of_invertible]))

/-- The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
datum Ψ modulo 𝔪 and basis polynomial i of weight κ in the negative letters. -/
noncomputable def kernelVector 𝔪 Ψ κ g h (i : WeylIndex m κ) := star
    (modKernelI O'.W O'.a b 𝔪 Ψ (fockLetters O'.signs O'.ord (-1) (nablaBasis ℂ _ κ i)) g h)

/-- The subgroup of K₀ of points whose reduction mod M²Q has the columns of 1 off e and whose
reduction A mod M² satisfies wA = w. -/
noncomputable abbrev rowFixingLevel {E r m} [Field E] [CMType E] [Fintype r] [Fintype m] {c} (S :
  LevelPlaces E) (w : Matrix c m _) (e : r ↪ m) :=
  (S.levelModulus 2).levelOfSubgroup (rowStabilizer reduceToR₀ w e)

/-- The class sum, at level `rowFixingLevel`, over h of the theta kernel of (W, I_m) at (g, h) with
datum `columnDatum` and the polynomial of y(h) in the positive letters. -/
noncomputable def cosetKernelSum {c} (w : Matrix c m O'.chosenModulusSq.ResRing) e (y : _ →
  WeylIndex m O'.colsPlus → ℂ) g := stdClassSum (rowFixingLevel _ w
  e) fun h ↦ modKernelI O'.W O'.a b _ (columnDatum (Modulus.charOfTamePart _ O'.ψ) reduceToR₀ w e)
  (letterPoly O'.signs O'.ord 1 _ (y h)) g h

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
