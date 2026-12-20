import ResearchSupport.GRHSource.Lib.Shimura.IntegralModel.NeatLevel
import ResearchSupport.GRHSource.New.Seesaw.IndexTypes
import ResearchSupport.GRHSource.Lib.SiegelWeil.Formula.SiegelWeilFormula

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Chosen places above g, the integer `Data.chosenGroupOrder`, principal level, trivial
stabilisers, sizes. -/

noncomputable section

variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}

namespace Data

/-- A chosen bijection from the infinite places of E to the chosen places above g_i. -/
def chosenEquiv : D.Φ ≃ D.ChosenPlace i :=
  (Parameters.nonempty_infinitePlace_equiv_finPlace (g_modEq_one ..) D.exists_cofactor).some

/-- For each i ∈ {0, 1}, the number of chosen places of E above g_i equals f, the number of
infinite places of E. -/
lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  (Fintype.card_congr (D.chosenEquiv i)).symm

lemma v_N_eq_exp_neg_one (h : ↑D.N ∈ w.1) : Valued.v (D.N : LocField w) = .exp (-1) := by
  simp [← Parameters.intValuation_p h (Parameters.not_dvd_N₁_mul_d_of_modEq_one D.N_modEq_one),
    ← v_algebraMap_eq_intValuation]

lemma intValuation_pi (h : D.π ∈ w.1) : w.intValuation D.π = .exp (-1) :=
  Parameters.intValuation_eq_of_mul_star D.N_modEq_one
  (D.π_mul_star ▸ w.1.mul_mem_right _ h) ⟨1, by simp [π_mul_star]⟩ h

/-- The product, over the chosen places w of E (those above g₀ and those above g₁), of the
orders of the groups GL_{rt}(𝔽_w), 𝔽_w the residue field. -/
def chosenGroupOrder := Nat.card (∀ x, GL (Fin (D.r * D.t)) (ResField (D.chosen x))) deriving NeZero

lemma prod_q_chosenPlace : ∏ x, (D.chosen x).q = D.gProd ^ D.f := by simp [chosen,
  Fintype.prod_sigma, D.q_eq_g (_ : D.ChosenPlace _).2.2, card_chosenPlace, gProd, mul_pow]

/-- The principal congruence subgroup of level `Data.piGBar` (1 at the chosen places) in the
finite adelic unitary group of rank
n. -/
abbrev chosenLevel := levelOf (n := n) D.chosen ⊥

lemma isChosen_star_iff {i} : ↑(D.g i) ∈ w.1 → (D.IsChosen (star w) ↔ ¬D.IsChosen w) :=
    (Parameters.star_mem_iff (g_modEq_one ..) · D.exists_cofactor)

/-- For a finite index set n with at most rt elements, the order of ∏_w GL_n(𝔽_w), over the
chosen places w above g₀ and g₁, divides `Data.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (h : Fintype.card n ≤ D.r * D.t) :
  .card (∀ x, GL n (ResField (D.chosen x))) ∣ D.chosenGroupOrder :=
  Subgroup.card_dvd_of_injective (.piMap fun _ ↦ extendGL (Function.Embedding.nonempty_of_card_le
  (by simpa)).some) (by simp [Function.Injective, funext_iff]; grind [extendGL_spec, Units.ext])

instance isConjApart_chosen : IsConjApart D.chosen := ⟨by grind [g_injective, q_eq_g, chosen,
  Function.Injective], fun i ↦ by grind [D.isChosen_star_iff i.2.2.2, chosen, IsChosen]⟩

lemma range_chosen : .range D.chosen =
  {w | D.IsChosen w} := by
    ext w
    change (∃ x, D.chosen x = w) ↔ D.IsChosen w
    constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      exact z.2.1
    · intro h
      obtain ⟨i, h₀, h₁⟩ := (D.isChosen_iff (w := w)).1 h
      exact ⟨⟨i, ⟨w, h₀, h₁⟩⟩, rfl⟩

lemma principalLevel_le_chosenLevel {a} (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel :=
  principalLevel_le_levelOf (Ideal.mem_of_dvd _ h ·.2.2.1)

private lemma chosen_scales (D : Data P) :
    (1000 : ℝ) ≤ D.logX ∧ 0 < D.logB ∧ 0 < D.logX₁ := by
  have hx : (1000 : ℝ) ≤ D.logX := by linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have hx₁ : 0 < D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  exact ⟨hx, by linarith only [hx₁, D.scale.2.2.2.1], hx₁⟩

private lemma chosen_rank_upper (D : Data P) : (D.n D.m : ℝ) ≤ Real.exp (6 * D.logX) := by
  have h : (D.n D.m : ℝ) ≤ Real.exp (5.5 * D.logX + 12) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper (D.n D.m) (5.5 * D.logX + 12)).out
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [(chosen_scales D).1]))

private lemma chosen_rank_square_lt (D : Data P) : (2 * (2 * D.n D.m)) ^ 2 < D.gProd := by
  have hE : (4 : ℝ) ≤ Real.exp D.logX := by linarith only [(chosen_scales D).1, Real.add_one_le_exp D.logX]
  have hr : 2 * (2 * (D.n D.m : ℝ)) ≤ Real.exp (7 * D.logX) := calc
    _ ≤ 4 * Real.exp (6 * D.logX) := by linarith only [chosen_rank_upper D]
    _ ≤ Real.exp D.logX * Real.exp (6 * D.logX) :=
      mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hG : Real.exp (20 * D.logB) ≤ (D.gProd : ℝ) :=
    (inferInstance : D.HasLogLower D.gProd (20 * D.logB)).out
  exact_mod_cast (show (2 * (2 * (D.n D.m : ℝ))) ^ 2 < (D.gProd : ℝ) by
    calc
      _ ≤ Real.exp (7 * D.logX) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hr 2
      _ = Real.exp (14 * D.logX) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ < Real.exp (20 * D.logB) := Real.exp_lt_exp.mpr (by
        linarith only [(chosen_scales D).1, D.scale.2.2.1, D.scale.2.2.2.1])
      _ ≤ _ := hG)

private lemma chosen_rank_le_rt (D : Data P) : 2 * D.n D.m ≤ D.r * D.t := by
  have hE : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [(chosen_scales D).1, Real.add_one_le_exp D.logX]
  have ht : Real.exp (5 * D.logX) ≤ (D.t : ℝ) := by
    rw [Data.t, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [D.r_mem.1, Nat.cast_nonneg (α := ℝ) D.r]
  exact_mod_cast (show 2 * (D.n D.m : ℝ) ≤ (D.r : ℝ) * D.t by
    calc
      _ ≤ 2 * Real.exp (6 * D.logX) := by linarith only [chosen_rank_upper D]
      _ ≤ Real.exp D.logX * Real.exp (6 * D.logX) :=
        mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
      _ ≤ Real.exp (5 * D.logX) * Real.exp (5 * D.logX) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [(chosen_scales D).1])
      _ ≤ _ := mul_le_mul D.r_mem.1 ht (Real.exp_pos _).le (Nat.cast_nonneg _))

private lemma chosen_eight_m_lt_conductor (D : Data P) : 8 * D.m < D.N₁ * P.d := by
  have hm : (D.m : ℝ) ≤ Real.exp (D.logX / 2 + 2) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    exact_mod_cast (show (2 : ℕ) ^ D.s = D.m ^ 22 by cases D.m_pow; simp_all [pow_mul])
  have hl : Real.exp (11 * D.logX) ≤ (2 : ℝ) ^ D.s := by
    rw [hPow, show Real.exp (11 * D.logX) = Real.exp (D.logX / 2) ^ (22 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 22
  have h0 : 8 * D.m < (2 : ℕ) ^ D.s := by
    exact_mod_cast (show 8 * (D.m : ℝ) < (2 : ℝ) ^ D.s by
      calc
        _ ≤ 8 * Real.exp (D.logX / 2 + 2) := by linarith only [hm]
        _ ≤ Real.exp 8 * Real.exp (D.logX / 2 + 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (8 : ℝ)]) (Real.exp_pos _).le
        _ < Real.exp (11 * D.logX) := by
          rw [← Real.exp_add]
          exact Real.exp_lt_exp.mpr (by linarith only [(chosen_scales D).1])
        _ ≤ _ := hl)
  have hDiv : (2 : ℕ) ^ D.s ∣ D.N₁ * P.d := (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans
    ((P.two_pow_dvd_N₁ (s := D.s)).trans (dvd_mul_right _ _))
  have hN : 0 < D.N₁ := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne P.N₀))
    (Nat.pos_of_ne_zero (NeZero.ne (towerDeg D.s)))
  have hp : 0 < D.N₁ * P.d := Nat.mul_pos hN (by have H := P.lt_d; omega)
  exact h0.trans_le (Nat.le_of_dvd hp hDiv)

/-- If n has at most 2𝗇_m elements, every subgroup K of the level `Data.chosenLevel` is a free level
for I_n: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
  ∀ g, classAut stdRatPoints K g = ⊥ := classAut_eq_bot D.isConjApart_chosen.1
  (by grw [prod_q_chosenPlace, h, finrank_eq_two_mul_card_infinitePlace,
  pow_mul]; gcongr; exact chosen_rank_square_lt D) hK

/-- Minkowski's lemma: for the standard definite hermitian space of rank at most 2n_m, a
subgroup K of the stabiliser of the standard lattice and any finite adelic g, the stabiliser
of gK in the rational unitary group has order dividing `Data.chosenGroupOrder`. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m) (hK : K ≤ Kf _ n) g :
    .card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := .trans (Subgroup.card_dvd_of_injective
  ((Kf.reduceFamily _).comp (.comp (.subgroupComap ..) (Subgroup.inclusion fun _ ↦ (hK ·.2))))
  ((injective_iff_map_eq_one _).2 (Subtype.ext <| (D.classAut_eq_bot_of_le_chosenLevel le_rfl hn
  _).le ⟨·.2.1, _, ·, rfl⟩))) (D.card_GL_dvd_chosenGroupOrder (hn.trans (chosen_rank_le_rt D)))

lemma IsChosen.not_star : D.IsChosen w →
  ¬D.IsChosen (star w) := by grind [isChosen_iff, isChosen_star_iff]

/-- For an integer n with 0 < |n| ≤ 8m and a finite place w of E, the residue character ω_w^n is
non-trivial if and only if w is a chosen place (`Data.IsChosen`). -/
lemma omega_zpow_ne_one (n : ℤ) (h : n ≠ 0 ∧ n.natAbs ≤ 8 * D.m := by omega) w : (D.ω ^ n) w ≠ 1 ↔
  D.IsChosen w := by
  by_cases D.IsChosen w <;> simp [*, ← orderOf_dvd_iff_zpow_eq_one, orderOf_ω, Int.natCast_dvd]
  use Nat.not_dvd_of_pos_of_lt (by lia) (h.2.trans_lt (chosen_eight_m_lt_conductor D)) ∘
    Parameters.N₁_mul_d_dvd_M_omega.trans

instance : D.HasLogUpper (P.Mω D.s) (D.logB / 9) := by
  have hB := (chosen_scales D).2.1
  have hx₁ := (chosen_scales D).2.2
  have hlo : 0 ≤ D.logB.log := by linarith only [(c_ge (P := P)).1, D.scale.1]
  have hN₀ : (P.N₀ : ℝ) ≤ Real.exp D.logB.log := by
    linarith only [(c_ge (P := P)).1, (c_ge (P := P)).2.1, D.scale.1,
      Real.add_one_le_exp D.logB.log]
  have hd : (P.d : ℝ) ≤ Real.exp D.logB.log := by
    linarith only [(c_ge (P := P)).1, (c_ge (P := P)).2.2.1, D.scale.1,
      Real.add_one_le_exp D.logB.log]
  have hbase : (P.N₀ : ℝ) * (P.d : ℝ) ≤ Real.exp (2 * D.logB.log) := calc
    _ ≤ Real.exp D.logB.log * Real.exp D.logB.log :=
      mul_le_mul hN₀ hd (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hxroot : D.logX₁ ≤ Real.sqrt D.logB := (Real.le_sqrt hx₁.le hB.le).2 (by
    rw [show D.logX₁ ^ 2 = Real.exp (2 * Real.log D.logX₁) by
      calc
        D.logX₁ ^ 2 = Real.exp (Real.log D.logX₁) ^ (2 : ℕ) :=
          congrArg (fun y : ℝ ↦ y ^ (2 : ℕ)) (Real.exp_log hx₁).symm
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num]
    -- logX₁ is already at least 1 by the locked scales.
    have hx1 : 1 ≤ D.logX₁ := by linarith only [(chosen_scales D).1, D.scale.2.2.1]
    rw [← Real.exp_log hB]
    exact Real.exp_le_exp.mpr (by linarith only [D.scale.2.2.2.2, Real.log_nonneg hx1]))
  have hlogroot : D.logB.log / 2 ≤ Real.sqrt D.logB :=
    (Real.le_sqrt (by linarith only [hlo]) hB.le).2 (by
      have h := Real.add_one_le_exp (D.logB.log / 2)
      have h₁ : D.logB.log / 2 ≤ Real.exp (D.logB.log / 2) := by linarith only [h]
      rw [pow_two]
      calc
        _ ≤ Real.exp (D.logB.log / 2) * Real.exp (D.logB.log / 2) :=
          mul_le_mul h₁ h₁ (by linarith only [hlo]) (Real.exp_pos _).le
        _ = D.logB := by
          rw [← Real.exp_add, show D.logB.log / 2 + D.logB.log / 2 = D.logB.log by ring, Real.exp_log hB])
  have hs : (D.s : ℝ) + 6 ≤ 33 * D.logX := by linarith only [D.s_le, (chosen_scales D).1]
  have hX : 1e6 * D.logX ≤ Real.sqrt D.logB := D.scale.2.2.1.trans hxroot
  have hExp : ((D.s : ℝ) + 6) * (2 * D.logB.log) ≤ D.logB / 9 := calc
    _ ≤ (33 * D.logX) * (4 * Real.sqrt D.logB) :=
      mul_le_mul hs (by linarith only [hlogroot]) (by linarith only [hlo])
        (by linarith only [(chosen_scales D).1])
    _ ≤ (33 / 1e6 * Real.sqrt D.logB) * (4 * Real.sqrt D.logB) :=
      mul_le_mul_of_nonneg_right (by linarith only [hX]) (by positivity)
    _ = (132 / 1e6) * D.logB := by
      calc
        _ = (132 / 1e6) * (Real.sqrt D.logB ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hB.le]
    _ ≤ _ := by linarith only [hB]
  constructor
  change |(P.Mω D.s : ℝ)| ≤ Real.exp (D.logB / 9)
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (P.Mω D.s)), Parameters.Mω, Nat.cast_pow, Nat.cast_mul]
  calc
    _ ≤ Real.exp (2 * D.logB.log) ^ (D.s + 6) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (((D.s : ℝ) + 6) * (2 * D.logB.log)) := by
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ _ := Real.exp_le_exp.mpr hExp

private lemma chosen_group_log_bound (D : Data P) :
    ((D.r : ℝ) * (D.t : ℝ)) ^ 2 * ((D.f : ℝ) * |Real.log (D.gProd : ℝ)|) ≤ Real.exp (32 * D.logX) := by
  have hr : (D.r : ℝ) ≤ Real.exp (5 * D.logX + 3) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.r (5 * D.logX + 3)).out
  have ht : (D.t : ℝ) ≤ Real.exp (5 * D.logX + 8) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hrt : (D.r : ℝ) * (D.t : ℝ) ≤ Real.exp (10 * D.logX + 11) := calc
    _ ≤ Real.exp (5 * D.logX + 3) * Real.exp (5 * D.logX + 8) :=
      mul_le_mul hr ht (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSq : ((D.r : ℝ) * (D.t : ℝ)) ^ 2 ≤ Real.exp (20 * D.logX + 22) := by
    rw [show Real.exp (20 * D.logX + 22) = Real.exp (10 * D.logX + 11) ^ (2 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (by positivity) hrt 2
  have hF : (D.f : ℝ) ≤ Real.exp (11 * D.logX + (D.logB.log / 5 + P.c)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.f (11 * D.logX + (D.logB.log / 5 + P.c))).out
  have hg : (D.gProd : ℝ) ≤ Real.exp (22 * D.logB) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.gProd (22 * D.logB)).out
  have hgPos : 0 < (D.gProd : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D.gProd))
  have hgOne : 1 ≤ (D.gProd : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne D.gProd))
  have hgLog : |Real.log (D.gProd : ℝ)| ≤ Real.exp (D.logB.log + 22) := by
    rw [abs_of_nonneg (Real.log_nonneg hgOne), Real.exp_add, Real.exp_log (chosen_scales D).2.1]
    have hl := (Real.log_le_iff_le_exp hgPos).2 hg
    have he : (22 : ℝ) ≤ Real.exp 22 := by linarith only [Real.add_one_le_exp (22 : ℝ)]
    exact hl.trans (by
      rw [mul_comm 22]
      exact mul_le_mul_of_nonneg_left he (chosen_scales D).2.1.le)
  have hFLog : (D.f : ℝ) * |Real.log (D.gProd : ℝ)| ≤
      Real.exp (11 * D.logX + (D.logB.log / 5 + P.c)) * Real.exp (D.logB.log + 22) :=
    mul_le_mul hF hgLog (abs_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (20 * D.logX + 22) *
        (Real.exp (11 * D.logX + (D.logB.log / 5 + P.c)) * Real.exp (D.logB.log + 22)) :=
      mul_le_mul hSq hFLog (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith only [(chosen_scales D).1, (c_ge (P := P)).1, D.scale.1, D.scale.2.1])

instance : D.HasLogUpper (.log D.chosenGroupOrder) (32 * D.logX) := ⟨by
  simp; grw [chosenGroupOrder, Nat.card_pi, card_GL_le _] <;> simp [card_ResField, Finset.prod_pow,
    prod_q_chosenPlace, Finset.prod_pos]
  exact chosen_group_log_bound D⟩

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
