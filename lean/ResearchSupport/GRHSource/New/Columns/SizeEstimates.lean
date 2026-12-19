import ResearchSupport.GRHSource.New.Core.ClassCountBound
import ResearchSupport.GRHSource.New.Columns.ColumnDefs

/-! Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).

This file: Size bookkeeping: row lengths, factorial sizes, class counts, sum of allowed losses. -/

open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup

namespace Data

attribute [-simp] posPart_of_nonneg posPart_of_nonpos

variable {P} (D : Data P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

private lemma cols_scale : (1000 : ℝ) ≤ D.logX := by
  linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma ceil_x₁_le_a : ⌈D.x₁⌉₊ ≤ D.a := by
  apply Nat.ceil_le.mpr
  exact (Real.exp_le_exp.mpr (by
    linarith only [cols_scale D, D.scale.2.2.1, D.scale.2.2.2.1])).trans
    (inferInstance : D.HasLogLower D.a (D.logB + D.logX + 0)).out

private lemma cols_h_square : (D.n D.m + 2) * D.h ≤ D.h₂ ^ 2 := by
  have hx := cols_scale D
  have hN : (D.n D.m : ℝ) ≤ Real.exp (6 * D.logX) :=
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper (D.n D.m) (5.5 * D.logX + 12)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))
  have hE : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  have hE' : (2 : ℝ) ≤ Real.exp (6 * D.logX) := by
    linarith only [hx, Real.add_one_le_exp (6 * D.logX)]
  have hN' : (D.n D.m : ℝ) + 2 ≤ Real.exp (7 * D.logX) := calc
    _ ≤ 2 * Real.exp (6 * D.logX) := by linarith only [hN, hE']
    _ ≤ Real.exp D.logX * Real.exp (6 * D.logX) :=
      mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hh : (D.h : ℝ) ≤ Real.exp (40 * D.logX + 27) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
  have hL : Real.exp (80 * D.logX) ≤ (D.h₂ : ℝ) ^ (2 : ℕ) := by
    rw [show Real.exp (80 * D.logX) = Real.exp (40 * D.logX + 0) ^ (2 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out 2
  exact_mod_cast (show ((D.n D.m : ℝ) + 2) * (D.h : ℝ) ≤ (D.h₂ : ℝ) ^ 2 by
    calc
      _ ≤ Real.exp (7 * D.logX) * Real.exp (40 * D.logX + 27) :=
        mul_le_mul hN' hh (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (80 * D.logX) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hx])
      _ ≤ _ := hL)

private lemma cols_omega_inv_ge_one : 1 ≤ (P.bigOmega D.s / (D.gProd : ℝ))⁻¹ := by
  have hu : |P.bigOmega D.s| ≤ Real.exp 0 :=
    (inferInstance : D.HasLogUpper (P.bigOmega D.s) (0 : ℝ)).out
  have ho : (P.bigOmega D.s : ℝ) ≤ 1 := by
    simpa only [Real.exp_zero] using (le_abs_self (P.bigOmega D.s)).trans hu
  have hp : 0 < P.bigOmega D.s :=
    (Real.exp_pos _).trans_le (inferInstance : D.HasLogLower (P.bigOmega D.s) (-13 * D.logX)).out
  have hg : (1 : ℝ) ≤ (D.gProd : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ D.gProd)
  rw [inv_div]
  exact (le_div_iff₀ hp).2 (by simpa only [one_mul] using ho.trans hg)

private lemma cols_global_log_le_x :
    1 + Real.log ((D.gProd * D.N : ℕ) : ℝ) ≤ D.x := by
  have hx := cols_scale D
  have hx₁ : 0 < D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : 0 < D.logB := by linarith only [hx₁, D.scale.2.2.2.1]
  have gpos : (0 : ℝ) < (D.gProd : ℝ) := by exact_mod_cast (NeZero.pos D.gProd)
  have npos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast D.N_prime.pos
  have lg : Real.log (D.gProd : ℝ) ≤ 22 * D.logB :=
    (Real.log_le_iff_le_exp gpos).2 ((le_abs_self _).trans
      (inferInstance : D.HasLogUpper D.gProd (22 * D.logB)).out)
  have lb : D.logB ≤ Real.exp (D.logX / 100) := by
    rw [← Real.exp_log hb]
    exact Real.exp_le_exp.mpr (by linarith only [D.scale.2.1])
  have lg' : Real.log (D.gProd : ℝ) ≤ Real.exp (D.logX * 0.6) := calc
    _ ≤ 22 * D.logB := lg
    _ ≤ Real.exp (D.logX / 10) * Real.exp (D.logX / 100) :=
      mul_le_mul (by linarith only [hx, Real.add_one_le_exp (D.logX / 10)]) lb hb.le (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx])
  have ln : Real.log (D.N : ℝ) ≤ Real.exp (D.logX * 0.6) :=
    ((le_abs_self _).trans
      (inferInstance : D.HasLogUpper (Real.log D.N) (D.logX / 2 + D.logB.log + 32)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.1]))
  have e1 : 1 ≤ Real.exp (D.logX * 0.6) := by
    linarith only [hx, Real.add_one_le_exp (D.logX * 0.6)]
  rw [Nat.cast_mul, Real.log_mul gpos.ne' npos.ne']
  calc
    _ ≤ 3 * Real.exp (D.logX * 0.6) := by linarith only [lg', ln, e1]
    _ ≤ Real.exp (D.logX / 10) * Real.exp (D.logX * 0.6) :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hx, Real.add_one_le_exp (D.logX / 10)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx])

/-- The number m(∑_τ (st(a) − Ask(a, τ)) + kU) − |𝒯|·a·log N, τ over the set 𝒯 of tops; see
`Data.jetSize`, `Data.primeSum`, U = `Data.dirCost`. -/
noncomputable def heightPerRow := D.m * (∑ τ ∈ D.tops,
  (D.jetSize D.a - D.primeSum D.a τ) + D.k * D.dirCost) - #D.tops * D.a * .log D.N

/-- The set of primes p < x₁ with Legendre symbol (p|d) ≠ 1, the primes below x₁ that do not
split in K. -/
noncomputable abbrev nonsplitPrimes := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

/-- For y ≤ a, an infinite place σ and a natural number U ≥ ⌈x₁⌉, Ask(y, σ) = ∑ 2·ask_p(y,
σ)·log p over the primes p < U, with Ask = `Data.primeSum` and ask_p = `Data.localAsk` at p. -/
lemma primeSum_eq_sum_localAsk {U} (hU : ⌈D.x₁⌉₊ ≤ U) {y} σ (hy : y ≤ ↑D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.localAsk p y σ * .log p := by
  simp [primeSum, lambdaClass, Unique.eq_default, ← sum_subtype_eq_sum_filter]; set G := fun _ ↦ _
  have h0 : ∀ ν ∉ range ⌈D.x₁⌉₊, G ν = 0 := by simp [G]; grw [← (nominalWeight_mem_Icc ..).1]; bound
  convert tsum_eq_tsum_primes_of_support_subset_prime_powers (summable_of_ne_finset_zero h0) (by
    simp_all [G, vonMangoldt]) <;> rw [tsum_eq_sum]
  have hceil := ceil_x₁_le_a D
  grind [vonMangoldt.map_zero]; congr with ⟨p, hp⟩
  erw [mul_right_comm, ← mul_assoc, ← tsum_mul_left, ← succ_injective.tsum_eq (by aesop)]
  obtain ⟨rfl, _⟩ | ⟨_, ⟨⟩⟩ := @chiK_cases P.d p ⟨hp⟩ _ <;> simp_all [G, neg_one_pow_eq_ite,
    vonMangoldt_apply_pow, vonMangoldt_apply_prime] <;> grind
  simp +contextual (disch := grind [le_self_pow₀, Primes]) [h0]

/-- For j < m, row i (from 0) of the weight on X_{j+1} at τ has length at most h₂² plus: κ_τ(1)
+ b₁ + b₂ if i = 0, w_0(τ) if 0 < i < k, and nothing otherwise. -/
lemma diagramWeight_le_by_index {j} (hj : j < D.m) τ i :
  diagramWeight (rankAt (D.X (j + 1))) D.κ (τ, i) ≤ ite (i = 0)
  (D.κ τ 1) (ite (i < D.k) (D.w 0 τ) 0) + (ite (i = 0) (D.b₁ + D.b₂) 0 + D.h₂ ^ 2) := by
  grw [diagramWeight_apply, rankAt, card_X, n_mono _ hj, (ite_self _).ge.trans (κ_le ..)]
  simp [tsub_mul]
  have hbound := cols_h_square D
  grind

lemma norm_map_star_piG_sq : ‖σ (star (D.piG : P.K).1)‖ ^ 2 = D.gProd := by
  simpa [-RingHom.coe_comp, gProd, sq] using! congr(‖σ.toRingHom.comp (star P.K.val.1) $D.norm_piG‖)

/-- For natural numbers l ≤ r + e, the Stirling term st = `Data.jetSize` satisfies st(l) ≤ st(r)
+ e·(log(r + e + 1) − log(Ω/g)), with Ω = `Parameters.bigOmega` and g = g₀g₁. -/
lemma jetSize_le_add {l r e : ℕ} (h : l ≤ r + e) :
    D.jetSize l ≤ D.jetSize r + (.log (↑(r + e) + 1) - (P.bigOmega D.s / D.gProd).log) * e := by
  grw [jetSize, jetSize, factorial_le h, ← factorial_mul_ascFactorial,
    (ascFactorial_le_pow_add ..).trans (by grw [le_succ (_ + _)])]
  simp (disch := positivity) [log_mul]; rify at h
  nlinarith [(P.bigOmega D.s / D.gProd).log_inv ▸ log_nonneg (cols_omega_inv_ge_one D)]

private lemma cols_class_scales :
    (D.f : ℝ) ≤ Real.exp (12 * D.logX) ∧
      (D.n D.m : ℝ) ≤ Real.exp (6 * D.logX) ∧
      (towerDeg D.s : ℝ) ≤ Real.exp (12 * D.logX) := by
  have hx := cols_scale D
  refine ⟨?_, ?_, ?_⟩
  · exact ((le_abs_self _).trans
      (inferInstance : D.HasLogUpper D.f (11 * D.logX + (D.logB.log / 5 + P.c))).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1]))
  · exact ((le_abs_self _).trans
      (inferInstance : D.HasLogUpper (D.n D.m) (5.5 * D.logX + 12)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))
  · exact ((le_abs_self _).trans
      (inferInstance : D.HasLogUpper (towerDeg D.s) (11 * D.logX + D.logB.log / 5)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.1]))

private lemma cols_core_class_bound :
    4 * (D.f : ℝ) * (2 * (D.n D.m : ℝ)) ^ 2 ≤ Real.exp (27 * D.logX) := by
  have hx := cols_scale D
  obtain ⟨hf, hn, _⟩ := cols_class_scales D
  have h2 : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  have h4 : (4 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  have hN : 2 * (D.n D.m : ℝ) ≤ Real.exp (7 * D.logX) := calc
    _ ≤ Real.exp D.logX * Real.exp (6 * D.logX) :=
      mul_le_mul h2 hn (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp D.logX * Real.exp (12 * D.logX)) * Real.exp (7 * D.logX) ^ (2 : ℕ) :=
      mul_le_mul (mul_le_mul h4 hf (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (pow_le_pow_left₀ (by positivity) hN 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma cols_log_discr_bound :
    Real.log ((1 + 2 * (6 * P.N₀ * towerDeg D.s * P.d * (D.f * 2 * D.n D.m) ^ 2) ^ 3 : ℕ) : ℝ) ≤
      Real.exp (2 * D.logX) := by
  have hx := cols_scale D
  obtain ⟨hf, hn, ht⟩ := cols_class_scales D
  have hc : P.c ≤ Real.exp D.logX := by
    linarith only [hx, D.scale.1, D.scale.2.1, Real.add_one_le_exp D.logX]
  have h2 : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  have h6 : (6 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
  have hF : (D.f : ℝ) * 2 * (D.n D.m : ℝ) ≤ Real.exp (19 * D.logX) := calc
    _ ≤ (Real.exp (12 * D.logX) * Real.exp D.logX) * Real.exp (6 * D.logX) :=
      mul_le_mul (mul_le_mul hf h2 (by norm_num) (Real.exp_pos _).le) hn (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hC : 6 * (P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (P.d : ℝ) ≤ Real.exp (15 * D.logX) := calc
    _ ≤ Real.exp D.logX * Real.exp D.logX * Real.exp (12 * D.logX) * Real.exp D.logX :=
      mul_le_mul (mul_le_mul
        (mul_le_mul h6 ((c_ge (P := P)).2.1.trans hc) (Nat.cast_nonneg _) (Real.exp_pos _).le)
        ht (Nat.cast_nonneg _) (by positivity)) ((c_ge (P := P)).2.2.1.trans hc) (Nat.cast_nonneg _)
        (by positivity)
    _ = _ := by repeat rw [← Real.exp_add]; congr 1; ring
  let B : ℝ := 6 * (P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (P.d : ℝ) * ((D.f : ℝ) * 2 * (D.n D.m : ℝ)) ^ 2
  have hB : B ≤ Real.exp (53 * D.logX) := calc
    _ ≤ Real.exp (15 * D.logX) * Real.exp (19 * D.logX) ^ (2 : ℕ) :=
      mul_le_mul hC (pow_le_pow_left₀ (by positivity) hF 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hB' : 2 * B ^ 3 ≤ Real.exp (160 * D.logX) := calc
    _ ≤ Real.exp D.logX * Real.exp (53 * D.logX) ^ (3 : ℕ) :=
      mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hB 3) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hlim : 1 + 2 * B ^ 3 ≤ Real.exp (161 * D.logX) := calc
    _ ≤ 2 * Real.exp (160 * D.logX) := by
      linarith only [hB', Real.add_one_le_exp (160 * D.logX), hx]
    _ ≤ Real.exp D.logX * Real.exp (160 * D.logX) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < 1 + 2 * B ^ 3 := by positivity
  have hlog := (Real.log_le_iff_le_exp hpos).2 hlim
  push_cast
  change Real.log (1 + 2 * B ^ 3) ≤ _
  refine hlog.trans ?_
  calc
    _ ≤ Real.exp D.logX * Real.exp D.logX :=
      mul_le_mul (by linarith only [hx, Real.add_one_le_exp D.logX])
        (by linarith only [Real.add_one_le_exp D.logX]) (by linarith only [hx]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private lemma cols_total_class_bound :
    4 * (D.f : ℝ) * (2 * (D.n D.m : ℝ)) ^ 2 *
      Real.log ((1 + 2 * (6 * P.N₀ * towerDeg D.s * P.d * (D.f * 2 * D.n D.m) ^ 2) ^ 3 : ℕ) : ℝ) ≤
      D.x ^ 29 := by
  have hnon : 0 ≤
      Real.log ((1 + 2 * (6 * P.N₀ * towerDeg D.s * P.d * (D.f * 2 * D.n D.m) ^ 2) ^ 3 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ (1 + 2 * _ ^ 3 : ℕ) by omega))
  calc
    _ ≤ Real.exp (27 * D.logX) * Real.exp (2 * D.logX) :=
      mul_le_mul (cols_core_class_bound D) (cols_log_discr_bound D) hnon (Real.exp_pos _).le
    _ = Real.exp (29 * D.logX) := by rw [← Real.exp_add]; congr 1; ring
    _ = D.x ^ 29 := by rw [← Real.exp_nat_mul]; norm_num [Data.x]

private lemma cols_level_class_bound :
    (2 * (D.n D.m : ℝ)) ^ 2 * 2 * (D.f : ℝ) ≤ D.x ^ 29 := by
  have hN : (0 : ℝ) ≤ (2 * (D.n D.m : ℝ)) ^ 2 * (D.f : ℝ) := by positivity
  calc
    _ ≤ 4 * (D.f : ℝ) * (2 * (D.n D.m : ℝ)) ^ 2 := by nlinarith only [hN]
    _ ≤ Real.exp (27 * D.logX) := cols_core_class_bound D
    _ ≤ Real.exp (29 * D.logX) := Real.exp_le_exp.mpr (by linarith only [cols_scale D])
    _ = D.x ^ 29 := by rw [← Real.exp_nat_mul]; norm_num [Data.x]

/-- Let G ≥ 1 be an integer and n an index set of size at most 2𝗇_m. If K contains the principal
level K(G), then I_n has at most exp(x^29(1 + log G)) classes at level K. -/
lemma card_stdClasses_le_exp_mul_log (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m) (h :
  principalLevel n G ≤ K) : Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + .log G)) := by
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨out⟩
  have := FiniteIndex.mk (relIndex_ne_zero_of_isLevel _ ∘ relIndex_eq_zero_of_le_left h)
  grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (Kf ..) K), card_prod, ← index,
    ← relIndex, relIndex_le_of_le_left h, relIndex_principalLevel_le, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
    card_classes_le P.cycloConductor_mem_different, shortBasisConst, hn, hn, ← le_exp_of_log_le] <;>
    simp [-cast_add, NeZero.one_le, NeZero.pos, ne, log_mul, mul_add, ← mul_assoc]
  gcongr
  · exact cols_total_class_bound D
  · exact cols_level_class_bound D

lemma card_stdClasses_le_exp (h : principalLevel n (D.piGBar * D.π) ≤ K) (hn : Fintype.card n ≤
  D.n D.m := by simpa using D.nat_le_of_hasLogBound) : Nat.card (StdClasses K) ≤ exp (D.x ^ 30) :=
  (D.card_stdClasses_le_exp_mul_log (D.gProd * D.N) (by lia) (by
  grw [← h, principalLevel_le_of_dvd]; simp [← piGBar_mul_star, ← π_mul_star, mul_dvd_mul])).trans
  (Real.exp_le_exp.mpr (by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left (cols_global_log_le_x D) (by positivity)))

/-- The allowed loss err(p): 3·loss(p) for a non-split prime p < x₁ (`Data.loss`, with the
factor m if p is short), otherwise 4mfb for p = N, and 0 for every other p. -/
noncomputable def allowedLoss p :=
  ite (p ∈ D.nonsplitPrimes) (3 * D.loss p) (ite (p = D.N) (4 * D.m * D.f * D.b) 0)

private lemma cols_harmonic_budget :
    3 * (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 2 * D.logX₁ * 2 *
      (4 * ∑ i ∈ Icc 1 ⌊D.x₁⌋₊, (i : ℝ)⁻¹) ≤ D.budget := by
  have hx := cols_scale D
  have hy : (1000 : ℝ) ≤ D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : 0 < D.logB := by linarith only [hy, D.scale.2.2.2.1]
  have yp : 0 < D.logX₁ := by linarith only [hy]
  have h1 : 1 ≤ D.x₁ := Real.one_le_exp yp.le
  have harm : (∑ i ∈ Icc 1 ⌊D.x₁⌋₊, (i : ℝ)⁻¹) ≤ 1 + D.logX₁ := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Real.log_exp] using
      harmonic_floor_le_one_add_log D.x₁ h1
  have pow6 : D.logX₁ ^ 6 ≤ D.logB := calc
    _ = Real.exp ((6 : ℝ) * Real.log D.logX₁) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log yp]
    _ ≤ Real.exp (Real.log D.logB) := Real.exp_le_exp.mpr D.scale.2.2.2.2
    _ = _ := Real.exp_log hb
  have pow4 : (48 : ℝ) ≤ D.logX₁ ^ 4 :=
    (show (48 : ℝ) ≤ (1000 : ℝ) ^ 4 from by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hy 4)
  have cH : 24 * D.logX₁ * (∑ i ∈ Icc 1 ⌊D.x₁⌋₊, (i : ℝ)⁻¹) ≤ D.logB := calc
    _ ≤ 24 * D.logX₁ * (1 + D.logX₁) := mul_le_mul_of_nonneg_left harm (by positivity)
    _ ≤ 48 * D.logX₁ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (show 1 + D.logX₁ ≤ 2 * D.logX₁ by linarith only [hy])
        (show 0 ≤ 24 * D.logX₁ by positivity)
      nlinarith only [h]
    _ ≤ D.logX₁ ^ 4 * D.logX₁ ^ 2 :=
      mul_le_mul_of_nonneg_right pow4 (by positivity)
    _ = D.logX₁ ^ 6 := by ring
    _ ≤ _ := pow6
  calc
    _ = ((D.f : ℝ) * (D.a : ℝ) * D.logB ^ 2) *
      (24 * D.logX₁ * (∑ i ∈ Icc 1 ⌊D.x₁⌋₊, (i : ℝ)⁻¹)) := by ring
    _ ≤ ((D.f : ℝ) * (D.a : ℝ) * D.logB ^ 2) * D.logB :=
      mul_le_mul_of_nonneg_left cH (by positivity)
    _ = D.budget := by unfold Data.budget; ring

private lemma cols_level_prime_loss :
    4 * (D.m : ℝ) * (D.f : ℝ) * D.b * Real.log (D.N : ℝ) ≤
      3 * (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 2 * D.logX₁ * 2 := by
  have hx := cols_scale D
  have hy : (1000 : ℝ) ≤ D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : (1000 : ℝ) ≤ D.logB := by linarith only [hy, D.scale.2.2.2.1]
  have hmp : (D.m : ℝ) ^ 2 ≤ 4 * D.x := calc
    _ ≤ (2 * Real.exp (D.logX / 2)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) D.m_mem.2 2
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num [Data.x]
      congr 1
      ring
  have ha : D.b * D.x ≤ (D.a : ℝ) := by
    change Real.exp D.logB * Real.exp D.logX ≤ _
    rw [← Real.exp_add]
    have ha' : Real.exp (D.logB + D.logX + 0) ≤ (D.a : ℝ) :=
      (inferInstance : D.HasLogLower D.a (D.logB + D.logX + 0)).out
    simpa only [add_zero] using ha'
  have hBY : (80 : ℝ) ≤ D.logB * D.logX₁ := calc
    _ ≤ D.logB := by linarith only [hb]
    _ = D.logB * 1 := by rw [mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hy]) (by linarith only [hb])
  have hD : 480 * D.logB ≤ 6 * D.logB ^ 2 * D.logX₁ := by
    have h := mul_le_mul_of_nonneg_right hBY (show 0 ≤ D.logB by linarith only [hb])
    nlinarith only [h]
  calc
    _ ≤ (4 * (D.m : ℝ) * (D.f : ℝ) * D.b) * (30 * (D.m : ℝ) * D.logB) :=
      mul_le_mul_of_nonneg_left D.log_N_mem_Icc.2 (by positivity)
    _ = (120 * (D.f : ℝ) * D.b * D.logB) * (D.m : ℝ) ^ 2 := by ring
    _ ≤ (120 * (D.f : ℝ) * D.b * D.logB) * (4 * D.x) :=
      mul_le_mul_of_nonneg_left hmp (by positivity)
    _ = ((D.f : ℝ) * (D.b * D.x)) * (480 * D.logB) := by ring
    _ ≤ ((D.f : ℝ) * (D.a : ℝ)) * (6 * D.logB ^ 2 * D.logX₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hD (by positivity) (by positivity)
    _ = _ := by ring

/-- For every finite set U of natural numbers, ∑_{p∈U} err(p) log p ≤ fa(log b)³, with
err = `Data.allowedLoss` the allowed loss; the bound is `Data.budget`. -/
lemma sum_allowedLoss_mul_log_le U : ∑ p ∈ U, D.allowedLoss p * .log p ≤ D.budget := by
  obtain := (HasLogBound.pos D : 0 < D.logX₁).le, D.hasLogUpper_of_le_of_nonneg
    (log_exp _ ▸ harmonic_eq_sum_Icc ▸ harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound)
  grw [sum_le_sum fun p _ ↦ ?_, (Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4).sum_fiberwise_eq_sum_filter _
    (fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!)
    (3 * D.f * D.a * D.logB ^ 2 * _ * 2 / ·.1), filter_subset]
  simp_all [sum_product, division_def, ← mul_sum]; exact cols_harmonic_budget D
  simp [allowedLoss, lt_ceil]; split_ifs with h h
  · obtain := h.2.1.two_le, le_floor h.1.le
    rsuffices ⟨u, a, b⟩ : ∃ u ∈ @filter .., @ite .. ≤ 2 * p / Prod.fst u
    grw [loss, b, ← single_le_sum (by bound) a, h.1, log_exp, cast_div_le]; simp [field]
    split; obtain ⟨c, _⟩ | ⟨c, _⟩ := ‹_› <;> [use (c, 3); use (c, 1)] <;>
      grind [c.div_lt_iff_lt_mul, mul_le_mul_left c D.le_m]
    use (p, 2); grind [mul_div_left]
  grw [h, ← single_le_sum (by bound) (a := (1, 0)) (by simpa)]
  exacts [(by simpa using cols_level_prime_loss D), by positivity]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
