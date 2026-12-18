import ResearchSupport.GRHSource.Lib.CM.Genus.QuadraticZeta

set_option maxHeartbeats 8000000

/-! Heights of families indexed by ℓ-adic embeddings; product formula. A height bound is defined,
through one auxiliary nonzero number, for families of complex numbers indexed by the isomorphisms of
C with an algebraic closure of Q_ℓ; bounds add in products and any bound for the constant family 1
is nonnegative (product formula). The product formula through a
norm and adelic norms changed place by place are standard. Related work: Gaudron, Pentes des fibrés
vectoriels adéliques, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006; K.
Conrad, Zorn's lemma and some applications II, notes.

This file: Heights of families indexed by ℓ-adic embeddings: additivity and product formula. -/

open Filter Finset IntermediateField Module Real AdjoinSimple

/-- The pairs of a prime l and a field isomorphism ι from ℂ to the algebraic closure of ℚ_l;
families of complex numbers are indexed by them. -/
abbrev PrimePadicIso := Σ l : Nat.Primes, ℂ ≃+* PadicAlgCl l

/-- The family y has height at most c: some H ≠ 0 and reals α, e_l have |σH| ≤ exp α for σ ∈ Aut
ℂ, |ι(H·y_ι)| ≤ exp e_l for ι : ℂ ≅ ℚ̄_l, and α + Σ_{primes l<M} e_l ≤ c for all large M. -/
def HeightLe c (y : _ → ℂ) := ∃ᵉ (H) (α) (e : ℕ → ℝ), H ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ α.exp) ∧
  (∀ ι : PrimePadicIso, ‖ι.2 (H * y ι)‖ ≤ (e ι.1).exp) ∧ ∀ᶠ M in atTop,
  α + ∑ l ∈ range M with l.Prime, e l ≤ c

/-- The product formula for ℚ, in logarithms: for a rational q ≠ 0 whose numerator (in absolute
value) and denominator are less than M, log |q| plus the sum of log |q|_p over the primes p
< M is zero. -/
lemma log_product_formula {M} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) : log q + ∑ p ∈ range M with
  p.Prime, log (padicNorm p q) = 0 := have := (congr(log $(Nat.prod_pow_prime_padicValNat · · M ·)))
  by by_cases q = 0 <;> simp_all [log_prod, padicValRat, padicValInt, sub_mul, q.cast_def, log_div]

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- Monotonicity of the height: if the family y has height at most c, c ≤ c', and |ι(y'_ι)| ≤
|ι(y_ι)| for every prime l and ι : ℂ ≅ ℚ̄_l, then y' has height at most c'. -/
lemma HeightLe.mono (h : HeightLe c y) (hc : c ≤ c') (hy : ∀ ι :
  PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y' := h.imp fun _ ↦ by gcongr; aesop

/-- If reals e_l have sum at most c over every finite set of primes, and |ι(y_ι)| ≤ exp(e_l) for
every prime l and isomorphism ι of ℂ with the algebraic closure of ℚ_l, then the family y
has height at most c. -/
lemma HeightLe.of_le {e : ℕ → ℝ} (he : ∀ T, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h : ∀ ι : PrimePadicIso, ‖ι.2 (y ι)‖ ≤ exp (e ι.1)) : HeightLe c y := ⟨1, 0, e, by aesop⟩

/-- Subadditivity of the height: if the families y and y' have heights at most c and c', then their
pointwise product yy' has height at most c + c'. -/
lemma HeightLe.mul : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y') :=
  fun ⟨H, α, e, a⟩ ⟨K, β, f, b⟩ ↦
  ⟨H * K, α + β, e + f, by simp_all [exp_add, mul_le_mul, exp_nonneg, mul_mul_mul_comm H K]
                           use a.2.2.2.choose + b.2.2.2.choose; grind⟩

/-- Height bounds add in finite products: if y_i has height at most c_i for each i in a finite
set s, then ∏_{i∈s} y_i has height at most ∑_{i∈s} c_i. -/
lemma HeightLe.prod {ι s} {c y : ι → _} (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s,
  c i) (∏ i ∈ s, y i) := by induction s using cons_induction <;> simp_all [mul, @of_le _ _ 0]

/-- If the family y has height at most c, then for every natural number n the family yⁿ, with
terms y_ι^n, has height at most n·c. -/
lemma HeightLe.pow (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := Iio n) fun _ _ ↦ h

private lemma compact_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (h_alg : IsAlgebraic ℚ H) {b : ℝ}
    (hb : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp b) :
    ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ ≤ exp (finrank ℚ ℚ⟮H⟯ * b) := by
  have : NumberField ℚ⟮H⟯ := { to_finiteDimensional := adjoin.finiteDimensional h_alg.isIntegral }
  have conj_le (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : ‖σ (gen ℚ H)‖ ≤ exp b := by
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* F, ∀ a : ℚ⟮H⟯, ι a = σ a :=
      exists_ringEquiv_extend hF ℚ⟮H⟯.val.toRingHom σ Subtype.val_injective σ.injective
    simpa [← hι] using hb ι
  calc _ = ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, ‖σ (gen ℚ H)‖ := by rw [Algebra.norm_eq_prod_embeddings, norm_prod]
    _ ≤ ∏ _σ : ℚ⟮H⟯ →ₐ[ℚ] F, exp b := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ conj_le σ
    _ = exp (finrank ℚ ℚ⟮H⟯ * b) := by simp [exp_nat_mul]

/-- Product formula: if the constant family 1 has height at most c, then c ≥ 0.

Heights of families indexed by ℓ-adic embeddings; product formula. -/
lemma HeightLe.nonneg (h : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, hα, he, h_sum⟩ := h
  have h_padic (l : ℕ) [hl : Fact l.Prime] (ι : ℂ ≃+* PadicAlgCl l) :
      ‖ι H‖ ≤ exp (e l) := by
    simpa using he ⟨⟨l, hl.out⟩, ι⟩
  have h_alg : IsAlgebraic ℚ H := isAlgebraic_of_padic (by simpa using h_padic 2)
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let n : ℕ := finrank ℚ ℚ⟮H⟯
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.2 (by simpa [Subtype.ext_iff] using hH)
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    simpa using compact_norm_gen_le rfl h_alg hα
  have h_fin (l : ℕ) (hl : l.Prime) : log (padicNorm l q) ≤ n * e l := by
    have : Fact l.Prime := ⟨hl⟩
    rw [← Padic.eq_padicNorm, log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq)),
      ← PadicAlgCl.norm_extends]
    exact compact_norm_gen_le mk_complex_eq_mk_padicAlgCl h_alg (h_padic l)
  obtain ⟨M, hM, hqM⟩ := (h_sum.and (eventually_gt_atTop (q.num.natAbs ⊔ q.den))).exists
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 (finrank_pos : 0 < n))
  calc 0 = log q + ∑ l ∈ range M with l.Prime, log (padicNorm l q) :=
      (log_product_formula (q := q) hqM).symm
    _ ≤ n * α + ∑ l ∈ range M with l.Prime, n * e l :=
      add_le_add h_inf (sum_le_sum fun l hl ↦ h_fin l (mem_filter.1 hl).2)
    _ = n * (α + ∑ l ∈ range M with l.Prime, e l) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left hM n.cast_nonneg

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
