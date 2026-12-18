import ResearchSupport.GRHSource.New.Exchange.TriangleLevelExponent

/-! This file: Galois conjugate of the lift is the lift for the conjugate Hecke character. Galois
conjugates of the lift's squared norm: factorials over periods, error bounded below. -/

open Finset G LValueData Matrix Parameters Prod Real Space

private lemma mapLiftRename {P s} {n : Type} [Fintype n] (X : LValueData (E P s) n)
    (e : Equiv.Perm (P.Φ s)) {μ ψ} is unr :
    let Y := LValueData.mk X.1 (X.jetDeg <| e.symm ·) μ ψ is X.one_lt_card unr
    ∀ F : MvPowerSeries (P.Φ s × n × Unit) ℂ,
      schurJet X.auxPair.κ (F.rename (Prod.map e.symm id)) =
      (schurJet Y.auxPair.κ F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _) := by
  intro Y F
  ext
  apply jet_rename (Equiv.prodCongr _ 1).toEmbedding
  rw [map_schur Y.isLiftWeight.1, schur_apply_eq_prod X.isLiftWeight.1, ← e.symm.prod_comp,
    schur_apply_eq_prod Y.isLiftWeight.1]
  simp
  rfl

private lemma mapLiftJetScalar {P s} {n : Type} [Fintype n] (X : LValueData (E P s) n)
    (e : Equiv.Perm (P.Φ s)) {μ ψ} is unr {σ : ℂ →+* ℂ} {a t : ℂ}
    {f g : 𝒮 ((stdSpace (E P s) Unit).hom (stdSpace (E P s) n))}
    (hJ : IsJetConjugate (V := (stdSpace (E P s) Unit).hom (stdSpace (E P s) n))
      σ e (P.jetScale s) t f (a • g)) :
    let Y := LValueData.mk X.1 (X.jetDeg <| e.symm ·) μ ψ is X.one_lt_card unr
    ∀ (i : WeylIndex n X.auxPair.κ),
      σ (P.jetScale s) ^ (∑ τ, X.jetDeg τ) *
        σ ((schurJet X.auxPair.κ (jetSeries _ 1 f) *ᵥ 1) i) =
      t ^ (∑ τ, X.jetDeg τ) * a *
        (schurJet Y.auxPair.κ (jetSeries _ 1 g) *ᵥ 1) (i <| e.symm ·) := by
  intro Y i
  have hJet := congr((schurJet X.auxPair.κ $hJ *ᵥ 1) i)
  rw [mapLiftRename X e (μ := μ) (ψ := ψ) is unr, submatrix_mulVec_equiv,
    schurJet_jetSeries_eq_smul Y.isLiftWeight] at hJet
  simpa [Equiv.piCongrLeft'_apply, entrywise, ← map_schurJet X.isLiftWeight, AuxPair.κ, mul_sum,
    mixedWeight, Y, X.one_lt_card, boxes, schurJet_jetSeries_eq_smul X.isLiftWeight (jetScale ..),
    mul_assoc (_ ^ _), Equiv.sum_comp] using! hJet

private lemma mapLiftLeftRatio {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] {m : ℕ} (σ : ℂ →+* ℂ) (g : Gf E Unit)
    (hm : Fintype.card n = 2 * m) :
    multiplierRatio σ (G.onHom (s := (1 : Unit → ℤˣ)) (s' := (1 : n → ℤˣ)) ((1, g), 1)).2 =
      ((WeilData.upsilonU1.1 (detFin 1 g⁻¹) : ℂ) /
        σ (WeilData.upsilonU1.1 (detFin 1 g⁻¹))) ^ m := by
  calc
    _ = multiplierRatio σ g⁻¹ ^ Fintype.card n := by
      unfold multiplierRatio
      rw [finMultiplier_onHom_left, map_pow, div_pow]
    _ = _ := by rw [hm, pow_mul, multiplierRatio_sq]

private lemma mapLiftUnitDetInv {E : Type} [Field E] [CMType E] (g : Gf E Unit) :
    detFin (1 : Unit → ℤˣ) g⁻¹ = (detFin (1 : Unit → ℤˣ) g)⁻¹ := by
  change G.det (s := (1 : Unit → ℤˣ)) (1, g⁻¹) = (G.det (s := (1 : Unit → ℤˣ)) (1, g))⁻¹
  rw [← map_inv] <;> exact congrArg _ (Prod.ext inv_one.symm rfl)

private lemma mapLiftCharScalar {a x y b r l : ℂ} (m : ℕ)
    (hy : y ≠ 0) (hb : b ≠ 0) :
    (a * y ^ m)⁻¹ * ((x⁻¹ / y⁻¹) ^ m * (r * l)) =
      (l * b * r) * (a * x ^ m * b)⁻¹ := by
  simp only [div_eq_mul_inv, inv_inv, mul_pow, inv_pow, mul_inv]
  calc
    _ = a⁻¹ * (x ^ m)⁻¹ * (r * l) * ((y ^ m)⁻¹ * y ^ m) := by ac_rfl
    _ = a⁻¹ * (x ^ m)⁻¹ * (r * l) * (b * b⁻¹) := by
      rw [inv_mul_cancel₀ (pow_ne_zero _ hy), mul_inv_cancel₀ hb]
    _ = _ := by ac_rfl


private lemma mapLiftFiniteCharacter {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] {m : ℕ} (σ : ℂ →+* ℂ) (μ ν : AutChar E)
    (g k : Gf E Unit) (hm : Fintype.card n = 2 * m)
    (hb : (ν.1 (detFin (1 : Unit → ℤˣ) g) : ℂ) =
      σ (μ.1 (detFin (1 : Unit → ℤˣ) g))) (r l : ℂ) :
    σ (((rankTwist μ n).1 (detFin (1 : Unit → ℤˣ) g) : ℂ)⁻¹) *
      ((((WeilData.upsilonU1.1 (detFin (1 : Unit → ℤˣ) g⁻¹) : ℂ) /
          σ (WeilData.upsilonU1.1 (detFin (1 : Unit → ℤˣ) g⁻¹))) ^ m) * (r * l)) =
    (l * ((rankTwist ν n).1 (detFin (1 : Unit → ℤˣ) k⁻¹) : ℂ) * r) *
      (((rankTwist ν n).1 (detFin (1 : Unit → ℤˣ) (g * k⁻¹)) : ℂ)⁻¹) := by
  let d := detFin (1 : Unit → ℤˣ) g
  let a : ℂ := ν.1 d
  let x : ℂ := WeilData.upsilonU1.1 d
  let b : ℂ := (rankTwist ν n).1 (detFin (1 : Unit → ℤˣ) k⁻¹)
  have hm' : Fintype.card n / 2 = m := by omega
  have hx0 : x ≠ 0 := Circle.coe_ne_zero _
  have hb0 : b ≠ 0 := Circle.coe_ne_zero _
  have hX : σ ((rankTwist μ n).1 d : ℂ) = a * (σ x) ^ m := by
    dsimp only [a, x]
    rw [show (ν.1 d : ℂ) = σ (μ.1 d) from hb]
    simp [rankTwist, hm']
  have hY : ((rankTwist ν n).1 d : ℂ) = a * x ^ m := by
    simp [a, x, rankTwist, hm']
  have hG : detFin (1 : Unit → ℤˣ) (g * k⁻¹) =
      d * detFin (1 : Unit → ℤˣ) k⁻¹ := by
    change G.det (s := (1 : Unit → ℤˣ)) (1, g * k⁻¹) =
      G.det (1, g) * G.det (1, k⁻¹)
    rw [← map_mul] <;> simp
  have hY' : ((rankTwist ν n).1 (detFin (1 : Unit → ℤˣ) (g * k⁻¹)) : ℂ) =
      a * x ^ m * b := by
    rw [hG, map_mul, Circle.coe_mul, hY]
  rw [map_inv₀, show σ ((rankTwist μ n).1 (detFin (1 : Unit → ℤˣ) g) : ℂ) =
      a * (σ x) ^ m from hX, mapLiftUnitDetInv, map_inv, Circle.coe_inv, map_inv₀, hY']
  exact mapLiftCharScalar (r := r) (l := l) m ((map_ne_zero σ).2 hx0) hb0

private lemma mapLiftOmegaPair {E : Type} [Field E] [CMType E] [WeilData E]
    {k : Type} [Fintype k] {s : k → ℤˣ} (V : Space E k s) (σ : ℂ →+* ℂ)
    (L : 𝒮 V →ₛₗ[σ] 𝒮 V) (hΩ : ∀ᵉ (f ∈ V.finitePart) (g),
      L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f))
    (p q : Gf E k) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    L (V.ω (1, p) (V.ω (1, q) f)) =
      (multiplierRatio σ p * multiplierRatio σ q) •
        V.ω (1, p) (V.ω (1, q) (L f)) := by
  rw [hΩ _ (omega_mem_finitePart q hf) p, hΩ _ hf q]
  simp only [map_smul, smul_smul]

private lemma mapLiftFiniteTransport {P s} {n : Type} [Fintype n]
    (X : LValueData (E P s) n) (e : Equiv.Perm (P.Φ s)) {μ : AutChar (E P s)} {ψ m} is unr
    (σ : Gal(ℂ/K P)) (hm : Fintype.card n = 2 * m) (hψ : IsEmpty X.1.TwistIndex)
    (hb : ∀ u, u.1.1 = 1 → μ.1 u = σ (X.μ.1 u)) (l : ℂ)
    (z : unitary (𝔸f (E P s))) :
    let V := (stdSpace (E P s) Unit).hom (stdSpace (E P s) n)
    let Y := LValueData.mk X.1 (X.jetDeg <| e.symm ·) μ ψ is X.one_lt_card unr
    ∀ (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V),
      (∀ᵉ (f ∈ V.finitePart) (g),
        L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f)) →
      (∀ Ψ, IsSchwartzBruhat X.1.places Ψ →
        L (V.name X.1.places Ψ V.vacElem) =
          l • V.ω (1, scalarFin (n × Unit) z) (V.name X.1.places (σ ∘ Ψ) V.vacElem)) →
      ∀ (g₀ : Gf (E P s) Unit) (h : Gf (E P s) n),
        let g₁ := g₀ * scalarFin Unit z⁻¹
        let f₀ := pairWeilFinite (stdSpace (E P s) Unit) (stdSpace (E P s) n)
          X.auxPair.a X.auxPair.b (g₀, h) X.auxPair.auxDatum
        let f₁ := pairWeilFinite (stdSpace (E P s) Unit) (stdSpace (E P s) n)
          Y.auxPair.a Y.auxPair.b (g₁, h) Y.auxPair.auxDatum
        let c₀ : ℂ := (l * Y.auxPair.b.1
          (G.det (s := (1 : Unit → ℤˣ)) (1, (scalarFin Unit z)⁻¹))) *
          multiplierRatio σ (onHom (s := X.auxPair.signs) (s' := 1) (1, 1, h)).2
        L f₀.1 = c₀ • f₁.1 := by
  intro V Y L hOmega hName g₀ h g₁ f₀ f₁ c₀
  have haX : X.auxPair.a = 1 := by simp [AuxPair.a, negCount]
  have haY : Y.auxPair.a = 1 := by simp [AuxPair.a, negCount]
  dsimp only [f₀, f₁, g₁, c₀]
  simp only [haX, haY, pairWeilFinite_apply_apply_coe, pairWeil_apply]
  rw [show G.onHom ((_, _ * _), _) = _ by simpa using ((map_mul _ ((1, _), 1, h) _).trans
      congr(_ * $(onHom_scalarFin z⁻¹ 1))), onHom_fin, ← fst_mul_snd (_, _)]
  let p : Gf (E P s) (n × Unit) :=
    (G.onHom (s := (1 : Unit → ℤˣ)) (s' := (1 : n → ℤˣ)) ((1, g₀), 1)).2
  let q : Gf (E P s) (n × Unit) :=
    (G.onHom (s := (1 : Unit → ℤˣ)) (s' := (1 : n → ℤˣ)) (1, 1, h)).2
  have hv : (X.auxPair.auxDatum.1 : 𝒮 V) ∈ V.finitePart := X.auxPair.auxDatum.2
  have ho := mapLiftOmegaPair V (σ : ℂ →+* ℂ) L hOmega p q hv
  have hn := hName
  dsimp only [V, p, q] at ho
  dsimp only [V] at hn
  simp only [map_smulₛₗ, snd_mul, ← one_mk_mul_one_mk, mul_apply_eq_comp,
    pairChar_apply, map_mul]
  erw [ho]
  simp only [map_smul, smul_smul, AuxPair.auxDatum, places_levelModulus,
    liftFn_eq_residueDatum, hn, isSchwartzBruhat_residueDatum _ X.apart.2]
  have hd : (detFin (1 : Unit → ℤˣ) g₀).1.1 = 1 := by simp [detFin] <;> rfl
  have hChar := mapLiftFiniteCharacter (n := n) (σ : ℂ →+* ℂ) X.μ μ g₀
    (scalarFin Unit z) hm (hb _ hd)
    (multiplierRatio σ (onHom (s := X.auxPair.signs) (s' := 1) (1, 1, h)).2) l
  have hRatio := mapLiftLeftRatio (n := n) (σ : ℂ →+* ℂ) g₀ hm
  rw [← hRatio] at hChar
  have hDet : detFin (1 : Unit → ℤˣ) (g₀ * (scalarFin Unit z)⁻¹) =
      detFin (1 : Unit → ℤˣ) g₀ * detFin (1 : Unit → ℤˣ) (scalarFin Unit z)⁻¹ := by
    change G.det (s := (1 : Unit → ℤˣ)) (1, g₀ * (scalarFin Unit z)⁻¹) =
      G.det (1, g₀) * G.det (1, (scalarFin Unit z)⁻¹)
    rw [← map_mul] <;> simp
  rw [hDet] at hChar
  have hOne u : ((1 : AutChar (E P s)).1 u : ℂ) = 1 := rfl
  congr 1
  · simpa only [AuxPair.b, Y, detFin, map_mul, Circle.coe_mul, Circle.coe_one, hOne,
      map_one, inv_one, mul_one, one_mul, mul_assoc, map_inv] using hChar
  · congr with
    simp [Y, univ_eq_empty, residueDatum, AuxPair.resDetDatum, apply_ite σ] <;> rfl

/-- Galois action on Ξ. Given n, places S with Q empty and σ ∈ Aut(ℂ/K), there are t, l ≠ 0, u with
|t| = Ω^{−1/2} such that, if |n| = 2m, X is on S and μ = σ∘X.μ at finite points, σ(per^D
Ξ(h)_i) = t^D·l·(μυ^m)(u)·(σΔ(h)/Δ(h))·Ξ′(h)_{i′}; D = ∑ dg, Ξ′ the lift for μ, places permuted by
σ; Ξ = `LValueData.trivialLift`, per = `Parameters.jetScale`, dg = `jetDeg`, σΔ/Δ =
`multiplierRatio` σ. -/
lemma LValueData.map_trivialLift {P s} n [Fintype n] (S : LevelPlaces (E P s)) (hψ :
  IsEmpty S.TwistIndex) (σ : Gal(ℂ/K P)) : ∃ t l u, ‖t‖ = (√(P.bigOmega s))⁻¹ ∧ l ≠ 0 ∧ ∀ {X :
  LValueData _ n} {e μ ψ m} is unr, X.1 = S → let Y := (mk X.1 (X.jetDeg <|
    e.symm ·) μ ψ is X.one_lt_card unr); Fintype.card n = 2 * m → placePerm s σ = e → (∀ u, u.1.1 =
    1 → μ.1 u = σ (X.μ.1 u)) → ∀ h i, σ ((P.jetScale s ^ (∑ τ, X.jetDeg τ) • X.trivialLift) h i) =
    (t ^ ∑ τ, X.jetDeg τ) * (l * Y.auxPair.b.1 u) * multiplierRatio σ (onHom (s :=
    X.auxPair.signs) (s' := 1) (1, 1, h)).2 * Y.trivialLift h (i <| e.symm ·) := by
  obtain ⟨t, l, z, L, T, hl, h1, hOmega, _, hName⟩ := exists_semilinear_isJetConjugate ((stdSpace _ Unit).hom
    (stdSpace _ n)) (R := S.places) (by grind [S.7.2]) σ
  exact ⟨t, l, G.det (s := (1 : Unit → ℤˣ)) (1, (scalarFin Unit z)⁻¹), by simpa using congr(√$T), hl, by
  introv a Y hm he hb
  subst a
  have hlevel : Y.chosenLevel = X.chosenLevel := rfl
  simp [hlevel, ↓Y.trivialLift_eq_stdClassSum_translate (scalarFin _ z⁻¹),
    trivialLift, apply_eq_evalForm, classSum, mul_sum,
    map_rat_smul, -MonoidHom.coe_range]
  refine Finset.sum_congr rfl ?_
  intro g _
  refine congrArg (fun z : ℂ ↦ (_ : ℚ) • z) ?_
  let g₀ : Gf (E P s) Unit := g.out
  let g₁ : Gf (E P s) Unit := g₀ * scalarFin Unit z⁻¹
  let f₀ := pairWeilFinite (stdSpace (E P s) Unit) (stdSpace (E P s) n)
    X.auxPair.a X.auxPair.b (g₀, h) X.auxPair.auxDatum
  let f₁ := pairWeilFinite (stdSpace (E P s) Unit) (stdSpace (E P s) n)
    Y.auxPair.a Y.auxPair.b (g₁, h) Y.auxPair.auxDatum
  let c₀ : ℂ := (l * Y.auxPair.b.1 (G.det (s := (1 : Unit → ℤˣ)) (1, (scalarFin Unit z)⁻¹))) *
    multiplierRatio σ (onHom (s := X.auxPair.signs) (s' := 1) (1, 1, h)).2
  have hL : L f₀.1 = c₀ • f₁.1 := by
    exact mapLiftFiniteTransport X e (μ := μ) (ψ := ψ) is unr σ hm hψ hb l z L
      hOmega hName g₀ h
  have hConj := (he ▸ h1) f₀.1 f₀.2
  rw [hL] at hConj
  have hJet := mapLiftJetScalar X e (μ := μ) (ψ := ψ) is unr
    (σ := (σ : ℂ →+* ℂ)) (t := t) hConj i
  have hX : X.kernelForm g.out h i =
      (schurJet X.auxPair.κ (jetSeries _ 1 f₀.1) *ᵥ 1) i := by
    first | rfl | simp only [↓← apply_eq_evalForm, kernelForm, kernelValue, f₀,
      pairWeilFinite_apply_apply_coe]
  have hY : Y.kernelForm g₁ h (i <| e.symm ·) =
      (schurJet Y.auxPair.κ (jetSeries _ 1 f₁.1) *ᵥ 1) (i <| e.symm ·) := by
    first | rfl | simp only [↓← apply_eq_evalForm, kernelForm, kernelValue, f₁,
      pairWeilFinite_apply_apply_coe]
  have hg₁ : g.out * (scalarFin Unit z)⁻¹ = g₁ := by
    simp only [g₀, g₁, map_inv]
  simpa only [↓← apply_eq_evalForm, hg₁, hX, hY, map_mul, map_pow, c₀, mul_assoc] using! hJet⟩

/-- For σ in Aut(ℂ/K) and fixed n, one c serves all pairs (ν, z) with |n| = 2z ≥ 4: untwisted,
log|σ(‖Ξ‖²)| = c + r + ∑_τ (log λ_τ! − λ_τ log(Ω/g)), λ_τ = c_τ − z, with r ≥ −4f, and r ≤
4f if all λ_τ = 0. -/
lemma Data.Pair.log_norm_map_norm_sq_trivialLift {P} (D : Data P) n [Fintype n] (σ : Gal(ℂ/K P)) :
    ∃ c, ∀ (p : D.Pair) (H : p.HasLiftRank n), ∃ r : ℝ, -(4 * D.f) ≤ r ∧ (p.IsFlat n →
  r ≤ 4 * D.f) ∧ log ‖σ (‖trivialLift H .one‖ ^ 2)‖ = c + r + ∑ τ, D.jetSize (p.c τ - p.z) := by
  choose t c z _ _ J using map_trivialLift n (D.levelPlaces .one) ⟨nofun⟩
  constructor; intro p H
  let X := lValueData H .one
  choose ν hν hb using X.hasWeight.exists_conj (σ := σ) placePerm_spec
  let Y := LValueData.mk X.1 _ ν _ hν X.6 (by clear * -; simp_all [X.7])
  obtain ⟨C, h⟩ := Y.inner_trivialLift_self_eq_L H.1.symm H.2
  set ℓ := ν⁻¹.L ..
  have : ℓ ≠ 0 ∧ _ :=
    abs_log_norm_eulerProd_le hν.inv.isHeckeOfType.norm_heckeCoeff_le le_rfl (mod_cast H.2)
  simp [finrank_eq_two_mul_card_infinitePlace, abs_le, -Set.Sum.elim_range] at this C
  use log (Fintype.card (WeylIndex n Y.auxPair.κ)) +
    log ‖ℓ‖, by grw [← log_natCast_nonneg]; linarith!,
    fun d ↦ by grw [Fintype.card_le_one_iff.2 fun _ _ ↦ linearIndependent_nablaBasis
    (R := ℂ).injective (by simp [nablaBasis_eq_one, Y, X, d])]; simp; linarith!
  erw [trivialLift, mul_pow, ← mul_assoc, mul_smul, norm_smul, norm_mul, norm_pow (star _),
    Complex.ofReal_mul, mul_pow, ← inner_self_eq_norm_sq_to_K (_ • X.trivialLift),
    ← Complex.ofReal_pow, mul_pow, pow_right_comm, D.norm_map_star_piG_sq 1, map_mul,
    LevelPlaces.map_inner_self_eq σ _ (J σ hν Y.7 rfl H.1 rfl hb) (J {(starRingAut * σ.toRingEquiv *
    starRingAut :) with commutes' x := by simpa using congr(star $(σ.4 (star x)))} hν _ rfl
    H.1 congr(.mulLeft (.mk $(by ext; simp [← map_star_complex, placePerm_spec])))
    (by simp [← Circle.coe_inv_eq_conj, ← hb · ·])) (by simp [multiplierRatio, div_mul_div_comm,
    finMultiplier_ne_zero, ← map_finMultiplier_mul_conj σ]), h,
    prod_coe_sort, hookNumber_eq_prod_factorial, ← Equiv.prod_comp (placePerm _ σ)]
  simp +instances [jetSize, log_mul, log_div, log_prod, *, X, Y, bigOmega_pos, NeZero.pos, log_sqrt,
    le_of_lt, prod_ne_zero_iff, ne_of_gt, ← sum_mul, -Fintype.card_pi, -H, ← sub_eq_iff_eq_add,
    twist_one_spec]
  ring; rfl

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
