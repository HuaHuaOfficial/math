/-
Adapted from OpenAI CP22 openai-math, lean/OAI/NumberTheory/Transcendence/Modularity.
Apache License 2.0; see CP22/openai-math/LICENSE for the license text.
Changed: narrowed imports, private project namespace, merged sections,
replaced scheme-level point transport by elementary affine changes, and
retained only the L-series comparison from GalEC/EulerProof.
GalEC/Integral.lean 63A9AB879B58483403DC71B1DF3294BAD948330218D5F2FD829166FD66EACD67
GalEC/RedPair.lean 435D0B9392A8952D320EB834AAE34082D4C80FB877C9481F799BC2680254163C
GalEC/Model.lean 19074F03A165804864A0D7C39AB920C64CDB33433A023562A0F663CA91ED4763
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 2400000

/-!
# Integral changes of Weierstrass equation

If a variable change v carries one integral equation to another,
and v.u is integral, its other coefficients are automatically
integral. In particular if v.u is a unit in the base ring, v is the
image of a variable change over it.

Proof without case distinctions on characteristics.

-/

noncomputable section

namespace DotsCPEuler.EC

open WeierstrassCurve Polynomial

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]

private lemma quartic (a b c : R) (x : K)
    (hx : x^4 = algebraMap R K a * x^2 + algebraMap R K b * x + algebraMap R K c) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^4 - (C a * X^2 + C b * X + C c), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

private lemma quadratic (a b : R) (x : K)
    (hx : x^2 = algebraMap R K a * x + algebraMap R K b) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^2 - (C a * X + C b), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

variable {W W' : WeierstrassCurve R} {v : VariableChange K}

private lemma clear_pow (u : Kˣ) (n : ℕ) (x : K) :
    (u : K)^n * ((u⁻¹ : Kˣ).val ^ n * x) = x := by
  rw [← mul_assoc, ← mul_pow, u.mul_inv, one_pow, one_mul]

theorem integral_change_coordinates
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a, algebraMap R K a = v.u) :
    (∃ r, algebraMap R K r = v.r) ∧
    (∃ s, algebraMap R K s = v.s) ∧
    (∃ t, algebraMap R K t = v.t) := by
  obtain ⟨a,ha⟩ := hu
  have hex : ∃ r, algebraMap R K r = v.r := by
    apply quartic W.b₄ (2*W.b₆ + a^6*W'.b₆) (W.b₈ - a^8 * W'.b₈)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, ha]
    rw [← map_b₄, ← map_b₆, ← map_b₆, ← map_b₈, ← map_b₈, ← h,
      variableChange_b₆, clear_pow, variableChange_b₈, clear_pow]
    ring
  refine ⟨hex,?_⟩
  obtain ⟨r,hr⟩ := hex
  constructor
  · apply quadratic (-W.a₁) (W.a₂ + 3*r - a^2 * W'.a₂)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₁, ← map_a₂, ← map_a₂, ← h, variableChange_a₂, clear_pow]
    ring
  · apply quadratic (-W.a₃ - r * W.a₁) (W.a₆ + r*W.a₄ + r^2*W.a₂ + r^3 - a^6*W'.a₆)
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₃, ← map_a₁, ← map_a₆, ← map_a₄, ← map_a₂, ← map_a₆,
      ← h, variableChange_a₆, clear_pow]
    ring

theorem exists_change_of_unit
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a : Rˣ, algebraMap R K a = v.u) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := integral_change_coordinates h ⟨a,ha⟩
  let w : VariableChange R := ⟨a,r,s,t⟩
  have e : w.map (algebraMap R K) = v := VariableChange.ext (Units.ext ha) hr hs ht
  refine ⟨w,e,WeierstrassCurve.map_injective (IsIntegralClosure.algebraMap_injective R R K) ?_⟩
  beta_reduce
  rw [← map_variableChange, e, h]

private lemma integral_of_ratio {a b : R} (ha : IsUnit a) {u : Kˣ} {n : ℕ} (hn : 0 < n)
    (h : algebraMap R K a = ((u⁻¹ : Kˣ).val) ^ n * algebraMap R K b) :
    ∃ c, algebraMap R K c = u := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  apply IsIntegral.of_pow hn
  apply IsIntegrallyClosedIn.isIntegral_iff.mpr
  refine ⟨b * (ha.unit⁻¹ : Rˣ), ?_⟩
  have : (u : K)^n * algebraMap R K a = algebraMap R K b := by rw [h, clear_pow]
  rw [map_mul, ← this, mul_assoc, ← map_mul,
    show a * (ha.unit⁻¹ : Rˣ) = 1 from ha.unit.mul_inv, map_one, mul_one]

lemma integral_change_u
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (h' : IsUnit W'.Δ ∨ IsUnit W'.c₄) :
    ∃ a, algebraMap R K a = v.u := by
  rcases h' with h' | h'
  · apply integral_of_ratio (b := W.Δ) h' (show 0 < 12 by decide)
    rw [← map_Δ, ← h, variableChange_Δ, map_Δ]
  · apply integral_of_ratio (b := W.c₄) h' (show 0 < 4 by decide)
    rw [← map_c₄, ← h, variableChange_c₄, map_c₄]

theorem exists_change_of_semistable
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hW : IsUnit W.Δ ∨ IsUnit W.c₄) (hW' : IsUnit W'.Δ ∨ IsUnit W'.c₄) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' := by
  apply exists_change_of_unit h
  obtain ⟨a,ha⟩ := integral_change_u h hW'
  have hi : v⁻¹ • W'.map (algebraMap R K) = W.map (algebraMap R K) := by
    rw [← h, inv_smul_smul]
  obtain ⟨b,hb⟩ := integral_change_u hi hW
  have he : a*b = 1 := by
    apply IsIntegralClosure.algebraMap_injective R R K
    rw [map_mul, map_one, ha, hb]
    exact v.u.mul_inv
  exact ⟨⟨a,b,he, (mul_comm _ _).trans he⟩, ha⟩

theorem exists_change_of_elliptic [W.IsElliptic] [W'.IsElliptic]
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' :=
  exists_change_of_semistable h (.inl W.isUnit_Δ) (.inl W'.isUnit_Δ)

end DotsCPEuler.EC
end

/-!
# Euler pairs read from residue equations
-/

noncomputable section

namespace DotsCPEuler.EC

open WeierstrassCurve Polynomial

section
variable {R S : Type} [CommRing R] [CommRing S]

/-- Tangent cone polynomial detecting split multiplicative reduction. -/
def tangentPoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

lemma tangentPoly_map (W : WeierstrassCurve R) (i : R →+* S) :
    tangentPoly (W.map i) = (tangentPoly W).map i := by
  simp [tangentPoly, map_ofNat]

def slope (v : VariableChange R) (r : R) : R :=
  (v.u⁻¹ : Rˣ) * (r - v.s)

lemma tangentPoly_eval_change (W : WeierstrassCurve R) (v : VariableChange R) (r : R) :
    (tangentPoly (v • W)).eval (slope v r) =
      ((v.u⁻¹ : Rˣ) : R)^6 * (tangentPoly W).eval r := by
  simp only [tangentPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    slope, variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₆, variableChange_b₄, variableChange_b₂]
  unfold c₄
  ring

@[simp] lemma slope_one (r : R) : slope 1 r = r := by simp [slope, VariableChange.one_def]

lemma slope_mul (v w : VariableChange R) (r : R) :
    slope (v*w) r = slope v (slope w r) := by
  simp only [slope, VariableChange.mul_def, mul_inv_rev, Units.val_mul]
  linear_combination -((v.u⁻¹ : Rˣ).val * v.s) * w.u.inv_mul

lemma slope_map (v : VariableChange R) (i : R →+* S) (r : R) :
    slope (v.map i) (i r) = i (slope v r) := by
  rw [slope, slope, map_mul, map_sub]
  rfl

lemma slope_bijective (v : VariableChange R) : Function.Bijective (slope v) :=
  Function.bijective_iff_has_inverse.mpr ⟨slope v⁻¹,
    fun _ => by rw [← slope_mul, inv_mul_cancel, slope_one],
    fun _ => by rw [← slope_mul, mul_inv_cancel, slope_one]⟩

end

section
variable {k k' : Type} [Field k] [Field k'] (W : WeierstrassCurve k)

lemma tangentPoly_splits (h : W.c₄ ≠ 0) :
    (tangentPoly W).Splits ↔ ∃ r, (tangentPoly W).eval r = 0 := by
  have hd : (tangentPoly W).natDegree = 2 := by
    rw [tangentPoly, sub_eq_add_neg, ← map_neg]
    exact natDegree_quadratic h
  exact ⟨fun hs => hs.exists_eval_eq_zero (by
    intro hz
    rw [natDegree, hz] at hd
    contradiction), fun ⟨_,h'⟩ => .of_natDegree_eq_two hd h'⟩

open Classical in
/-- Local parameter pair (linear trace, quadratic determinant) for a reduction equation. -/
def redPair : ℤ × ℤ :=
  if W.Δ ≠ 0 then
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point, Nat.card k)
  else if W.c₄ ≠ 0 then
    ((if (tangentPoly W).Splits then 1 else -1), 0)
  else (0, 0)


/-- Replacement for projective-scheme/EC.Iso transport. This is
an affine calculation over every field, including residue characteristic 2. -/
private lemma affine_embed (u : VariableChange k) (h : W.Δ ≠ 0) :
    Nonempty (W.toAffine.Point ↪ (u • W).toAffine.Point) := by
  let a : k := ((u.u⁻¹:kˣ):k)
  have ha : a ≠ 0 := (u.u⁻¹:kˣ).ne_zero
  have h' : (u • W).Δ ≠ 0 := by simp [variableChange_Δ,h]
  let X' (x : k) := a^2 * (x-u.r)
  let Y' (x y : k) := a^3 * (y-u.s*(x-u.r)-u.t)
  have hh (x y : k) (hx : W.toAffine.Nonsingular x y) :
      (u • W).toAffine.Nonsingular (X' x) (Y' x y) := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero h').mp
    have hy := (Affine.equation_iff_nonsingular_of_Δ_ne_zero h).mpr hx
    rw [Affine.equation_iff'] at hy ⊢
    simp only [X',Y',a,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆]
    linear_combination (((u.u⁻¹ : kˣ):k)^6)*hy
  let f : W.toAffine.Point → (u • W).toAffine.Point
    | .zero => .zero
    | .some x y hxy => .some (X' x) (Y' x y) (hh x y hxy)
  refine ⟨⟨f, ?_⟩⟩
  intro P Q
  cases P with
  | zero => cases Q <;> simp [f]
  | some x y hxy =>
    cases Q with
    | zero => simp [f]
    | some z w hzw =>
      simp only [f,Affine.Point.some.injEq]
      rintro ⟨e₁,e₂⟩
      have hx : x = z := sub_left_inj.mp (mul_left_cancel₀ (pow_ne_zero 2 ha)
        (show a^2 * (x-u.r) = a^2 * (z-u.r) from e₁))
      subst z
      exact ⟨rfl,sub_left_inj.mp (sub_left_inj.mp
        (mul_left_cancel₀ (pow_ne_zero 3 ha)
          (show a^3 * (y-u.s*(x-u.r)-u.t) = a^3 * (w-u.s*(x-u.r)-u.t) from e₂)))⟩

lemma affine_count (v : VariableChange k) (h : W.Δ ≠ 0) :
    Nat.card (v • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hr : (v • W).Δ ≠ 0 := by simp [variableChange_Δ,h]
  have rev := affine_embed (v • W) v⁻¹ hr
  rw [inv_smul_smul] at rev
  exact Nat.card_congr (Function.Embedding.antisymm rev.some (affine_embed W v h).some).some

lemma field_count (i : k ≃+* k') :
    Nat.card W.toAffine.Point = Nat.card (W.map i.toRingHom).toAffine.Point := by
  classical
  let d : {q:k×k // W.toAffine.Nonsingular q.1 q.2} ≃
      {q:k'×k' // (W.map i.toRingHom).toAffine.Nonsingular q.1 q.2} :=
    Equiv.subtypeEquiv (i.toEquiv.prodCongr i.toEquiv) (fun q =>
      (W.toAffine.map_nonsingular (f:=i.toRingHom) i.injective q.1 q.2).symm)
  exact Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans
    (d.optionCongr.trans (W.map i.toRingHom).toAffine.nonsingularPointEquiv.symm))


lemma redPair_change (v : VariableChange k) :
    redPair (v • W) = redPair W := by
  classical
  have hΔ : (v • W).Δ ≠ 0 ↔ W.Δ ≠ 0 := by simp [variableChange_Δ]
  have hc : (v • W).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [variableChange_c₄]
  unfold redPair
  simp only [hΔ, hc]
  split
  · rename_i h
    rw [affine_count W v h]
  split
  · rename_i h
    have : (tangentPoly (v • W)).Splits ↔ (tangentPoly W).Splits := by
      rw [tangentPoly_splits _ (hc.mpr h), tangentPoly_splits _ h,
        (slope_bijective v).surjective.exists]
      simp [tangentPoly_eval_change]
    simp only [this]
  · rfl

lemma redPair_equiv (i : k ≃+* k') :
    redPair (W.map i.toRingHom) = redPair W := by
  classical
  have hs : (tangentPoly (W.map i.toRingHom)).Splits ↔ (tangentPoly W).Splits := by
    rw [tangentPoly_map]
    refine ⟨fun h => ?_, fun h => h.map _⟩
    have := h.map i.symm.toRingHom
    rwa [Polynomial.map_map,
      RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id] at this
  unfold redPair
  simp only [hs, map_Δ, map_c₄, ne_eq, map_eq_zero]
  split
  · rename_i h
    rw [← field_count W i, Nat.card_congr i.toEquiv]
  · rfl

end

end DotsCPEuler.EC
end

/-!
# Economical integral models
-/

noncomputable section

namespace DotsCPEuler.EC

open WeierstrassCurve

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
/-- An integral model is economical if any variable change to another
integral model has inverse scaling factor integral. -/
def Economical (M : WeierstrassCurve R) : Prop :=
  ∀ (v : VariableChange K) (N : WeierstrassCurve R),
    v • M.map (algebraMap R K) = N.map (algebraMap R K) →
      ∃ b : R, algebraMap R K b = (v.u⁻¹ : Kˣ)

structure IsModel (E : WeierstrassCurve K) (M : WeierstrassCurve R) : Prop where
  iso : ∃ v : VariableChange K, v • E = M.map (algebraMap R K)
  eco : Economical K M

variable {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

section

variable [IsIntegrallyClosedIn R K]

variable (K) in
lemma economical_of_semistable (h : IsUnit M.Δ ∨ IsUnit M.c₄) :
    Economical K M := by
  intro v N e
  have he : v⁻¹ • N.map (algebraMap R K) = M.map (algebraMap R K) := by
    rw [← e, inv_smul_smul]
  exact integral_change_u he h

lemma Economical.change (h : Economical K M) (h' : Economical K N)
    (v : VariableChange K)
    (e : v • M.map (algebraMap R K) = N.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • M = N := by
  apply exists_change_of_unit e
  obtain ⟨b,hb⟩ := h v N e
  obtain ⟨a,ha⟩ := h' v⁻¹ M (by rw [← e, inv_smul_smul])
  have ha' : algebraMap R K a = v.u := by rw [ha]; rfl
  have he : a*b = 1 := by
    apply IsIntegralClosure.algebraMap_injective R R K
    rw [map_mul, map_one, ha', hb]
    exact v.u.mul_inv
  exact ⟨⟨a,b,he, (mul_comm _ _).trans he⟩, ha'⟩

lemma IsModel.change (h : IsModel E M) (h' : IsModel E N) :
    ∃ w : VariableChange R, w • M = N := by
  obtain ⟨v,e⟩ := h.iso
  obtain ⟨v',e'⟩ := h'.iso
  obtain ⟨w,-,hw⟩ := h.eco.change h'.eco (v' * v⁻¹) (by
    rw [mul_smul, ← e, inv_smul_smul, e'])
  exact ⟨w, hw⟩

lemma IsModel.redPair_eq (h : IsModel E M) (h' : IsModel E N)
    {k : Type} [Field k] (i : R →+* k) :
    redPair (M.map i) = redPair (N.map i) := by
  obtain ⟨w,rfl⟩ := h.change h'
  rw [← map_variableChange, redPair_change]

end

section Transport
variable {S L : Type} [CommRing S] [Field L] [Algebra S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K))
include e

lemma model_sq (M : WeierstrassCurve R) :
    (M.map i.toRingHom).map (algebraMap S L) =
      (M.map (algebraMap R K)).map j.toRingHom :=
  congrArg M.map e

lemma IsModel.transport (h : IsModel E M) :
    IsModel (E.map j.toRingHom) (M.map i.toRingHom) where
  iso := by
    obtain ⟨v,hv⟩ := h.iso
    refine ⟨v.map j.toRingHom, ?_⟩
    rw [map_variableChange, hv, model_sq i j e]
  eco := by
    intro w N he
    obtain ⟨v,rfl⟩ : ∃ v : VariableChange K, v.map j.toRingHom = w :=
      ⟨w.map j.symm.toRingHom, by
        rw [VariableChange.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, VariableChange.map_id]⟩
    obtain ⟨N,rfl⟩ : ∃ N' : WeierstrassCurve R, N'.map i.toRingHom = N :=
      ⟨N.map i.symm.toRingHom, by
        rw [map_map, RingEquiv.toRingHom_comp_symm_toRingHom, WeierstrassCurve.map_id]⟩
    rw [model_sq i j e, model_sq i j e, map_variableChange] at he
    obtain ⟨b,hb⟩ := h.eco v N (WeierstrassCurve.map_injective j.toRingHom.injective he)
    exact ⟨i b, (RingHom.congr_fun e b).trans (congrArg j hb)⟩

end Transport

section DVR
open IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma economical_integralModel (E : WeierstrassCurve K) [E.IsMinimal R] [E.IsElliptic] :
    Economical K (E.integralModel R) := by
  intro v N e
  rw [show (E.integralModel R).map (algebraMap R K) = E from baseChange_integralModel_eq ..] at e
  have : (v • E).IsIntegral R := ⟨⟨N,e⟩⟩
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := E)).le (j := v) this
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow] at h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  rw [show w = maximalIdeal R from HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)]
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0),
    ← mul_le_mul_iff_left₀ (((maximalIdeal R).valuation K).pos_iff.mpr E.isUnit_Δ.ne_zero), one_mul]
  exact h

variable (E)

lemma isModel_integralModel [E.IsElliptic] (F : WeierstrassCurve K) [F.IsMinimal R]
    (hi : ∃ v : VariableChange K, v • E = F) :
    IsModel E (F.integralModel R) := by
  obtain ⟨v,rfl⟩ := hi
  exact ⟨⟨v, (baseChange_integralModel_eq ..).symm⟩, economical_integralModel R _⟩

def model : WeierstrassCurve R :=
  (E.minimal R).integralModel R

lemma isModel [E.IsElliptic] : IsModel E (model R E) :=
  isModel_integralModel R E (E.minimal R) ⟨_,rfl⟩

open IsLocalRing

/-- Local parameter pair. -/
def localPair : ℤ × ℤ :=
  redPair ((model R E).map (residue R))

variable {E R}

lemma IsModel.localPair_eq [E.IsElliptic] (h : IsModel E M) :
    localPair R E = redPair (M.map (residue R)) := by
  exact (isModel R E).redPair_eq h _

lemma localPair_transport (E : WeierstrassCurve K) [E.IsElliptic]
    {S L : Type} [CommRing S] [Field L] [Algebra S L]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K)) :
    localPair S (E.map j.toRingHom) = localPair R E := by
  rw [((isModel R E).transport i j e).localPair_eq, (isModel R E).localPair_eq,
    ← redPair_equiv ((model R E).map (residue R)) (ResidueField.mapEquiv i), map_map, map_map]
  rw [show (ResidueField.mapEquiv i).toRingHom.comp (residue R) =
    (residue S).comp i.toRingHom from RingHom.ext (ResidueField.map_residue _)]

variable (R E)
variable (F : WeierstrassCurve K) [F.IsMinimal R]

lemma redPair_good (hg : F.HasGoodReduction R) :
    redPair (F.reduction R) =
      ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (F.reduction R).toAffine.Point,
        (Nat.card (ResidueField R) : ℤ)) := by
  have := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  rw [redPair, ite_eq_left (F.reduction R).isUnit_Δ.ne_zero]

lemma redPair_bad_aux (h : ¬F.HasGoodReduction R) :
    ¬(F.reduction R).Δ ≠ 0 :=
  fun hn => h ((hasGoodReduction_iff_isElliptic_reduction R).mpr
    ⟨isUnit_iff_ne_zero.mpr hn⟩)

lemma c₄_reduction_eq_zero :
    (F.reduction R).c₄ = 0 ↔
      (valuation K (IsDiscreteValuationRing.maximalIdeal R)) F.c₄ < 1 := by
  rw [reduction, map_c₄, residue_eq_zero_iff, ← integralModel_c₄_eq R F,
    valuation_lt_one_iff_mem]
  rfl

open Classical in
lemma redPair_mul (hm : F.HasMultiplicativeReduction R) :
    redPair (F.reduction R) =
      ((if F.HasSplitMultiplicativeReduction R then 1 else -1),0) := by
  have hc : (F.reduction R).c₄ ≠ 0 := (c₄_reduction_eq_zero R F).not.mpr
    (by rw [hm.multiplicativeReduction]; exact lt_irrefl _)
  rw [redPair, ite_eq_right (redPair_bad_aux R F hm.not_hasGoodReduction), ite_eq_left hc]
  have hs : (tangentPoly (F.reduction R)).Splits ↔ F.HasSplitMultiplicativeReduction R := by
    rw [reduction, tangentPoly_map, hasSplitMultiplicativeReduction_iff]
    exact ⟨fun h => ⟨hm,h⟩, fun ⟨_,h⟩ => h⟩
  simp only [hs]

lemma redPair_additive (ha : F.HasAdditiveReduction R) :
    redPair (F.reduction R) = (0,0) := by
  rw [redPair, ite_eq_right (redPair_bad_aux R F ha.not_hasGoodReduction),
    ite_eq_right (not_not.mpr ((c₄_reduction_eq_zero R F).mpr ha.additiveReduction))]

open Polynomial in
lemma localPolynomial_eq :
    E.localPolynomial R =
      1 - C (localPair R E).1 * X + C (localPair R E).2 * X ^ 2 := by
  classical
  have : localPair R E = redPair ((E.minimal R).reduction R) := rfl
  rw [this, localPolynomial]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := E.minimal R) with h|h|h
  · rw [ite_eq_left h, redPair_good R _ h]
  · rw [ite_eq_right h.not_hasGoodReduction, ite_eq_left h, redPair_mul R _ h]
    split <;> simp
  · have hn : ¬ (E.minimal R).HasSplitMultiplicativeReduction R :=
      fun hs => h.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction
    rw [ite_eq_right h.not_hasGoodReduction, ite_eq_right hn, ite_eq_right h.not_hasMultiplicativeReduction,
      redPair_additive R _ h]
    simp

end DVR

end DotsCPEuler.EC
end

#print axioms DotsCPEuler.EC.affine_count
#print axioms DotsCPEuler.EC.field_count
#print axioms DotsCPEuler.EC.IsModel.localPair_eq
#print axioms DotsCPEuler.EC.localPair_transport
#print axioms DotsCPEuler.EC.localPolynomial_eq

/-
Adapted from OpenAI CP22 openai-math, lean/OAI/NumberTheory/Transcendence/Modularity.
Apache License 2.0; see CP22/openai-math/LICENSE for the license text.
Changed: narrowed imports, private project namespace, merged sections,
replaced scheme-level point transport by elementary affine changes, and
retained only the L-series comparison from GalEC/EulerProof.
Euler.lean A6BF2781AE21ADA82B1CB9404DD150DB2D0ED32DCC6A93318772A36299D52683
GalEC/EulerProof.lean 93F6E214A18A9A7F64CE912F6B7E7B97EBEC2468D124F5EA6EA8DF1FD0FA0CD5
-/

set_option maxHeartbeats 2400000

/-!
# Quadratic Euler factors

`eulerCoeff`: the local recursion, with arguments trace, determinant.
`euler`: Euler product, as an arithmetic function.
For modularity: use also for spherical Whittaker functions with unramified
parameters; if the Hecke scalar for the central double coset is `s`,
use determinant `q*s`.
-/

noncomputable section

namespace DotsCPEuler

open Filter
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients of a reciprocal quadratic. -/
def eulerCoeff (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | n+2 => t * eulerCoeff t d (n+1) - d * eulerCoeff t d n

@[simp]
lemma eulerCoeff_zero (t d : R) : eulerCoeff t d 0 = 1 :=
  eulerCoeff.eq_1 ..

@[simp]
lemma eulerCoeff_one (t d : R) : eulerCoeff t d 1 = t :=
  eulerCoeff.eq_2 ..

lemma eulerCoeff_add_two (t d : R) (n : ℕ) :
    eulerCoeff t d (n+2) = t * eulerCoeff t d (n+1) - d * eulerCoeff t d n :=
  eulerCoeff.eq_3 ..

lemma eulerCoeff_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (t d : R) (n : ℕ) :
    f (eulerCoeff t d n) = eulerCoeff (f t) (f d) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih₁ ih₂ => rw [eulerCoeff_add_two, map_sub, map_mul, map_mul, ih₁, ih₂,
      ← eulerCoeff_add_two]

lemma eulerCoeff_succ_split (a b : R) (n : ℕ) :
    eulerCoeff (a+b) (a*b) (n+1) = a * eulerCoeff (a+b) (a*b) n + b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [eulerCoeff_add_two, ih]; ring

open PowerSeries

lemma mk_eulerCoeff (t d : R) :
    mk (eulerCoeff t d) = (1 - C t * X + C d * X^2).invOfUnit 1 := by
  apply left_inv_eq_right_inv _ (mul_invOfUnit _ _ (by simp))
  rw [mul_add, mul_sub, mul_one, sq]
  simp only [← mul_assoc]
  ext (_ | _ | n)
  all_goals simp only [map_add, map_sub, coeff_one, coeff_succ_mul_X, coeff_zero_mul_X,
    coeff_mul_C, coeff_mk]
  · simp
  · simp
  · rw [eulerCoeff_add_two, ite_eq_right (by omega)]
    ring

open ArithmeticFunction

/-- Euler product of reciprocal quadratics. -/
def euler (t d : Nat.Primes → R) : ArithmeticFunction R :=
  eulerProduct fun q : Nat.Primes => ofPowerSeries q (mk (eulerCoeff (t q) (d q)))

/-- For instance, one may apply this with the index equivalence induced by the norm on
the nonzero prime ideals of ℚ. -/
lemma euler_eq (t d : Nat.Primes → R) {ι : Type*} (e : ι ≃ Nat.Primes) :
    euler t d = eulerProduct fun i =>
      ofPowerSeries (e i)
        ((1 - C (t (e i)) * X + C (d (e i)) * X^2).invOfUnit 1) := by
  let : UniformSpace (ArithmeticFunction R) := ArithmeticFunction.uniformSpace
  simp_rw [← mk_eulerCoeff]
  exact (e.tprod_eq
    (fun q : Nat.Primes => ofPowerSeries q (mk (eulerCoeff (t q) (d q))))).symm

variable (t d : Nat.Primes → R)

lemma isMultiplicative_euler : (euler t d).IsMultiplicative :=
  isMultiplicative_eulerProduct _ fun q =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ q.prop.isPrimePow _ (by simp)

@[simp]
lemma euler_one : euler t d 1 = 1 := (isMultiplicative_euler ..).1

lemma euler_prime_pow (p : Nat.Primes) (k : ℕ) :
    euler t d (p.val ^ k) = eulerCoeff (t p) (d p) k := by
  let c := fun q => mk (eulerCoeff (t q) (d q))
  let f := fun q : Nat.Primes => ofPowerSeries q (c q)
  have cc (q) : (c q).constantCoeff = 1 := by simp [c]
  have peel {q : Nat.Primes} (hne : q ≠ p) (g : ArithmeticFunction R) :
      (f q * g) (p.val ^ k) = g (p.val ^ k) := by
    conv_rhs => rw [← one_mul g]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨m, n⟩ h
    have dv : m ∣ p.val^k := ⟨n, (Nat.mem_divisorsAntidiagonal.mp h).1.symm⟩
    dsimp
    congr 1
    by_cases hm : m = 1
    · simp [f, hm, cc]
    unfold f
    rw [one_apply_ne hm, ofPowerSeries_apply q.prop.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨j, rfl⟩
      have dq := q.prop.dvd_of_dvd_pow
        ((dvd_pow_self q.val (show j ≠ 0 by rintro rfl; simp at hm)).trans dv)
      exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp dq))
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun b => (Set.finite_Iic b).preimage (Subtype.val_injective.injOn)⟩
  have H := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => q.val) c cc (p.val ^ k)
  obtain ⟨s, hs, hp⟩ := (H.and (eventually_finset_mem_atTop p)).exists
  refine hs.symm.trans ?_
  change (∏ q ∈ s, f q) _ = _
  clear hs H
  rw [← Finset.prod_erase_mul _ _ hp]
  suffices ∀ u : Finset Nat.Primes, p ∉ u →
      ((∏ q ∈ u, f q) * f p) (p.val ^ k) = eulerCoeff (t p) (d p) k from
    this _ (by simp)
  intro u
  induction u using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    intro _
    exact (ofPowerSeries_apply_pow p.prop.one_lt ..).trans (coeff_mk ..)
  | @insert q u h ih =>
    intro hp
    rw [Finset.mem_insert, not_or] at hp
    obtain ⟨hne, hpu⟩ := hp
    rw [Finset.prod_insert h, mul_assoc, peel (Ne.symm hne)]
    exact ih hpu

/-- The prime support packaged exactly as a finset of `Nat.Primes`. -/
def eulerSupport (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

lemma mem_eulerSupport {p : Nat.Primes} {n : ℕ} :
    p ∈ eulerSupport n ↔ n.factorization p.val ≠ 0 := by
  exact (Finset.mem_subtype).trans
    ((Nat.support_factorization n) ▸ Finsupp.mem_support_iff)

lemma prod_eulerSupport {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ eulerSupport n, f p.val = ∏ p ∈ n.primeFactors, f p :=
  Finset.prod_subtype_of_mem f (fun _ => Nat.prime_of_mem_primeFactors)

lemma prod_pow_eulerSupport {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ eulerSupport n, p.val ^ n.factorization p.val = n := by
  rw [prod_eulerSupport n (fun p => p ^ n.factorization p), ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

lemma euler_prod {n : ℕ} (hn : n ≠ 0) :
    euler t d n = ∏ p ∈ eulerSupport n, eulerCoeff (t p) (d p) (n.factorization p.val) := by
  rw [(isMultiplicative_euler t d).multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization, ← prod_eulerSupport]
  exact Finset.prod_congr rfl fun p _ => euler_prime_pow t d p _

end DotsCPEuler
end

/-!
# Euler pairs compute elliptic L-series
-/

noncomputable section

namespace DotsCPEuler.EC

open WeierstrassCurve IsLocalRing

variable (W : WeierstrassCurve ℚ)

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

def pair (q : Nat.Primes) : ℤ × ℤ :=
  localPair ℤ_[q] (W.baseChange ℚ_[q])

-- Also GoodProof.card_residue; not imported here
private lemma card_residue (q : Nat.Primes) :
    Nat.card (ResidueField ℤ_[q]) = q.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

variable [W.IsElliptic]

open NumberField IsDedekindDomain Rat.HeightOneSpectrum in
lemma LFunction_eq :
    W.LFunction = euler (fun q => (pair W q).1) (fun q => (pair W q).2) := by
  rw [LFunction, euler_eq _ _ (primesEquiv (R := 𝓞 ℚ))]
  apply congrArg
  ext1 v
  let q := primesEquiv v
  let i := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let j := (adicCompletion.padicEquiv v).toRingEquiv
  have hc : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = q.val :=
    (Nat.card_congr (ResidueField.mapEquiv i).toEquiv).trans (card_residue q)
  have he : (W.baseChange (v.adicCompletion ℚ)).map j.toRingHom = W.baseChange ℚ_[q] :=
    congrArg W.map (show j.toRingHom.comp (algebraMap ℚ _) = algebraMap ℚ ℚ_[q] from
      Subsingleton.elim ..)
  have : (W.baseChange (v.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  have hp := localPair_transport (W.baseChange (v.adicCompletion ℚ)) i j (RingHom.ext
    (adicCompletionIntegers.coe_padicIntEquiv_apply v))
  rw [he] at hp
  rw [localEulerFactor, localPowerSeries, localPolynomial_eq, hc, ← hp]
  simp only [pair, q, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_pow]

end DotsCPEuler.EC
end

#print axioms DotsCPEuler.EC.LFunction_eq
#print axioms DotsCPEuler.euler_prod

