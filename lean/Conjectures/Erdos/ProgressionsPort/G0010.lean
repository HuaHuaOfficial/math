import Conjectures.Erdos.ProgressionsPort.G0000
import Conjectures.Erdos.ProgressionsPort.G0001
import Conjectures.Erdos.ProgressionsPort.G0002
import Conjectures.Erdos.ProgressionsPort.G0004

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.SecondaryMeshGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def secondaryBoundaryMargin (boundary beta : ℝ) : ℝ := replacementAccuracy boundary beta

noncomputable def secondaryMeshDelta (boundary movement beta : ℝ) : ℝ :=
  replacementAccuracy movement (secondaryBoundaryMargin boundary beta)

theorem secondaryMeshAllocation_spec {boundary movement beta : ℝ}
    (hboundary : 0 ≤ boundary) (hmovement : 0 ≤ movement) (hbeta : 0 < beta) :
    0 < secondaryBoundaryMargin boundary beta ∧ secondaryBoundaryMargin boundary beta ≤ 1 ∧
      boundary * secondaryBoundaryMargin boundary beta ≤ beta ∧
      0 < secondaryMeshDelta boundary movement beta ∧ secondaryMeshDelta boundary movement beta ≤ 1 ∧
      secondaryMeshDelta boundary movement beta * movement ≤ secondaryBoundaryMargin boundary beta := by
  have hm := replacementAccuracy_spec hboundary hbeta
  have hd := replacementAccuracy_spec hmovement hm.1
  exact ⟨hm.1, hm.2.1, hm.2.2, hd.1, hd.2.1, (mul_comm _ _).trans_le hd.2.2⟩

theorem secondaryMeshAllocation_inverse_bounds {boundary movement beta P : ℝ}
    (hboundary : 0 ≤ boundary) (hmovement : 0 ≤ movement) (hbeta : 0 < beta) (hP : 0 ≤ P)
    (hboundaryP : boundary ≤ Real.exp P) (hmovementP : movement ≤ Real.exp P)
    (hbetaP : beta⁻¹ ≤ Real.exp P) :
    (secondaryBoundaryMargin boundary beta)⁻¹ ≤ Real.exp (2 * P + 2) ∧
      (secondaryMeshDelta boundary movement beta)⁻¹ ≤ Real.exp (4 * P + 6) := by
  have hm := replacementAccuracy_inverse_le_exp hboundary hbeta hP hboundaryP hbetaP
  refine ⟨hm, ?_⟩
  have hmargin := (replacementAccuracy_spec hboundary hbeta).1
  have hmovement' : movement ≤ Real.exp (2 * P + 2) :=
    hmovementP.trans (Real.exp_le_exp.mpr (by linarith))
  have hd := replacementAccuracy_inverse_le_exp hmovement hmargin (by linarith : 0 ≤ 2 * P + 2)
    hmovement' hm
  exact hd.trans_eq (by congr 1; ring)

theorem secondaryMeshAllocation_size_bounds {boundary movement beta P H scale : ℝ}
    (hboundary : 0 ≤ boundary) (hmovement : 0 ≤ movement) (hbeta : 0 < beta) (hP : 0 ≤ P)
    (hboundaryP : boundary ≤ Real.exp P) (hmovementP : movement ≤ Real.exp P)
    (hbetaP : beta⁻¹ ≤ Real.exp P) (hH : Real.exp (2 * P + 2) ≤ H)
    (hscale : 4 * Real.exp (4 * P + 6) ≤ scale) :
    1 ≤ secondaryBoundaryMargin boundary beta * H ∧
      4 ≤ secondaryMeshDelta boundary movement beta * scale := by
  have hs := secondaryMeshAllocation_spec hboundary hmovement hbeta
  have hi := secondaryMeshAllocation_inverse_bounds hboundary hmovement hbeta hP hboundaryP hmovementP hbetaP
  constructor
  · have h := mul_le_mul_of_nonneg_left (hi.1.trans hH) hs.1.le
    simpa only [mul_inv_cancel₀ hs.1.ne'] using h
  · have hdiv : 4 / secondaryMeshDelta boundary movement beta ≤ scale := by
      calc
        _ = 4 * (secondaryMeshDelta boundary movement beta)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 4 * Real.exp (4 * P + 6) := mul_le_mul_of_nonneg_left hi.2 (by norm_num)
        _ ≤ scale := hscale
    simpa only [mul_comm] using (div_le_iff₀ hs.2.2.2.1).mp hdiv

end Erdos3

end

section

namespace Erdos3

noncomputable def secondaryMovementBudget (movement sourceRatio parameterRatio : ℝ) : ℝ :=
  movement + sourceRatio + parameterRatio

theorem secondaryMesh_geometry {boundary movement sourceRatio parameterRatio beta : ℝ}
    (hb : 0 ≤ boundary) (hm : 0 ≤ movement) (hs : 0 ≤ sourceRatio) (hp : 0 ≤ parameterRatio)
    (hbeta : 0 < beta) :
    let M := secondaryMovementBudget movement sourceRatio parameterRatio
    let margin := secondaryBoundaryMargin boundary beta
    let delta := secondaryMeshDelta boundary M beta
    0 < margin ∧ margin ≤ 1 ∧ boundary * margin ≤ beta ∧
      0 < delta ∧ delta ≤ 1 ∧ delta * movement ≤ margin ∧
      delta * sourceRatio ≤ 1 ∧ delta * parameterRatio ≤ 1 := by
  intro M margin delta
  have hM : 0 ≤ M := by dsimp only [M, secondaryMovementBudget]; positivity
  have h := secondaryMeshAllocation_spec hb hM hbeta
  change 0 < margin ∧ margin ≤ 1 ∧ boundary * margin ≤ beta ∧
    0 < delta ∧ delta ≤ 1 ∧ delta * M ≤ margin at h
  have hmM : movement ≤ M := by dsimp only [M, secondaryMovementBudget]; linarith
  have hsM : sourceRatio ≤ M := by dsimp only [M, secondaryMovementBudget]; linarith
  have hpM : parameterRatio ≤ M := by dsimp only [M, secondaryMovementBudget]; linarith
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    (mul_le_mul_of_nonneg_left hmM h.2.2.2.1.le).trans h.2.2.2.2.2,
    ((mul_le_mul_of_nonneg_left hsM h.2.2.2.1.le).trans h.2.2.2.2.2).trans h.2.1,
    ((mul_le_mul_of_nonneg_left hpM h.2.2.2.1.le).trans h.2.2.2.2.2).trans h.2.1⟩

theorem secondaryMovementBudget_le_exp {movement sourceRatio parameterRatio P : ℝ}
    (hm : movement ≤ Real.exp P) (hs : sourceRatio ≤ Real.exp P)
    (hp : parameterRatio ≤ Real.exp P) :
    secondaryMovementBudget movement sourceRatio parameterRatio ≤ Real.exp (P + 3) := by
  have hthree : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left hthree (Real.exp_nonneg P)
  unfold secondaryMovementBudget
  linarith

theorem normalizedMesh_upper_of_ratio {delta scale ratio : ℝ} (N : ℕ)
    (hdelta : 0 ≤ delta) (hbudget : delta * ratio ≤ 1)
    (hscale : scale ≤ ratio * (N : ℝ)) : delta * scale ≤ 2 * (N : ℝ) := by
  have h := mul_le_mul_of_nonneg_left hscale hdelta
  have h' := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg N)
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedModularProductivityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_preparedModularProductivity_budget (Aprod Cresource : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {Pmaster Plate required : ℝ},
      0 ≤ Pmaster → 0 ≤ Plate →
      required ≤ (Pmaster + Plate + Cresource) ^ Cresource →
      max required ((4 * (Plate + 8) ^ 2 + Aprod) ^ Aprod) ≤
        (Pmaster + Plate + C) ^ C := by
  let cost : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C Cresource) ^ Cresource +
      (4 * (Polynomial.X + 8) ^ 2 + Polynomial.C Aprod) ^ Aprod
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget cost
  refine ⟨C, hC, ?_⟩
  intro Pmaster Plate required hP hL hrequired
  have h := hbudget (Pmaster + Plate) (add_nonneg hP hL)
  have hsum : (Pmaster + Plate + Cresource) ^ Cresource +
      (4 * (Pmaster + Plate + 8) ^ 2 + Aprod) ^ Aprod ≤
      (Pmaster + Plate + C) ^ C := by
    simpa [cost, Polynomial.eval₂_pow] using h
  have hprod : (4 * (Plate + 8) ^ 2 + Aprod) ^ Aprod ≤
      (4 * (Pmaster + Plate + 8) ^ 2 + Aprod) ^ Aprod := by
    gcongr
    linarith only [hP]
  have h0 : 0 ≤ (Pmaster + Plate + Cresource) ^ Cresource := by positivity
  have h1 : 0 ≤ (4 * (Pmaster + Plate + 8) ^ 2 + Aprod) ^ Aprod := by positivity
  exact max_le (by linarith) (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Results.LinearFormsBasic
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

structure AffineForm (ι R : Type*) [Zero R] where
  constant : R
  coefficient : ι → R

namespace AffineForm

def eval {ι R : Type*} [Fintype ι] [Semiring R]
    (ψ : AffineForm ι R) (x : ι → R) : R :=
  ψ.constant + ∑ i, ψ.coefficient i * x i

@[simp]
theorem eval_zero {ι R : Type*} [Fintype ι] [Semiring R]
    (ψ : AffineForm ι R) :
    ψ.eval (fun _ => 0) = ψ.constant := by
  simp [eval]

end AffineForm

abbrev CubePoint (k N : ℕ) :=
  Fin k → Bool → ZMod N

abbrev DeletedCube (k : ℕ) (j : Fin k) :=
  {i : Fin k // i ≠ j} → Bool

def apLinearForm (k N : ℕ) (j : Fin k) (ω : DeletedCube k j)
    (x : CubePoint k N) : ZMod N :=
  ∑ i : {i : Fin k // i ≠ j},
    (((i.1 : ℤ) - (j : ℤ) : ℤ) : ZMod N) * x i.1 (ω i)

abbrev LinearFormsExponent (k : ℕ) :=
  (j : Fin k) → DeletedCube k j → Bool

def linearFormsProduct (k N : ℕ) (ν : ZMod N → ℝ)
    (e : LinearFormsExponent k) (x : CubePoint k N) : ℝ :=
  ∏ j : Fin k, ∏ ω : DeletedCube k j,
    if e j ω then ν (apLinearForm k N j ω x) else 1

def HasLinearFormsCondition (k N : ℕ) [NeZero N]
    (ν : ZMod N → ℝ) (η : ℝ) : Prop :=
  ∀ e : LinearFormsExponent k,
    |mean (linearFormsProduct k N ν e) - 1| ≤ η

theorem HasLinearFormsCondition.mono {k N : ℕ} [NeZero N]
    {ν : ZMod N → ℝ} {η η' : ℝ}
    (hν : HasLinearFormsCondition k N ν η) (hη : η ≤ η') :
    HasLinearFormsCondition k N ν η' :=
  fun e => (hν e).trans hη

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.PolynomialApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped Pointwise

noncomputable def finitePairing
    {Ω : Type*} [Fintype Ω] (f q : Ω → ℝ) : ℝ :=
  mean (fun x => f x * q x)

theorem finitePairing_add_left
    {Ω : Type*} [Fintype Ω]
    (f g q : Ω → ℝ) :
    finitePairing (f + g) q =
      finitePairing f q + finitePairing g q := by
  rw [finitePairing, finitePairing, finitePairing, ← mean_add]
  apply congrArg mean
  funext x
  simp only [Pi.add_apply]
  ring

theorem finitePairing_add_right
    {Ω : Type*} [Fintype Ω]
    (f q r : Ω → ℝ) :
    finitePairing f (q + r) =
      finitePairing f q + finitePairing f r := by
  rw [finitePairing, finitePairing, finitePairing, ← mean_add]
  apply congrArg mean
  funext x
  simp only [Pi.add_apply]
  ring

theorem finitePairing_sub_left
    {Ω : Type*} [Fintype Ω]
    (f g q : Ω → ℝ) :
    finitePairing (f - g) q =
      finitePairing f q - finitePairing g q := by
  rw [finitePairing, finitePairing, finitePairing, ← mean_sub]
  apply congrArg mean
  funext x
  simp only [Pi.sub_apply]
  ring

theorem finitePairing_sub_right
    {Ω : Type*} [Fintype Ω]
    (f q r : Ω → ℝ) :
    finitePairing f (q - r) =
      finitePairing f q - finitePairing f r := by
  rw [finitePairing, finitePairing, finitePairing, ← mean_sub]
  apply congrArg mean
  funext x
  simp only [Pi.sub_apply]
  ring

theorem finitePairing_smul_left
    {Ω : Type*} [Fintype Ω]
    (c : ℝ) (f q : Ω → ℝ) :
    finitePairing (c • f) q = c * finitePairing f q := by
  rw [finitePairing, finitePairing, ← mean_smul]
  apply congrArg mean
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem finitePairing_smul_right
    {Ω : Type*} [Fintype Ω]
    (c : ℝ) (f q : Ω → ℝ) :
    finitePairing f (c • q) = c * finitePairing f q := by
  rw [finitePairing, finitePairing, ← mean_smul]
  apply congrArg mean
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem finitePairing_comm
    {Ω : Type*} [Fintype Ω]
    (f q : Ω → ℝ) :
    finitePairing f q = finitePairing q f := by
  apply congrArg mean
  funext x
  exact mul_comm _ _

theorem finitePairing_mono_left
    {Ω : Type*} [Fintype Ω]
    {f g q : Ω → ℝ}
    (hfg : ∀ x, f x ≤ g x) (hq : ∀ x, 0 ≤ q x) :
    finitePairing f q ≤ finitePairing g q :=
  mean_mono fun x => mul_le_mul_of_nonneg_right (hfg x) (hq x)

theorem finitePairing_mono_right
    {Ω : Type*} [Fintype Ω]
    {f q r : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hqr : ∀ x, q x ≤ r x) :
    finitePairing f q ≤ finitePairing f r :=
  mean_mono fun x => mul_le_mul_of_nonneg_left (hqr x) (hf x)

def IsUnitBounded {Ω : Type*} (g : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ x, g x ≤ 1

theorem IsUnitBounded.nonneg
    {Ω : Type*} {g : Ω → ℝ} (hg : IsUnitBounded g) :
    ∀ x, 0 ≤ g x :=
  hg.1

theorem IsUnitBounded.le_one
    {Ω : Type*} {g : Ω → ℝ} (hg : IsUnitBounded g) :
    ∀ x, g x ≤ 1 :=
  hg.2

theorem isUnitBounded_zero {Ω : Type*} :
    IsUnitBounded (fun _ : Ω => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

theorem isUnitBounded_one {Ω : Type*} :
    IsUnitBounded (fun _ : Ω => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, fun _ => le_rfl⟩

def unitCubeSet (Ω : Type*) : Set (Ω → ℝ) :=
  {g | IsUnitBounded g}

theorem unitCubeSet_eq_Icc (Ω : Type*) :
    unitCubeSet Ω =
      Set.Icc (fun _ : Ω => (0 : ℝ)) (fun _ => 1) := by
  ext g
  simp [unitCubeSet, IsUnitBounded, Set.mem_Icc, Pi.le_def]

theorem unitCubeSet_convex (Ω : Type*) :
    Convex ℝ (unitCubeSet Ω) := by
  rw [unitCubeSet_eq_Icc]
  exact convex_Icc _ _

theorem unitCubeSet_compact (Ω : Type*) :
    IsCompact (unitCubeSet Ω) := by
  rw [unitCubeSet_eq_Icc]
  exact isCompact_Icc

theorem unitCubeSet_closed (Ω : Type*) :
    IsClosed (unitCubeSet Ω) := by
  rw [unitCubeSet_eq_Icc]
  exact isClosed_Icc

theorem unitCubeSet_nonempty (Ω : Type*) :
    (unitCubeSet Ω).Nonempty :=
  ⟨fun _ => 0, isUnitBounded_zero⟩

noncomputable def finitePairingLinearMap
    {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) :
    (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := finitePairing f q
  map_add' f g := finitePairing_add_left f g q
  map_smul' c f := by
    simpa [smul_eq_mul] using finitePairing_smul_left c f q

noncomputable def finitePairingCLM
    {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) :
    (Ω → ℝ) →L[ℝ] ℝ :=
  (finitePairingLinearMap q).toContinuousLinearMap

@[simp]
theorem finitePairingCLM_apply
    {Ω : Type*} [Fintype Ω] (q f : Ω → ℝ) :
    finitePairingCLM q f = finitePairing f q :=
  rfl

noncomputable def finiteTestProfile
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) :
    (Ω → ℝ) →L[ℝ] (τ → ℝ) :=
  ContinuousLinearMap.pi (fun t => finitePairingCLM (q t))

@[simp]
theorem finiteTestProfile_apply
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (f : Ω → ℝ) (t : τ) :
    finiteTestProfile q f t = finitePairing f (q t) :=
  rfl

def profileErrorSet (τ : Type*) (ε : ℝ) : Set (τ → ℝ) :=
  Set.Icc (fun _ : τ => -ε) (fun _ => ε)

theorem mem_profileErrorSet_iff
    {τ : Type*} {ε : ℝ} {e : τ → ℝ} :
    e ∈ profileErrorSet τ ε ↔ ∀ t, |e t| ≤ ε := by
  constructor
  · rintro ⟨hlower, hupper⟩ t
    exact abs_le.mpr ⟨hlower t, hupper t⟩
  · intro h
    exact
      ⟨fun t => (abs_le.mp (h t)).1,
        fun t => (abs_le.mp (h t)).2⟩

theorem profileErrorSet_convex (τ : Type*) (ε : ℝ) :
    Convex ℝ (profileErrorSet τ ε) :=
  convex_Icc _ _

theorem profileErrorSet_compact
    (τ : Type*) (ε : ℝ) :
    IsCompact (profileErrorSet τ ε) :=
  isCompact_Icc

theorem profileErrorSet_closed (τ : Type*) (ε : ℝ) :
    IsClosed (profileErrorSet τ ε) :=
  isClosed_Icc

theorem profileErrorSet_nonempty
    (τ : Type*) {ε : ℝ} (hε : 0 ≤ ε) :
    (profileErrorSet τ ε).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  rw [mem_profileErrorSet_iff]
  intro t
  simpa using hε

noncomputable def denseModelProfileSet
    (Ω τ : Type*) [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ε : ℝ) : Set (τ → ℝ) :=
  finiteTestProfile q '' unitCubeSet Ω + profileErrorSet τ ε

theorem denseModelProfileSet_convex
    (Ω τ : Type*) [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ε : ℝ) :
    Convex ℝ (denseModelProfileSet Ω τ q ε) := by
  change Convex ℝ
    (finiteTestProfile q '' unitCubeSet Ω +
      profileErrorSet τ ε)
  exact
    (unitCubeSet_convex Ω).linear_image
      (finiteTestProfile q).toLinearMap |>.add
        (profileErrorSet_convex τ ε)

theorem denseModelProfileSet_compact
    (Ω τ : Type*) [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ε : ℝ) :
    IsCompact (denseModelProfileSet Ω τ q ε) := by
  change IsCompact
    (finiteTestProfile q '' unitCubeSet Ω +
      profileErrorSet τ ε)
  exact
    ((unitCubeSet_compact Ω).image
      (finiteTestProfile q).continuous).add
        (profileErrorSet_compact τ ε)

theorem denseModelProfileSet_closed
    (Ω τ : Type*) [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ε : ℝ) :
    IsClosed (denseModelProfileSet Ω τ q ε) :=
  (denseModelProfileSet_compact Ω τ q ε).isClosed

theorem denseModelProfileSet_nonempty
    (Ω τ : Type*) [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (denseModelProfileSet Ω τ q ε).Nonempty :=
  by
    change
      (finiteTestProfile q '' unitCubeSet Ω +
        profileErrorSet τ ε).Nonempty
    exact
      ((unitCubeSet_nonempty Ω).image
        (finiteTestProfile q)).add
          (profileErrorSet_nonempty τ hε)

def HasFiniteDenseModel
    {Ω τ : Type*} [Fintype Ω]
    (q : τ → Ω → ℝ) (f : Ω → ℝ) (ε : ℝ) : Prop :=
  ∃ g : Ω → ℝ, IsUnitBounded g ∧
    ∀ t, |finitePairing (f - g) (q t)| ≤ ε

theorem hasFiniteDenseModel_iff_profile_mem
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (f : Ω → ℝ) (ε : ℝ) :
    HasFiniteDenseModel q f ε ↔
      finiteTestProfile q f ∈
        denseModelProfileSet Ω τ q ε := by
  constructor
  · rintro ⟨g, hg, hmatch⟩
    change
      finiteTestProfile q f ∈
        finiteTestProfile q '' unitCubeSet Ω +
          profileErrorSet τ ε
    refine ⟨finiteTestProfile q g, ⟨g, hg, rfl⟩,
      finiteTestProfile q (f - g), ?_, ?_⟩
    · rw [mem_profileErrorSet_iff]
      intro t
      exact hmatch t
    · ext t
      simp only [Pi.add_apply, finiteTestProfile_apply]
      rw [finitePairing_sub_left]
      ring
  · intro hmem
    change
      finiteTestProfile q f ∈
        finiteTestProfile q '' unitCubeSet Ω +
          profileErrorSet τ ε at hmem
    rcases hmem with ⟨p, ⟨g, hg, rfl⟩, e, he, hsum⟩
    refine ⟨g, hg, ?_⟩
    rw [mem_profileErrorSet_iff] at he
    intro t
    have ht := congrFun hsum t
    simp only [Pi.add_apply, finiteTestProfile_apply] at ht
    rw [finitePairing_sub_left]
    rw [← ht]
    simpa using he t

theorem exists_finiteDenseModel_separator
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (f : Ω → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : ¬HasFiniteDenseModel q f ε) :
    ∃ L : StrongDual ℝ (τ → ℝ), L ≠ 0 ∧
      ∀ (g : Ω → ℝ), IsUnitBounded g →
        ∀ e ∈ profileErrorSet τ ε,
          L (finiteTestProfile q g + e) <
            L (finiteTestProfile q f) := by
  have hnotmem :
      finiteTestProfile q f ∉
        denseModelProfileSet Ω τ q ε := by
    simpa [hasFiniteDenseModel_iff_profile_mem] using hfail
  obtain ⟨L, u, hleft, hright⟩ :=
    geometric_hahn_banach_closed_point
      (denseModelProfileSet_convex Ω τ q ε)
      (denseModelProfileSet_closed Ω τ q ε)
      hnotmem
  have hLne : L ≠ 0 := by
    obtain ⟨s, hs⟩ :=
      denseModelProfileSet_nonempty Ω τ q hε
    intro hzero
    have hslt := hleft s hs
    rw [hzero] at hslt hright
    simp only [zero_apply] at hslt hright
    linarith
  refine ⟨L, hLne, ?_⟩
  intro g hg e he
  have hmem :
      finiteTestProfile q g + e ∈
        denseModelProfileSet Ω τ q ε := by
    change
      finiteTestProfile q g + e ∈
        finiteTestProfile q '' unitCubeSet Ω +
          profileErrorSet τ ε
    exact ⟨finiteTestProfile q g, ⟨g, hg, rfl⟩,
      e, he, rfl⟩
  exact (hleft _ hmem).trans hright

noncomputable def dualCoefficient
    {τ : Type*} [Fintype τ]
    (L : StrongDual ℝ (τ → ℝ)) (t : τ) : ℝ := by
  classical
  exact L (Pi.single t 1)

theorem dual_apply_eq_sum_coefficient
    {τ : Type*} [Fintype τ]
    (L : StrongDual ℝ (τ → ℝ)) (v : τ → ℝ) :
    L v = ∑ t, dualCoefficient L t * v t := by
  classical
  calc
    L v =
        L (∑ t, (v t) •
          Pi.single (M := fun _ : τ => ℝ) t 1) := by
      rw [← pi_eq_sum_univ' v]
    _ = ∑ t,
        L ((v t) •
          Pi.single (M := fun _ : τ => ℝ) t 1) := by
      exact map_sum L _ _
    _ = ∑ t, dualCoefficient L t * v t := by
      apply Fintype.sum_congr
      intro t
      rw [map_smul]
      simp [dualCoefficient, mul_comm]

noncomputable def coefficientL1
    {τ : Type*} [Fintype τ] (c : τ → ℝ) : ℝ :=
  ∑ t, |c t|

theorem coefficientL1_nonneg
    {τ : Type*} [Fintype τ] (c : τ → ℝ) :
    0 ≤ coefficientL1 c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coefficientL1_eq_zero_iff
    {τ : Type*} [Fintype τ] (c : τ → ℝ) :
    coefficientL1 c = 0 ↔ c = 0 := by
  classical
  constructor
  · intro h
    funext t
    have ht : |c t| = 0 := by
      exact
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => abs_nonneg (c i))).mp h t
            (Finset.mem_univ t)
    exact abs_eq_zero.mp ht
  · rintro rfl
    simp [coefficientL1]

theorem coefficientL1_smul
    {τ : Type*} [Fintype τ] (a : ℝ) (c : τ → ℝ) :
    coefficientL1 (a • c) = |a| * coefficientL1 c := by
  classical
  simp [coefficientL1, abs_mul, Finset.mul_sum]

theorem coefficientL1_dualCoefficient_pos
    {τ : Type*} [Fintype τ]
    {L : StrongDual ℝ (τ → ℝ)} (hL : L ≠ 0) :
    0 < coefficientL1 (dualCoefficient L) := by
  classical
  have hexists : ∃ t, dualCoefficient L t ≠ 0 := by
    by_contra h
    push Not at h
    apply hL
    ext v
    rw [dual_apply_eq_sum_coefficient]
    simp [h]
  obtain ⟨t, ht⟩ := hexists
  unfold coefficientL1
  exact Finset.sum_pos'
    (fun i _ => abs_nonneg (dualCoefficient L i))
    ⟨t, Finset.mem_univ t, abs_pos.mpr ht⟩

noncomputable def finiteTestCombination
    {Ω τ : Type*} [Fintype τ]
    (q : τ → Ω → ℝ) (c : τ → ℝ) : Ω → ℝ :=
  ∑ t, c t • q t

@[simp]
theorem finiteTestCombination_zero
    {Ω τ : Type*} [Fintype τ] (q : τ → Ω → ℝ) :
    finiteTestCombination q 0 = 0 := by
  classical
  ext x
  simp [finiteTestCombination]

theorem finiteTestCombination_smul_coeff
    {Ω τ : Type*} [Fintype τ]
    (q : τ → Ω → ℝ) (a : ℝ) (c : τ → ℝ) :
    finiteTestCombination q (a • c) =
      a • finiteTestCombination q c := by
  classical
  ext x
  simp [finiteTestCombination, Finset.mul_sum, mul_assoc]

theorem finitePairing_finiteTestCombination
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (f : Ω → ℝ) (q : τ → Ω → ℝ) (c : τ → ℝ) :
    finitePairing f (finiteTestCombination q c) =
      ∑ t, c t * finitePairing f (q t) := by
  rw [finiteTestCombination]
  unfold finitePairing mean
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  apply Fintype.sum_congr
  intro t
  calc
    (Finset.univ.expect fun x => f x * (c t * q t x)) =
        Finset.univ.expect (fun x => c t * (f x * q t x)) := by
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = c t *
        Finset.univ.expect (fun x => f x * q t x) := by
      exact (Finset.mul_expect Finset.univ
        (fun x => f x * q t x) (c t)).symm

theorem dual_profile_eq_pairing_combination
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (L : StrongDual ℝ (τ → ℝ))
    (q : τ → Ω → ℝ) (f : Ω → ℝ) :
    L (finiteTestProfile q f) =
      finitePairing f
        (finiteTestCombination q (dualCoefficient L)) := by
  rw [dual_apply_eq_sum_coefficient,
    finitePairing_finiteTestCombination]
  apply Fintype.sum_congr
  intro t
  rw [finiteTestProfile_apply]

noncomputable def dualErrorVector
    {τ : Type*} [Fintype τ]
    (ε : ℝ) (L : StrongDual ℝ (τ → ℝ)) : τ → ℝ :=
  fun t => ε *
    ((SignType.sign (dualCoefficient L t) : SignType) : ℝ)

theorem dualErrorVector_mem
    {τ : Type*} [Fintype τ]
    {ε : ℝ} (hε : 0 ≤ ε)
    (L : StrongDual ℝ (τ → ℝ)) :
    dualErrorVector ε L ∈ profileErrorSet τ ε := by
  rw [mem_profileErrorSet_iff]
  intro t
  rw [dualErrorVector, abs_mul, abs_of_nonneg hε]
  have hsign :
      |((SignType.sign (dualCoefficient L t) : SignType) : ℝ)| ≤ 1 := by
    rw [sign_apply]
    split_ifs <;> norm_num
  simpa using mul_le_mul_of_nonneg_left hsign hε

theorem dual_apply_dualErrorVector
    {τ : Type*} [Fintype τ]
    (ε : ℝ) (L : StrongDual ℝ (τ → ℝ)) :
    L (dualErrorVector ε L) =
      ε * coefficientL1 (dualCoefficient L) := by
  rw [dual_apply_eq_sum_coefficient]
  calc
    (∑ t, dualCoefficient L t * dualErrorVector ε L t) =
        ∑ t, ε * |dualCoefficient L t| := by
      apply Fintype.sum_congr
      intro t
      rw [dualErrorVector]
      rw [← self_mul_sign (dualCoefficient L t)]
      ring
    _ = ε * coefficientL1 (dualCoefficient L) := by
      rw [coefficientL1, Finset.mul_sum]

def positivePart {Ω : Type*} (q : Ω → ℝ) : Ω → ℝ :=
  fun x => max (q x) 0

@[simp]
theorem positivePart_apply
    {Ω : Type*} (q : Ω → ℝ) (x : Ω) :
    positivePart q x = max (q x) 0 :=
  rfl

theorem positivePart_nonneg
    {Ω : Type*} (q : Ω → ℝ) (x : Ω) :
    0 ≤ positivePart q x :=
  le_max_right _ _

theorem le_positivePart
    {Ω : Type*} (q : Ω → ℝ) (x : Ω) :
    q x ≤ positivePart q x :=
  le_max_left _ _

@[simp]
theorem positivePart_of_nonneg
    {Ω : Type*} {q : Ω → ℝ} {x : Ω}
    (hx : 0 ≤ q x) :
    positivePart q x = q x :=
  max_eq_left hx

@[simp]
theorem positivePart_of_nonpos
    {Ω : Type*} {q : Ω → ℝ} {x : Ω}
    (hx : q x ≤ 0) :
    positivePart q x = 0 :=
  max_eq_right hx

@[simp]
theorem positivePart_zero {Ω : Type*} :
    positivePart (0 : Ω → ℝ) = 0 := by
  ext x
  simp [positivePart]

theorem positivePart_smul_of_nonneg
    {Ω : Type*} {a : ℝ} (ha : 0 ≤ a) (q : Ω → ℝ) :
    positivePart (a • q) = a • positivePart q := by
  ext x
  simp only [positivePart, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

noncomputable def positiveSupportIndicator
    {Ω : Type*} (q : Ω → ℝ) : Ω → ℝ :=
  fun x => if 0 ≤ q x then 1 else 0

theorem positiveSupportIndicator_unitBounded
    {Ω : Type*} (q : Ω → ℝ) :
    IsUnitBounded (positiveSupportIndicator q) := by
  constructor <;> intro x <;>
    simp only [positiveSupportIndicator] <;>
    split <;> norm_num

@[simp]
theorem positiveSupportIndicator_mul
    {Ω : Type*} (q : Ω → ℝ) (x : Ω) :
    positiveSupportIndicator q x * q x =
      positivePart q x := by
  by_cases hx : 0 ≤ q x
  · simp [positiveSupportIndicator, positivePart, hx]
  · have hx' : q x ≤ 0 := le_of_not_ge hx
    simp [positiveSupportIndicator, positivePart, hx, hx']

theorem finitePairing_positiveSupportIndicator
    {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) :
    finitePairing (positiveSupportIndicator q) q =
      mean (positivePart q) := by
  apply congrArg mean
  funext x
  exact positiveSupportIndicator_mul q x

theorem finitePairing_le_mean_positivePart
    {Ω : Type*} [Fintype Ω]
    {g q : Ω → ℝ} (hg : IsUnitBounded g) :
    finitePairing g q ≤ mean (positivePart q) := by
  apply mean_mono
  intro x
  by_cases hx : 0 ≤ q x
  · rw [positivePart_of_nonneg hx]
    exact mul_le_of_le_one_left hx (hg.le_one x)
  · rw [positivePart_of_nonpos (le_of_not_ge hx)]
    exact mul_nonpos_of_nonneg_of_nonpos
      (hg.nonneg x) (le_of_not_ge hx)

theorem finitePairing_le_majorant_positivePart
    {Ω : Type*} [Fintype Ω]
    {f ν q : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) :
    finitePairing f q ≤ finitePairing ν (positivePart q) := by
  apply mean_mono
  intro x
  by_cases hx : 0 ≤ q x
  · rw [positivePart_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (hfν x) hx
  · rw [positivePart_of_nonpos (le_of_not_ge hx), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos
      (hf0 x) (le_of_not_ge hx)

@[simp]
theorem finitePairing_one_left
    {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) :
    finitePairing (fun _ : Ω => (1 : ℝ)) q = mean q := by
  simp [finitePairing]

theorem majorant_positivePart_correlation_of_separates_unitCube
    {Ω : Type*} [Fintype Ω]
    {f ν q : Ω → ℝ} {δ : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hsep :
      ∀ g : Ω → ℝ, IsUnitBounded g →
        finitePairing g q + δ < finitePairing f q) :
    δ < finitePairing (ν - fun _ => 1) (positivePart q) := by
  have hsupport := hsep (positiveSupportIndicator q)
    (positiveSupportIndicator_unitBounded q)
  rw [finitePairing_positiveSupportIndicator] at hsupport
  have hmajorant :
      finitePairing f q ≤ finitePairing ν (positivePart q) :=
    finitePairing_le_majorant_positivePart
      (q := q) hf0 hfν
  rw [finitePairing_sub_left, finitePairing_one_left]
  linarith

def HasPositivePartCorrelationBound
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ν : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ c : τ → ℝ,
    finitePairing (ν - fun _ => 1)
        (positivePart (finiteTestCombination q c)) ≤
      ε * coefficientL1 c

def HasNormalizedPositivePartCorrelationBound
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ν : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ c : τ → ℝ, coefficientL1 c = 1 →
    finitePairing (ν - fun _ => 1)
        (positivePart (finiteTestCombination q c)) ≤ ε

theorem hasPositivePartCorrelationBound_of_normalized
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) (ν : Ω → ℝ) (ε : ℝ)
    (h :
      HasNormalizedPositivePartCorrelationBound q ν ε) :
    HasPositivePartCorrelationBound q ν ε := by
  intro c
  by_cases hc : coefficientL1 c = 0
  · have hc0 : c = 0 :=
      (coefficientL1_eq_zero_iff c).mp hc
    subst c
    rw [hc]
    simp [finitePairing, positivePart]
  · have hcpos : 0 < coefficientL1 c :=
      lt_of_le_of_ne (coefficientL1_nonneg c) (Ne.symm hc)
    let A := coefficientL1 c
    let c' : τ → ℝ := A⁻¹ • c
    have hApos : 0 < A := hcpos
    have hc'L1 : coefficientL1 c' = 1 := by
      change coefficientL1 (A⁻¹ • c) = 1
      rw [coefficientL1_smul, abs_of_pos (inv_pos.mpr hApos)]
      exact inv_mul_cancel₀ hApos.ne'
    have hnormalized := h c' hc'L1
    have hcombination :
        finiteTestCombination q c' =
          A⁻¹ • finiteTestCombination q c := by
      exact finiteTestCombination_smul_coeff q A⁻¹ c
    rw [hcombination,
      positivePart_smul_of_nonneg (inv_nonneg.mpr hApos.le),
      finitePairing_smul_right] at hnormalized
    have hmul :=
      mul_le_mul_of_nonneg_left hnormalized hApos.le
    rw [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] at hmul
    simpa [A, mul_comm] using hmul

theorem hasFiniteDenseModel_of_positivePartCorrelationBound
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (q : τ → Ω → ℝ) {f ν : Ω → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hf0 : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hpseudo : HasPositivePartCorrelationBound q ν ε) :
    HasFiniteDenseModel q f ε := by
  by_contra hfail
  obtain ⟨L, _hL, hsep⟩ :=
    exists_finiteDenseModel_separator q f hε hfail
  have hsepPair :
      ∀ g : Ω → ℝ, IsUnitBounded g →
        finitePairing g
            (finiteTestCombination q (dualCoefficient L)) +
              ε * coefficientL1 (dualCoefficient L) <
          finitePairing f
            (finiteTestCombination q (dualCoefficient L)) := by
    intro g hg
    have h := hsep g hg (dualErrorVector ε L)
      (dualErrorVector_mem hε L)
    rw [map_add, dual_profile_eq_pairing_combination,
      dual_apply_dualErrorVector,
      dual_profile_eq_pairing_combination] at h
    exact h
  have hpositive :=
    majorant_positivePart_correlation_of_separates_unitCube
      hf0 hfν hsepPair
  exact (not_lt_of_ge (hpseudo (dualCoefficient L))) hpositive

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators Polynomial

def testMonomial
    {Ω τ : Type*} (q : τ → Ω → ℝ)
    {n : ℕ} (s : Fin n → τ) : Ω → ℝ :=
  fun x => ∏ i, q (s i) x

@[simp]
theorem testMonomial_apply
    {Ω τ : Type*} (q : τ → Ω → ℝ)
    {n : ℕ} (s : Fin n → τ) (x : Ω) :
    testMonomial q s x = ∏ i, q (s i) x :=
  rfl

noncomputable def polynomialCoefficientL1 (p : ℝ[X]) : ℝ :=
  ∑ n ∈ p.support, |p.coeff n|

theorem polynomialCoefficientL1_nonneg (p : ℝ[X]) :
    0 ≤ polynomialCoefficientL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp]
theorem finiteTestCombination_apply
    {Ω τ : Type*} [Fintype τ]
    (q : τ → Ω → ℝ) (c : τ → ℝ) (x : Ω) :
    finiteTestCombination q c x = ∑ t, c t * q t x := by
  classical
  simp [finiteTestCombination]

theorem finitePairing_finset_sum_right
    {Ω κ : Type*} [Fintype Ω]
    (f : Ω → ℝ) (s : Finset κ) (q : κ → Ω → ℝ) :
    finitePairing f (fun x => ∑ i ∈ s, q i x) =
      ∑ i ∈ s, finitePairing f (q i) := by
  classical
  unfold finitePairing mean
  calc
    (𝔼 x, f x * ∑ i ∈ s, q i x) =
        𝔼 x, ∑ i ∈ s, f x * q i x := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ s, 𝔼 x, f x * q i x := by
      exact Finset.expect_sum_comm Finset.univ s _

theorem finitePairing_fintype_sum_right
    {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (f : Ω → ℝ) (q : κ → Ω → ℝ) :
    finitePairing f (fun x => ∑ i, q i x) =
      ∑ i, finitePairing f (q i) := by
  simpa using finitePairing_finset_sum_right f Finset.univ q

theorem finiteTestCombination_pow_eq_sum_monomials
    {Ω τ : Type*} [Fintype τ]
    (q : τ → Ω → ℝ) (c : τ → ℝ)
    (n : ℕ) (x : Ω) :
    (finiteTestCombination q c x) ^ n =
      ∑ s : Fin n → τ,
        (∏ i, c (s i)) * testMonomial q s x := by
  classical
  rw [finiteTestCombination_apply, Fintype.sum_pow]
  apply Fintype.sum_congr
  intro s
  rw [Finset.prod_mul_distrib]
  rfl

theorem polynomial_eval_finiteTestCombination
    {Ω τ : Type*} [Fintype τ]
    (p : ℝ[X]) (q : τ → Ω → ℝ) (c : τ → ℝ) (x : Ω) :
    p.eval (finiteTestCombination q c x) =
      ∑ n ∈ p.support,
        ∑ s : Fin n → τ,
          (p.coeff n * ∏ i, c (s i)) *
            testMonomial q s x := by
  classical
  rw [Polynomial.eval_eq_sum]
  change
    (∑ n ∈ p.support,
      p.coeff n * (finiteTestCombination q c x) ^ n) = _
  apply Finset.sum_congr rfl
  intro n hn
  rw [finiteTestCombination_pow_eq_sum_monomials,
    Finset.mul_sum]
  apply Fintype.sum_congr
  intro s
  ring

theorem finitePairing_polynomial_eval_finiteTestCombination
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (f : Ω → ℝ) (p : ℝ[X])
    (q : τ → Ω → ℝ) (c : τ → ℝ) :
    finitePairing f
        (fun x => p.eval (finiteTestCombination q c x)) =
      ∑ n ∈ p.support,
        ∑ s : Fin n → τ,
          (p.coeff n * ∏ i, c (s i)) *
            finitePairing f (testMonomial q s) := by
  classical
  have heval :
      (fun x => p.eval (finiteTestCombination q c x)) =
        fun x => ∑ n ∈ p.support,
          ∑ s : Fin n → τ,
            (p.coeff n * ∏ i, c (s i)) *
              testMonomial q s x := by
    funext x
    exact polynomial_eval_finiteTestCombination p q c x
  rw [heval, finitePairing_finset_sum_right]
  apply Finset.sum_congr rfl
  intro n hn
  rw [finitePairing_fintype_sum_right]
  apply Fintype.sum_congr
  intro s
  change
    finitePairing f
        ((p.coeff n * ∏ i, c (s i)) • testMonomial q s) =
      _
  exact
    finitePairing_smul_right
      (p.coeff n * ∏ i, c (s i)) f (testMonomial q s)

theorem sum_abs_coefficientMonomial
    {τ : Type*} [Fintype τ]
    (c : τ → ℝ) (n : ℕ) :
    ∑ s : Fin n → τ, |∏ i, c (s i)| =
      coefficientL1 c ^ n := by
  classical
  unfold coefficientL1
  rw [Fintype.sum_pow]
  apply Fintype.sum_congr
  intro s
  rw [Finset.abs_prod]

def HasMonomialCorrelationBound
    {Ω τ : Type*} [Fintype Ω]
    (q : τ → Ω → ℝ) (ν : Ω → ℝ)
    (d : ℕ) (η : ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ d → ∀ s : Fin n → τ,
    |finitePairing (ν - fun _ => 1) (testMonomial q s)| ≤ η

theorem abs_finitePairing_polynomial_eval_le
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    {q : τ → Ω → ℝ} {ν : Ω → ℝ}
    {η : ℝ} (p : ℝ[X]) (c : τ → ℝ)
    (hc : coefficientL1 c = 1)
    (hmono :
      HasMonomialCorrelationBound q ν p.natDegree η) :
    |finitePairing (ν - fun _ => 1)
        (fun x => p.eval (finiteTestCombination q c x))| ≤
      polynomialCoefficientL1 p * η := by
  classical
  rw [finitePairing_polynomial_eval_finiteTestCombination]
  calc
    |∑ n ∈ p.support,
        ∑ s : Fin n → τ,
          (p.coeff n * ∏ i, c (s i)) *
            finitePairing (ν - fun _ => 1)
              (testMonomial q s)| ≤
        ∑ n ∈ p.support,
          |∑ s : Fin n → τ,
            (p.coeff n * ∏ i, c (s i)) *
              finitePairing (ν - fun _ => 1)
                (testMonomial q s)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ p.support, |p.coeff n| * η := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        |∑ s : Fin n → τ,
            (p.coeff n * ∏ i, c (s i)) *
              finitePairing (ν - fun _ => 1)
                (testMonomial q s)| ≤
            ∑ s : Fin n → τ,
              |(p.coeff n * ∏ i, c (s i)) *
                finitePairing (ν - fun _ => 1)
                  (testMonomial q s)| := by
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin n → τ,
              |p.coeff n| * |∏ i, c (s i)| * η := by
          apply Finset.sum_le_sum
          intro s hs
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hmono n
              (Polynomial.le_natDegree_of_mem_supp n hn) s)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |p.coeff n| *
              (∑ s : Fin n → τ, |∏ i, c (s i)|) * η := by
          rw [Finset.mul_sum, Finset.sum_mul]
        _ = |p.coeff n| * η := by
          rw [sum_abs_coefficientMonomial, hc, one_pow, mul_one]
    _ = polynomialCoefficientL1 p * η := by
      rw [polynomialCoefficientL1, Finset.sum_mul]

def IsUnitBoundedTestFamily
    {Ω τ : Type*} (q : τ → Ω → ℝ) : Prop :=
  ∀ t, IsUnitBounded (q t)

theorem abs_finiteTestCombination_le_coefficientL1
    {Ω τ : Type*} [Fintype τ]
    {q : τ → Ω → ℝ}
    (hq : IsUnitBoundedTestFamily q)
    (c : τ → ℝ) (x : Ω) :
    |finiteTestCombination q c x| ≤ coefficientL1 c := by
  classical
  rw [finiteTestCombination_apply]
  calc
    |∑ t, c t * q t x| ≤ ∑ t, |c t * q t x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |c t| := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul]
      have habs : |q t x| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [(hq t).nonneg x]
        · exact (hq t).le_one x
      exact mul_le_of_le_one_right (abs_nonneg (c t)) habs
    _ = coefficientL1 c := by
      rfl

theorem finiteTestCombination_mem_unitInterval
    {Ω τ : Type*} [Fintype τ]
    {q : τ → Ω → ℝ}
    (hq : IsUnitBoundedTestFamily q)
    {c : τ → ℝ} (hc : coefficientL1 c = 1)
    (x : Ω) :
    finiteTestCombination q c x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa [hc] using
    abs_finiteTestCombination_le_coefficientL1 hq c x

def ApproximatesPositivePartOnUnitInterval
    (p : ℝ[X]) (δ : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |p.eval x - max x 0| ≤ δ

theorem exists_polynomial_approximating_positivePart
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ[X], ApproximatesPositivePartOnUnitInterval p δ := by
  have hcontinuous :
      ContinuousOn (fun x : ℝ => max x 0)
        (Set.Icc (-1 : ℝ) 1) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn
      (-1 : ℝ) 1 (fun x : ℝ => max x 0)
      hcontinuous δ hδ
  exact ⟨p, fun x hx => (hp x hx).le⟩

theorem polynomial_eval_approximates_positivePart_combination
    {Ω τ : Type*} [Fintype τ]
    {q : τ → Ω → ℝ}
    (hq : IsUnitBoundedTestFamily q)
    {p : ℝ[X]} {δ : ℝ}
    (hp : ApproximatesPositivePartOnUnitInterval p δ)
    {c : τ → ℝ} (hc : coefficientL1 c = 1)
    (x : Ω) :
    |p.eval (finiteTestCombination q c x) -
        positivePart (finiteTestCombination q c) x| ≤ δ := by
  exact hp _ (finiteTestCombination_mem_unitInterval hq hc x)

theorem abs_finitePairing_le_mul_mean_abs
    {Ω : Type*} [Fintype Ω]
    (f e : Ω → ℝ) {δ : ℝ}
    (he : ∀ x, |e x| ≤ δ) :
    |finitePairing f e| ≤ δ * mean (fun x => |f x|) := by
  calc
    |finitePairing f e| ≤ mean (fun x => |f x * e x|) := by
      unfold finitePairing mean
      exact Finset.abs_expect_le Finset.univ _
    _ ≤ mean (fun x => δ * |f x|) := by
      apply mean_mono
      intro x
      rw [abs_mul]
      have hmul :=
        mul_le_mul_of_nonneg_left (he x) (abs_nonneg (f x))
      simpa [mul_comm] using hmul
    _ = δ * mean (fun x => |f x|) :=
      mean_smul δ _

noncomputable def centeredAbsoluteMean
    {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) : ℝ :=
  mean fun x => |ν x - 1|

theorem centeredAbsoluteMean_nonneg
    {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) :
    0 ≤ centeredAbsoluteMean ν :=
  mean_nonneg fun _ => abs_nonneg _

theorem centeredAbsoluteMean_le_mean_add_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    centeredAbsoluteMean ν ≤ mean ν + 1 := by
  unfold centeredAbsoluteMean
  calc
    mean (fun x => |ν x - 1|) ≤
        mean (fun x => ν x + 1) := by
      apply mean_mono
      intro x
      rw [abs_le]
      constructor <;> linarith [hν x]
    _ = mean ν + mean (fun _ : Ω => (1 : ℝ)) :=
      mean_add _ _
    _ = mean ν + 1 := by
      rw [mean_const]

theorem hasNormalizedPositivePartCorrelationBound_of_polynomial
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    {q : τ → Ω → ℝ} {ν : Ω → ℝ}
    (hq : IsUnitBoundedTestFamily q)
    {p : ℝ[X]} {δ η M : ℝ}
    (hδ : 0 ≤ δ)
    (hp : ApproximatesPositivePartOnUnitInterval p δ)
    (hM : centeredAbsoluteMean ν ≤ M)
    (hmono :
      HasMonomialCorrelationBound q ν p.natDegree η) :
    HasNormalizedPositivePartCorrelationBound q ν
      (polynomialCoefficientL1 p * η + δ * M) := by
  intro c hc
  let Q := finiteTestCombination q c
  let P : Ω → ℝ := fun x => p.eval (Q x)
  have hpoly :
      finitePairing (ν - fun _ => 1) P ≤
        polynomialCoefficientL1 p * η := by
    exact le_trans (le_abs_self _) <|
      abs_finitePairing_polynomial_eval_le p c hc hmono
  have hpoint :
      ∀ x, |positivePart Q x - P x| ≤ δ := by
    intro x
    have hx :=
      polynomial_eval_approximates_positivePart_combination
        hq hp hc x
    simpa [Q, P, abs_sub_comm] using hx
  have herr0 :
      |finitePairing (ν - fun _ => 1)
        (positivePart Q - P)| ≤
          δ * centeredAbsoluteMean ν := by
    have hbase :=
      abs_finitePairing_le_mul_mean_abs
        (ν - fun _ => 1) (positivePart Q - P)
        (by
          intro x
          simpa using hpoint x)
    have hcentered :
        (fun x =>
          |(ν - (fun _ : Ω => (1 : ℝ))) x|) =
          (fun x => |ν x - 1|) := by
      funext x
      rfl
    rw [hcentered] at hbase
    exact hbase
  have herr :
      finitePairing (ν - fun _ => 1)
          (positivePart Q - P) ≤ δ * M := by
    calc
      finitePairing (ν - fun _ => 1)
          (positivePart Q - P) ≤
          |finitePairing (ν - fun _ => 1)
            (positivePart Q - P)| :=
        le_abs_self _
      _ ≤ δ * centeredAbsoluteMean ν := herr0
      _ ≤ δ * M :=
        mul_le_mul_of_nonneg_left hM hδ
  have hsplit :
      finitePairing (ν - fun _ => 1) (positivePart Q) =
        finitePairing (ν - fun _ => 1) P +
          finitePairing (ν - fun _ => 1)
            (positivePart Q - P) := by
    rw [← finitePairing_add_right]
    congr 1
    funext x
    simp
  rw [hsplit]
  exact add_le_add hpoly herr

theorem hasPositivePartCorrelationBound_of_polynomial
    {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    {q : τ → Ω → ℝ} {ν : Ω → ℝ}
    (hq : IsUnitBoundedTestFamily q)
    {p : ℝ[X]} {δ η M : ℝ}
    (hδ : 0 ≤ δ)
    (hp : ApproximatesPositivePartOnUnitInterval p δ)
    (hM : centeredAbsoluteMean ν ≤ M)
    (hmono :
      HasMonomialCorrelationBound q ν p.natDegree η) :
    HasPositivePartCorrelationBound q ν
      (polynomialCoefficientL1 p * η + δ * M) :=
  hasPositivePartCorrelationBound_of_normalized q ν _
    (hasNormalizedPositivePartCorrelationBound_of_polynomial
      hq hδ hp hM hmono)

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.SimplexTelescoping
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

abbrev DeletedVector {k : ℕ} (V : Fin k → Type*) (j : Fin k) :=
  (i : {i : Fin k // i ≠ j}) → V i.1

def deleteCoordinate {k : ℕ} {V : Fin k → Type*}
    (x : (i : Fin k) → V i) (j : Fin k) :
    DeletedVector V j :=
  fun i => x i.1

structure WeightedSimplexSystem {k : ℕ} (V : Fin k → Type*) where
  edgeWeight : (j : Fin k) → DeletedVector V j → ℝ

namespace WeightedSimplexSystem

def simplexWeight {k : ℕ} {V : Fin k → Type*}
    (H : WeightedSimplexSystem V) (x : (i : Fin k) → V i) : ℝ :=
  ∏ j : Fin k, H.edgeWeight j (deleteCoordinate x j)

noncomputable def simplexCount {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] (H : WeightedSimplexSystem V) : ℝ :=
  mean H.simplexWeight

theorem simplexWeight_nonneg {k : ℕ} {V : Fin k → Type*}
    (H : WeightedSimplexSystem V)
    (hH : ∀ j x, 0 ≤ H.edgeWeight j x)
    (x : (i : Fin k) → V i) :
    0 ≤ H.simplexWeight x := by
  exact Finset.prod_nonneg fun j _ => hH j (deleteCoordinate x j)

theorem simplexCount_nonneg {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : WeightedSimplexSystem V)
    (hH : ∀ j x, 0 ≤ H.edgeWeight j x) :
    0 ≤ H.simplexCount :=
  mean_nonneg (H.simplexWeight_nonneg hH)

theorem simplexWeight_mono {k : ℕ} {V : Fin k → Type*}
    (H G : WeightedSimplexSystem V)
    (hH : ∀ j x, 0 ≤ H.edgeWeight j x)
    (hHG : ∀ j x, H.edgeWeight j x ≤ G.edgeWeight j x)
    (x : (i : Fin k) → V i) :
    H.simplexWeight x ≤ G.simplexWeight x := by
  exact Finset.prod_le_prod₀
    (fun j _ => hH j (deleteCoordinate x j))
    (fun j _ => hHG j (deleteCoordinate x j))

theorem simplexCount_mono {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V)
    (hH : ∀ j x, 0 ≤ H.edgeWeight j x)
    (hHG : ∀ j x, H.edgeWeight j x ≤ G.edgeWeight j x) :
    H.simplexCount ≤ G.simplexCount :=
  mean_mono (H.simplexWeight_mono G hH hHG)

end WeightedSimplexSystem

def apSimplexForm (k N : ℕ) (j : Fin k)
    (x : DeletedVector (fun _ : Fin k => ZMod N) j) : ZMod N :=
  ∑ i : {i : Fin k // i ≠ j},
    (((i.1 : ℤ) - (j : ℤ) : ℤ) : ZMod N) * x i

def simplexCoordinateSum (k N : ℕ)
    (x : Fin k → ZMod N) : ZMod N :=
  ∑ i : Fin k, x i

def simplexCoordinateMoment (k N : ℕ)
    (x : Fin k → ZMod N) : ZMod N :=
  ∑ i : Fin k, (i : ZMod N) * x i

theorem apSimplexForm_deleteCoordinate (k N : ℕ) (j : Fin k)
    (x : Fin k → ZMod N) :
    apSimplexForm k N j (deleteCoordinate x j) =
      simplexCoordinateMoment k N x -
        (j : ZMod N) * simplexCoordinateSum k N x := by
  classical
  let f : Fin k → ZMod N :=
    fun i => (((i : ℤ) - (j : ℤ) : ℤ) : ZMod N) * x i
  have hsplit :=
    Fintype.sum_subtype_add_sum_subtype (fun i : Fin k => i ≠ j) f
  have hcomplement :
      (∑ i : {i : Fin k // ¬i ≠ j}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i
    simp only [Finset.mem_univ, forall_const]
    have hij : i.1 = j := not_ne_iff.mp i.2
    rw [hij]
    simp [f]
  have hsum : (∑ i : {i : Fin k // i ≠ j}, f i.1) = ∑ i : Fin k, f i := by
    rw [hcomplement, add_zero] at hsplit
    exact hsplit
  rw [apSimplexForm]
  change (∑ i : {i : Fin k // i ≠ j}, f i.1) =
    simplexCoordinateMoment k N x -
      (j : ZMod N) * simplexCoordinateSum k N x
  rw [hsum]
  simp only [simplexCoordinateMoment, simplexCoordinateSum, f]
  push_cast
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

def apSimplexSystem (k N : ℕ) (f : ZMod N → ℝ) :
    WeightedSimplexSystem (fun _ : Fin k => ZMod N) where
  edgeWeight j x := f (apSimplexForm k N j x)

theorem apSimplexSystem_simplexWeight
    (k N : ℕ) (f : ZMod N → ℝ)
    (x : Fin k → ZMod N) :
    (apSimplexSystem k N f).simplexWeight x =
      cyclicAPProduct k N f
        (simplexCoordinateMoment k N x)
        (-simplexCoordinateSum k N x) := by
  apply Finset.prod_congr rfl
  intro j _
  change
    f (apSimplexForm k N j (deleteCoordinate x j)) =
      f (cyclicAPTerm
        (simplexCoordinateMoment k N x)
        (-simplexCoordinateSum k N x) j)
  congr 1
  rw [apSimplexForm_deleteCoordinate]
  simp [cyclicAPTerm]
  ring

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def simplexTailSum (r N : ℕ) (y : Fin r → ZMod N) : ZMod N :=
  ∑ i : Fin r, y i

def simplexTailMoment (r N : ℕ) (y : Fin r → ZMod N) : ZMod N :=
  ∑ i : Fin r, (i.succ.succ : ZMod N) * y i

def simplexCoordinatesOfAP (r N : ℕ) (a d : ZMod N)
    (y : Fin r → ZMod N) : Fin (r + 2) → ZMod N :=
  Fin.cases
    (simplexTailMoment r N y - a - d - simplexTailSum r N y)
    (Fin.cases (a - simplexTailMoment r N y) y)

@[simp]
theorem simplexCoordinatesOfAP_zero (r N : ℕ) (a d : ZMod N)
    (y : Fin r → ZMod N) :
    simplexCoordinatesOfAP r N a d y 0 =
      simplexTailMoment r N y - a - d - simplexTailSum r N y :=
  rfl

@[simp]
theorem simplexCoordinatesOfAP_one (r N : ℕ) (a d : ZMod N)
    (y : Fin r → ZMod N) :
    simplexCoordinatesOfAP r N a d y 1 =
      a - simplexTailMoment r N y :=
  rfl

@[simp]
theorem simplexCoordinatesOfAP_succ_succ (r N : ℕ)
    (a d : ZMod N) (y : Fin r → ZMod N) (i : Fin r) :
    simplexCoordinatesOfAP r N a d y i.succ.succ = y i :=
  rfl

theorem simplexCoordinateSum_decompose (r N : ℕ)
    (x : Fin (r + 2) → ZMod N) :
    simplexCoordinateSum (r + 2) N x =
      x 0 + x 1 +
        simplexTailSum r N (fun i => x i.succ.succ) := by
  simp [simplexCoordinateSum, simplexTailSum, Fin.sum_univ_succ,
    add_assoc]

theorem simplexCoordinateMoment_decompose (r N : ℕ)
    (x : Fin (r + 2) → ZMod N) :
    simplexCoordinateMoment (r + 2) N x =
      x 1 + simplexTailMoment r N (fun i => x i.succ.succ) := by
  simp [simplexCoordinateMoment, simplexTailMoment,
    Fin.sum_univ_succ]

@[simp]
theorem simplexCoordinateSum_coordinatesOfAP (r N : ℕ)
    (a d : ZMod N) (y : Fin r → ZMod N) :
    simplexCoordinateSum (r + 2) N
        (simplexCoordinatesOfAP r N a d y) = -d := by
  rw [simplexCoordinateSum_decompose]
  simp
  ring

@[simp]
theorem simplexCoordinateMoment_coordinatesOfAP (r N : ℕ)
    (a d : ZMod N) (y : Fin r → ZMod N) :
    simplexCoordinateMoment (r + 2) N
        (simplexCoordinatesOfAP r N a d y) = a := by
  rw [simplexCoordinateMoment_decompose]
  simp

def simplexAPEquiv (r N : ℕ) :
    (Fin (r + 2) → ZMod N) ≃
      (ZMod N × ZMod N) × (Fin r → ZMod N) where
  toFun x :=
    ((simplexCoordinateMoment (r + 2) N x,
      -simplexCoordinateSum (r + 2) N x),
      fun i => x i.succ.succ)
  invFun y := simplexCoordinatesOfAP r N y.1.1 y.1.2 y.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => rfl) i) i
    · change
        simplexCoordinatesOfAP r N
            (simplexCoordinateMoment (r + 2) N x)
            (-simplexCoordinateSum (r + 2) N x)
            (fun i => x i.succ.succ) 0 =
          x 0
      rw [simplexCoordinatesOfAP_zero,
        simplexCoordinateMoment_decompose,
        simplexCoordinateSum_decompose]
      ring
    · change
        simplexCoordinatesOfAP r N
            (simplexCoordinateMoment (r + 2) N x)
            (-simplexCoordinateSum (r + 2) N x)
            (fun i => x i.succ.succ) 1 =
          x 1
      rw [simplexCoordinatesOfAP_one,
        simplexCoordinateMoment_decompose]
      ring
  right_inv y := by
    rcases y with ⟨⟨a, d⟩, tail⟩
    apply Prod.ext
    · apply Prod.ext
      · change
          simplexCoordinateMoment (r + 2) N
              (simplexCoordinatesOfAP r N a d tail) =
            a
        exact simplexCoordinateMoment_coordinatesOfAP r N a d tail
      · change
          -simplexCoordinateSum (r + 2) N
              (simplexCoordinatesOfAP r N a d tail) =
            d
        rw [simplexCoordinateSum_coordinatesOfAP]
        simp
    · funext i
      change simplexCoordinatesOfAP r N a d tail i.succ.succ = tail i
      exact simplexCoordinatesOfAP_succ_succ r N a d tail i

theorem mean_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ x, f x = g (e x)) :
    mean f = mean g := by
  exact Fintype.expect_equiv e f g h

theorem mean_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    mean (fun p : α × β => f p.1 p.2) = mean₂ f := by
  simpa [mean, mean₂] using
    (Finset.expect_product'
      (Finset.univ : Finset α) (Finset.univ : Finset β) f)

theorem mean_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (f : α → ℝ) :
    mean (fun p : α × β => f p.1) = mean f := by
  calc
    mean (fun p : α × β => f p.1) =
        mean₂ (fun a (_ : β) => f a) := by
      exact mean_prod (fun a (_ : β) => f a)
    _ = mean f := by
      simp [mean₂]

theorem apSimplexSystem_simplexCount_eq_cyclicAPCount
    (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    (apSimplexSystem (r + 2) N f).simplexCount =
      cyclicAPCount (r + 2) N f := by
  rw [WeightedSimplexSystem.simplexCount, cyclicAPCount]
  calc
    mean (apSimplexSystem (r + 2) N f).simplexWeight =
        mean (fun x : Fin (r + 2) → ZMod N =>
          cyclicAPProduct (r + 2) N f
            (simplexCoordinateMoment (r + 2) N x)
            (-simplexCoordinateSum (r + 2) N x)) := by
      apply congrArg mean
      funext x
      exact apSimplexSystem_simplexWeight (r + 2) N f x
    _ =
        mean (fun y :
            (ZMod N × ZMod N) × (Fin r → ZMod N) =>
          cyclicAPProduct (r + 2) N f y.1.1 y.1.2) := by
      apply mean_equiv (simplexAPEquiv r N)
      intro x
      rfl
    _ =
        mean (fun p : ZMod N × ZMod N =>
          cyclicAPProduct (r + 2) N f p.1 p.2) := by
      exact mean_prod_fst
        (fun p : ZMod N × ZMod N =>
          cyclicAPProduct (r + 2) N f p.1 p.2)
    _ =
        mean₂ (fun a d =>
          cyclicAPProduct (r + 2) N f a d) := by
      exact mean_prod
        (fun a d => cyclicAPProduct (r + 2) N f a d)

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

structure SimplexHypergraph {k : ℕ} (V : Fin k → Type*) where
  edge : (j : Fin k) → DeletedVector V j → Prop

namespace SimplexHypergraph

noncomputable def edgeFinset {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (j : Fin k) :
    Finset (DeletedVector V j) := by
  classical
  exact Finset.univ.filter (H.edge j)

@[simp]
theorem mem_edgeFinset {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (j : Fin k)
    (x : DeletedVector V j) :
    x ∈ H.edgeFinset j ↔ H.edge j x := by
  classical
  simp [edgeFinset]

noncomputable def simplexFinset {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    Finset ((i : Fin k) → V i) := by
  classical
  exact Finset.univ.filter fun x => ∀ j, H.edge j (deleteCoordinate x j)

@[simp]
theorem mem_simplexFinset {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (x : (i : Fin k) → V i) :
    x ∈ H.simplexFinset ↔
      ∀ j, H.edge j (deleteCoordinate x j) := by
  classical
  simp [simplexFinset]

noncomputable def toWeighted {k : ℕ} {V : Fin k → Type*}
    (H : SimplexHypergraph V) : WeightedSimplexSystem V := by
  classical
  exact
    { edgeWeight := fun j x => if H.edge j x then 1 else 0 }

@[simp]
theorem toWeighted_edgeWeight_of_edge {k : ℕ}
    {V : Fin k → Type*} (H : SimplexHypergraph V)
    {j : Fin k} {x : DeletedVector V j}
    (hx : H.edge j x) :
    H.toWeighted.edgeWeight j x = 1 := by
  classical
  simp [toWeighted, hx]

@[simp]
theorem toWeighted_edgeWeight_of_not_edge {k : ℕ}
    {V : Fin k → Type*} (H : SimplexHypergraph V)
    {j : Fin k} {x : DeletedVector V j}
    (hx : ¬H.edge j x) :
    H.toWeighted.edgeWeight j x = 0 := by
  classical
  simp [toWeighted, hx]

theorem toWeighted_edgeWeight_nonneg {k : ℕ}
    {V : Fin k → Type*} (H : SimplexHypergraph V)
    (j : Fin k) (x : DeletedVector V j) :
    0 ≤ H.toWeighted.edgeWeight j x := by
  classical
  simp only [toWeighted]
  split <;> norm_num

theorem toWeighted_edgeWeight_le_one {k : ℕ}
    {V : Fin k → Type*} (H : SimplexHypergraph V)
    (j : Fin k) (x : DeletedVector V j) :
    H.toWeighted.edgeWeight j x ≤ 1 := by
  classical
  simp only [toWeighted]
  split <;> norm_num

theorem toWeighted_simplexWeight_eq_indicator {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)]
    (H : SimplexHypergraph V) (x : (i : Fin k) → V i) :
    H.toWeighted.simplexWeight x =
      finsetIndicator H.simplexFinset x := by
  classical
  by_cases hx : x ∈ H.simplexFinset
  · have hedges :
        ∀ j, H.edge j (deleteCoordinate x j) :=
      (H.mem_simplexFinset x).mp hx
    simp [WeightedSimplexSystem.simplexWeight, toWeighted,
      finsetIndicator, hx, hedges]
  · have hnot :
        ¬∀ j, H.edge j (deleteCoordinate x j) := by
      simpa using hx
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hzero :
        ∏ i : Fin k,
            H.toWeighted.edgeWeight i (deleteCoordinate x i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact toWeighted_edgeWeight_of_not_edge H hj
    rw [WeightedSimplexSystem.simplexWeight, hzero]
    exact (finsetIndicator_of_not_mem hx).symm

theorem toWeighted_simplexCount_eq_card_div {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    H.toWeighted.simplexCount =
      (H.simplexFinset.card : ℝ) /
        Fintype.card ((i : Fin k) → V i) := by
  classical
  rw [WeightedSimplexSystem.simplexCount]
  have hfun :
      H.toWeighted.simplexWeight =
        finsetIndicator H.simplexFinset := by
    funext x
    exact toWeighted_simplexWeight_eq_indicator H x
  rw [hfun, mean_finsetIndicator]

def IsSimplexCover {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V)
    (deleted : (j : Fin k) → Finset (DeletedVector V j)) : Prop :=
  ∀ x ∈ H.simplexFinset,
    ∃ j, deleteCoordinate x j ∈ deleted j

theorem isSimplexCover_iff {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V)
    (deleted : (j : Fin k) → Finset (DeletedVector V j)) :
    H.IsSimplexCover deleted ↔
      ∀ x, (∀ j, deleteCoordinate x j ∉ deleted j) →
        ∃ j, ¬H.edge j (deleteCoordinate x j) := by
  classical
  constructor
  · intro hcover x hsurvives
    by_contra h
    push Not at h
    have hx : x ∈ H.simplexFinset := by
      simpa using h
    obtain ⟨j, hj⟩ := hcover x hx
    exact hsurvives j hj
  · intro hnosimplex x hx
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := hnosimplex x h
    exact hj ((H.mem_simplexFinset x).mp hx j)

end SimplexHypergraph

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem prod_sub_prod_eq_sum_ordered
    {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (f g : ι → ℝ) :
    (∏ i ∈ s, f i) - ∏ i ∈ s, g i =
      ∑ i ∈ s,
        (f i - g i) *
          (∏ j ∈ s with j < i, f j) *
          ∏ j ∈ s with i < j, g j := by
  have h :=
    Finset.prod_add_ordered s g (fun i => f i - g i)
  have hleft :
      (∏ i ∈ s, (g i + (f i - g i))) =
        ∏ i ∈ s, f i := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hlower (i : ι) :
      (∏ j ∈ s with j < i,
          (g j + (f j - g j))) =
        ∏ j ∈ s with j < i, f j := by
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [hleft] at h
  simp_rw [hlower] at h
  linarith

def mixedSimplexTerm {k : ℕ} {V : Fin k → Type*}
    (H G : WeightedSimplexSystem V) (j : Fin k)
    (x : (i : Fin k) → V i) : ℝ :=
  (H.edgeWeight j (deleteCoordinate x j) -
      G.edgeWeight j (deleteCoordinate x j)) *
    (∏ i ∈ (Finset.univ : Finset (Fin k)) with i < j,
      H.edgeWeight i (deleteCoordinate x i)) *
    ∏ i ∈ (Finset.univ : Finset (Fin k)) with j < i,
      G.edgeWeight i (deleteCoordinate x i)

theorem simplexWeight_sub_eq_sum_mixed
    {k : ℕ} {V : Fin k → Type*}
    (H G : WeightedSimplexSystem V)
    (x : (i : Fin k) → V i) :
    H.simplexWeight x - G.simplexWeight x =
      ∑ j : Fin k, mixedSimplexTerm H G j x := by
  change
    (∏ j : Fin k,
        H.edgeWeight j (deleteCoordinate x j)) -
      ∏ j : Fin k,
        G.edgeWeight j (deleteCoordinate x j) =
      ∑ j : Fin k, mixedSimplexTerm H G j x
  simpa [mixedSimplexTerm] using
    prod_sub_prod_eq_sum_ordered Finset.univ
      (fun j : Fin k =>
        H.edgeWeight j (deleteCoordinate x j))
      (fun j : Fin k =>
        G.edgeWeight j (deleteCoordinate x j))

noncomputable def mixedSimplexCorrelation
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V) (j : Fin k) : ℝ :=
  mean (mixedSimplexTerm H G j)

theorem simplexCount_sub_eq_sum_mixedCorrelation
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V) :
    H.simplexCount - G.simplexCount =
      ∑ j : Fin k, mixedSimplexCorrelation H G j := by
  rw [WeightedSimplexSystem.simplexCount,
    WeightedSimplexSystem.simplexCount, ← mean_sub]
  calc
    mean (fun x => H.simplexWeight x - G.simplexWeight x) =
        mean (fun x =>
          ∑ j : Fin k, mixedSimplexTerm H G j x) := by
      apply congrArg mean
      funext x
      exact simplexWeight_sub_eq_sum_mixed H G x
    _ = ∑ j : Fin k, mean (mixedSimplexTerm H G j) :=
      mean_finset_sum Finset.univ
        (fun j => mixedSimplexTerm H G j)
    _ = ∑ j : Fin k, mixedSimplexCorrelation H G j := by
      rfl

theorem abs_simplexCount_sub_le_sum_mixedCorrelation
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V) :
    |H.simplexCount - G.simplexCount| ≤
      ∑ j : Fin k, |mixedSimplexCorrelation H G j| := by
  rw [simplexCount_sub_eq_sum_mixedCorrelation]
  exact Finset.abs_sum_le_sum_abs _ _

def MixedSimplexCorrelationLe
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V) (ε : ℝ) : Prop :=
  ∀ j, |mixedSimplexCorrelation H G j| ≤ ε

theorem simplexCount_abs_sub_le_of_mixedCorrelation
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)]
    (H G : WeightedSimplexSystem V) {ε : ℝ}
    (h : MixedSimplexCorrelationLe H G ε) :
    |H.simplexCount - G.simplexCount| ≤ (k : ℝ) * ε := by
  calc
    |H.simplexCount - G.simplexCount| ≤
        ∑ j : Fin k, |mixedSimplexCorrelation H G j| :=
      abs_simplexCount_sub_le_sum_mixedCorrelation H G
    _ ≤ ∑ _j : Fin k, ε :=
      Finset.sum_le_sum fun j _ => h j
    _ = (k : ℝ) * ε := by
      simp

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.BooleanCutReduction
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def eraseCoordinate {G : Type*} {r : ℕ}
    (i : Fin r) (x : Fin r → G) : Fin (r - 1) → G := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n => exact fun j => x (i.succAbove j)

@[simp]
theorem eraseCoordinate_apply {G : Type*} {n : ℕ}
    (i : Fin (n + 1)) (x : Fin (n + 1) → G) (j : Fin n) :
    eraseCoordinate i x j = x (i.succAbove j) :=
  rfl

theorem eraseCoordinate_eq_removeNth
    {G : Type*} {n : ℕ}
    (i : Fin (n + 1)) (x : Fin (n + 1) → G) :
    eraseCoordinate i x = Fin.removeNth i x :=
  rfl

@[simp]
theorem eraseCoordinate_insertNth {G : Type*} {n : ℕ}
    (i : Fin (n + 1)) (a : G) (x : Fin n → G) :
    eraseCoordinate i (Fin.insertNth i a x) = x := by
  funext j
  simp only [eraseCoordinate_apply, Fin.insertNth_apply_succAbove]

abbrev CutTestFamily (G : Type*) (r : ℕ) :=
  (i : Fin r) → (Fin (r - 1) → G) → ℝ

def IsBoundedCutTest {G : Type*} {r : ℕ}
    (u : CutTestFamily G r) : Prop :=
  (∀ i x, 0 ≤ u i x) ∧ (∀ i x, u i x ≤ 1)

theorem IsBoundedCutTest.nonneg
    {G : Type*} {r : ℕ} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) :
    ∀ i x, 0 ≤ u i x :=
  hu.1

theorem IsBoundedCutTest.le_one
    {G : Type*} {r : ℕ} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) :
    ∀ i x, u i x ≤ 1 :=
  hu.2

theorem isBoundedCutTest_const
    {G : Type*} {r : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsBoundedCutTest (fun _ : Fin r => fun _ : Fin (r - 1) → G => c) :=
  ⟨fun _ _ => hc0, fun _ _ => hc1⟩

@[simp]
theorem isBoundedCutTest_zero
    {G : Type*} {r : ℕ} :
    IsBoundedCutTest
      (fun _ : Fin r => fun _ : Fin (r - 1) → G => (0 : ℝ)) :=
  isBoundedCutTest_const (by positivity) (by norm_num)

@[simp]
theorem isBoundedCutTest_one
    {G : Type*} {r : ℕ} :
    IsBoundedCutTest
      (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)) :=
  isBoundedCutTest_const (by positivity) le_rfl

theorem IsBoundedCutTest.mono
    {G : Type*} {r : ℕ} {u v : CutTestFamily G r}
    (hu : IsBoundedCutTest u)
    (hv0 : ∀ i x, 0 ≤ v i x)
    (hvu : ∀ i x, v i x ≤ u i x) :
    IsBoundedCutTest v :=
  ⟨hv0, fun i x => (hvu i x).trans (hu.le_one i x)⟩

theorem IsBoundedCutTest.mul
    {G : Type*} {r : ℕ} {u v : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (hv : IsBoundedCutTest v) :
    IsBoundedCutTest (fun i x => u i x * v i x) := by
  constructor
  · exact fun i x => mul_nonneg (hu.nonneg i x) (hv.nonneg i x)
  · exact fun coordinate point =>
      (mul_le_of_le_one_left (hv.nonneg coordinate point)
        (hu.le_one coordinate point)).trans (hv.le_one coordinate point)

noncomputable def cutCorrelation
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) (u : CutTestFamily G r) : ℝ :=
  mean fun x : Fin r → G =>
    (f (∑ i, x i) - g (∑ i, x i)) *
      ∏ i, u i (eraseCoordinate i x)

def CutDiscrepancyLe
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) (ε : ℝ) : Prop :=
  ∀ u : CutTestFamily G r,
    (∀ i x, 0 ≤ u i x) →
    (∀ i x, u i x ≤ 1) →
    |cutCorrelation r f g u| ≤ ε

theorem CutDiscrepancyLe.apply_bounded
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (h : CutDiscrepancyLe r f g ε)
    (u : CutTestFamily G r) (hu : IsBoundedCutTest u) :
    |cutCorrelation r f g u| ≤ ε :=
  h u hu.nonneg hu.le_one

@[simp]
theorem cutCorrelation_self
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f : G → ℝ) (u : CutTestFamily G r) :
    cutCorrelation r f f u = 0 := by
  simp [cutCorrelation]

theorem cutCorrelation_swap
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) (u : CutTestFamily G r) :
    cutCorrelation r g f u = -cutCorrelation r f g u := by
  calc
    cutCorrelation r g f u =
        mean (fun x : Fin r → G =>
          (-1 : ℝ) *
            ((f (∑ i, x i) - g (∑ i, x i)) *
              ∏ i, u i (eraseCoordinate i x))) := by
      apply congrArg mean
      funext x
      ring
    _ = (-1 : ℝ) *
        mean (fun x : Fin r → G =>
          (f (∑ i, x i) - g (∑ i, x i)) *
            ∏ i, u i (eraseCoordinate i x)) :=
      mean_smul _ _
    _ = -cutCorrelation r f g u := by
      simp [cutCorrelation]

theorem cutCorrelation_add_middle
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g h : G → ℝ) (u : CutTestFamily G r) :
    cutCorrelation r f h u =
      cutCorrelation r f g u + cutCorrelation r g h u := by
  rw [cutCorrelation, cutCorrelation, cutCorrelation, ← mean_add]
  apply congrArg mean
  funext x
  ring

theorem CutDiscrepancyLe.mono
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε ε' : ℝ}
    (h : CutDiscrepancyLe r f g ε) (hε : ε ≤ ε') :
    CutDiscrepancyLe r f g ε' := by
  intro u hu0 hu1
  exact (h u hu0 hu1).trans hε

theorem CutDiscrepancyLe.refl
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f : G → ℝ) :
    CutDiscrepancyLe r f f 0 := by
  intro u _ _
  simp

theorem CutDiscrepancyLe.refl_of_nonneg
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f : G → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    CutDiscrepancyLe r f f ε :=
  (CutDiscrepancyLe.refl r f).mono hε

theorem CutDiscrepancyLe.of_eq
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} (hfg : f = g) :
    CutDiscrepancyLe r f g 0 := by
  subst g
  exact CutDiscrepancyLe.refl r f

theorem CutDiscrepancyLe.symm
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (h : CutDiscrepancyLe r f g ε) :
    CutDiscrepancyLe r g f ε := by
  intro u hu0 hu1
  rw [cutCorrelation_swap, abs_neg]
  exact h u hu0 hu1

theorem CutDiscrepancyLe.triangle
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g h : G → ℝ} {ε δ : ℝ}
    (hfg : CutDiscrepancyLe r f g ε)
    (hgh : CutDiscrepancyLe r g h δ) :
    CutDiscrepancyLe r f h (ε + δ) := by
  intro u hu0 hu1
  calc
    |cutCorrelation r f h u| =
        |cutCorrelation r f g u + cutCorrelation r g h u| := by
      rw [cutCorrelation_add_middle]
    _ ≤ |cutCorrelation r f g u| + |cutCorrelation r g h u| :=
      abs_add_le _ _
    _ ≤ ε + δ :=
      add_le_add (hfg u hu0 hu1) (hgh u hu0 hu1)

theorem CutDiscrepancyLe.epsilon_nonneg
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (h : CutDiscrepancyLe r f g ε) :
    0 ≤ ε := by
  exact (abs_nonneg (cutCorrelation r f g
    (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)))).trans
      (h (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ))
        (fun _ _ => by norm_num) (fun _ _ => le_rfl))

theorem mean_add_right
    {G : Type*} [Fintype G] [AddCommGroup G]
    (h : G → ℝ) (c : G) :
    mean (fun x => h (x + c)) = mean h := by
  unfold mean
  exact Fintype.expect_equiv (Equiv.addRight c)
    (fun x => h (x + c)) h (fun _ => rfl)

theorem mean_sum_fin_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (h : G → ℝ) :
    mean (fun x : Fin (n + 1) → G => h (∑ i, x i)) = mean h := by
  calc
    mean (fun x : Fin (n + 1) → G => h (∑ i, x i)) =
        mean (fun p : G × (Fin n → G) =>
          h (p.1 + ∑ i, p.2 i)) := by
      unfold mean
      apply Fintype.expect_equiv
        (Fin.insertNthEquiv (fun _ : Fin (n + 1) => G) 0).symm
      intro x
      congr 1
      rw [Fin.sum_univ_succ]
      rfl
    _ = mean₂ (fun a : G => fun y : Fin n → G =>
          h (a + ∑ i, y i)) := by
      simpa [mean, mean₂] using
        (Finset.expect_product (Finset.univ : Finset G)
          (Finset.univ : Finset (Fin n → G))
          (fun p : G × (Fin n → G) => h (p.1 + ∑ i, p.2 i)))
    _ = mean₂ (fun y : Fin n → G => fun a : G =>
          h (a + ∑ i, y i)) := mean₂_comm _
    _ = mean (fun _ : Fin n → G => mean h) := by
      apply congrArg mean
      funext y
      exact mean_add_right h (∑ i, y i)
    _ = mean h := mean_const _

theorem mean_sum_fin_of_pos
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) (h : G → ℝ) :
    mean (fun x : Fin r → G => h (∑ i, x i)) = mean h := by
  cases r with
  | zero => simp at hr
  | succ n => exact mean_sum_fin_succ n h

@[simp]
theorem cutCorrelation_one
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) :
    cutCorrelation r f g
      (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)) =
    mean (fun x : Fin r → G =>
      f (∑ i, x i) - g (∑ i, x i)) := by
  simp [cutCorrelation]

theorem cutCorrelation_one_eq_mean_sub
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) (f g : G → ℝ) :
    cutCorrelation r f g
      (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)) =
    mean f - mean g := by
  calc
    cutCorrelation r f g
        (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)) =
      mean (fun x : Fin r → G =>
        f (∑ i, x i) - g (∑ i, x i)) :=
      cutCorrelation_one r f g
    _ = mean (fun z : G => f z - g z) :=
      mean_sum_fin_of_pos hr (fun z => f z - g z)
    _ = mean f - mean g := mean_sub f g

theorem CutDiscrepancyLe.abs_mean_sub_le
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (h : CutDiscrepancyLe r f g ε) (hr : 0 < r) :
    |mean f - mean g| ≤ ε := by
  have hone := h
    (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  simpa [cutCorrelation_one_eq_mean_sub hr f g] using hone

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def mulAddEquivOfIsUnit
    {R : Type*} [CommRing R] (a : R) (ha : IsUnit a) :
    R ≃+ R :=
  DistribMulAction.toAddEquiv R ha.unit

@[simp]
theorem mulAddEquivOfIsUnit_apply
    {R : Type*} [CommRing R] (a : R) (ha : IsUnit a)
    (x : R) :
    mulAddEquivOfIsUnit a ha x = a * x := by
  change (ha.unit : R) * x = a * x
  rw [IsUnit.unit_spec]

def coordinatewiseAddEquiv
    {ι G : Type*} [AddCommGroup G] (e : ι → G ≃+ G) :
    (ι → G) ≃ (ι → G) where
  toFun x i := e i (x i)
  invFun x i := (e i).symm (x i)
  left_inv x := by
    funext i
    exact (e i).symm_apply_apply (x i)
  right_inv x := by
    funext i
    exact (e i).apply_symm_apply (x i)

@[simp]
theorem coordinatewiseAddEquiv_apply
    {ι G : Type*} [AddCommGroup G] (e : ι → G ≃+ G)
    (x : ι → G) (i : ι) :
    coordinatewiseAddEquiv e x i = e i (x i) :=
  rfl

@[simp]
theorem coordinatewiseAddEquiv_symm_apply
    {ι G : Type*} [AddCommGroup G] (e : ι → G ≃+ G)
    (x : ι → G) (i : ι) :
    (coordinatewiseAddEquiv e).symm x i =
      (e i).symm (x i) :=
  rfl

def pullCutTest
    {G : Type*} [AddCommGroup G] {r : ℕ}
    (e : Fin r → G ≃+ G) (u : CutTestFamily G r) :
    CutTestFamily G r := by
  cases r with
  | zero =>
      exact fun i => Fin.elim0 i
  | succ n =>
      exact fun i y =>
        u i (fun t => (e (i.succAbove t)).symm (y t))

theorem IsBoundedCutTest.pull
    {G : Type*} [AddCommGroup G] {r : ℕ}
    {e : Fin r → G ≃+ G} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) :
    IsBoundedCutTest (pullCutTest e u) := by
  constructor
  · intro i x
    cases r with
    | zero => exact Fin.elim0 i
    | succ n =>
        exact hu.nonneg i
          (fun t => (e (i.succAbove t)).symm (x t))
  · intro i x
    cases r with
    | zero => exact Fin.elim0 i
    | succ n =>
        exact hu.le_one i
          (fun t => (e (i.succAbove t)).symm (x t))

noncomputable def linearCutCorrelation
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (e : Fin r → G ≃+ G)
    (f g : G → ℝ) (u : CutTestFamily G r) : ℝ :=
  mean fun x : Fin r → G =>
    (f (∑ i, e i (x i)) -
        g (∑ i, e i (x i))) *
      ∏ i, u i (eraseCoordinate i x)

theorem linearCutCorrelation_eq_cutCorrelation
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (e : Fin r → G ≃+ G)
    (f g : G → ℝ) (u : CutTestFamily G r) :
    linearCutCorrelation r e f g u =
      cutCorrelation r f g (pullCutTest e u) := by
  cases r with
  | zero =>
      simp [linearCutCorrelation, cutCorrelation, pullCutTest]
  | succ n =>
      unfold linearCutCorrelation cutCorrelation mean
      apply Fintype.expect_equiv (coordinatewiseAddEquiv e)
      intro x
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      change
        u i (eraseCoordinate i x) =
          u i (fun t =>
            (e (i.succAbove t)).symm
              (eraseCoordinate i
                (coordinatewiseAddEquiv e x) t))
      congr 1
      funext t
      simp

theorem CutDiscrepancyLe.abs_linearCutCorrelation_le
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (h : CutDiscrepancyLe r f g ε)
    (e : Fin r → G ≃+ G)
    (u : CutTestFamily G r) (hu : IsBoundedCutTest u) :
    |linearCutCorrelation r e f g u| ≤ ε := by
  rw [linearCutCorrelation_eq_cutCorrelation]
  exact h.apply_bounded (pullCutTest e u) hu.pull

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def sumFiberTuple {G : Type*} [AddCommGroup G]
    (n : ℕ) (z : G) (y : Fin n → G) : Fin (n + 1) → G :=
  Fin.cons (z - ∑ i, y i) y

@[simp]
theorem sumFiberTuple_zero {G : Type*} [AddCommGroup G]
    (n : ℕ) (z : G) (y : Fin n → G) :
    sumFiberTuple n z y 0 = z - ∑ i, y i :=
  rfl

@[simp]
theorem sumFiberTuple_succ {G : Type*} [AddCommGroup G]
    (n : ℕ) (z : G) (y : Fin n → G) (i : Fin n) :
    sumFiberTuple n z y i.succ = y i :=
  rfl

@[simp]
theorem sum_sumFiberTuple {G : Type*} [AddCommGroup G]
    (n : ℕ) (z : G) (y : Fin n → G) :
    ∑ i, sumFiberTuple n z y i = z := by
  simp [sumFiberTuple, Fin.sum_univ_succ]

def sumFiberEquiv (G : Type*) [AddCommGroup G] (n : ℕ) :
    (Fin (n + 1) → G) ≃ G × (Fin n → G) where
  toFun x := (∑ i, x i, Fin.tail x)
  invFun p := sumFiberTuple n p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ k, x k) - ∑ j, Fin.tail x j = x 0
      rw [Fin.sum_univ_succ]
      change x 0 + (∑ j : Fin n, x j.succ) -
        ∑ j : Fin n, x j.succ = x 0
      abel
    · rfl
  right_inv p := by
    apply Prod.ext
    · exact sum_sumFiberTuple n p.1 p.2
    · funext j
      rfl

noncomputable def zeroFiberDelta
    {G : Type*} [Fintype G] [AddCommGroup G] (z : G) : ℝ := by
  classical
  exact if z = 0 then (Fintype.card G : ℝ) else 0

@[simp]
theorem zeroFiberDelta_zero
    {G : Type*} [Fintype G] [AddCommGroup G] :
    zeroFiberDelta (G := G) 0 = Fintype.card G := by
  classical
  simp [zeroFiberDelta]

@[simp]
theorem zeroFiberDelta_of_ne
    {G : Type*} [Fintype G] [AddCommGroup G]
    {z : G} (hz : z ≠ 0) :
    zeroFiberDelta z = 0 := by
  classical
  simp [zeroFiberDelta, hz]

theorem zeroFiberDelta_nonneg
    {G : Type*} [Fintype G] [AddCommGroup G] (z : G) :
    0 ≤ zeroFiberDelta z := by
  classical
  simp only [zeroFiberDelta]
  split_ifs
  · positivity
  · exact le_rfl

noncomputable def fiberConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (w : (Fin r → G) → ℝ) (z : G) : ℝ := by
  cases r with
  | zero =>
      exact zeroFiberDelta z * w (fun i => Fin.elim0 i)
  | succ n =>
      exact mean fun y : Fin n → G => w (sumFiberTuple n z y)

@[simp]
theorem fiberConvolution_arity_zero
    {G : Type*} [Fintype G] [AddCommGroup G]
    (w : (Fin 0 → G) → ℝ) (z : G) :
    fiberConvolution 0 w z =
      zeroFiberDelta z * w (fun i => Fin.elim0 i) :=
  rfl

@[simp]
theorem fiberConvolution_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (w : (Fin (n + 1) → G) → ℝ) (z : G) :
    fiberConvolution (n + 1) w z =
      mean fun y : Fin n → G => w (sumFiberTuple n z y) :=
  rfl

def cutTestProduct {G : Type*} {r : ℕ}
    (u : CutTestFamily G r) (x : Fin r → G) : ℝ :=
  ∏ i, u i (eraseCoordinate i x)

@[simp]
theorem cutTestProduct_one {G : Type*} {r : ℕ} (x : Fin r → G) :
    cutTestProduct
      (fun _ : Fin r => fun _ : Fin (r - 1) → G => (1 : ℝ)) x = 1 := by
  simp [cutTestProduct]

theorem cutTestProduct_nonneg
    {G : Type*} {r : ℕ} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (x : Fin r → G) :
    0 ≤ cutTestProduct u x :=
  Finset.prod_nonneg fun i _ => hu.nonneg i (eraseCoordinate i x)

theorem cutTestProduct_le_one
    {G : Type*} {r : ℕ} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (x : Fin r → G) :
    cutTestProduct u x ≤ 1 :=
  Finset.prod_le_one₀
    (fun i _ => hu.nonneg i (eraseCoordinate i x))
    (fun i _ => hu.le_one i (eraseCoordinate i x))

theorem cutTestProduct_mem_Icc
    {G : Type*} {r : ℕ} {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (x : Fin r → G) :
    cutTestProduct u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cutTestProduct_nonneg hu x, cutTestProduct_le_one hu x⟩

@[simp]
theorem cutTestProduct_mul
    {G : Type*} {r : ℕ} (u v : CutTestFamily G r)
    (x : Fin r → G) :
    cutTestProduct (fun i y => u i y * v i y) x =
      cutTestProduct u x * cutTestProduct v x := by
  simp [cutTestProduct, Finset.prod_mul_distrib]

noncomputable def generalizedConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (u : CutTestFamily G r) (z : G) : ℝ :=
  fiberConvolution r (cutTestProduct u) z

@[simp]
theorem generalizedConvolution_arity_zero
    {G : Type*} [Fintype G] [AddCommGroup G]
    (u : CutTestFamily G 0) (z : G) :
    generalizedConvolution 0 u z = zeroFiberDelta z := by
  simp [generalizedConvolution, cutTestProduct]

@[simp]
theorem generalizedConvolution_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (u : CutTestFamily G (n + 1)) (z : G) :
    generalizedConvolution (n + 1) u z =
      mean fun y : Fin n → G =>
        cutTestProduct u (sumFiberTuple n z y) :=
  rfl

theorem fiberConvolution_add
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (w v : (Fin r → G) → ℝ) (z : G) :
    fiberConvolution r (w + v) z =
      fiberConvolution r w z + fiberConvolution r v z := by
  cases r with
  | zero =>
      rw [fiberConvolution_arity_zero, fiberConvolution_arity_zero,
        fiberConvolution_arity_zero]
      simp [mul_add]
  | succ n =>
      rw [fiberConvolution_succ, fiberConvolution_succ,
        fiberConvolution_succ]
      exact mean_add
        (fun y : Fin n → G => w (sumFiberTuple n z y))
        (fun y : Fin n → G => v (sumFiberTuple n z y))

theorem fiberConvolution_smul
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (c : ℝ) (w : (Fin r → G) → ℝ) (z : G) :
    fiberConvolution r (fun x => c * w x) z =
      c * fiberConvolution r w z := by
  cases r with
  | zero =>
      rw [fiberConvolution_arity_zero, fiberConvolution_arity_zero]
      ring
  | succ n =>
      rw [fiberConvolution_succ, fiberConvolution_succ]
      exact mean_smul c (fun y : Fin n → G =>
        w (sumFiberTuple n z y))

@[simp]
theorem fiberConvolution_zero_weight
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (z : G) :
    fiberConvolution r (fun _ => (0 : ℝ)) z = 0 := by
  simpa using fiberConvolution_smul r 0 (fun _ => (1 : ℝ)) z

@[simp]
theorem fiberConvolution_const_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (c : ℝ) (z : G) :
    fiberConvolution (n + 1) (fun _ => c) z = c := by
  rw [fiberConvolution_succ]
  exact mean_const c

theorem fiberConvolution_linearCombination
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (a b : ℝ) (w v : (Fin r → G) → ℝ) (z : G) :
    fiberConvolution r (fun x => a * w x + b * v x) z =
      a * fiberConvolution r w z + b * fiberConvolution r v z := by
  change fiberConvolution r
    ((fun x => a * w x) + (fun x => b * v x)) z = _
  rw [fiberConvolution_add, fiberConvolution_smul,
    fiberConvolution_smul]

theorem fiberConvolution_nonneg_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    {n : ℕ} {w : (Fin (n + 1) → G) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (z : G) :
    0 ≤ fiberConvolution (n + 1) w z := by
  rw [fiberConvolution_succ]
  exact mean_nonneg fun y => hw (sumFiberTuple n z y)

theorem fiberConvolution_le_one_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    {n : ℕ} {w : (Fin (n + 1) → G) → ℝ}
    (hw : ∀ x, w x ≤ 1) (z : G) :
    fiberConvolution (n + 1) w z ≤ 1 := by
  rw [fiberConvolution_succ]
  exact mean_le_of_le_const fun y => hw (sumFiberTuple n z y)

theorem fiberConvolution_mono_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    {n : ℕ} {w v : (Fin (n + 1) → G) → ℝ}
    (hwv : ∀ x, w x ≤ v x) (z : G) :
    fiberConvolution (n + 1) w z ≤ fiberConvolution (n + 1) v z := by
  rw [fiberConvolution_succ, fiberConvolution_succ]
  exact mean_mono fun y => hwv (sumFiberTuple n z y)

theorem generalizedConvolution_nonneg_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    {n : ℕ} {u : CutTestFamily G (n + 1)}
    (hu : IsBoundedCutTest u) (z : G) :
    0 ≤ generalizedConvolution (n + 1) u z :=
  fiberConvolution_nonneg_succ (cutTestProduct_nonneg hu) z

theorem generalizedConvolution_le_one_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    {n : ℕ} {u : CutTestFamily G (n + 1)}
    (hu : IsBoundedCutTest u) (z : G) :
    generalizedConvolution (n + 1) u z ≤ 1 :=
  fiberConvolution_le_one_succ (cutTestProduct_le_one hu) z

theorem generalizedConvolution_mem_Icc
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (z : G) :
    generalizedConvolution r u z ∈ Set.Icc (0 : ℝ) 1 := by
  cases r with
  | zero => simp at hr
  | succ n =>
      exact ⟨generalizedConvolution_nonneg_succ hu z,
        generalizedConvolution_le_one_succ hu z⟩

theorem generalizedConvolution_nonneg
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (z : G) :
    0 ≤ generalizedConvolution r u z :=
  (generalizedConvolution_mem_Icc hr hu z).1

theorem generalizedConvolution_le_one
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) {u : CutTestFamily G r}
    (hu : IsBoundedCutTest u) (z : G) :
    generalizedConvolution r u z ≤ 1 :=
  (generalizedConvolution_mem_Icc hr hu z).2

@[simp]
theorem generalizedConvolution_one_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (z : G) :
    generalizedConvolution (n + 1)
      (fun _ : Fin (n + 1) => fun _ : Fin n → G => (1 : ℝ)) z = 1 := by
  rw [generalizedConvolution_succ]
  calc
    mean (fun y : Fin n → G =>
        cutTestProduct
          (fun _ : Fin (n + 1) => fun _ : Fin n → G => (1 : ℝ))
          (sumFiberTuple n z y)) =
        mean (fun _ : Fin n → G => (1 : ℝ)) := by
      apply congrArg mean
      funext y
      exact cutTestProduct_one (sumFiberTuple n z y)
    _ = 1 := mean_const 1

@[simp]
theorem generalizedConvolution_zero_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (z : G) :
    generalizedConvolution (n + 1)
      (fun _ : Fin (n + 1) => fun _ : Fin n → G => (0 : ℝ)) z = 0 := by
  rw [generalizedConvolution_succ]
  simp [cutTestProduct]

theorem fiberConvolution_pairing_zero
    {G : Type*} [Fintype G] [AddCommGroup G]
    (w : (Fin 0 → G) → ℝ) (h : G → ℝ) :
    mean (fun x : Fin 0 → G => h (∑ i, x i) * w x) =
      mean (fun z : G => h z * fiberConvolution 0 w z) := by
  classical
  let e : Fin 0 → G := fun i => Fin.elim0 i
  calc
    mean (fun x : Fin 0 → G => h (∑ i, x i) * w x) =
        h 0 * w e := by
      have heq :
          (fun x : Fin 0 → G => h (∑ i, x i) * w x) =
            (fun _ : Fin 0 → G => h 0 * w e) := by
        funext x
        have hx : x = e := Subsingleton.elim _ _
        subst x
        simp [e]
      rw [heq]
      exact mean_const _
    _ = mean (fun z : G => h z * fiberConvolution 0 w z) := by
      rw [mean, Fintype.expect_eq_sum_div_card]
      simp [fiberConvolution_arity_zero, zeroFiberDelta, e]
      field_simp

theorem fiberConvolution_pairing_succ
    {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (w : (Fin (n + 1) → G) → ℝ) (h : G → ℝ) :
    mean (fun x : Fin (n + 1) → G => h (∑ i, x i) * w x) =
      mean (fun z : G => h z * fiberConvolution (n + 1) w z) := by
  calc
    mean (fun x : Fin (n + 1) → G => h (∑ i, x i) * w x) =
        mean (fun p : G × (Fin n → G) =>
          h p.1 * w (sumFiberTuple n p.1 p.2)) := by
      unfold mean
      apply Fintype.expect_equiv (sumFiberEquiv G n)
      intro x
      change h (∑ i, x i) * w x =
        h (∑ i, x i) *
          w (sumFiberTuple n (∑ i, x i) (Fin.tail x))
      have hx : sumFiberTuple n (∑ i, x i) (Fin.tail x) = x :=
        (sumFiberEquiv G n).left_inv x
      rw [hx]
    _ = mean₂ (fun z : G => fun y : Fin n → G =>
          h z * w (sumFiberTuple n z y)) := by
      simpa [mean, mean₂] using
        (Finset.expect_product (Finset.univ : Finset G)
          (Finset.univ : Finset (Fin n → G))
          (fun p : G × (Fin n → G) =>
            h p.1 * w (sumFiberTuple n p.1 p.2)))
    _ = mean (fun z : G =>
          h z * mean (fun y : Fin n → G =>
            w (sumFiberTuple n z y))) := by
      apply congrArg mean
      funext z
      exact mean_smul (h z) _
    _ = mean (fun z : G =>
          h z * fiberConvolution (n + 1) w z) := by
      rfl

theorem fiberConvolution_pairing
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (w : (Fin r → G) → ℝ) (h : G → ℝ) :
    mean (fun x : Fin r → G => h (∑ i, x i) * w x) =
      mean (fun z : G => h z * fiberConvolution r w z) := by
  cases r with
  | zero => exact fiberConvolution_pairing_zero w h
  | succ n => exact fiberConvolution_pairing_succ n w h

theorem mean_fiberConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (w : (Fin r → G) → ℝ) :
    mean (fiberConvolution r w) = mean w := by
  have hpair := fiberConvolution_pairing r w (fun _ : G => (1 : ℝ))
  simpa using hpair.symm

theorem mean_generalizedConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (u : CutTestFamily G r) :
    mean (generalizedConvolution r u) = mean (cutTestProduct u) :=
  mean_fiberConvolution r (cutTestProduct u)

theorem cutCorrelation_eq_mean_mul_generalizedConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) (u : CutTestFamily G r) :
    cutCorrelation r f g u =
      mean (fun z : G =>
        (f z - g z) * generalizedConvolution r u z) := by
  exact fiberConvolution_pairing r (cutTestProduct u)
    (fun z => f z - g z)

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem apCoefficient_isUnit_of_coprime_factorial
    {k N : ℕ}
    (hN : Nat.Coprime N (Nat.factorial (k - 1)))
    (i j : Fin k) (hij : i ≠ j) :
    IsUnit (((i : ℤ) - (j : ℤ) : ℤ) : ZMod N) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime,
    Int.isCoprime_iff_nat_coprime]
  have hdiff :
      (i : ℤ) - (j : ℤ) ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h
  have hpos :
      0 < Int.natAbs ((i : ℤ) - (j : ℤ)) :=
    Int.natAbs_pos.mpr hdiff
  have hle :
      Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ k - 1 := by
    have hi : (i : ℕ) ≤ k - 1 := by omega
    have hj : (j : ℕ) ≤ k - 1 := by omega
    exact Int.natAbs_coe_sub_coe_le_of_le hi hj
  have hdvd :
      Int.natAbs ((i : ℤ) - (j : ℤ)) ∣
        Nat.factorial (k - 1) :=
    Nat.dvd_factorial hpos hle
  simpa using hN.coprime_dvd_right hdvd

noncomputable def apCoefficientAddEquiv
    {k N : ℕ}
    (hN : Nat.Coprime N (Nat.factorial (k - 1)))
    (i j : Fin k) (hij : i ≠ j) :
    ZMod N ≃+ ZMod N :=
  mulAddEquivOfIsUnit
    ((((i : ℤ) - (j : ℤ) : ℤ) : ZMod N))
    (apCoefficient_isUnit_of_coprime_factorial hN i j hij)

@[simp]
theorem apCoefficientAddEquiv_apply
    {k N : ℕ}
    (hN : Nat.Coprime N (Nat.factorial (k - 1)))
    (i j : Fin k) (hij : i ≠ j) (x : ZMod N) :
    apCoefficientAddEquiv hN i j hij x =
      (((i : ℤ) - (j : ℤ) : ℤ) : ZMod N) * x := by
  simp [apCoefficientAddEquiv]

noncomputable def finSuccAboveEquiv {n : ℕ} (j : Fin (n + 1)) :
    Fin n ≃ {i : Fin (n + 1) // i ≠ j} :=
  Equiv.ofBijective
    (fun t : Fin n => ⟨j.succAbove t, Fin.succAbove_ne j t⟩)
    ⟨by
      intro a b hab
      apply Fin.succAbove_right_injective
      exact congrArg Subtype.val hab,
    by
      intro i
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq i.2
      exact ⟨t, Subtype.ext ht⟩⟩

@[simp]
theorem finSuccAboveEquiv_apply_val
    {n : ℕ} (j : Fin (n + 1)) (t : Fin n) :
    (finSuccAboveEquiv j t).1 = j.succAbove t :=
  rfl

noncomputable def finTupleToDeletedVector
    {n : ℕ} {G : Type*}
    (j : Fin (n + 1))
    (y : Fin n → G) :
    DeletedVector (fun _ : Fin (n + 1) => G) j :=
  fun i => y ((finSuccAboveEquiv j).symm i)

@[simp]
theorem finTupleToDeletedVector_succAbove
    {n : ℕ} {G : Type*}
    (j : Fin (n + 1))
    (y : Fin n → G)
    (t : Fin n) :
    finTupleToDeletedVector j y
        (finSuccAboveEquiv j t) =
      y t := by
  simp [finTupleToDeletedVector]

theorem apSimplexForm_finTupleToDeletedVector
    (n N : ℕ) (j : Fin (n + 1))
    (y : Fin n → ZMod N) :
    apSimplexForm (n + 1) N j
        (finTupleToDeletedVector j y) =
      ∑ t : Fin n,
        ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
          ZMod N) * y t) := by
  rw [apSimplexForm]
  symm
  exact Fintype.sum_equiv (finSuccAboveEquiv j)
    (fun t : Fin n =>
      ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
        ZMod N) * y t))
    (fun i : {i : Fin (n + 1) // i ≠ j} =>
      ((((i.1 : ℤ) - (j : ℤ) : ℤ) : ZMod N) *
        finTupleToDeletedVector j y i))
    (fun t => by simp)

theorem deleteCoordinate_eq_finTupleToDeletedVector
    {n : ℕ} {G : Type*}
    (j : Fin (n + 1)) (x : Fin (n + 1) → G) :
    deleteCoordinate x j =
      finTupleToDeletedVector j
        (fun t => x (j.succAbove t)) := by
  funext i
  change x i.1 =
    x (j.succAbove ((finSuccAboveEquiv j).symm i))
  apply congrArg x
  have hi :=
    congrArg Subtype.val
      ((finSuccAboveEquiv j).apply_symm_apply i)
  exact hi.symm

theorem apSimplexForm_deleteCoordinate_eq_weightedSum
    (n N : ℕ) (j : Fin (n + 1))
    (x : Fin (n + 1) → ZMod N) :
    apSimplexForm (n + 1) N j (deleteCoordinate x j) =
      ∑ t : Fin n,
        ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
          ZMod N) * x (j.succAbove t)) := by
  rw [deleteCoordinate_eq_finTupleToDeletedVector,
    apSimplexForm_finTupleToDeletedVector]

noncomputable def apFaceScalingEquiv
    {n N : ℕ}
    (hN : Nat.Coprime N (Nat.factorial n))
    (j : Fin (n + 1)) (t : Fin n) :
    ZMod N ≃+ ZMod N :=
  apCoefficientAddEquiv
    (by simpa using hN) (j.succAbove t) j
    (Fin.succAbove_ne j t)

@[simp]
theorem apFaceScalingEquiv_apply
    {n N : ℕ}
    (hN : Nat.Coprime N (Nat.factorial n))
    (j : Fin (n + 1)) (t : Fin n) (x : ZMod N) :
    apFaceScalingEquiv hN j t x =
      ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
        ZMod N) * x) := by
  simp [apFaceScalingEquiv]

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators Polynomial

def bernoulliAssignmentWeight
    {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (b : κ → Bool) : ℝ :=
  ∏ i, if b i then p i else 1 - p i

def booleanValue {κ : Type*} (b : κ → Bool) (i : κ) : ℝ :=
  if b i then 1 else 0

theorem bernoulliAssignmentWeight_nonneg
    {κ : Type*} [Fintype κ]
    {p : κ → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (b : κ → Bool) :
    0 ≤ bernoulliAssignmentWeight p b := by
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : b i
  · simpa [hi] using hp0 i
  · simp only [hi, Bool.false_eq_true,
      ↓reduceIte]
    linarith [hp1 i]

theorem sum_bernoulliAssignmentWeight
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) :
    ∑ b : κ → Bool, bernoulliAssignmentWeight p b = 1 := by
  change
    (∑ b : κ → Bool,
      ∏ i, if b i then p i else 1 - p i) = 1
  calc
    (∑ b : κ → Bool,
        ∏ i, if b i then p i else 1 - p i) =
        ∏ i, ∑ bit : Bool,
          if bit then p i else 1 - p i :=
      (Fintype.prod_sum
        (fun i : κ => fun bit : Bool =>
          if bit then p i else 1 - p i)).symm
    _ = ∏ _i : κ, (1 : ℝ) := by
      apply Fintype.prod_congr
      intro i
      simp
    _ = 1 := by simp

theorem sum_bernoulliAssignmentWeight_mul_selected
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) (s : Finset κ) :
    ∑ b : κ → Bool,
        bernoulliAssignmentWeight p b *
          ∏ i ∈ s, booleanValue b i =
      ∏ i ∈ s, p i := by
  calc
    (∑ b : κ → Bool,
        bernoulliAssignmentWeight p b *
          ∏ i ∈ s, booleanValue b i) =
        ∑ b : κ → Bool,
          ∏ i,
            (if b i then p i else 1 - p i) *
              (if i ∈ s then booleanValue b i else 1) := by
      apply Fintype.sum_congr
      intro b
      have hselected :
          (∏ i ∈ s, booleanValue b i) =
            ∏ i, if i ∈ s then booleanValue b i else 1 :=
        (Fintype.prod_ite_mem s
          (fun i => booleanValue b i)).symm
      rw [bernoulliAssignmentWeight, hselected]
      rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ bit : Bool,
          (if bit then p i else 1 - p i) *
            (if i ∈ s then
              (if bit then (1 : ℝ) else 0) else 1) :=
      (Fintype.prod_sum
        (fun i : κ => fun bit : Bool =>
          (if bit then p i else 1 - p i) *
            (if i ∈ s then
              (if bit then (1 : ℝ) else 0) else 1))).symm
    _ = ∏ i, if i ∈ s then p i else 1 := by
      apply Fintype.prod_congr
      intro i
      by_cases hi : i ∈ s <;> simp [hi]
    _ = ∏ i ∈ s, p i := by
      exact Fintype.prod_ite_mem s p

theorem sum_bernoulliAssignmentWeight_mul_embedding
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    (p : κ → ℝ) (e : ι ↪ κ) :
    ∑ b : κ → Bool,
        bernoulliAssignmentWeight p b *
          ∏ i : ι, booleanValue b (e i) =
      ∏ i : ι, p (e i) := by
  simpa only [Finset.prod_map, Finset.mem_univ, true_and,
    Finset.coe_univ, Function.Embedding.coeFn_mk] using
    (sum_bernoulliAssignmentWeight_mul_selected p
      (Finset.univ.map e))

abbrev CutTestCoordinate (G : Type*) (r : ℕ) :=
  Fin r × (Fin (r - 1) → G)

abbrev BooleanCutAssignment (G : Type*) (r : ℕ) :=
  CutTestCoordinate G r → Bool

def cutTestFamilyOfBooleanAssignment
    {G : Type*} {r : ℕ}
    (b : BooleanCutAssignment G r) :
    CutTestFamily G r :=
  fun i y => booleanValue b ⟨i, y⟩

theorem cutTestFamilyOfBooleanAssignment_bounded
    {G : Type*} {r : ℕ}
    (b : BooleanCutAssignment G r) :
    IsBoundedCutTest (cutTestFamilyOfBooleanAssignment b) := by
  constructor <;> intro i y <;>
    unfold cutTestFamilyOfBooleanAssignment booleanValue <;>
    split <;> norm_num

def cutTestCoordinateValue
    {G : Type*} {r : ℕ}
    (u : CutTestFamily G r) :
    CutTestCoordinate G r → ℝ :=
  fun q => u q.1 q.2

def usedCutTestCoordinateEmbedding
    {G : Type*} {r : ℕ} (x : Fin r → G) :
    Fin r ↪ CutTestCoordinate G r where
  toFun i := ⟨i, eraseCoordinate i x⟩
  inj' := by
    intro i j h
    exact congrArg Prod.fst h

@[simp]
theorem usedCutTestCoordinateEmbedding_apply
    {G : Type*} {r : ℕ} (x : Fin r → G) (i : Fin r) :
    usedCutTestCoordinateEmbedding x i =
      (i, eraseCoordinate i x) :=
  rfl

theorem cutTestProduct_eq_sum_boolean
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (u : CutTestFamily G r) (x : Fin r → G) :
    cutTestProduct u x =
      ∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          cutTestProduct
            (cutTestFamilyOfBooleanAssignment b) x := by
  classical
  symm
  simpa [cutTestProduct, cutTestCoordinateValue,
    cutTestFamilyOfBooleanAssignment,
    usedCutTestCoordinateEmbedding_apply] using
    (sum_bernoulliAssignmentWeight_mul_embedding
      (cutTestCoordinateValue u)
      (usedCutTestCoordinateEmbedding x))

theorem cutCorrelation_eq_sum_boolean
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ) (u : CutTestFamily G r) :
    cutCorrelation r f g u =
      ∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          cutCorrelation r f g
            (cutTestFamilyOfBooleanAssignment b) := by
  unfold cutCorrelation
  calc
    mean (fun x : Fin r → G =>
        (f (∑ i, x i) - g (∑ i, x i)) *
          ∏ i, u i (eraseCoordinate i x)) =
        mean (fun x : Fin r → G =>
          ∑ b : BooleanCutAssignment G r,
            bernoulliAssignmentWeight
                (cutTestCoordinateValue u) b *
              ((f (∑ i, x i) - g (∑ i, x i)) *
                cutTestProduct
                  (cutTestFamilyOfBooleanAssignment b) x)) := by
      apply congrArg mean
      funext x
      change
        (f (∑ i, x i) - g (∑ i, x i)) *
            cutTestProduct u x =
          _
      rw [cutTestProduct_eq_sum_boolean u x]
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro b
      ring
    _ = ∑ b : BooleanCutAssignment G r,
        mean (fun x : Fin r → G =>
          bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b *
            ((f (∑ i, x i) - g (∑ i, x i)) *
              cutTestProduct
                (cutTestFamilyOfBooleanAssignment b) x)) := by
      unfold mean
      exact Finset.expect_sum_comm Finset.univ Finset.univ _
    _ = ∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          mean (fun x : Fin r → G =>
            (f (∑ i, x i) - g (∑ i, x i)) *
              cutTestProduct
                (cutTestFamilyOfBooleanAssignment b) x) := by
      apply Fintype.sum_congr
      intro b
      exact mean_smul
        (bernoulliAssignmentWeight
          (cutTestCoordinateValue u) b) _
    _ = _ := by
      rfl

theorem abs_cutCorrelation_le_of_boolean
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} {f g : G → ℝ} {ε : ℝ}
    (u : CutTestFamily G r) (hu : IsBoundedCutTest u)
    (hboolean :
      ∀ b : BooleanCutAssignment G r,
        |cutCorrelation r f g
          (cutTestFamilyOfBooleanAssignment b)| ≤ ε) :
    |cutCorrelation r f g u| ≤ ε := by
  classical
  rw [cutCorrelation_eq_sum_boolean]
  calc
    |∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          cutCorrelation r f g
            (cutTestFamilyOfBooleanAssignment b)| ≤
        ∑ b : BooleanCutAssignment G r,
          |bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b *
            cutCorrelation r f g
              (cutTestFamilyOfBooleanAssignment b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b * ε := by
      apply Finset.sum_le_sum
      intro b _
      have hw :
          0 ≤ bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b :=
        bernoulliAssignmentWeight_nonneg
          (p := cutTestCoordinateValue u)
          (fun q => hu.nonneg q.1 q.2)
          (fun q => hu.le_one q.1 q.2) b
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hboolean b) hw
    _ = ε := by
      rw [← Finset.sum_mul,
        sum_bernoulliAssignmentWeight, one_mul]

noncomputable def booleanCutConvolution
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (b : BooleanCutAssignment G r) : G → ℝ :=
  generalizedConvolution r
    (cutTestFamilyOfBooleanAssignment b)

theorem booleanCutConvolution_unitBounded
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r)
    (b : BooleanCutAssignment G r) :
    IsUnitBounded (booleanCutConvolution r b) := by
  constructor
  · intro z
    exact generalizedConvolution_nonneg hr
      (cutTestFamilyOfBooleanAssignment_bounded b) z
  · intro z
    exact generalizedConvolution_le_one hr
      (cutTestFamilyOfBooleanAssignment_bounded b) z

theorem booleanCutConvolution_unitBoundedFamily
    {G : Type*} [Fintype G] [AddCommGroup G]
    {r : ℕ} (hr : 0 < r) :
    IsUnitBoundedTestFamily
      (booleanCutConvolution (G := G) r) :=
  fun b => booleanCutConvolution_unitBounded hr b

theorem cutCorrelation_boolean_eq_pairing
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f g : G → ℝ)
    (b : BooleanCutAssignment G r) :
    cutCorrelation r f g
        (cutTestFamilyOfBooleanAssignment b) =
      finitePairing (f - g) (booleanCutConvolution r b) := by
  rw [cutCorrelation_eq_mean_mul_generalizedConvolution]
  rfl

theorem exists_cutDiscrepancy_model_of_finiteBooleanModel
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (f : G → ℝ) {ε : ℝ}
    (hmodel :
      HasFiniteDenseModel
        (booleanCutConvolution (G := G) r) f ε) :
    ∃ g : G → ℝ, IsUnitBounded g ∧
      CutDiscrepancyLe r f g ε := by
  obtain ⟨g, hg, hmatch⟩ := hmodel
  refine ⟨g, hg, ?_⟩
  intro u hu0 hu1
  apply abs_cutCorrelation_le_of_boolean u ⟨hu0, hu1⟩
  intro b
  rw [cutCorrelation_boolean_eq_pairing]
  exact hmatch b

theorem exists_cutDiscrepancy_model_of_positivePartCorrelationBound
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (r : ℕ) {f ν : G → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hf0 : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hpseudo :
      HasPositivePartCorrelationBound
        (booleanCutConvolution (G := G) r) ν ε) :
    ∃ g : G → ℝ, IsUnitBounded g ∧
      CutDiscrepancyLe r f g ε := by
  apply exists_cutDiscrepancy_model_of_finiteBooleanModel r f
  exact hasFiniteDenseModel_of_positivePartCorrelationBound
    (booleanCutConvolution (G := G) r)
    hε hf0 hfν hpseudo

theorem exists_cutDiscrepancy_model_of_monomialCorrelationBound
    {G : Type*} [Fintype G] [AddCommGroup G]
    (r : ℕ) (hr : 0 < r)
    {f ν : G → ℝ}
    {p : ℝ[X]} {δ η M : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hM0 : 0 ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hp : ApproximatesPositivePartOnUnitInterval p δ)
    (hM : centeredAbsoluteMean ν ≤ M)
    (hmono :
      HasMonomialCorrelationBound
        (booleanCutConvolution (G := G) r)
        ν p.natDegree η) :
    ∃ g : G → ℝ, IsUnitBounded g ∧
      CutDiscrepancyLe r f g
        (polynomialCoefficientL1 p * η + δ * M) := by
  classical
  apply
    exists_cutDiscrepancy_model_of_positivePartCorrelationBound
      r
  · exact add_nonneg
      (mul_nonneg (polynomialCoefficientL1_nonneg p) hη)
      (mul_nonneg hδ hM0)
  · exact hf0
  · exact hfν
  · exact hasPositivePartCorrelationBound_of_polynomial
      (booleanCutConvolution_unitBoundedFamily hr)
      hδ hp hM hmono

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedPattern
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

abbrev OrderedFace (k r : ℕ) :=
  Fin r ↪o Fin k

instance orderedFaceDecidableEq
    (k r : ℕ) : DecidableEq (OrderedFace k r) :=
  Function.Injective.decidableEq
    (f := fun e : OrderedFace k r => (e : Fin r → Fin k))
    DFunLike.coe_injective

def orderedFaceTuple
    {G : Type*} {k r : ℕ}
    (e : OrderedFace k r) (x : Fin k → G) :
    Fin r → G :=
  fun i => x (e i)

abbrev OrderedFaceComplement
    {k r : ℕ} (e : OrderedFace k r) :=
  {v : Fin k // v ∉ Set.range e}

noncomputable def orderedFaceSumEquiv
    {k r : ℕ} (e : OrderedFace k r) :
    Fin r ⊕ OrderedFaceComplement e ≃ Fin k :=
  (Equiv.sumCongr e.toEmbedding.toEquivRange
      (Equiv.refl (OrderedFaceComplement e))).trans
    (Equiv.sumCompl
      (fun v : Fin k => v ∈ Set.range e))

noncomputable def splitOrderedFaceEquiv
    {G : Type*} {k r : ℕ} (e : OrderedFace k r) :
    (Fin k → G) ≃
      ((Fin r → G) × (OrderedFaceComplement e → G)) :=
  (Equiv.piCongrLeft (fun _ : Fin k => G)
      (orderedFaceSumEquiv e)).symm.trans
    (Equiv.sumPiEquivProdPi
      (fun _ : Fin r ⊕ OrderedFaceComplement e => G))

@[simp]
theorem splitOrderedFaceEquiv_fst
    {G : Type*} {k r : ℕ} (e : OrderedFace k r)
    (x : Fin k → G) :
    (splitOrderedFaceEquiv e x).1 =
      orderedFaceTuple e x := by
  funext i
  simp [splitOrderedFaceEquiv, orderedFaceSumEquiv,
    orderedFaceTuple]
  rfl

def orderedFaceComplementTuple
    {G : Type*} {k r : ℕ}
    (e : OrderedFace k r) (x : Fin k → G) :
    OrderedFaceComplement e → G :=
  fun v => x v.1

@[simp]
theorem splitOrderedFaceEquiv_snd
    {G : Type*} {k r : ℕ} (e : OrderedFace k r)
    (x : Fin k → G) :
    (splitOrderedFaceEquiv e x).2 =
      orderedFaceComplementTuple e x := by
  funext v
  simp [splitOrderedFaceEquiv, orderedFaceSumEquiv,
    orderedFaceComplementTuple]

@[simp]
theorem orderedFaceTuple_splitOrderedFaceEquiv_symm
    {G : Type*} {k r : ℕ} (e : OrderedFace k r)
    (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple e
        ((splitOrderedFaceEquiv e).symm (y, z)) = y := by
  rw [← splitOrderedFaceEquiv_fst]
  simp

@[simp]
theorem orderedFaceComplementTuple_splitOrderedFaceEquiv_symm
    {G : Type*} {k r : ℕ} (e : OrderedFace k r)
    (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceComplementTuple e
        ((splitOrderedFaceEquiv e).symm (y, z)) = z := by
  rw [← splitOrderedFaceEquiv_snd]
  simp

theorem mean_splitOrderedFace
    {G : Type*} [Fintype G] {k r : ℕ}
    (e : OrderedFace k r) (f : (Fin k → G) → ℝ) :
    mean f =
      mean₂ (fun y : Fin r → G =>
        fun z : OrderedFaceComplement e → G =>
          f ((splitOrderedFaceEquiv e).symm (y, z))) := by
  calc
    mean f =
        mean (fun p :
          (Fin r → G) × (OrderedFaceComplement e → G) =>
            f ((splitOrderedFaceEquiv e).symm p)) := by
      unfold mean
      apply Fintype.expect_equiv
        (splitOrderedFaceEquiv e)
      intro x
      simp
    _ = _ := by
      simpa only [Prod.eta] using
        (mean_prod_type
          (fun y : Fin r → G =>
            fun z : OrderedFaceComplement e → G =>
              f ((splitOrderedFaceEquiv e).symm (y, z))))

theorem exists_orderedFace_coordinate_not_mem_range
    {k r : ℕ} {e f : OrderedFace k r}
    (hef : e ≠ f) :
    ∃ i : Fin r, e i ∉ Set.range f := by
  classical
  by_contra hnone
  push Not at hnone
  have hsubset :
      Finset.univ.map e.toEmbedding ⊆
        Finset.univ.map f.toEmbedding := by
    intro v hv
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j, hj⟩ := hnone i
    exact Finset.mem_map.mpr
      ⟨j, Finset.mem_univ _, hj⟩
  have heq :
      Finset.univ.map e.toEmbedding =
        Finset.univ.map f.toEmbedding := by
    apply Finset.eq_of_subset_of_card_le hsubset
    simp
  have hrange : Set.range e = Set.range f := by
    ext v
    have hv := Finset.ext_iff.mp heq v
    simpa using hv
  exact hef (OrderEmbedding.range_inj_of_wellFoundedLT.mp hrange)

noncomputable def orderedFaceMissingCoordinate
    {k r : ℕ} (e f : OrderedFace k r) (hef : e ≠ f) :
    Fin r :=
  Classical.choose
    (exists_orderedFace_coordinate_not_mem_range hef)

theorem orderedFaceMissingCoordinate_not_mem_range
    {k r : ℕ} (e f : OrderedFace k r) (hef : e ≠ f) :
    e (orderedFaceMissingCoordinate e f hef) ∉
      Set.range f :=
  Classical.choose_spec
    (exists_orderedFace_coordinate_not_mem_range hef)

structure WeightedOrderedPattern
    (G : Type*) (k r : ℕ) where
  edgeWeight : OrderedFace k r → (Fin r → G) → ℝ

namespace WeightedOrderedPattern

noncomputable def patternWeight
    {G : Type*} {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (x : Fin k → G) : ℝ :=
  ∏ e : OrderedFace k r,
    H.edgeWeight e (orderedFaceTuple e x)

noncomputable def patternCount
    {G : Type*} [Fintype G] {k r : ℕ}
    (H : WeightedOrderedPattern G k r) : ℝ :=
  mean H.patternWeight

def EdgeWeightsInUnitInterval
    {G : Type*} {k r : ℕ}
    (H : WeightedOrderedPattern G k r) : Prop :=
  ∀ e y, 0 ≤ H.edgeWeight e y ∧ H.edgeWeight e y ≤ 1

theorem patternWeight_nonneg
    {G : Type*} {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (hH : ∀ e y, 0 ≤ H.edgeWeight e y)
    (x : Fin k → G) :
    0 ≤ H.patternWeight x := by
  exact Finset.prod_nonneg fun e _ => hH e _

theorem patternCount_nonneg
    {G : Type*} [Fintype G] {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (hH : ∀ e y, 0 ≤ H.edgeWeight e y) :
    0 ≤ H.patternCount :=
  mean_nonneg (H.patternWeight_nonneg hH)

end WeightedOrderedPattern

structure OrderedPattern
    (G : Type*) (k r : ℕ) where
  edge : OrderedFace k r → (Fin r → G) → Prop

namespace OrderedPattern

def IsOccurrence
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    (x : Fin k → G) : Prop :=
  ∀ e, H.edge e (orderedFaceTuple e x)

noncomputable def occurrenceFinset
    {G : Type*} [Fintype G] [DecidableEq G] {k r : ℕ}
    (H : OrderedPattern G k r) :
    Finset (Fin k → G) := by
  classical
  exact Finset.univ.filter H.IsOccurrence

@[simp]
theorem mem_occurrenceFinset
    {G : Type*} [Fintype G] [DecidableEq G] {k r : ℕ}
    (H : OrderedPattern G k r)
    (x : Fin k → G) :
    x ∈ H.occurrenceFinset ↔ H.IsOccurrence x := by
  simp [occurrenceFinset]

noncomputable def toWeighted
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r) :
    WeightedOrderedPattern G k r := by
  classical
  exact
    { edgeWeight := fun e y =>
        if H.edge e y then 1 else 0 }

theorem toWeighted_edgeWeight_nonneg
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    (e : OrderedFace k r) (y : Fin r → G) :
    0 ≤ H.toWeighted.edgeWeight e y := by
  classical
  by_cases h : H.edge e y <;>
    simp [toWeighted, h]

theorem toWeighted_edgeWeight_le_one
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    (e : OrderedFace k r) (y : Fin r → G) :
    H.toWeighted.edgeWeight e y ≤ 1 := by
  classical
  by_cases h : H.edge e y <;>
    simp [toWeighted, h]

theorem toWeighted_unitInterval
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r) :
    H.toWeighted.EdgeWeightsInUnitInterval :=
  fun e y =>
    ⟨H.toWeighted_edgeWeight_nonneg e y,
      H.toWeighted_edgeWeight_le_one e y⟩

theorem toWeighted_patternWeight_of_occurrence
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    {x : Fin k → G} (hx : H.IsOccurrence x) :
    H.toWeighted.patternWeight x = 1 := by
  classical
  unfold WeightedOrderedPattern.patternWeight
  apply Finset.prod_eq_one
  intro e _he
  simp [toWeighted, hx e]

theorem toWeighted_patternWeight_of_not_occurrence
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    {x : Fin k → G} (hx : ¬H.IsOccurrence x) :
    H.toWeighted.patternWeight x = 0 := by
  classical
  unfold WeightedOrderedPattern.patternWeight
  obtain ⟨e, he⟩ := not_forall.mp hx
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp [toWeighted, he]

theorem toWeighted_patternCount_eq
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : OrderedPattern G k r) :
    H.toWeighted.patternCount =
      (H.occurrenceFinset.card : ℝ) /
        Fintype.card (Fin k → G) := by
  rw [WeightedOrderedPattern.patternCount]
  have hfun :
      H.toWeighted.patternWeight =
        finsetIndicator H.occurrenceFinset := by
    funext x
    by_cases hx : H.IsOccurrence x
    · rw [H.toWeighted_patternWeight_of_occurrence hx,
        finsetIndicator_of_mem]
      exact (H.mem_occurrenceFinset x).2 hx
    · rw [H.toWeighted_patternWeight_of_not_occurrence hx,
        finsetIndicator_of_not_mem]
      exact fun hmem =>
        hx ((H.mem_occurrenceFinset x).1 hmem)
  rw [hfun, mean_finsetIndicator]

abbrev DeletionFamily
    {G : Type*} [DecidableEq G] (k r : ℕ) :=
  (e : OrderedFace k r) → Finset (Fin r → G)

def IsCover
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    (D : DeletionFamily (G := G) k r) : Prop :=
  ∀ x, x ∈ H.occurrenceFinset →
    ∃ e, orderedFaceTuple e x ∈ D e

noncomputable def faceDeletionDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k r)
    (e : OrderedFace k r) : ℝ :=
  (D e).card / Fintype.card (Fin r → G)

def emptyDeletion
    {G : Type*} [DecidableEq G] (k r : ℕ) :
    DeletionFamily (G := G) k r :=
  fun _ => ∅

@[simp]
theorem faceDeletionDensity_empty
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (e : OrderedFace k r) :
    faceDeletionDensity
        (emptyDeletion (G := G) k r) e = 0 := by
  simp [faceDeletionDensity, emptyDeletion]

end OrderedPattern

def HasUniformOrderedPatternRemoval (k r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G],
        ∀ H : OrderedPattern G k r,
          H.toWeighted.patternCount < c →
            ∃ D : OrderedPattern.DeletionFamily
                (G := G) k r,
              H.IsCover D ∧
                ∀ e, OrderedPattern.faceDeletionDensity D e ≤ ε

theorem OrderedPattern.isOccurrence_all_of_rank_zero
    {G : Type*} {k : ℕ}
    (H : OrderedPattern G k 0)
    {x₀ : Fin k → G} (hx₀ : H.IsOccurrence x₀)
    (x : Fin k → G) :
    H.IsOccurrence x := by
  intro e
  have htuple :
      orderedFaceTuple e x =
        orderedFaceTuple e x₀ := by
    funext i
    exact Fin.elim0 i
  rw [htuple]
  exact hx₀ e

theorem hasUniformOrderedPatternRemoval_zero (k : ℕ) :
    HasUniformOrderedPatternRemoval k 0 := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro G _instFintype _instDecidableEq _instNonempty H hcount
  have hempty : H.occurrenceFinset = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hx₀' : H.IsOccurrence x₀ :=
      (H.mem_occurrenceFinset x₀).1 hx₀
    have hall : H.occurrenceFinset = Finset.univ := by
      ext x
      simp only [H.mem_occurrenceFinset,
        Finset.mem_univ, iff_true]
      exact H.isOccurrence_all_of_rank_zero hx₀' x
    have hcount_one :
        H.toWeighted.patternCount = 1 := by
      rw [H.toWeighted_patternCount_eq, hall]
      simp
    rw [hcount_one] at hcount
    exact (lt_irrefl 1) hcount
  refine
    ⟨OrderedPattern.emptyDeletion k 0, ?_,
      fun e => ?_⟩
  · intro x hx
    rw [hempty] at hx
    simp at hx
  · rw [OrderedPattern.faceDeletionDensity_empty]
    exact hε.le

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativeScalarPassageDiscount
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def relativeScalarPassageSlack (τ : ℝ) : ℝ := τ / (2 * (1 - τ))

theorem relativeScalarPassageSlack_bounds {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    0 < relativeScalarPassageSlack τ ∧ relativeScalarPassageSlack τ ≤ 1 := by
  have hd : 0 < 2 * (1 - τ) := by linarith
  exact ⟨div_pos hτ hd, (div_le_one hd).mpr (by linarith)⟩

theorem relativeScalarPassageSlack_level {τ Λ : ℝ} (hτ : τ < 1) :
    (1 + relativeScalarPassageSlack τ) * ((1 - τ) * Λ) = (1 - τ / 2) * Λ := by
  unfold relativeScalarPassageSlack
  have hd : 1 - τ ≠ 0 := by linarith
  field_simp
  ring

theorem relativeScalarPassageScore_le {τ Λ f g : ℝ}
    (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hΛ : 0 ≤ Λ) (hg : 0 ≤ g) :
    (f - Λ) * g ≤ f * g -
      (1 + relativeScalarPassageSlack τ) * ((1 - τ) * Λ) * g := by
  rw [relativeScalarPassageSlack_level (by linarith : τ < 1)]
  nlinarith [mul_nonneg (mul_nonneg hτ.le hΛ) hg]

theorem relativeScalarPassage_mesh_score
    {Ω : Type*} [Fintype Ω] (original mesh : FiniteProbabilityWeights Ω)
    (f g : Ω → ℝ) {τ Λ δ η : ℝ}
    (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hΛ : 0 ≤ Λ) (hg : ∀ x, 0 ≤ g x)
    (hscore : δ ≤ original.mean (fun x => (f x - Λ) * g x))
    (happrox : |original.mean (fun x => (f x - Λ) * g x) -
      mesh.mean (fun x => (f x - Λ) * g x)| ≤ η) :
    δ - η ≤ mesh.mean (fun x => f x * g x -
      (1 + relativeScalarPassageSlack τ) * ((1 - τ) * Λ) * g x) := by
  have hnear := (abs_le.mp happrox).2
  calc
    δ - η ≤ mesh.mean (fun x => (f x - Λ) * g x) := by linarith
    _ ≤ _ := mesh.mean_mono (fun x => relativeScalarPassageScore_le hτ hτhalf hΛ (hg x))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.GeneratorCells
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

abbrev BooleanCutTest (Ω : Type*) [DecidableEq Ω] :=
  Finset Ω

namespace BooleanCutTest

def eval (A : BooleanCutTest Ω) : Ω → ℝ :=
  finsetIndicator A

omit [Fintype Ω] in
@[simp]
theorem eval_of_mem (A : BooleanCutTest Ω) {x : Ω} (hx : x ∈ A) :
    A.eval x = 1 :=
  finsetIndicator_of_mem hx

omit [Fintype Ω] in
@[simp]
theorem eval_of_not_mem (A : BooleanCutTest Ω) {x : Ω} (hx : x ∉ A) :
    A.eval x = 0 :=
  finsetIndicator_of_not_mem hx

omit [Fintype Ω] in
theorem eval_sq (A : BooleanCutTest Ω) (x : Ω) :
    A.eval x ^ 2 = A.eval x := by
  by_cases hx : x ∈ A <;> simp [hx]

omit [Fintype Ω] in
theorem eval_nonneg (A : BooleanCutTest Ω) (x : Ω) :
    0 ≤ A.eval x := by
  by_cases hx : x ∈ A <;> simp [hx]

omit [Fintype Ω] in
theorem eval_le_one (A : BooleanCutTest Ω) (x : Ω) :
    A.eval x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

end BooleanCutTest

def IsPartitionMeasurable (P : FacePartition Ω) (g : Ω → ℝ) : Prop :=
  ∀ x y, y ∈ P.part x → g y = g x

namespace IsPartitionMeasurable

theorem of_le {P Q : FacePartition Ω} {g : Ω → ℝ}
    (hPQ : P ≤ Q) (hg : IsPartitionMeasurable Q g) :
    IsPartitionMeasurable P g := by
  intro x y hy
  exact hg x y (FacePartition.part_subset_of_le hPQ x hy)

theorem conditionalMean_eq {P : FacePartition Ω} {g : Ω → ℝ}
    (hg : IsPartitionMeasurable P g) (x : Ω) :
    conditionalMean P g x = g x := by
  rw [conditionalMean]
  calc
    Finset.expect (P.part x) g =
        Finset.expect (P.part x) (fun _ => g x) := by
      apply Finset.expect_congr rfl
      intro y hy
      exact hg x y hy
    _ = g x := Finset.expect_const (by simp) _

theorem conditionalMean (P : FacePartition Ω) (f : Ω → ℝ) :
    IsPartitionMeasurable P (conditionalMean P f) := by
  intro x y hy
  exact conditionalMean_eq_of_mem_part P f hy

end IsPartitionMeasurable

theorem booleanCut_measurable_generatedBy (A : BooleanCutTest Ω) :
    IsPartitionMeasurable
      (FacePartition.generatedBy ({A} : Finset (Finset Ω))) A.eval := by
  intro x y hy
  have hxy : x ∈ A ↔ y ∈ A := by
    have hsignature :=
      (FacePartition.mem_part_generatedBy_iff
        ({A} : Finset (Finset Ω)) x y).1 hy
    exact hsignature A (by simp)
  by_cases hx : x ∈ A
  · have hyA : y ∈ A := hxy.mp hx
    simp [hx, hyA]
  · have hyA : y ∉ A := by
      intro hy
      exact hx (hxy.mpr hy)
    simp [hx, hyA]

structure FaceRegularityState (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  partition : FacePartition Ω

abbrev FaceRegularitySystem
    (ι : Type*) (face : ι → Type*)
    [∀ i, Fintype (face i)] [∀ i, DecidableEq (face i)] :=
  ∀ i, FaceRegularityState (face i)

namespace FaceRegularityState

noncomputable def structured (S : FaceRegularityState Ω)
    (f : Ω → ℝ) : Ω → ℝ :=
  conditionalMean S.partition f

noncomputable def residual (S : FaceRegularityState Ω)
    (f : Ω → ℝ) : Ω → ℝ :=
  fun x => f x - S.structured f x

noncomputable def energy (S : FaceRegularityState Ω)
    (f : Ω → ℝ) : ℝ :=
  partitionEnergy S.partition f

noncomputable def booleanCutCorrelation
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) : ℝ :=
  mean fun x => S.residual f x * A.eval x

def refineBy (S : FaceRegularityState Ω)
    (A : BooleanCutTest Ω) : FaceRegularityState Ω where
  partition :=
    FacePartition.join S.partition
      (FacePartition.generatedBy ({A} : Finset (Finset Ω)))

@[simp]
theorem partition_refineBy (S : FaceRegularityState Ω)
    (A : BooleanCutTest Ω) :
    (S.refineBy A).partition =
      FacePartition.join S.partition
        (FacePartition.generatedBy ({A} : Finset (Finset Ω))) :=
  rfl

theorem refineBy_le (S : FaceRegularityState Ω)
    (A : BooleanCutTest Ω) :
    (S.refineBy A).partition ≤ S.partition :=
  FacePartition.join_le_left _ _

theorem booleanCut_measurable_refineBy (S : FaceRegularityState Ω)
    (A : BooleanCutTest Ω) :
    IsPartitionMeasurable (S.refineBy A).partition A.eval := by
  apply IsPartitionMeasurable.of_le
    (FacePartition.join_le_right S.partition
      (FacePartition.generatedBy ({A} : Finset (Finset Ω))))
  exact booleanCut_measurable_generatedBy A

theorem complexity_refineBy_le (S : FaceRegularityState Ω)
    (A : BooleanCutTest Ω) :
    FacePartition.complexity (S.refineBy A).partition ≤
      2 * FacePartition.complexity S.partition := by
  have hgenerated :
      FacePartition.complexity
          (FacePartition.generatedBy ({A} : Finset (Finset Ω))) ≤ 2 := by
    simpa using
      FacePartition.complexity_generatedBy_le
        ({A} : Finset (Finset Ω))
  calc
    FacePartition.complexity (S.refineBy A).partition ≤
        FacePartition.complexity S.partition *
          FacePartition.complexity
            (FacePartition.generatedBy
              ({A} : Finset (Finset Ω))) :=
      FacePartition.complexity_join_le _ _
    _ ≤ FacePartition.complexity S.partition * 2 :=
      Nat.mul_le_mul_left _ hgenerated
    _ = 2 * FacePartition.complexity S.partition := by
      omega

theorem structured_nonneg (S : FaceRegularityState Ω)
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ S.structured f x :=
  conditionalMean_nonneg S.partition hf x

theorem structured_le_one (S : FaceRegularityState Ω)
    {f : Ω → ℝ} (hf : ∀ x, f x ≤ 1) (x : Ω) :
    S.structured f x ≤ 1 :=
  conditionalMean_le_one S.partition hf x

@[simp]
theorem conditionalMean_residual (S : FaceRegularityState Ω)
    (f : Ω → ℝ) (x : Ω) :
    conditionalMean S.partition (S.residual f) x = 0 := by
  change
    conditionalMean S.partition
      (fun y => f y - conditionalMean S.partition f y) x = 0
  rw [conditionalMean_sub]
  rw [conditionalMean_idem]
  ring

@[simp]
theorem mean_residual (S : FaceRegularityState Ω) (f : Ω → ℝ) :
    mean (S.residual f) = 0 := by
  change
    mean (fun x => f x - conditionalMean S.partition f x) = 0
  rw [mean_sub]
  rw [mean_conditionalMean]
  ring

theorem conditionalMean_residual_refineBy
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) (x : Ω) :
    conditionalMean (S.refineBy A).partition (S.residual f) x =
      (S.refineBy A).structured f x - S.structured f x := by
  change
    conditionalMean (S.refineBy A).partition
        (fun y => f y - conditionalMean S.partition f y) x =
      conditionalMean (S.refineBy A).partition f x -
        conditionalMean S.partition f x
  rw [conditionalMean_sub]
  rw [conditionalMean_reverse_tower_of_le
    (S.refineBy A).partition S.partition (S.refineBy_le A)]

theorem mean_mul_eq_mean_conditionalMean_mul
    (P : FacePartition Ω) (u v : Ω → ℝ)
    (hv : IsPartitionMeasurable P v) :
    mean (fun x => u x * v x) =
      mean (fun x => conditionalMean P u x * v x) := by
  calc
    mean (fun x => u x * v x) =
        mean (conditionalMean P (fun x => u x * v x)) :=
      (mean_conditionalMean P _).symm
    _ = mean (fun x => conditionalMean P u x * v x) := by
      apply congrArg mean
      funext x
      exact conditionalMean_mul_right_of_constant_on_part
        P u v x (hv x)

theorem booleanCutCorrelation_eq_projection
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) :
    S.booleanCutCorrelation f A =
      mean (fun x =>
        ((S.refineBy A).structured f x - S.structured f x) *
          A.eval x) := by
  rw [booleanCutCorrelation]
  calc
    mean (fun x => S.residual f x * A.eval x) =
        mean (fun x =>
          conditionalMean (S.refineBy A).partition (S.residual f) x *
            A.eval x) :=
      mean_mul_eq_mean_conditionalMean_mul
        (S.refineBy A).partition (S.residual f) A.eval
        (S.booleanCut_measurable_refineBy A)
    _ = mean (fun x =>
        ((S.refineBy A).structured f x - S.structured f x) *
          A.eval x) := by
      apply congrArg mean
      funext x
      rw [S.conditionalMean_residual_refineBy f A x]

omit [DecidableEq Ω] in

theorem mean_mul_sq_le_sq_mul_sq (u v : Ω → ℝ) :
    mean (fun x => u x * v x) ^ 2 ≤
      mean (fun x => u x ^ 2) * mean (fun x => v x ^ 2) := by
  simpa [mean] using
    (Finset.expect_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset Ω) u v)

theorem mean_booleanCut_sq_le_one [Nonempty Ω]
    (A : BooleanCutTest Ω) :
    mean (fun x => A.eval x ^ 2) ≤ 1 := by
  apply mean_le_of_le_const
  intro x
  rw [A.eval_sq x]
  exact A.eval_le_one x

theorem energy_refineBy_sub_eq_mean_sq
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) :
    (S.refineBy A).energy f - S.energy f =
      mean (fun x =>
        ((S.refineBy A).structured f x - S.structured f x) ^ 2) := by
  simpa [energy, structured] using
    partitionEnergy_sub_eq_mean_sq
      (S.refineBy A).partition S.partition (S.refineBy_le A) f

theorem booleanCutCorrelation_sq_le_energyIncrement [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) :
    S.booleanCutCorrelation f A ^ 2 ≤
      (S.refineBy A).energy f - S.energy f := by
  rw [S.booleanCutCorrelation_eq_projection f A]
  let d : Ω → ℝ :=
    fun x => (S.refineBy A).structured f x - S.structured f x
  have hcs :
      mean (fun x => d x * A.eval x) ^ 2 ≤
        mean (fun x => d x ^ 2) *
          mean (fun x => A.eval x ^ 2) :=
    mean_mul_sq_le_sq_mul_sq d A.eval
  have hd : 0 ≤ mean (fun x => d x ^ 2) :=
    mean_nonneg fun x => sq_nonneg _
  have hA := mean_booleanCut_sq_le_one A
  calc
    mean (fun x =>
        ((S.refineBy A).structured f x - S.structured f x) *
          A.eval x) ^ 2 =
        mean (fun x => d x * A.eval x) ^ 2 := rfl
    _ ≤ mean (fun x => d x ^ 2) *
        mean (fun x => A.eval x ^ 2) := hcs
    _ ≤ mean (fun x => d x ^ 2) := by
      nlinarith
    _ = (S.refineBy A).energy f - S.energy f := by
      exact (S.energy_refineBy_sub_eq_mean_sq f A).symm

theorem energy_increment_of_booleanCut [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (A : BooleanCutTest Ω) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hcorrelation : ε ≤ |S.booleanCutCorrelation f A|) :
    S.energy f + ε ^ 2 ≤ (S.refineBy A).energy f := by
  have hsquare :
      ε ^ 2 ≤ S.booleanCutCorrelation f A ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hε] using hcorrelation
  have hincrement :=
    S.booleanCutCorrelation_sq_le_energyIncrement f A
  linarith

def IsRegularAgainst (S : FaceRegularityState Ω)
    (f : Ω → ℝ) (cuts : Finset (BooleanCutTest Ω))
    (ε : ℝ) : Prop :=
  ∀ A ∈ cuts, |S.booleanCutCorrelation f A| ≤ ε

theorem exists_booleanCut_of_not_regular
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) {ε : ℝ}
    (h : ¬ S.IsRegularAgainst f cuts ε) :
    ∃ A ∈ cuts, ε < |S.booleanCutCorrelation f A| := by
  classical
  by_contra hnone
  apply h
  intro A hA
  by_contra hle
  apply hnone
  exact ⟨A, hA, lt_of_not_ge hle⟩

theorem energy_increment_budget [Nonempty Ω]
    (states : ℕ → FaceRegularityState Ω)
    (f : Ω → ℝ) {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hgain : ∀ i, i < m →
      (states i).energy f + ε ^ 2 ≤ (states (i + 1)).energy f) :
    (m : ℝ) * ε ^ 2 ≤ 1 := by
  have growth :
      ∀ n : ℕ,
        (∀ i, i < n →
          (states i).energy f + ε ^ 2 ≤
            (states (i + 1)).energy f) →
        (states 0).energy f + (n : ℝ) * ε ^ 2 ≤
          (states n).energy f := by
    intro n
    induction n with
    | zero =>
        intro _
        simp
    | succ n ih =>
        intro hn
        have hprevious := ih (fun i hi =>
          hn i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hstep := hn n (Nat.lt_succ_self n)
        calc
          (states 0).energy f + (↑(Nat.succ n) : ℝ) * ε ^ 2 =
              ((states 0).energy f + (n : ℝ) * ε ^ 2) +
                ε ^ 2 := by
            push_cast
            ring
          _ ≤ (states n).energy f + ε ^ 2 :=
            by linarith
          _ ≤ (states (Nat.succ n)).energy f := by
            simpa [Nat.succ_eq_add_one] using hstep
  have hgrowth := growth m hgain
  have hnonneg :
      0 ≤ (states 0).energy f :=
    partitionEnergy_nonneg (states 0).partition f
  have hupper :
      (states m).energy f ≤ 1 :=
    partitionEnergy_le_one (states m).partition hf0 hf1
  linarith

theorem no_long_energy_increment_run [Nonempty Ω]
    (states : ℕ → FaceRegularityState Ω)
    (f : Ω → ℝ) {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hlong : 1 < (m : ℝ) * ε ^ 2)
    (hgain : ∀ i, i < m →
      (states i).energy f + ε ^ 2 ≤
        (states (i + 1)).energy f) :
    False := by
  have hbudget :=
    energy_increment_budget states f hf0 hf1 hgain
  linarith

theorem exists_regular_state_in_refinement_run [Nonempty Ω]
    (states : ℕ → FaceRegularityState Ω)
    (witness : ℕ → BooleanCutTest Ω)
    (f : Ω → ℝ) (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong : 1 < (m : ℝ) * ε ^ 2)
    (hrefine : ∀ i, i < m →
      states (i + 1) = (states i).refineBy (witness i))
    (hchoose : ∀ i, i < m →
      ¬(states i).IsRegularAgainst f cuts ε →
      witness i ∈ cuts ∧
        ε ≤ |(states i).booleanCutCorrelation f (witness i)|) :
    ∃ i, i < m ∧ (states i).IsRegularAgainst f cuts ε := by
  by_contra hregular
  have hnotregular :
      ∀ i, i < m →
        ¬(states i).IsRegularAgainst f cuts ε := by
    intro i hi hisRegular
    exact hregular ⟨i, hi, hisRegular⟩
  have hgain :
      ∀ i, i < m →
        (states i).energy f + ε ^ 2 ≤
          (states (i + 1)).energy f := by
    intro i hi
    have hcorrelation :=
      (hchoose i hi (hnotregular i hi)).2
    have hincrement :=
      (states i).energy_increment_of_booleanCut
        f (witness i) hε hcorrelation
    rw [hrefine i hi]
    exact hincrement
  exact no_long_energy_increment_run
    states f hf0 hf1 hlong hgain

noncomputable def chosenIrregularCut
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    BooleanCutTest Ω := by
  classical
  exact
    if h : S.IsRegularAgainst f cuts ε then ∅
    else
      Classical.choose
        (S.exists_booleanCut_of_not_regular f cuts h)

theorem chosenIrregularCut_mem
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (h : ¬S.IsRegularAgainst f cuts ε) :
    S.chosenIrregularCut f cuts ε ∈ cuts := by
  simp only [chosenIrregularCut, dite_eq_right h]
  exact
    (Classical.choose_spec
      (S.exists_booleanCut_of_not_regular f cuts h)).1

theorem chosenIrregularCut_correlation
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (h : ¬S.IsRegularAgainst f cuts ε) :
    ε <
      |S.booleanCutCorrelation f
        (S.chosenIrregularCut f cuts ε)| := by
  simp only [chosenIrregularCut, dite_eq_right h]
  exact
    (Classical.choose_spec
      (S.exists_booleanCut_of_not_regular f cuts h)).2

noncomputable def regularityRun
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    ℕ → FaceRegularityState Ω
  | 0 => S
  | n + 1 =>
      let T := regularityRun S f cuts ε n
      T.refineBy (T.chosenIrregularCut f cuts ε)

@[simp]
theorem regularityRun_zero
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    S.regularityRun f cuts ε 0 = S :=
  rfl

@[simp]
theorem regularityRun_succ
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    S.regularityRun f cuts ε (n + 1) =
      (S.regularityRun f cuts ε n).refineBy
        ((S.regularityRun f cuts ε n).chosenIrregularCut
          f cuts ε) :=
  rfl

theorem regularityRun_partition_le
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    (S.regularityRun f cuts ε n).partition ≤ S.partition := by
  induction n with
  | zero =>
      exact le_rfl
  | succ n ih =>
      exact
        le_trans
          ((S.regularityRun f cuts ε n).refineBy_le
            ((S.regularityRun f cuts ε n).chosenIrregularCut
              f cuts ε))
          ih

theorem regularityRun_complexity_le
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    FacePartition.complexity
        (S.regularityRun f cuts ε n).partition ≤
      2 ^ n * FacePartition.complexity S.partition := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        FacePartition.complexity
            (S.regularityRun f cuts ε (n + 1)).partition ≤
            2 * FacePartition.complexity
              (S.regularityRun f cuts ε n).partition := by
          rw [regularityRun_succ]
          exact
            (S.regularityRun f cuts ε n).complexity_refineBy_le
              ((S.regularityRun f cuts ε n).chosenIrregularCut
                f cuts ε)
        _ ≤ 2 * (2 ^ n *
              FacePartition.complexity S.partition) :=
          Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) *
              FacePartition.complexity S.partition := by
          rw [pow_succ]
          ring

noncomputable def regularityRunCuts
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    Finset (BooleanCutTest Ω) := by
  classical
  exact (Finset.range n).image fun i =>
    (S.regularityRun f cuts ε i).chosenIrregularCut
      f cuts ε

@[simp]
theorem regularityRunCuts_zero
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    S.regularityRunCuts f cuts ε 0 = ∅ := by
  simp [regularityRunCuts]

@[simp]
theorem regularityRunCuts_succ
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    S.regularityRunCuts f cuts ε (n + 1) =
      insert
        ((S.regularityRun f cuts ε n).chosenIrregularCut
          f cuts ε)
        (S.regularityRunCuts f cuts ε n) := by
  classical
  simp [regularityRunCuts, Finset.range_add_one]

theorem chosenIrregularCut_mem_of_empty_mem
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (hempty : (∅ : BooleanCutTest Ω) ∈ cuts) :
    S.chosenIrregularCut f cuts ε ∈ cuts := by
  by_cases hregular : S.IsRegularAgainst f cuts ε
  · simpa [chosenIrregularCut, hregular] using hempty
  · exact S.chosenIrregularCut_mem f cuts ε hregular

theorem regularityRunCuts_subset
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (hempty : (∅ : BooleanCutTest Ω) ∈ cuts)
    (n : ℕ) :
    S.regularityRunCuts f cuts ε n ⊆ cuts := by
  classical
  intro A hA
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hA
  exact chosenIrregularCut_mem_of_empty_mem
    (S.regularityRun f cuts ε i) f cuts ε hempty

theorem regularityRun_partition_eq_join_generatedBy
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (n : ℕ) :
    (S.regularityRun f cuts ε n).partition =
      FacePartition.join S.partition
        (FacePartition.generatedBy
          (S.regularityRunCuts f cuts ε n)) := by
  induction n with
  | zero =>
      rw [regularityRun_zero, regularityRunCuts_zero,
        FacePartition.generatedBy_empty]
      change S.partition = S.partition ⊓ ⊤
      exact (inf_top_eq S.partition).symm
  | succ n ih =>
      let A : BooleanCutTest Ω :=
        (S.regularityRun f cuts ε n).chosenIrregularCut
          f cuts ε
      calc
        (S.regularityRun f cuts ε (n + 1)).partition =
            FacePartition.join
              (S.regularityRun f cuts ε n).partition
              (FacePartition.generatedBy
                ({A} : Finset (Finset Ω))) := by
          rfl
        _ =
            FacePartition.join
              (FacePartition.join S.partition
                (FacePartition.generatedBy
                  (S.regularityRunCuts f cuts ε n)))
              (FacePartition.generatedBy
                ({A} : Finset (Finset Ω))) := by
          rw [ih]
        _ =
            FacePartition.join S.partition
              (FacePartition.join
                (FacePartition.generatedBy
                  (S.regularityRunCuts f cuts ε n))
                (FacePartition.generatedBy
                  ({A} : Finset (Finset Ω)))) := by
          exact inf_assoc _ _ _
        _ =
            FacePartition.join S.partition
              (FacePartition.generatedBy
                (insert A
                  (S.regularityRunCuts f cuts ε n))) := by
          rw [FacePartition.generatedBy_insert]
        _ =
            FacePartition.join S.partition
              (FacePartition.generatedBy
                (S.regularityRunCuts f cuts ε (n + 1))) := by
          rw [regularityRunCuts_succ]

theorem exists_regular_run_index_before [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong : 1 < (m : ℝ) * ε ^ 2) :
    ∃ i : ℕ, i < m ∧
      (S.regularityRun f cuts ε i).IsRegularAgainst
        f cuts ε := by
  exact
    exists_regular_state_in_refinement_run
      (S.regularityRun f cuts ε)
      (fun n =>
        (S.regularityRun f cuts ε n).chosenIrregularCut
          f cuts ε)
      f cuts hf0 hf1 hε hlong
      (fun n _ => S.regularityRun_succ f cuts ε n)
      (fun n _ hn =>
        ⟨(S.regularityRun f cuts ε n).chosenIrregularCut_mem
            f cuts ε hn,
          le_of_lt
            (chosenIrregularCut_correlation
              (S.regularityRun f cuts ε n) f cuts ε hn)⟩)

theorem exists_regular_refinement_before [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong : 1 < (m : ℝ) * ε ^ 2) :
    ∃ i : ℕ, ∃ T : FaceRegularityState Ω,
      i < m ∧
      T.partition ≤ S.partition ∧
      T.IsRegularAgainst f cuts ε ∧
      FacePartition.complexity T.partition ≤
        2 ^ i * FacePartition.complexity S.partition := by
  obtain ⟨i, hi, hregular⟩ :=
    S.exists_regular_run_index_before f cuts
      hf0 hf1 hε hlong
  exact
    ⟨i, S.regularityRun f cuts ε i, hi,
      S.regularityRun_partition_le f cuts ε i,
      hregular,
      S.regularityRun_complexity_le f cuts ε i⟩

theorem exists_regular_refinement [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 < ε) :
    ∃ m i : ℕ, ∃ T : FaceRegularityState Ω,
      1 < (m : ℝ) * ε ^ 2 ∧
      i < m ∧
      T.partition ≤ S.partition ∧
      T.IsRegularAgainst f cuts ε ∧
      FacePartition.complexity T.partition ≤
        2 ^ i * FacePartition.complexity S.partition := by
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε ^ 2)
  have hlong : 1 < (m : ℝ) * ε ^ 2 := by
    calc
      1 = (1 / ε ^ 2) * ε ^ 2 := by
        field_simp
      _ < (m : ℝ) * ε ^ 2 :=
        mul_lt_mul_of_pos_right hm hεsq
  obtain ⟨i, T, hi, hTS, hregular, hcomplexity⟩ :=
    S.exists_regular_refinement_before f cuts
      hf0 hf1 hε.le hlong
  exact
    ⟨m, i, T, hlong, hi, hTS, hregular, hcomplexity⟩

theorem exists_regular_refinement_allCuts [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ)
    {ε : ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 < ε) :
    ∃ m i : ℕ, ∃ T : FaceRegularityState Ω,
      1 < (m : ℝ) * ε ^ 2 ∧
      i < m ∧
      T.partition ≤ S.partition ∧
      (∀ A : BooleanCutTest Ω,
        |T.booleanCutCorrelation f A| ≤ ε) ∧
      FacePartition.complexity T.partition ≤
        2 ^ i * FacePartition.complexity S.partition := by
  classical
  obtain ⟨m, i, T, hlong, hi, hTS, hregular, hcomplexity⟩ :=
    S.exists_regular_refinement f
      (Finset.univ : Finset (BooleanCutTest Ω))
      hf0 hf1 hε
  refine ⟨m, i, T, hlong, hi, hTS, ?_, hcomplexity⟩
  intro A
  exact hregular A (Finset.mem_univ A)

end FaceRegularityState

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def booleanFaceCutSupport
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (b : BooleanCutAssignment G r) :
    BooleanCutTest (Fin r → G) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ i, b ⟨i, eraseCoordinate i x⟩ = true

@[simp]
theorem mem_booleanFaceCutSupport
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (b : BooleanCutAssignment G r) (x : Fin r → G) :
    x ∈ booleanFaceCutSupport b ↔
      ∀ i, b ⟨i, eraseCoordinate i x⟩ = true := by
  simp [booleanFaceCutSupport]

theorem booleanFaceCutSupport_eval
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (b : BooleanCutAssignment G r) (x : Fin r → G) :
    (booleanFaceCutSupport b).eval x =
      cutTestProduct (cutTestFamilyOfBooleanAssignment b) x := by
  classical
  by_cases h : ∀ i, b ⟨i, eraseCoordinate i x⟩ = true
  · have hx : x ∈ booleanFaceCutSupport b := by
      simp [booleanFaceCutSupport, h]
    rw [BooleanCutTest.eval_of_mem _ hx]
    unfold cutTestProduct
    symm
    apply Finset.prod_eq_one
    intro i _
    simp [cutTestFamilyOfBooleanAssignment, booleanValue, h i]
  · have hx : x ∉ booleanFaceCutSupport b := by
      simpa [booleanFaceCutSupport] using h
    rw [BooleanCutTest.eval_of_not_mem _ hx]
    obtain ⟨i, hi⟩ := not_forall.mp h
    cases hb : b ⟨i, eraseCoordinate i x⟩ with
    | false =>
        unfold cutTestProduct
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [cutTestFamilyOfBooleanAssignment,
          booleanValue, hb]
    | true =>
        exact (hi hb).elim

noncomputable def booleanFaceCutSupports
    (G : Type*) [Fintype G] [DecidableEq G] (r : ℕ) :
    Finset (BooleanCutTest (Fin r → G)) := by
  classical
  exact Finset.univ.image booleanFaceCutSupport

theorem booleanFaceCutSupport_mem_supports
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (b : BooleanCutAssignment G r) :
    booleanFaceCutSupport b ∈ booleanFaceCutSupports G r := by
  classical
  exact Finset.mem_image.mpr
    ⟨b, Finset.mem_univ b, rfl⟩

theorem booleanFaceCutSupport_false
    {G : Type*} [Fintype G] [DecidableEq G]
    {r : ℕ} (hr : 0 < r) :
    booleanFaceCutSupport
        (fun _ : CutTestCoordinate G r => false) =
      ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hall :=
      (mem_booleanFaceCutSupport
        (fun _ : CutTestCoordinate G r => false) x).1 hx
    have hfalse := hall ⟨0, hr⟩
    simp at hfalse
  · intro hx
    simp at hx

theorem empty_mem_booleanFaceCutSupports
    {G : Type*} [Fintype G] [DecidableEq G]
    {r : ℕ} (hr : 0 < r) :
    (∅ : BooleanCutTest (Fin r → G)) ∈
      booleanFaceCutSupports G r := by
  classical
  apply Finset.mem_image.mpr
  refine
    ⟨(fun _ : CutTestCoordinate G r => false),
      Finset.mem_univ _, ?_⟩
  exact booleanFaceCutSupport_false hr

namespace FaceRegularityState

noncomputable def faceCutCorrelation
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ) (u : CutTestFamily G r) : ℝ :=
  mean fun x => S.residual f x * cutTestProduct u x

theorem faceCutCorrelation_boolean
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ)
    (b : BooleanCutAssignment G r) :
    S.faceCutCorrelation f
        (cutTestFamilyOfBooleanAssignment b) =
      S.booleanCutCorrelation f (booleanFaceCutSupport b) := by
  unfold faceCutCorrelation booleanCutCorrelation
  apply congrArg mean
  funext x
  rw [booleanFaceCutSupport_eval]

theorem faceCutCorrelation_eq_sum_boolean
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ) (u : CutTestFamily G r) :
    S.faceCutCorrelation f u =
      ∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          S.faceCutCorrelation f
            (cutTestFamilyOfBooleanAssignment b) := by
  unfold faceCutCorrelation
  calc
    mean (fun x : Fin r → G =>
        S.residual f x * cutTestProduct u x) =
        mean (fun x : Fin r → G =>
          ∑ b : BooleanCutAssignment G r,
            bernoulliAssignmentWeight
                (cutTestCoordinateValue u) b *
              (S.residual f x *
                cutTestProduct
                  (cutTestFamilyOfBooleanAssignment b) x)) := by
      apply congrArg mean
      funext x
      rw [cutTestProduct_eq_sum_boolean u x,
        Finset.mul_sum]
      apply Fintype.sum_congr
      intro b
      ring
    _ =
        ∑ b : BooleanCutAssignment G r,
          mean (fun x : Fin r → G =>
            bernoulliAssignmentWeight
                (cutTestCoordinateValue u) b *
              (S.residual f x *
                cutTestProduct
                  (cutTestFamilyOfBooleanAssignment b) x)) := by
      unfold mean
      exact Finset.expect_sum_comm Finset.univ Finset.univ _
    _ =
        ∑ b : BooleanCutAssignment G r,
          bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b *
            mean (fun x : Fin r → G =>
              S.residual f x *
                cutTestProduct
                  (cutTestFamilyOfBooleanAssignment b) x) := by
      apply Fintype.sum_congr
      intro b
      exact mean_smul
        (bernoulliAssignmentWeight
          (cutTestCoordinateValue u) b) _
    _ = _ := by
      rfl

def IsFaceCutRegular
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ) (ε : ℝ) : Prop :=
  ∀ u : CutTestFamily G r,
    IsBoundedCutTest u →
      |S.faceCutCorrelation f u| ≤ ε

theorem isFaceCutRegular_of_regularAgainst_supports
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ) {ε : ℝ}
    (hregular :
      S.IsRegularAgainst f (booleanFaceCutSupports G r) ε) :
    S.IsFaceCutRegular f ε := by
  intro u hu
  rw [faceCutCorrelation_eq_sum_boolean]
  calc
    |∑ b : BooleanCutAssignment G r,
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          S.faceCutCorrelation f
            (cutTestFamilyOfBooleanAssignment b)| ≤
        ∑ b : BooleanCutAssignment G r,
          |bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b *
            S.faceCutCorrelation f
              (cutTestFamilyOfBooleanAssignment b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤
        ∑ b : BooleanCutAssignment G r,
          bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b * ε := by
      apply Finset.sum_le_sum
      intro b _
      have hw :
          0 ≤ bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b :=
        bernoulliAssignmentWeight_nonneg
          (p := cutTestCoordinateValue u)
          (fun q => hu.nonneg q.1 q.2)
          (fun q => hu.le_one q.1 q.2) b
      rw [abs_mul, abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [faceCutCorrelation_boolean]
      exact hregular (booleanFaceCutSupport b)
        (booleanFaceCutSupport_mem_supports b)
    _ = ε := by
      rw [← Finset.sum_mul,
        sum_bernoulliAssignmentWeight, one_mul]

theorem exists_faceCutRegular_refinement
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ)
    {ε : ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 < ε) :
    ∃ m i : ℕ, ∃ T : FaceRegularityState (Fin r → G),
      1 < (m : ℝ) * ε ^ 2 ∧
      i < m ∧
      T.partition ≤ S.partition ∧
      T.IsFaceCutRegular f ε ∧
      FacePartition.complexity T.partition ≤
        2 ^ i * FacePartition.complexity S.partition := by
  obtain ⟨m, i, T, hlong, hi, hTS, hregular, hcomplexity⟩ :=
    S.exists_regular_refinement f
      (booleanFaceCutSupports G r) hf0 hf1 hε
  exact
    ⟨m, i, T, hlong, hi, hTS,
      T.isFaceCutRegular_of_regularAgainst_supports f hregular,
      hcomplexity⟩

theorem exists_faceCutRegular_refinement_with_generators_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 0 < r)
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ)
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong : 1 < (m : ℝ) * ε ^ 2) :
    ∃ i : ℕ,
      ∃ T : FaceRegularityState (Fin r → G),
      ∃ F : Finset (BooleanCutTest (Fin r → G)),
        i < m ∧
        T.partition =
          FacePartition.join S.partition
            (FacePartition.generatedBy F) ∧
        F ⊆ booleanFaceCutSupports G r ∧
        F.card ≤ i ∧
        T.IsFaceCutRegular f ε ∧
        FacePartition.complexity T.partition ≤
          2 ^ i * FacePartition.complexity S.partition := by
  let cuts := booleanFaceCutSupports G r
  obtain ⟨i, hi, hregular⟩ :=
    S.exists_regular_run_index_before f cuts
      hf0 hf1 hε hlong
  let T := S.regularityRun f cuts ε i
  let F := S.regularityRunCuts f cuts ε i
  have hpart :
      T.partition =
        FacePartition.join S.partition
          (FacePartition.generatedBy F) :=
    S.regularityRun_partition_eq_join_generatedBy
      f cuts ε i
  have hsubset :
      F ⊆ booleanFaceCutSupports G r := by
    exact S.regularityRunCuts_subset f cuts ε
      (by
        dsimp [cuts]
        exact empty_mem_booleanFaceCutSupports hr)
      i
  have hcard : F.card ≤ i := by
    unfold F regularityRunCuts
    exact Finset.card_image_le.trans_eq (Finset.card_range i)
  have hface : T.IsFaceCutRegular f ε :=
    T.isFaceCutRegular_of_regularAgainst_supports
      f hregular
  have hcomplexity :
      FacePartition.complexity T.partition ≤
        2 ^ i * FacePartition.complexity S.partition :=
    S.regularityRun_complexity_le f cuts ε i
  exact
    ⟨i, T, F, hi, hpart, hsubset,
      hcard, hface, hcomplexity⟩

theorem exists_faceCutRegular_refinement_with_generators
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 0 < r)
    (S : FaceRegularityState (Fin r → G))
    (f : (Fin r → G) → ℝ)
    {ε : ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (hε : 0 < ε) :
    ∃ m i : ℕ,
      ∃ T : FaceRegularityState (Fin r → G),
      ∃ F : Finset (BooleanCutTest (Fin r → G)),
        1 < (m : ℝ) * ε ^ 2 ∧
        i < m ∧
        T.partition =
          FacePartition.join S.partition
            (FacePartition.generatedBy F) ∧
        F ⊆ booleanFaceCutSupports G r ∧
        F.card ≤ i ∧
        T.IsFaceCutRegular f ε ∧
        FacePartition.complexity T.partition ≤
          2 ^ i * FacePartition.complexity S.partition := by
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε ^ 2)
  have hlong : 1 < (m : ℝ) * ε ^ 2 := by
    calc
      1 = (1 / ε ^ 2) * ε ^ 2 := by
        field_simp
      _ < (m : ℝ) * ε ^ 2 :=
        mul_lt_mul_of_pos_right hm hεsq
  obtain ⟨i, T, F, hi, hpart, hsubset, hcard,
      hface, hcomplexity⟩ :=
    S.exists_faceCutRegular_refinement_with_generators_before
      hr f hf0 hf1 hε.le hlong
  exact
    ⟨m, i, T, F, hlong, hi, hpart, hsubset,
      hcard, hface, hcomplexity⟩

end FaceRegularityState

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

noncomputable def representingBooleanFaceCutAssignment
    (G : Type*) [Fintype G] [DecidableEq G] (r : ℕ)
    (A : BooleanCutTest (Fin r → G)) :
    BooleanCutAssignment G r := by
  classical
  exact
    if hA : A ∈ booleanFaceCutSupports G r then
      Classical.choose
        (show ∃ b : BooleanCutAssignment G r,
            booleanFaceCutSupport b = A by
          obtain ⟨b, _hb, hsupport⟩ :=
            Finset.mem_image.mp hA
          exact ⟨b, hsupport⟩)
    else
      fun _ => false

theorem booleanFaceCutSupport_representing
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    {A : BooleanCutTest (Fin r → G)}
    (hA : A ∈ booleanFaceCutSupports G r) :
    booleanFaceCutSupport
        (representingBooleanFaceCutAssignment G r A) = A := by
  classical
  simp only [representingBooleanFaceCutAssignment, dite_eq_left hA]
  exact
    Classical.choose_spec
      (show ∃ b : BooleanCutAssignment G r,
          booleanFaceCutSupport b = A by
        obtain ⟨b, _hb, hsupport⟩ :=
          Finset.mem_image.mp hA
        exact ⟨b, hsupport⟩)

abbrev GeneratorBranch
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (F : Finset (BooleanCutTest (Fin r → G))) :=
  F → Fin r

@[simp]
theorem card_generatorBranch
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (F : Finset (BooleanCutTest (Fin r → G))) :
    Fintype.card (GeneratorBranch F) = r ^ F.card := by
  simp [GeneratorBranch]

noncomputable def lowerGeneratorCell
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (F : Finset (BooleanCutTest (Fin r → G)))
    (y : Fin r → G) (w : GeneratorBranch F) (i : Fin r) :
    BooleanCutTest (Fin (r - 1) → G) := by
  classical
  exact Finset.univ.filter fun z =>
    ∀ A : F,
      (y ∈ A.1 →
        representingBooleanFaceCutAssignment G r A.1
            ⟨i, z⟩ = true) ∧
      (y ∉ A.1 → w A = i →
        representingBooleanFaceCutAssignment G r A.1
            ⟨i, z⟩ = false)

@[simp]
theorem mem_lowerGeneratorCell
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (F : Finset (BooleanCutTest (Fin r → G)))
    (y : Fin r → G) (w : GeneratorBranch F) (i : Fin r)
    (z : Fin (r - 1) → G) :
    z ∈ lowerGeneratorCell F y w i ↔
      ∀ A : F,
        (y ∈ A.1 →
          representingBooleanFaceCutAssignment G r A.1
              ⟨i, z⟩ = true) ∧
        (y ∉ A.1 → w A = i →
          representingBooleanFaceCutAssignment G r A.1
              ⟨i, z⟩ = false) := by
  simp [lowerGeneratorCell]

theorem mem_generatedBy_part_iff_exists_lowerGeneratorCells
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (hr : 0 < r)
    (F : Finset (BooleanCutTest (Fin r → G)))
    (hF : F ⊆ booleanFaceCutSupports G r)
    (y x : Fin r → G) :
    x ∈ (FacePartition.generatedBy F).part y ↔
      ∃ w : GeneratorBranch F,
        ∀ i,
          eraseCoordinate i x ∈
            lowerGeneratorCell F y w i := by
  classical
  constructor
  · intro hpart
    have hsignature :
        ∀ A ∈ F, (y ∈ A ↔ x ∈ A) :=
      (FacePartition.mem_part_generatedBy_iff F y x).1 hpart
    have hwitness :
        ∀ A : F, y ∉ A.1 →
          ∃ i : Fin r,
            representingBooleanFaceCutAssignment G r A.1
                ⟨i, eraseCoordinate i x⟩ = false := by
      intro A hyA
      have hxA : x ∉ A.1 := by
        intro hx
        exact hyA ((hsignature A.1 A.2).2 hx)
      have hsupport :
          booleanFaceCutSupport
              (representingBooleanFaceCutAssignment G r A.1) =
            A.1 :=
        booleanFaceCutSupport_representing (hF A.2)
      have hnotall :
          ¬∀ i,
            representingBooleanFaceCutAssignment G r A.1
                ⟨i, eraseCoordinate i x⟩ = true := by
        intro hall
        apply hxA
        rw [← hsupport]
        exact
          (mem_booleanFaceCutSupport
            (representingBooleanFaceCutAssignment G r A.1) x).2
            hall
      obtain ⟨i, hi⟩ := not_forall.mp hnotall
      refine ⟨i, ?_⟩
      cases hb :
          representingBooleanFaceCutAssignment G r A.1
            ⟨i, eraseCoordinate i x⟩ with
      | false => rfl
      | true => exact (hi hb).elim
    let w : GeneratorBranch F := fun A =>
      if hyA : y ∉ A.1 then
        Classical.choose (hwitness A hyA)
      else
        ⟨0, hr⟩
    refine ⟨w, ?_⟩
    intro i
    rw [mem_lowerGeneratorCell]
    intro A
    constructor
    · intro hyA
      have hxA : x ∈ A.1 :=
        (hsignature A.1 A.2).1 hyA
      have hsupport :
          booleanFaceCutSupport
              (representingBooleanFaceCutAssignment G r A.1) =
            A.1 :=
        booleanFaceCutSupport_representing (hF A.2)
      have hxSupport :
          x ∈ booleanFaceCutSupport
            (representingBooleanFaceCutAssignment G r A.1) := by
        simpa only [hsupport] using hxA
      exact
        (mem_booleanFaceCutSupport
          (representingBooleanFaceCutAssignment G r A.1) x).1
          hxSupport i
    · intro hyA hwi
      have hchosen :=
        Classical.choose_spec (hwitness A hyA)
      have hw :
          w A = Classical.choose (hwitness A hyA) := by
        simp [w, hyA]
      rw [hw] at hwi
      simpa only [hwi] using hchosen
  · rintro ⟨w, hcells⟩
    apply
      (FacePartition.mem_part_generatedBy_iff F y x).2
    intro A hAF
    let A' : F := ⟨A, hAF⟩
    have hsupport :
        booleanFaceCutSupport
            (representingBooleanFaceCutAssignment G r A) =
          A :=
      booleanFaceCutSupport_representing (hF hAF)
    constructor
    · intro hyA
      have hall :
          ∀ i,
            representingBooleanFaceCutAssignment G r A
                ⟨i, eraseCoordinate i x⟩ = true := by
        intro i
        exact
          ((mem_lowerGeneratorCell F y w i
            (eraseCoordinate i x)).1 (hcells i) A').1 hyA
      rw [← hsupport]
      exact
        (mem_booleanFaceCutSupport
          (representingBooleanFaceCutAssignment G r A) x).2
          hall
    · intro hxA
      by_contra hyA
      have hxSupport :
          x ∈ booleanFaceCutSupport
            (representingBooleanFaceCutAssignment G r A) := by
        simpa only [hsupport] using hxA
      have htrue :=
        (mem_booleanFaceCutSupport
          (representingBooleanFaceCutAssignment G r A) x).1
          hxSupport (w A')
      have hfalse :=
        ((mem_lowerGeneratorCell F y w (w A')
          (eraseCoordinate (w A') x)).1
          (hcells (w A')) A').2 hyA rfl
      rw [htrue] at hfalse
      simp at hfalse

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FastSymbolCorrectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_fastSymbolCorrectionBudget (a ce cr : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (p : ℝ), 0 ≤ p →
      let p₀ : ℝ := p + (p + 2) ^ a + (p + 2) ^ 4 + 2
      let p₁ : ℝ := p₀ + (p₀ + ce) ^ ce + (p₀ + cr) ^ cr
      let p₂ : ℝ := p₁ + ((p₁ + 2) ^ 10 + 2) ^ 36 + ((p₁ + 2) ^ 10 + 2) ^ 18 + 2
      (p₂ + ce) ^ ce + (p₂ + cr) ^ cr ≤ (p + C) ^ C := by
  let B₀ : Polynomial ℕ := Polynomial.X + (Polynomial.X + 2) ^ a + (Polynomial.X + 2) ^ 4 + 2
  let B₁ : Polynomial ℕ := B₀ + (B₀ + Polynomial.C ce) ^ ce + (B₀ + Polynomial.C cr) ^ cr
  let B₂ : Polynomial ℕ := B₁ + ((B₁ + 2) ^ 10 + 2) ^ 36 + ((B₁ + 2) ^ 10 + 2) ^ 18 + 2
  let B : Polynomial ℕ := (B₂ + Polynomial.C ce) ^ ce + (B₂ + Polynomial.C cr) ^ cr
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [B, B₂, B₁, B₀, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.Separation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem eq_zero_of_integer_mul_of_abs_lt {x D : ℝ} (hD : 0 < D)
    (hgrid : ∃ z : ℤ, D * x = z) (hsmall : |x| < 1 / D) : x = 0 := by
  obtain ⟨z, hz⟩ := hgrid
  have hzsmall : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos hD]
    have h := (lt_div_iff₀ hD).mp hsmall
    nlinarith
  have hz0 : z = 0 := by
    have h : |z| < (1 : ℤ) := by exact_mod_cast hzsmall
    have hnonneg := abs_nonneg z
    have habs : |z| = 0 := by omega
    exact abs_eq_zero.mp habs
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hD.ne'

theorem separate_kernel {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] (ι → ℝ)) (a b : V) {D : ℝ} (hD : 0 < D)
    (hsum : Q (a + b) = 0)
    (hgrid : ∀ i, ∃ z : ℤ, D * Q b i = z)
    (hsmall : ∀ i, |Q a i| < 1 / D) : Q a = 0 ∧ Q b = 0 := by
  have hcoords : ∀ i, Q a i + Q b i = 0 := by
    intro i
    have h := congrFun hsum i
    simpa only [map_add, Pi.add_apply, Pi.zero_apply] using h
  have hb : Q b = 0 := by
    funext i
    apply eq_zero_of_integer_mul_of_abs_lt hD (hgrid i)
    have hneg : Q b i = -(Q a i) := by linarith [hcoords i]
    simpa only [hneg, abs_neg] using hsmall i
  refine ⟨?_, hb⟩
  funext i
  change Q a i = 0
  have hbi : Q b i = 0 := congrFun hb i
  linarith [hcoords i]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

def HasDenseAPCount (k N : ℕ) [NeZero N]
    (δ c : ℝ) : Prop :=
  ∀ A : Finset (ZMod N),
    δ ≤ mean (finsetIndicator A) →
      c ≤ cyclicAPCount k N (finsetIndicator A)

def HasWeightedAPCount (k N : ℕ) [NeZero N]
    (δ c : ℝ) : Prop :=
  ∀ g : ZMod N → ℝ,
    (∀ x, 0 ≤ g x) →
    (∀ x, g x ≤ 1) →
    δ ≤ mean g →
      c ≤ cyclicAPCount k N g

def HasUniformDenseAPCount (k : ℕ) (δ c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], HasDenseAPCount k N δ c

def HasUniformWeightedAPCount (k : ℕ) (δ c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], HasWeightedAPCount k N δ c

theorem weightedAPCount_of_denseAPCount
    {k N : ℕ} [NeZero N] {δ c : ℝ}
    (hδ0 : 0 ≤ δ)
    (hdense : HasDenseAPCount k N (δ / 2) c)
    {g : ZMod N → ℝ}
    (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1)
    (hmean : δ ≤ mean g) :
    (δ / 2) ^ k * c ≤ cyclicAPCount k N g := by
  let A : Finset (ZMod N) :=
    Finset.univ.filter fun x => δ / 2 ≤ g x
  have hpoint :
      ∀ x : ZMod N,
        g x ≤ δ / 2 + finsetIndicator A x := by
    intro x
    by_cases hx : x ∈ A
    · rw [finsetIndicator_of_mem hx]
      linarith [hg1 x]
    · rw [finsetIndicator_of_not_mem hx, add_zero]
      have hnot : ¬δ / 2 ≤ g x := by
        simpa [A] using hx
      exact le_of_lt (lt_of_not_ge hnot)
  have hmean_upper :=
    mean_mono (f := g)
      (g := fun x => δ / 2 + finsetIndicator A x) hpoint
  rw [mean_add, mean_const] at hmean_upper
  have hAmean : δ / 2 ≤ mean (finsetIndicator A) := by
    linarith
  have hsetCount := hdense A hAmean
  have hscaled_nonneg :
      ∀ x : ZMod N,
        0 ≤ δ / 2 * finsetIndicator A x := by
    intro x
    exact mul_nonneg (div_nonneg hδ0 (by norm_num))
      (by
        unfold finsetIndicator
        split <;> norm_num)
  have hscaled_le :
      ∀ x : ZMod N,
        δ / 2 * finsetIndicator A x ≤ g x := by
    intro x
    by_cases hx : x ∈ A
    · rw [finsetIndicator_of_mem hx, mul_one]
      simpa [A] using (Finset.mem_filter.mp hx).2
    · rw [finsetIndicator_of_not_mem hx, mul_zero]
      exact hg0 x
  have hcountMono :
      cyclicAPCount k N
          (fun x => δ / 2 * finsetIndicator A x) ≤
        cyclicAPCount k N g :=
    cyclicAPCount_mono (k := k) (N := N)
      hscaled_nonneg hscaled_le
  rw [cyclicAPCount_smul] at hcountMono
  calc
    (δ / 2) ^ k * c ≤
        (δ / 2) ^ k *
          cyclicAPCount k N (finsetIndicator A) :=
      mul_le_mul_of_nonneg_left hsetCount
        (pow_nonneg (div_nonneg hδ0 (by norm_num)) _)
    _ ≤ cyclicAPCount k N g := hcountMono

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace SimplexHypergraph

abbrev DeletionFamily {k : ℕ} (V : Fin k → Type*) :=
  (j : Fin k) → Finset (DeletedVector V j)

noncomputable def deleteEdges {k : ℕ} {V : Fin k → Type*}
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    SimplexHypergraph V := by
  classical
  exact
    { edge := fun j x => H.edge j x ∧ x ∉ deleted j }

@[simp]
theorem deleteEdges_edge {k : ℕ} {V : Fin k → Type*}
    (H : SimplexHypergraph V) (deleted : DeletionFamily V)
    (j : Fin k) (x : DeletedVector V j) :
    (H.deleteEdges deleted).edge j x ↔
      H.edge j x ∧ x ∉ deleted j := by
  classical
  simp [deleteEdges]

@[simp]
theorem mem_deleteEdges_simplexFinset {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V)
    (x : (i : Fin k) → V i) :
    x ∈ (H.deleteEdges deleted).simplexFinset ↔
      x ∈ H.simplexFinset ∧
        ∀ j, deleteCoordinate x j ∉ deleted j := by
  classical
  simp only [mem_simplexFinset, deleteEdges_edge, forall_and]

def IsSimplexFree {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] (H : SimplexHypergraph V) : Prop :=
  H.simplexFinset = ∅

theorem isSimplexFree_iff {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    H.IsSimplexFree ↔
      ∀ x, ∃ j, ¬H.edge j (deleteCoordinate x j) := by
  classical
  rw [IsSimplexFree, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_simplexFinset]
  push Not
  rfl

def emptyDeletion {k : ℕ} (V : Fin k → Type*) :
    DeletionFamily V :=
  fun _ => ∅

@[simp]
theorem mem_emptyDeletion {k : ℕ} {V : Fin k → Type*}
    (j : Fin k) (x : DeletedVector V j) :
    x ∉ emptyDeletion V j := by
  simp [emptyDeletion]

@[simp]
theorem deleteEdges_empty_simplexFinset {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    (H.deleteEdges (emptyDeletion V)).simplexFinset =
      H.simplexFinset := by
  classical
  ext x
  simp

theorem deleteEdges_simplexFinset_antitone {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V)
    {deleted₁ deleted₂ : DeletionFamily V}
    (hdel : ∀ j, deleted₁ j ⊆ deleted₂ j) :
    (H.deleteEdges deleted₂).simplexFinset ⊆
      (H.deleteEdges deleted₁).simplexFinset := by
  intro x hx
  rw [mem_deleteEdges_simplexFinset] at hx ⊢
  exact ⟨hx.1, fun j hj => hx.2 j (hdel j hj)⟩

theorem IsSimplexCover.mono {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {H : SimplexHypergraph V}
    {deleted₁ deleted₂ : DeletionFamily V}
    (hcover : H.IsSimplexCover deleted₁)
    (hdel : ∀ j, deleted₁ j ⊆ deleted₂ j) :
    H.IsSimplexCover deleted₂ := by
  intro x hx
  obtain ⟨j, hj⟩ := hcover x hx
  exact ⟨j, hdel j hj⟩

def IsEdgeDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) : Prop :=
  ∀ j, deleted j ⊆ H.edgeFinset j

noncomputable def trimDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    DeletionFamily V := by
  classical
  exact fun j => deleted j ∩ H.edgeFinset j

theorem trimDeletion_isEdgeDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    H.IsEdgeDeletion (H.trimDeletion deleted) := by
  classical
  intro j
  exact Finset.inter_subset_right

theorem trimDeletion_subset {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V)
    (j : Fin k) :
    H.trimDeletion deleted j ⊆ deleted j := by
  classical
  exact Finset.inter_subset_left

theorem IsSimplexCover.trim {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {H : SimplexHypergraph V} {deleted : DeletionFamily V}
    (hcover : H.IsSimplexCover deleted) :
    H.IsSimplexCover (H.trimDeletion deleted) := by
  classical
  intro x hx
  obtain ⟨j, hj⟩ := hcover x hx
  refine ⟨j, Finset.mem_inter.mpr ⟨hj, ?_⟩⟩
  exact H.mem_edgeFinset j (deleteCoordinate x j) |>.2
    ((H.mem_simplexFinset x).1 hx j)

theorem trimDeletion_simplexFinset {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    (H.deleteEdges (H.trimDeletion deleted)).simplexFinset =
      (H.deleteEdges deleted).simplexFinset := by
  classical
  ext x
  rw [mem_deleteEdges_simplexFinset,
    mem_deleteEdges_simplexFinset]
  constructor
  · rintro ⟨hx, havoid⟩
    refine ⟨hx, fun j hj => ?_⟩
    apply havoid j
    refine Finset.mem_inter.mpr ⟨hj, ?_⟩
    exact (H.mem_edgeFinset j (deleteCoordinate x j)).2
      ((H.mem_simplexFinset x).1 hx j)
  · rintro ⟨hx, havoid⟩
    exact ⟨hx, fun j hj => havoid j (Finset.mem_inter.mp hj).1⟩

noncomputable def fullEdgeDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) : DeletionFamily V :=
  H.edgeFinset

theorem fullEdgeDeletion_isEdgeDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    H.IsEdgeDeletion H.fullEdgeDeletion :=
  fun _ => Finset.Subset.rfl

theorem fullEdgeDeletion_isSimplexCover {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [Nonempty (Fin k)] (H : SimplexHypergraph V) :
    H.IsSimplexCover H.fullEdgeDeletion := by
  classical
  intro x hx
  let j : Fin k := Classical.choice inferInstance
  refine ⟨j, ?_⟩
  exact (H.mem_edgeFinset j (deleteCoordinate x j)).2
    ((H.mem_simplexFinset x).1 hx j)

noncomputable def projectedSimplexDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) : DeletionFamily V := by
  classical
  exact fun j =>
    H.simplexFinset.image (fun x => deleteCoordinate x j)

theorem projectedSimplexDeletion_isEdgeDeletion {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    H.IsEdgeDeletion H.projectedSimplexDeletion := by
  classical
  intro j e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact (H.mem_edgeFinset j (deleteCoordinate x j)).2
    ((H.mem_simplexFinset x).1 hx j)

theorem projectedSimplexDeletion_isSimplexCover {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [Nonempty (Fin k)] (H : SimplexHypergraph V) :
    H.IsSimplexCover H.projectedSimplexDeletion := by
  classical
  intro x hx
  let j : Fin k := Classical.choice inferInstance
  refine ⟨j, ?_⟩
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem card_projectedSimplexDeletion_le {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (j : Fin k) :
    (H.projectedSimplexDeletion j).card ≤
      H.simplexFinset.card := by
  classical
  exact Finset.card_image_le

def deletionCount {k : ℕ} {V : Fin k → Type*}
    (deleted : DeletionFamily V) : ℕ :=
  ∑ j, (deleted j).card

@[simp]
theorem deletionCount_empty {k : ℕ} (V : Fin k → Type*) :
    deletionCount (emptyDeletion V) = 0 := by
  simp [deletionCount, emptyDeletion]

theorem deletionCount_mono {k : ℕ} {V : Fin k → Type*}
    {deleted₁ deleted₂ : DeletionFamily V}
    (hdel : ∀ j, deleted₁ j ⊆ deleted₂ j) :
    deletionCount deleted₁ ≤ deletionCount deleted₂ := by
  apply Finset.sum_le_sum
  intro j _
  exact Finset.card_le_card (hdel j)

theorem deletionCount_le_of_card_le {k m : ℕ}
    {V : Fin k → Type*} (deleted : DeletionFamily V)
    (hcard : ∀ j, (deleted j).card ≤ m) :
    deletionCount deleted ≤ k * m := by
  calc
    deletionCount deleted ≤ ∑ _j : Fin k, m := by
      apply Finset.sum_le_sum
      intro j _
      exact hcard j
    _ = k * m := by
      simp

theorem deletionCount_trim_le {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    deletionCount (H.trimDeletion deleted) ≤
      deletionCount deleted :=
  deletionCount_mono (H.trimDeletion_subset deleted)

theorem deletionCount_projectedSimplexDeletion_le {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    deletionCount H.projectedSimplexDeletion ≤
      k * H.simplexFinset.card := by
  calc
    deletionCount H.projectedSimplexDeletion ≤
        ∑ _j : Fin k, H.simplexFinset.card := by
      apply Finset.sum_le_sum
      intro j _
      exact H.card_projectedSimplexDeletion_le j
    _ = k * H.simplexFinset.card := by
      simp

theorem exists_simplexCover_card_le_simplexFinset {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [Nonempty (Fin k)] (H : SimplexHypergraph V) :
    ∃ deleted : DeletionFamily V,
      H.IsSimplexCover deleted ∧
      H.IsEdgeDeletion deleted ∧
      (∀ j, (deleted j).card ≤ H.simplexFinset.card) ∧
      deletionCount deleted ≤ k * H.simplexFinset.card :=
  ⟨H.projectedSimplexDeletion,
    H.projectedSimplexDeletion_isSimplexCover,
    H.projectedSimplexDeletion_isEdgeDeletion,
    H.card_projectedSimplexDeletion_le,
    H.deletionCount_projectedSimplexDeletion_le⟩

def deletionCapacity {k : ℕ} (V : Fin k → Type*)
    [∀ i, Fintype (V i)] : ℕ :=
  ∑ j, Fintype.card (DeletedVector V j)

@[simp]
theorem card_deletedVector_fin (k n : ℕ) (j : Fin k) :
    Fintype.card
        (DeletedVector (fun _ : Fin k => Fin n) j) =
      n ^ (k - 1) := by
  simp [DeletedVector, Fintype.card_pi]

@[simp]
theorem deletionCapacity_fin (k n : ℕ) :
    deletionCapacity (fun _ : Fin k => Fin n) =
      k * n ^ (k - 1) := by
  simp [deletionCapacity]

theorem deletionCount_le_capacity {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) :
    deletionCount deleted ≤ deletionCapacity V := by
  apply Finset.sum_le_sum
  intro j _
  exact (deleted j).card_le_univ

noncomputable def colorDeletionDensity {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) (j : Fin k) : ℝ :=
  ((deleted j).card : ℝ) /
    Fintype.card (DeletedVector V j)

theorem colorDeletionDensity_nonneg {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) (j : Fin k) :
    0 ≤ colorDeletionDensity deleted j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem colorDeletionDensity_le_one {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) (j : Fin k) :
    colorDeletionDensity deleted j ≤ 1 := by
  apply div_le_one_of_le₀
  · exact_mod_cast (deleted j).card_le_univ
  · exact Nat.cast_nonneg _

@[simp]
theorem colorDeletionDensity_fin {k n : ℕ}
    (deleted :
      DeletionFamily (fun _ : Fin k => Fin n))
    (j : Fin k) :
    colorDeletionDensity deleted j =
      ((deleted j).card : ℝ) / (n ^ (k - 1) : ℕ) := by
  simp [colorDeletionDensity]

noncomputable def normalizedDeletionCost {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) : ℝ :=
  (deletionCount deleted : ℝ) / (deletionCapacity V : ℝ)

theorem normalizedDeletionCost_nonneg {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) :
    0 ≤ normalizedDeletionCost deleted := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalizedDeletionCost_le_one {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (deleted : DeletionFamily V) :
    normalizedDeletionCost deleted ≤ 1 := by
  apply div_le_one_of_le₀
  · exact_mod_cast deletionCount_le_capacity deleted
  · exact Nat.cast_nonneg _

theorem normalizedDeletionCost_mono {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {deleted₁ deleted₂ : DeletionFamily V}
    (hdel : ∀ j, deleted₁ j ⊆ deleted₂ j) :
    normalizedDeletionCost deleted₁ ≤
      normalizedDeletionCost deleted₂ := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast deletionCount_mono hdel
  · exact Nat.cast_nonneg _

theorem normalizedDeletionCost_trim_le {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) (deleted : DeletionFamily V) :
    normalizedDeletionCost (H.trimDeletion deleted) ≤
      normalizedDeletionCost deleted :=
  normalizedDeletionCost_mono (H.trimDeletion_subset deleted)

@[simp]
theorem normalizedDeletionCost_empty {k : ℕ}
    (V : Fin k → Type*) [∀ i, Fintype (V i)] :
    normalizedDeletionCost (emptyDeletion V) = 0 := by
  simp [normalizedDeletionCost]

theorem exists_minimum_simplexCover {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [Nonempty (Fin k)] (H : SimplexHypergraph V) :
    ∃ deleted : DeletionFamily V,
      H.IsSimplexCover deleted ∧
      H.IsEdgeDeletion deleted ∧
      ∀ other : DeletionFamily V,
        H.IsSimplexCover other →
          deletionCount deleted ≤ deletionCount other := by
  classical
  let covers : Finset (DeletionFamily V) :=
    Finset.univ.filter H.IsSimplexCover
  have covers_nonempty : covers.Nonempty := by
    refine ⟨H.fullEdgeDeletion, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, H.fullEdgeDeletion_isSimplexCover⟩
  obtain ⟨deleted, hdeleted, hminimal⟩ :=
    Finset.exists_min_image covers deletionCount covers_nonempty
  have hcover : H.IsSimplexCover deleted :=
    (Finset.mem_filter.mp hdeleted).2
  refine
    ⟨H.trimDeletion deleted, hcover.trim,
      H.trimDeletion_isEdgeDeletion deleted, ?_⟩
  intro other hother
  calc
    deletionCount (H.trimDeletion deleted) ≤
        deletionCount deleted :=
      H.deletionCount_trim_le deleted
    _ ≤ deletionCount other := by
      apply hminimal other
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hother⟩

theorem exists_minimum_normalized_simplexCover {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [Nonempty (Fin k)] (H : SimplexHypergraph V) :
    ∃ deleted : DeletionFamily V,
      H.IsSimplexCover deleted ∧
      H.IsEdgeDeletion deleted ∧
      ∀ other : DeletionFamily V,
        H.IsSimplexCover other →
          normalizedDeletionCost deleted ≤
            normalizedDeletionCost other := by
  obtain ⟨deleted, hcover, hedge, hminimal⟩ :=
    H.exists_minimum_simplexCover
  refine ⟨deleted, hcover, hedge, ?_⟩
  intro other hother
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hminimal other hother
  · exact Nat.cast_nonneg _

end SimplexHypergraph

def NoSimplexAfterDeleting {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V)
    (deleted : SimplexHypergraph.DeletionFamily V) : Prop :=
  (H.deleteEdges deleted).IsSimplexFree

theorem isSimplexCover_iff_noSimplexAfterDeleting {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V)
    (deleted : SimplexHypergraph.DeletionFamily V) :
    H.IsSimplexCover deleted ↔
      NoSimplexAfterDeleting H deleted := by
  classical
  constructor
  · intro hcover
    rw [NoSimplexAfterDeleting,
      SimplexHypergraph.IsSimplexFree,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [SimplexHypergraph.mem_deleteEdges_simplexFinset] at hx
    obtain ⟨j, hj⟩ := hcover x hx.1
    exact hx.2 j hj
  · intro hfree x hx
    by_contra h
    push Not at h
    have hsurvives :
        x ∈ (H.deleteEdges deleted).simplexFinset :=
      (H.mem_deleteEdges_simplexFinset deleted x).2 ⟨hx, h⟩
    rw [NoSimplexAfterDeleting,
      SimplexHypergraph.IsSimplexFree] at hfree
    rw [hfree] at hsurvives
    simp at hsurvives

theorem NoSimplexAfterDeleting.mono {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {H : SimplexHypergraph V}
    {deleted₁ deleted₂ : SimplexHypergraph.DeletionFamily V}
    (hfree : NoSimplexAfterDeleting H deleted₁)
    (hdel : ∀ j, deleted₁ j ⊆ deleted₂ j) :
    NoSimplexAfterDeleting H deleted₂ := by
  apply (isSimplexCover_iff_noSimplexAfterDeleting H deleted₂).1
  apply SimplexHypergraph.IsSimplexCover.mono
    ((isSimplexCover_iff_noSimplexAfterDeleting
      H deleted₁).2 hfree)
  exact hdel

theorem emptyDeletion_isSimplexCover_iff {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : SimplexHypergraph V) :
    H.IsSimplexCover (SimplexHypergraph.emptyDeletion V) ↔
      H.IsSimplexFree := by
  rw [isSimplexCover_iff_noSimplexAfterDeleting,
    NoSimplexAfterDeleting,
    SimplexHypergraph.IsSimplexFree,
    SimplexHypergraph.deleteEdges_empty_simplexFinset]
  rfl

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def apSetHypergraph (k N : ℕ) (A : Finset (ZMod N)) :
    SimplexHypergraph (fun _ : Fin k => ZMod N) where
  edge j x := apSimplexForm k N j x ∈ A

@[simp]
theorem apSetHypergraph_edge
    (k N : ℕ) (A : Finset (ZMod N))
    (j : Fin k)
    (x : DeletedVector (fun _ : Fin k => ZMod N) j) :
    (apSetHypergraph k N A).edge j x ↔
      apSimplexForm k N j x ∈ A :=
  Iff.rfl

@[simp]
theorem apSetHypergraph_toWeighted_edgeWeight
    (k N : ℕ) (A : Finset (ZMod N))
    (j : Fin k)
    (x : DeletedVector (fun _ : Fin k => ZMod N) j) :
    (apSetHypergraph k N A).toWeighted.edgeWeight j x =
      finsetIndicator A (apSimplexForm k N j x) := by
  classical
  by_cases hx : apSimplexForm k N j x ∈ A
  · rw [SimplexHypergraph.toWeighted_edgeWeight_of_edge]
    · exact (finsetIndicator_of_mem hx).symm
    · exact hx
  · rw [SimplexHypergraph.toWeighted_edgeWeight_of_not_edge]
    · exact (finsetIndicator_of_not_mem hx).symm
    · exact hx

theorem apSetHypergraph_simplexCount_eq_cyclicAPCount
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N)) :
    (apSetHypergraph (r + 2) N A).toWeighted.simplexCount =
      cyclicAPCount (r + 2) N (finsetIndicator A) := by
  rw [← apSimplexSystem_simplexCount_eq_cyclicAPCount
    r N (finsetIndicator A)]
  simp only [WeightedSimplexSystem.simplexCount]
  apply congrArg mean
  funext x
  apply Finset.prod_congr rfl
  intro j _
  exact apSetHypergraph_toWeighted_edgeWeight
    (r + 2) N A j (deleteCoordinate x j)

abbrev DiagonalAPParameter
    (r N : ℕ) (A : Finset (ZMod N)) :=
  ↥A × (Fin r → ZMod N)

def diagonalAPSimplex
    (r N : ℕ) (A : Finset (ZMod N))
    (p : DiagonalAPParameter r N A) :
    Fin (r + 2) → ZMod N :=
  simplexCoordinatesOfAP r N p.1.1 0 p.2

@[simp]
theorem simplexCoordinateSum_diagonalAPSimplex
    (r N : ℕ) (A : Finset (ZMod N))
    (p : DiagonalAPParameter r N A) :
    simplexCoordinateSum (r + 2) N
      (diagonalAPSimplex r N A p) = 0 := by
  simp [diagonalAPSimplex]

@[simp]
theorem simplexCoordinateMoment_diagonalAPSimplex
    (r N : ℕ) (A : Finset (ZMod N))
    (p : DiagonalAPParameter r N A) :
    simplexCoordinateMoment (r + 2) N
      (diagonalAPSimplex r N A p) = p.1.1 := by
  simp [diagonalAPSimplex]

@[simp]
theorem apSimplexForm_diagonalAPSimplex
    (r N : ℕ) (A : Finset (ZMod N))
    (p : DiagonalAPParameter r N A)
    (j : Fin (r + 2)) :
    apSimplexForm (r + 2) N j
        (deleteCoordinate (diagonalAPSimplex r N A p) j) =
      p.1.1 := by
  rw [apSimplexForm_deleteCoordinate,
    simplexCoordinateMoment_diagonalAPSimplex,
    simplexCoordinateSum_diagonalAPSimplex]
  simp

theorem diagonalAPSimplex_mem_simplexFinset
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (p : DiagonalAPParameter r N A) :
    diagonalAPSimplex r N A p ∈
      (apSetHypergraph (r + 2) N A).simplexFinset := by
  let : ∀ _ : Fin (r + 2), Fintype (ZMod N) :=
    fun _ => inferInstance
  rw [SimplexHypergraph.mem_simplexFinset]
  intro j
  rw [apSetHypergraph_edge,
    apSimplexForm_diagonalAPSimplex]
  exact p.1.2

theorem diagonalAPSimplex_injective
    (r N : ℕ) (A : Finset (ZMod N)) :
    Function.Injective (diagonalAPSimplex r N A) := by
  intro p q hpq
  apply Prod.ext
  · apply Subtype.ext
    have hmoment :=
      congrArg
        (simplexCoordinateMoment (r + 2) N) hpq
    simpa using hmoment
  · funext i
    exact congrFun hpq i.succ.succ

noncomputable def deletedVectorToFinTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    Fin n → G :=
  fun t => x (finSuccAboveEquiv j t)

@[simp]
theorem deletedVectorToFinTuple_deleteCoordinate
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : Fin (n + 1) → G) (t : Fin n) :
    deletedVectorToFinTuple j (deleteCoordinate x j) t =
      x (j.succAbove t) :=
  rfl

theorem eq_of_deletedVectorToFinTuple_eq_of_sum_eq
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {x y : Fin (n + 1) → G}
    {j l : Fin (n + 1)}
    (hjl : j = l)
    (hdeleted :
      deletedVectorToFinTuple j (deleteCoordinate x j) =
        deletedVectorToFinTuple l (deleteCoordinate y l))
    (hsum : (∑ i, x i) = ∑ i, y i) :
    x = y := by
  subst l
  have hother :
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          x i =
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          y i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hij
    subst i
    exact congrFun hdeleted t
  have hj : x j = y j := by
    apply add_left_cancel
      (a :=
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          x i)
    calc
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          x i) + x j =
          ∑ i, x i :=
        Finset.sum_erase_add _ _ (Finset.mem_univ j)
      _ = ∑ i, y i := hsum
      _ =
          (∑ i ∈
              (Finset.univ : Finset (Fin (n + 1))).erase j,
              y i) + y j :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
      _ =
          (∑ i ∈
              (Finset.univ : Finset (Fin (n + 1))).erase j,
              x i) + y j := by
        rw [hother]
  funext i
  by_cases hij : i = j
  · simpa [hij] using hj
  · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hij
    subst i
    exact congrFun hdeleted t

namespace SimplexHypergraph

noncomputable def deletionSlotFinset
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (deleted :
      DeletionFamily (fun _ : Fin (n + 1) => G)) :
    Finset (Fin (n + 1) × (Fin n → G)) := by
  classical
  exact Finset.univ.biUnion fun j =>
    (deleted j).image fun x =>
      (j, deletedVectorToFinTuple j x)

theorem mem_deletionSlotFinset
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (deleted :
      DeletionFamily (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j)
    (hx : x ∈ deleted j) :
    (j, deletedVectorToFinTuple j x) ∈
      deletionSlotFinset deleted := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ j, ?_⟩
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem card_deletionSlotFinset_le_deletionCount
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (deleted :
      DeletionFamily (fun _ : Fin (n + 1) => G)) :
    (deletionSlotFinset deleted).card ≤
      deletionCount deleted := by
  classical
  calc
    (deletionSlotFinset deleted).card ≤
        ∑ j : Fin (n + 1),
          ((deleted j).image fun x =>
            (j, deletedVectorToFinTuple j x)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ j : Fin (n + 1), (deleted j).card := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le
    _ = deletionCount deleted := rfl

end SimplexHypergraph

noncomputable def diagonalCoverColor
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted)
    (p : DiagonalAPParameter r N A) :
    Fin (r + 2) :=
  Classical.choose
    (hcover (diagonalAPSimplex r N A p)
      (diagonalAPSimplex_mem_simplexFinset r N A p))

@[simp]
theorem diagonalCoverColor_mem
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted)
    (p : DiagonalAPParameter r N A) :
    deleteCoordinate (diagonalAPSimplex r N A p)
        (diagonalCoverColor r N A deleted hcover p) ∈
      deleted (diagonalCoverColor r N A deleted hcover p) :=
  Classical.choose_spec
    (hcover (diagonalAPSimplex r N A p)
      (diagonalAPSimplex_mem_simplexFinset r N A p))

noncomputable def diagonalCoveredSlot
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted)
    (p : DiagonalAPParameter r N A) :
    Fin (r + 2) × (Fin (r + 1) → ZMod N) :=
  let j := diagonalCoverColor r N A deleted hcover p
  (j, deletedVectorToFinTuple j
    (deleteCoordinate (diagonalAPSimplex r N A p) j))

theorem diagonalCoveredSlot_mem_deletionSlotFinset
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted)
    (p : DiagonalAPParameter r N A) :
    diagonalCoveredSlot r N A deleted hcover p ∈
      SimplexHypergraph.deletionSlotFinset deleted := by
  classical
  exact SimplexHypergraph.mem_deletionSlotFinset deleted
    (diagonalCoverColor r N A deleted hcover p)
    (deleteCoordinate (diagonalAPSimplex r N A p)
      (diagonalCoverColor r N A deleted hcover p))
    (diagonalCoverColor_mem r N A deleted hcover p)

theorem diagonalCoveredSlot_injective
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted) :
    Function.Injective
      (diagonalCoveredSlot r N A deleted hcover) := by
  intro p q hpq
  apply diagonalAPSimplex_injective r N A
  apply eq_of_deletedVectorToFinTuple_eq_of_sum_eq
  · exact congrArg Prod.fst hpq
  · exact congrArg Prod.snd hpq
  · change
      simplexCoordinateSum (r + 2) N
          (diagonalAPSimplex r N A p) =
        simplexCoordinateSum (r + 2) N
          (diagonalAPSimplex r N A q)
    simp

@[simp]
theorem card_diagonalAPParameter
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N)) :
    Fintype.card (DiagonalAPParameter r N A) =
      A.card * N ^ r := by
  simp [DiagonalAPParameter, ZMod.card]

theorem card_diagonalAPParameter_le_deletionCount
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted) :
    Fintype.card (DiagonalAPParameter r N A) ≤
      SimplexHypergraph.deletionCount deleted := by
  classical
  let f := diagonalCoveredSlot r N A deleted hcover
  calc
    Fintype.card (DiagonalAPParameter r N A) =
        (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _
        (diagonalCoveredSlot_injective r N A deleted hcover)]
      simp
    _ ≤
        (SimplexHypergraph.deletionSlotFinset deleted).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨p, _hp, rfl⟩ := Finset.mem_image.mp hy
      exact diagonalCoveredSlot_mem_deletionSlotFinset
        r N A deleted hcover p
    _ ≤ SimplexHypergraph.deletionCount deleted :=
      SimplexHypergraph.card_deletionSlotFinset_le_deletionCount
        deleted

@[simp]
theorem deletionCapacity_zmod
    (r N : ℕ) [NeZero N] :
    SimplexHypergraph.deletionCapacity
        (fun _ : Fin (r + 2) => ZMod N) =
      (r + 2) * N ^ (r + 1) := by
  simp [SimplexHypergraph.deletionCapacity, DeletedVector,
    Fintype.card_pi, ZMod.card]

theorem mean_finsetIndicator_div_le_normalizedDeletionCost
    (r N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (deleted :
      SimplexHypergraph.DeletionFamily
        (fun _ : Fin (r + 2) => ZMod N))
    (hcover :
      (apSetHypergraph (r + 2) N A).IsSimplexCover deleted) :
    mean (finsetIndicator A) / (r + 2 : ℝ) ≤
      SimplexHypergraph.normalizedDeletionCost deleted := by
  have hcount :
      A.card * N ^ r ≤
        SimplexHypergraph.deletionCount deleted := by
    simpa using
      card_diagonalAPParameter_le_deletionCount
        r N A deleted hcover
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne N)
  rw [mean_finsetIndicator, ZMod.card,
    SimplexHypergraph.normalizedDeletionCost,
    deletionCapacity_zmod]
  calc
    (A.card : ℝ) / (N : ℝ) / (r + 2 : ℝ) =
        ((A.card * N ^ r : ℕ) : ℝ) /
          (((r + 2) * N ^ (r + 1) : ℕ) : ℝ) := by
      norm_num [Nat.cast_mul, Nat.cast_pow]
      field_simp
      ring
    _ ≤
        (SimplexHypergraph.deletionCount deleted : ℝ) /
          (((r + 2) * N ^ (r + 1) : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hcount
      · positivity

def HasUniformCyclicPartiteSimplexRemoval (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N],
        ∀ H :
            SimplexHypergraph (fun _ : Fin k => ZMod N),
          H.toWeighted.simplexCount < c →
            ∃ deleted :
                SimplexHypergraph.DeletionFamily
                  (fun _ : Fin k => ZMod N),
              H.IsSimplexCover deleted ∧
                SimplexHypergraph.normalizedDeletionCost
                    deleted ≤ ε

theorem exists_uniformDenseAPCount_of_simplexRemoval
    (r : ℕ)
    (hrem :
      HasUniformCyclicPartiteSimplexRemoval (r + 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformDenseAPCount (r + 2) δ c := by
  let ε : ℝ := (δ / (r + 2 : ℝ)) / 2
  have hk : 0 < (r + 2 : ℝ) := by positivity
  have hbase : 0 < δ / (r + 2 : ℝ) :=
    div_pos hδ hk
  have hε : 0 < ε := by
    exact div_pos hbase (by norm_num)
  obtain ⟨c, hc, hremove⟩ := hrem ε hε
  refine ⟨c, hc, ?_⟩
  intro N inst A hA
  by_contra hcount
  have hcount_lt :
      cyclicAPCount (r + 2) N (finsetIndicator A) < c :=
    lt_of_not_ge hcount
  have hsimplex_lt :
      (apSetHypergraph (r + 2) N A).toWeighted.simplexCount <
        c := by
    simpa [apSetHypergraph_simplexCount_eq_cyclicAPCount]
      using hcount_lt
  obtain ⟨deleted, hcover, hcost⟩ :=
    hremove N (apSetHypergraph (r + 2) N A) hsimplex_lt
  have hlower :
      mean (finsetIndicator A) / (r + 2 : ℝ) ≤
        SimplexHypergraph.normalizedDeletionCost deleted :=
    mean_finsetIndicator_div_le_normalizedDeletionCost
      r N A deleted hcover
  have hdensity :
      δ / (r + 2 : ℝ) ≤
        mean (finsetIndicator A) / (r + 2 : ℝ) :=
    div_le_div_of_nonneg_right hA hk.le
  have hε_lt : ε < δ / (r + 2 : ℝ) := by
    dsimp [ε]
    linarith
  linarith

theorem exists_uniformWeightedAPCount_of_simplexRemoval
    (r : ℕ)
    (hrem :
      HasUniformCyclicPartiteSimplexRemoval (r + 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformWeightedAPCount (r + 2) δ c := by
  obtain ⟨c₀, hc₀, hdense⟩ :=
    exists_uniformDenseAPCount_of_simplexRemoval
      r hrem (half_pos hδ)
  refine ⟨(δ / 2) ^ (r + 2) * c₀, ?_, ?_⟩
  · exact mul_pos (pow_pos (half_pos hδ) _) hc₀
  · intro N inst g hg0 hg1 hmean
    exact weightedAPCount_of_denseAPCount
      hδ.le (hdense N) hg0 hg1 hmean

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def orderedFacet {n : ℕ} (j : Fin (n + 1)) :
    OrderedFace (n + 1) n :=
  Fin.succAboveOrderEmb j

noncomputable def orderedFacetEquiv (n : ℕ) :
    Fin (n + 1) ≃ OrderedFace (n + 1) n :=
  (Set.powersetCard.ofSingleton :
      Fin (n + 1) ≃ Set.powersetCard (Fin (n + 1)) 1) |>.trans
    ((Set.powersetCard.compl (m := n) (n := 1) (by simp) :
        Set.powersetCard (Fin (n + 1)) 1 ≃
          Set.powersetCard (Fin (n + 1)) n) |>.trans
      (Set.powersetCard.ofFinEmbEquiv :
        OrderedFace (n + 1) n ≃
          Set.powersetCard (Fin (n + 1)) n).symm)

@[simp]
theorem orderedFacetEquiv_apply
    {n : ℕ} (j : Fin (n + 1)) :
    orderedFacetEquiv n j = orderedFacet j := by
  apply OrderEmbedding.range_inj_of_wellFoundedLT.mp
  change
    Set.range ((orderedFacetEquiv n) j) =
      Set.range (Fin.succAboveOrderEmb j)
  rw [Fin.range_succAboveOrderEmb]
  ext i
  simp only [orderedFacetEquiv, Equiv.trans_apply]
  rw [
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  rw [Set.powersetCard.mem_compl]
  change
    i ∉ ({j} : Finset (Fin (n + 1))) ↔
      i ∈ ({j} : Set (Fin (n + 1)))ᶜ
  simp

@[simp]
theorem deletedVectorToFinTuple_finTupleToDeletedVector
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (y : Fin n → G) :
    deletedVectorToFinTuple j
        (finTupleToDeletedVector j y) = y := by
  funext t
  simp [deletedVectorToFinTuple]

@[simp]
theorem finTupleToDeletedVector_deletedVectorToFinTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    finTupleToDeletedVector j
        (deletedVectorToFinTuple j x) = x := by
  funext i
  change
    x (finSuccAboveEquiv j
        ((finSuccAboveEquiv j).symm i)) = x i
  rw [(finSuccAboveEquiv j).apply_symm_apply]

noncomputable def deletedVectorFinTupleEquiv
    {G : Type*} {n : ℕ} (j : Fin (n + 1)) :
    DeletedVector (fun _ : Fin (n + 1) => G) j ≃
      (Fin n → G) where
  toFun := deletedVectorToFinTuple j
  invFun := finTupleToDeletedVector j
  left_inv := finTupleToDeletedVector_deletedVectorToFinTuple j
  right_inv := deletedVectorToFinTuple_finTupleToDeletedVector j

@[simp]
theorem deletedVectorToFinTuple_deleteCoordinate_eq_orderedFaceTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : Fin (n + 1) → G) :
    deletedVectorToFinTuple j (deleteCoordinate x j) =
      orderedFaceTuple (orderedFacet j) x := by
  rfl

@[simp]
theorem finTupleToDeletedVector_orderedFaceTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : Fin (n + 1) → G) :
    finTupleToDeletedVector j
        (orderedFaceTuple (orderedFacet j) x) =
      deleteCoordinate x j := by
  rw [←
    finTupleToDeletedVector_deletedVectorToFinTuple j
      (deleteCoordinate x j)]
  congr

noncomputable def SimplexHypergraph.toOrderedPattern
    {G : Type*} {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G)) :
    OrderedPattern G (n + 1) n where
  edge e y :=
    let j := (orderedFacetEquiv n).symm e
    H.edge j (finTupleToDeletedVector j y)

@[simp]
theorem SimplexHypergraph.toOrderedPattern_edge_orderedFacet
    {G : Type*} {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) (y : Fin n → G) :
    H.toOrderedPattern.edge (orderedFacet j) y ↔
      H.edge j (finTupleToDeletedVector j y) := by
  change
    H.edge ((orderedFacetEquiv n).symm (orderedFacet j))
        (finTupleToDeletedVector
          ((orderedFacetEquiv n).symm (orderedFacet j)) y) ↔
      H.edge j (finTupleToDeletedVector j y)
  have hj :
      (orderedFacetEquiv n).symm (orderedFacet j) = j := by
    rw [← orderedFacetEquiv_apply]
    exact (orderedFacetEquiv n).symm_apply_apply j
  rw [hj]

theorem SimplexHypergraph.toOrderedPattern_isOccurrence_iff
    {G : Type*} {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G))
    (x : Fin (n + 1) → G) :
    H.toOrderedPattern.IsOccurrence x ↔
      ∀ j, H.edge j (deleteCoordinate x j) := by
  constructor
  · intro hx j
    have hj := hx (orderedFacet j)
    rw [H.toOrderedPattern_edge_orderedFacet] at hj
    simpa using hj
  · intro hx e
    let j := (orderedFacetEquiv n).symm e
    have he : orderedFacet j = e := by
      rw [← orderedFacetEquiv_apply]
      exact (orderedFacetEquiv n).apply_symm_apply e
    rw [← he]
    rw [H.toOrderedPattern_edge_orderedFacet]
    simpa using hx j

theorem SimplexHypergraph.toOrderedPattern_occurrenceFinset
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G)) :
    H.toOrderedPattern.occurrenceFinset =
      H.simplexFinset := by
  ext x
  rw [OrderedPattern.mem_occurrenceFinset,
    SimplexHypergraph.mem_simplexFinset,
    H.toOrderedPattern_isOccurrence_iff]

theorem SimplexHypergraph.toOrderedPattern_patternCount
    {G : Type*} [Fintype G] [Nonempty G]
    {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G)) :
    H.toOrderedPattern.toWeighted.patternCount =
      H.toWeighted.simplexCount := by
  classical
  rw [OrderedPattern.toWeighted_patternCount_eq,
    SimplexHypergraph.toWeighted_simplexCount_eq_card_div,
    H.toOrderedPattern_occurrenceFinset]

noncomputable def orderedDeletionToSimplex
    {G : Type*} [DecidableEq G] {n : ℕ}
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n) :
    SimplexHypergraph.DeletionFamily
      (fun _ : Fin (n + 1) => G) := by
  classical
  exact fun j =>
    (D (orderedFacet j)).image
      (finTupleToDeletedVector j)

@[simp]
theorem mem_orderedDeletionToSimplex_iff
    {G : Type*} [DecidableEq G] {n : ℕ}
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n)
    (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    x ∈ orderedDeletionToSimplex D j ↔
      deletedVectorToFinTuple j x ∈ D (orderedFacet j) := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [← hyx]
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr
      ⟨deletedVectorToFinTuple j x, hx,
        finTupleToDeletedVector_deletedVectorToFinTuple j x⟩

@[simp]
theorem card_orderedDeletionToSimplex
    {G : Type*} [DecidableEq G] {n : ℕ}
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n)
    (j : Fin (n + 1)) :
    (orderedDeletionToSimplex D j).card =
      (D (orderedFacet j)).card := by
  classical
  rw [orderedDeletionToSimplex,
    Finset.card_image_of_injective _]
  intro y z hyz
  have htuple :=
    congrArg (deletedVectorToFinTuple j) hyz
  simpa using htuple

theorem SimplexHypergraph.isSimplexCover_orderedDeletionToSimplex
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph (fun _ : Fin (n + 1) => G))
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n)
    (hcover : H.toOrderedPattern.IsCover D) :
    H.IsSimplexCover (orderedDeletionToSimplex D) := by
  intro x hx
  have hxOrdered :
      x ∈ H.toOrderedPattern.occurrenceFinset := by
    rw [H.toOrderedPattern_occurrenceFinset]
    exact hx
  obtain ⟨e, he⟩ := hcover x hxOrdered
  let j := (orderedFacetEquiv n).symm e
  have heq : orderedFacet j = e := by
    rw [← orderedFacetEquiv_apply]
    exact (orderedFacetEquiv n).apply_symm_apply e
  refine ⟨j, (mem_orderedDeletionToSimplex_iff D j _).2 ?_⟩
  rw [
    deletedVectorToFinTuple_deleteCoordinate_eq_orderedFaceTuple,
    heq]
  exact he

theorem colorDeletionDensity_orderedDeletionToSimplex
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n)
    (j : Fin (n + 1)) :
    SimplexHypergraph.colorDeletionDensity
        (orderedDeletionToSimplex D) j =
      OrderedPattern.faceDeletionDensity
        D (orderedFacet j) := by
  rw [SimplexHypergraph.colorDeletionDensity,
    OrderedPattern.faceDeletionDensity,
    card_orderedDeletionToSimplex]
  have hcard :
      Fintype.card
          (DeletedVector
            (fun _ : Fin (n + 1) => G) j) =
        Fintype.card (Fin n → G) :=
    Fintype.card_congr (deletedVectorFinTupleEquiv j)
  rw [hcard]

theorem normalizedDeletionCost_orderedDeletionToSimplex_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (D : OrderedPattern.DeletionFamily
      (G := G) (n + 1) n)
    {ε : ℝ}
    (hD :
      ∀ e, OrderedPattern.faceDeletionDensity D e ≤ ε) :
    SimplexHypergraph.normalizedDeletionCost
        (orderedDeletionToSimplex D) ≤ ε := by
  let M : ℕ := Fintype.card (Fin n → G)
  have hM : 0 < M := Fintype.card_pos
  have hface (j : Fin (n + 1)) :
      Fintype.card
          (DeletedVector
            (fun _ : Fin (n + 1) => G) j) = M := by
    exact Fintype.card_congr (deletedVectorFinTupleEquiv j)
  have hcard (j : Fin (n + 1)) :
      ((orderedDeletionToSimplex D j).card : ℝ) ≤
        ε * M := by
    have hdensity :=
      colorDeletionDensity_orderedDeletionToSimplex D j
    have hbound := hD (orderedFacet j)
    rw [← hdensity] at hbound
    rw [SimplexHypergraph.colorDeletionDensity,
      hface] at hbound
    have hMR : (0 : ℝ) < M := by
      exact_mod_cast hM
    exact (div_le_iff₀ hMR).mp hbound
  have hcount :
      (SimplexHypergraph.deletionCount
          (orderedDeletionToSimplex D) : ℝ) ≤
        (n + 1 : ℝ) * (ε * M) := by
    calc
      (SimplexHypergraph.deletionCount
          (orderedDeletionToSimplex D) : ℝ) =
          ∑ j : Fin (n + 1),
            ((orderedDeletionToSimplex D j).card : ℝ) := by
        simp [SimplexHypergraph.deletionCount]
      _ ≤ ∑ _j : Fin (n + 1), ε * M :=
        Finset.sum_le_sum fun j _ => hcard j
      _ = (n + 1 : ℝ) * (ε * M) := by
        simp
  have hcapacity :
      SimplexHypergraph.deletionCapacity
          (fun _ : Fin (n + 1) => G) =
        (n + 1) * M := by
    unfold SimplexHypergraph.deletionCapacity
    simp_rw [hface]
    simp
  rw [SimplexHypergraph.normalizedDeletionCost,
    hcapacity]
  have hdenom :
      (0 : ℝ) < ((n + 1) * M : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) hM
  apply (div_le_iff₀ hdenom).2
  calc
    (SimplexHypergraph.deletionCount
        (orderedDeletionToSimplex D) : ℝ) ≤
        (n + 1 : ℝ) * (ε * M) := hcount
    _ = ε * (((n + 1) * M : ℕ) : ℝ) := by
      push_cast
      ring

theorem hasUniformCyclicPartiteSimplexRemoval_of_ordered
    (n : ℕ)
    (hordered :
      HasUniformOrderedPatternRemoval (n + 1) n) :
    HasUniformCyclicPartiteSimplexRemoval (n + 1) := by
  intro ε hε
  obtain ⟨c, hc, hremove⟩ := hordered ε hε
  refine ⟨c, hc, ?_⟩
  intro N inst H hcount
  have horderedCount :
      H.toOrderedPattern.toWeighted.patternCount < c := by
    rw [H.toOrderedPattern_patternCount]
    exact hcount
  obtain ⟨D, hcover, hD⟩ :=
    hremove (ZMod N) H.toOrderedPattern horderedCount
  exact
    ⟨orderedDeletionToSimplex D,
      H.isSimplexCover_orderedDeletionToSimplex D hcover,
      normalizedDeletionCost_orderedDeletionToSimplex_le D hD⟩

theorem hasUniformCyclicPartiteSimplexRemoval_add_two_of_ordered
    (r : ℕ)
    (hordered :
      HasUniformOrderedPatternRemoval (r + 2) (r + 1)) :
    HasUniformCyclicPartiteSimplexRemoval (r + 2) := by
  simpa [Nat.add_assoc] using
    (hasUniformCyclicPartiteSimplexRemoval_of_ordered
      (r + 1) (by simpa [Nat.add_assoc] using hordered))

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

theorem exists_uniformDenseAPCount_of_orderedRemoval
    (r : ℕ)
    (hordered :
      HasUniformOrderedPatternRemoval (r + 2) (r + 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformDenseAPCount (r + 2) δ c :=
  exists_uniformDenseAPCount_of_simplexRemoval r
    (hasUniformCyclicPartiteSimplexRemoval_add_two_of_ordered
      r hordered)
    hδ

theorem exists_uniformWeightedAPCount_of_orderedRemoval
    (r : ℕ)
    (hordered :
      HasUniformOrderedPatternRemoval (r + 2) (r + 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformWeightedAPCount (r + 2) δ c :=
  exists_uniformWeightedAPCount_of_simplexRemoval r
    (hasUniformCyclicPartiteSimplexRemoval_add_two_of_ordered
      r hordered)
    hδ

theorem exists_uniformDenseAPCount_of_orderedRemoval_of_two_le
    (k : ℕ) (hk : 2 ≤ k)
    (hordered :
      HasUniformOrderedPatternRemoval k (k - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformDenseAPCount k δ c := by
  have hcolors : k - 2 + 2 = k := by
    omega
  have hrank : k - 2 + 1 = k - 1 := by
    omega
  have hordered' :
      HasUniformOrderedPatternRemoval
        (k - 2 + 2) (k - 2 + 1) := by
    simpa only [hcolors, hrank] using hordered
  simpa only [hcolors] using
    (exists_uniformDenseAPCount_of_orderedRemoval
      (k - 2) hordered' hδ)

theorem exists_uniformWeightedAPCount_of_orderedRemoval_of_two_le
    (k : ℕ) (hk : 2 ≤ k)
    (hordered :
      HasUniformOrderedPatternRemoval k (k - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      HasUniformWeightedAPCount k δ c := by
  have hcolors : k - 2 + 2 = k := by
    omega
  have hrank : k - 2 + 1 = k - 1 := by
    omega
  have hordered' :
      HasUniformOrderedPatternRemoval
        (k - 2 + 2) (k - 2 + 1) := by
    simpa only [hcolors, hrank] using hordered
  simpa only [hcolors] using
    (exists_uniformWeightedAPCount_of_orderedRemoval
      (k - 2) hordered' hδ)

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedCounting
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def EdgeWeightsInUnitInterval {k : ℕ} {V : Fin k → Type*}
    (H : WeightedSimplexSystem V) : Prop :=
  ∀ j x, 0 ≤ H.edgeWeight j x ∧ H.edgeWeight j x ≤ 1

def EdgeSupDistanceLe {k : ℕ} {V : Fin k → Type*}
    (H G : WeightedSimplexSystem V) (ε : ℝ) : Prop :=
  ∀ j x, |H.edgeWeight j x - G.edgeWeight j x| ≤ ε

theorem abs_prod_sub_prod_le_card_mul
    {ι : Type*}
    (s : Finset ι) (f g : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i)
    (hg1 : ∀ i ∈ s, g i ≤ 1)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ ε) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      (s.card : ℝ) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
      have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a s)
      have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a s)
      have hdiffa :
          |f a - g a| ≤ ε :=
        hfg a (Finset.mem_insert_self a s)
      have hfprod0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      have hfprod1 : (∏ i ∈ s, f i) ≤ 1 :=
        Finset.prod_le_one₀
          (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
      have hgprod0 : 0 ≤ ∏ i ∈ s, g i :=
        Finset.prod_nonneg fun i hi => hg0 i (Finset.mem_insert_of_mem hi)
      have hgprod1 : (∏ i ∈ s, g i) ≤ 1 :=
        Finset.prod_le_one₀
          (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
      have ih' :
          |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
            (s.card : ℝ) * ε :=
        ih
          (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hfirst :
          |f a - g a| * |∏ i ∈ s, f i| ≤ ε := by
        calc
          |f a - g a| * |∏ i ∈ s, f i| ≤
              ε * |∏ i ∈ s, f i| :=
            mul_le_mul_of_nonneg_right hdiffa (abs_nonneg _)
          _ ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left
              (by simpa [abs_of_nonneg hfprod0] using hfprod1) hε
          _ = ε := mul_one ε
      have hsecond :
          |g a| *
              |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
            (s.card : ℝ) * ε := by
        calc
          |g a| *
                |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
              1 *
                |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| :=
            mul_le_mul_of_nonneg_right
              (by simpa [abs_of_nonneg hga0] using hga1)
              (abs_nonneg _)
          _ ≤ 1 * ((s.card : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left ih' zero_le_one
          _ = (s.card : ℝ) * ε := one_mul _
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.card_insert_of_notMem ha]
      calc
        |f a * (∏ i ∈ s, f i) -
              g a * ∏ i ∈ s, g i| =
            |(f a - g a) * (∏ i ∈ s, f i) +
              g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| := by
                congr 1
                ring
        _ ≤
            |f a - g a| * |∏ i ∈ s, f i| +
              |g a| *
                |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| := by
          simpa [abs_mul] using
            abs_add_le
              ((f a - g a) * (∏ i ∈ s, f i))
              (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
        _ ≤ ε + (s.card : ℝ) * ε :=
          add_le_add hfirst hsecond
        _ = ((s.card + 1 : ℕ) : ℝ) * ε := by
          push_cast
          ring

theorem simplexWeight_abs_sub_le
    {k : ℕ} {V : Fin k → Type*}
    (H G : WeightedSimplexSystem V) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hH : EdgeWeightsInUnitInterval H)
    (hG : EdgeWeightsInUnitInterval G)
    (hHG : EdgeSupDistanceLe H G ε)
    (x : (i : Fin k) → V i) :
    |H.simplexWeight x - G.simplexWeight x| ≤ (k : ℝ) * ε := by
  change
    |(∏ j : Fin k, H.edgeWeight j (deleteCoordinate x j)) -
        ∏ j : Fin k, G.edgeWeight j (deleteCoordinate x j)| ≤
      (k : ℝ) * ε
  simpa using
    abs_prod_sub_prod_le_card_mul Finset.univ
      (fun j => H.edgeWeight j (deleteCoordinate x j))
      (fun j => G.edgeWeight j (deleteCoordinate x j))
      hε
      (fun j _ => (hH j (deleteCoordinate x j)).1)
      (fun j _ => (hH j (deleteCoordinate x j)).2)
      (fun j _ => (hG j (deleteCoordinate x j)).1)
      (fun j _ => (hG j (deleteCoordinate x j)).2)
      (fun j _ => hHG j (deleteCoordinate x j))

theorem simplexCount_abs_sub_le
    {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (H G : WeightedSimplexSystem V) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hH : EdgeWeightsInUnitInterval H)
    (hG : EdgeWeightsInUnitInterval G)
    (hHG : EdgeSupDistanceLe H G ε) :
    |H.simplexCount - G.simplexCount| ≤ (k : ℝ) * ε := by
  rw [WeightedSimplexSystem.simplexCount,
    WeightedSimplexSystem.simplexCount, ← mean_sub]
  calc
    |mean (fun x => H.simplexWeight x - G.simplexWeight x)| ≤
        mean (fun x => |H.simplexWeight x - G.simplexWeight x|) := by
      exact Finset.abs_expect_le Finset.univ _
    _ ≤ mean (fun _ => (k : ℝ) * ε) :=
      mean_mono fun x => simplexWeight_abs_sub_le H G hε hH hG hHG x
    _ = (k : ℝ) * ε := mean_const _

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def orderedAPEdgeFactor
    (k N : ℕ) (f g : ZMod N → ℝ)
    (j i : Fin k) (x : Fin k → ZMod N) : ℝ :=
  (if i < j then
      f (apSimplexForm k N i (deleteCoordinate x i))
    else 1) *
  (if j < i then
      g (apSimplexForm k N i (deleteCoordinate x i))
    else 1)

@[simp]
theorem orderedAPEdgeFactor_self
    (k N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin k) (x : Fin k → ZMod N) :
    orderedAPEdgeFactor k N f g j j x = 1 := by
  simp [orderedAPEdgeFactor]

@[simp]
theorem deleteCoordinate_update_same
    {k : ℕ} {G : Type*}
    (x : Fin k → G) (i : Fin k) (a : G) :
    deleteCoordinate (Function.update x i a) i =
      deleteCoordinate x i := by
  funext q
  simp [deleteCoordinate, q.2]

theorem insertNth_eraseCoordinate_eq_update
    {n : ℕ} {G : Type*}
    (i : Fin (n + 1)) (a : G) (x : Fin (n + 1) → G) :
    Fin.insertNth i a (eraseCoordinate i x) =
      Function.update x i a := by
  exact Fin.insertNth_removeNth i a x

theorem insertNth_insertNth_eraseCoordinate
    {n : ℕ} {G : Type*}
    (j : Fin (n + 2)) (t : Fin (n + 1))
    (a b : G) (y : Fin (n + 1) → G) :
    Fin.insertNth j a
        (Fin.insertNth t b (eraseCoordinate t y)) =
      (Function.update (Fin.insertNth j a y)
        (j.succAbove t) b : Fin (n + 2) → G) := by
  rw [insertNth_eraseCoordinate_eq_update, Fin.insertNth_update]

def apMixedCutTest
    (n N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin (n + 2)) (a : ZMod N) :
    CutTestFamily (ZMod N) (n + 1) :=
  fun t z =>
    orderedAPEdgeFactor (n + 2) N f g j (j.succAbove t)
      (Fin.insertNth j a (Fin.insertNth t 0 z))

theorem apMixedCutTest_eraseCoordinate
    (n N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin (n + 2)) (a : ZMod N)
    (t : Fin (n + 1)) (y : Fin (n + 1) → ZMod N) :
    apMixedCutTest n N f g j a t (eraseCoordinate t y) =
      orderedAPEdgeFactor (n + 2) N f g j (j.succAbove t)
        (Fin.insertNth j a y) := by
  rw [apMixedCutTest, insertNth_insertNth_eraseCoordinate]
  unfold orderedAPEdgeFactor
  simp only [deleteCoordinate_update_same]

theorem apMixedCutTest_bounded
    (n N : ℕ) (f g : ZMod N → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (j : Fin (n + 2)) (a : ZMod N) :
    IsBoundedCutTest (apMixedCutTest n N f g j a) := by
  constructor
  · intro t z
    unfold apMixedCutTest orderedAPEdgeFactor
    by_cases htj : j.succAbove t < j
    · have hjt : ¬j < j.succAbove t :=
        not_lt_of_ge (le_of_lt htj)
      simp [htj, hjt, hf0]
    · by_cases hjt : j < j.succAbove t
      · simp [htj, hjt, hg0]
      · exact (Fin.succAbove_ne j t
          (le_antisymm (not_lt.mp hjt) (not_lt.mp htj))).elim
  · intro t z
    unfold apMixedCutTest orderedAPEdgeFactor
    by_cases htj : j.succAbove t < j
    · have hjt : ¬j < j.succAbove t :=
        not_lt_of_ge (le_of_lt htj)
      simpa [htj, hjt] using
        hf1 (apSimplexForm (n + 2) N (j.succAbove t)
          (deleteCoordinate
            (Fin.insertNth j a (Fin.insertNth t 0 z))
            (j.succAbove t)))
    · by_cases hjt : j < j.succAbove t
      · simpa [htj, hjt] using
          hg1 (apSimplexForm (n + 2) N (j.succAbove t)
            (deleteCoordinate
              (Fin.insertNth j a (Fin.insertNth t 0 z))
              (j.succAbove t)))
      · exact (Fin.succAbove_ne j t
          (le_antisymm (not_lt.mp hjt) (not_lt.mp htj))).elim

theorem prod_orderedAPEdgeFactor
    (k N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin k) (x : Fin k → ZMod N) :
    (∏ i : Fin k, orderedAPEdgeFactor k N f g j i x) =
      (∏ i ∈ (Finset.univ : Finset (Fin k)) with i < j,
        f (apSimplexForm k N i (deleteCoordinate x i))) *
      ∏ i ∈ (Finset.univ : Finset (Fin k)) with j < i,
        g (apSimplexForm k N i (deleteCoordinate x i)) := by
  rw [Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  rfl

theorem prod_apMixedCutTest_eraseCoordinate
    (n N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin (n + 2)) (a : ZMod N)
    (y : Fin (n + 1) → ZMod N) :
    (∏ t : Fin (n + 1),
        apMixedCutTest n N f g j a t
          (eraseCoordinate t y)) =
      (∏ i ∈ (Finset.univ : Finset (Fin (n + 2))) with i < j,
        f (apSimplexForm (n + 2) N i
          (deleteCoordinate (Fin.insertNth j a y) i))) *
      ∏ i ∈ (Finset.univ : Finset (Fin (n + 2))) with j < i,
        g (apSimplexForm (n + 2) N i
          (deleteCoordinate (Fin.insertNth j a y) i)) := by
  simp_rw [apMixedCutTest_eraseCoordinate]
  calc
    (∏ t : Fin (n + 1),
        orderedAPEdgeFactor (n + 2) N f g j
          (j.succAbove t) (Fin.insertNth j a y)) =
        ∏ i : Fin (n + 2),
          orderedAPEdgeFactor (n + 2) N f g j i
            (Fin.insertNth j a y) := by
      symm
      calc
        (∏ i : Fin (n + 2),
            orderedAPEdgeFactor (n + 2) N f g j i
              (Fin.insertNth j a y)) =
            orderedAPEdgeFactor (n + 2) N f g j j
                (Fin.insertNth j a y) *
              ∏ t : Fin (n + 1),
                orderedAPEdgeFactor (n + 2) N f g j
                  (j.succAbove t) (Fin.insertNth j a y) :=
          Fin.prod_univ_succAbove _ j
        _ = ∏ t : Fin (n + 1),
              orderedAPEdgeFactor (n + 2) N f g j
                (j.succAbove t) (Fin.insertNth j a y) := by
          rw [orderedAPEdgeFactor_self, one_mul]
    _ = _ := prod_orderedAPEdgeFactor
      (n + 2) N f g j (Fin.insertNth j a y)

theorem apSimplexForm_deleteCoordinate_insertNth
    (n N : ℕ) (j : Fin (n + 2))
    (a : ZMod N) (y : Fin (n + 1) → ZMod N) :
    apSimplexForm (n + 2) N j
        (deleteCoordinate (Fin.insertNth j a y) j) =
      ∑ t : Fin (n + 1),
        ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
          ZMod N) * y t) := by
  rw [apSimplexForm_deleteCoordinate_eq_weightedSum]
  simp

theorem mean_insertNth
    {G : Type*} [Fintype G] (n : ℕ)
    (j : Fin (n + 1)) (F : (Fin (n + 1) → G) → ℝ) :
    mean F =
      mean₂ (fun a : G => fun y : Fin n → G =>
        F (Fin.insertNth j a y)) := by
  calc
    mean F =
        mean (fun p : G × (Fin n → G) =>
          F (Fin.insertNth j p.1 p.2)) := by
      unfold mean
      apply Fintype.expect_equiv
        (Fin.insertNthEquiv (fun _ : Fin (n + 1) => G) j).symm
      intro x
      congr 1
      simp
    _ = mean₂ (fun a : G => fun y : Fin n → G =>
          F (Fin.insertNth j a y)) := by
      simpa [mean, mean₂] using
        (Finset.expect_product
          (Finset.univ : Finset G)
          (Finset.univ : Finset (Fin n → G))
          (fun p : G × (Fin n → G) =>
            F (Fin.insertNth j p.1 p.2)))

theorem mixedSimplexTerm_ap_insertNth
    (n N : ℕ) (f g : ZMod N → ℝ)
    (j : Fin (n + 2)) (a : ZMod N)
    (y : Fin (n + 1) → ZMod N) :
    mixedSimplexTerm
        (apSimplexSystem (n + 2) N f)
        (apSimplexSystem (n + 2) N g) j
        (Fin.insertNth j a y) =
      (f (∑ t : Fin (n + 1),
          ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
            ZMod N) * y t)) -
        g (∑ t : Fin (n + 1),
          ((((j.succAbove t : ℤ) - (j : ℤ) : ℤ) :
            ZMod N) * y t))) *
      ∏ t : Fin (n + 1),
        apMixedCutTest n N f g j a t
          (eraseCoordinate t y) := by
  unfold mixedSimplexTerm
  change
    (f (apSimplexForm (n + 2) N j
        (deleteCoordinate (Fin.insertNth j a y) j)) -
      g (apSimplexForm (n + 2) N j
        (deleteCoordinate (Fin.insertNth j a y) j))) *
      (∏ i ∈ (Finset.univ : Finset (Fin (n + 2))) with i < j,
        f (apSimplexForm (n + 2) N i
          (deleteCoordinate (Fin.insertNth j a y) i))) *
      (∏ i ∈ (Finset.univ : Finset (Fin (n + 2))) with j < i,
        g (apSimplexForm (n + 2) N i
          (deleteCoordinate (Fin.insertNth j a y) i))) = _
  rw [apSimplexForm_deleteCoordinate_insertNth,
    prod_apMixedCutTest_eraseCoordinate]
  ring

theorem mixedSimplexCorrelation_ap_eq_mean_linearCutCorrelation
    (n N : ℕ) [NeZero N]
    (hN : Nat.Coprime N (Nat.factorial (n + 1)))
    (f g : ZMod N → ℝ) (j : Fin (n + 2)) :
    mixedSimplexCorrelation
        (apSimplexSystem (n + 2) N f)
        (apSimplexSystem (n + 2) N g) j =
      mean (fun a : ZMod N =>
        linearCutCorrelation (n + 1)
          (apFaceScalingEquiv hN j) f g
          (apMixedCutTest n N f g j a)) := by
  unfold mixedSimplexCorrelation
  rw [mean_insertNth (n + 1) j]
  unfold mean₂
  apply congrArg mean
  funext a
  unfold linearCutCorrelation
  apply congrArg mean
  funext y
  change
    mixedSimplexTerm
        (apSimplexSystem (n + 2) N f)
        (apSimplexSystem (n + 2) N g) j
        (Fin.insertNth j a y) =
      (f (∑ i, apFaceScalingEquiv hN j i (y i)) -
        g (∑ i, apFaceScalingEquiv hN j i (y i))) *
      ∏ i, apMixedCutTest n N f g j a i
        (eraseCoordinate i y)
  rw [mixedSimplexTerm_ap_insertNth]
  simp only [apFaceScalingEquiv_apply]

theorem abs_mixedSimplexCorrelation_ap_le
    (n N : ℕ) [NeZero N]
    (hN : Nat.Coprime N (Nat.factorial (n + 1)))
    (f g : ZMod N → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {ε : ℝ} (hcut : CutDiscrepancyLe (n + 1) f g ε)
    (j : Fin (n + 2)) :
    |mixedSimplexCorrelation
        (apSimplexSystem (n + 2) N f)
        (apSimplexSystem (n + 2) N g) j| ≤ ε := by
  rw [mixedSimplexCorrelation_ap_eq_mean_linearCutCorrelation
    n N hN f g j]
  calc
    |mean (fun a : ZMod N =>
        linearCutCorrelation (n + 1)
          (apFaceScalingEquiv hN j) f g
          (apMixedCutTest n N f g j a))| ≤
        mean (fun a : ZMod N =>
          |linearCutCorrelation (n + 1)
            (apFaceScalingEquiv hN j) f g
            (apMixedCutTest n N f g j a)|) := by
      exact Finset.abs_expect_le Finset.univ _
    _ ≤ mean (fun _a : ZMod N => ε) := by
      apply mean_mono
      intro a
      exact hcut.abs_linearCutCorrelation_le
        (apFaceScalingEquiv hN j)
        (apMixedCutTest n N f g j a)
        (apMixedCutTest_bounded n N f g
          hf0 hf1 hg0 hg1 j a)
    _ = ε := mean_const _

theorem apSimplexSystem_mixedCorrelationLe
    (n N : ℕ) [NeZero N]
    (hN : Nat.Coprime N (Nat.factorial (n + 1)))
    (f g : ZMod N → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {ε : ℝ} (hcut : CutDiscrepancyLe (n + 1) f g ε) :
    MixedSimplexCorrelationLe
      (apSimplexSystem (n + 2) N f)
      (apSimplexSystem (n + 2) N g) ε := by
  intro j
  exact abs_mixedSimplexCorrelation_ap_le
    n N hN f g hf0 hf1 hg0 hg1 hcut j

theorem cyclicAPCount_abs_sub_le_of_cutDiscrepancy
    (n N : ℕ) [NeZero N]
    (hN : Nat.Coprime N (Nat.factorial (n + 1)))
    (f g : ZMod N → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {ε : ℝ} (hcut : CutDiscrepancyLe (n + 1) f g ε) :
    |cyclicAPCount (n + 2) N f -
        cyclicAPCount (n + 2) N g| ≤
      ((n + 2 : ℕ) : ℝ) * ε := by
  rw [← apSimplexSystem_simplexCount_eq_cyclicAPCount n N f,
    ← apSimplexSystem_simplexCount_eq_cyclicAPCount n N g]
  exact simplexCount_abs_sub_le_of_mixedCorrelation
    (apSimplexSystem (n + 2) N f)
    (apSimplexSystem (n + 2) N g)
    (apSimplexSystem_mixedCorrelationLe
      n N hN f g hf0 hf1 hg0 hg1 hcut)

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def deletedFaceTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    Fin n → G :=
  fun t => x (finSuccAboveEquiv j t)

@[simp]
theorem deletedFaceTuple_finTupleToDeletedVector
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (y : Fin n → G) :
    deletedFaceTuple j (finTupleToDeletedVector j y) = y := by
  funext t
  simp [deletedFaceTuple]

@[simp]
theorem finTupleToDeletedVector_deletedFaceTuple
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    finTupleToDeletedVector j (deletedFaceTuple j x) = x := by
  funext i
  change
    x (finSuccAboveEquiv j
      ((finSuccAboveEquiv j).symm i)) = x i
  rw [(finSuccAboveEquiv j).apply_symm_apply]

@[simp]
theorem deletedFaceTuple_deleteCoordinate
    {G : Type*} {n : ℕ} (j : Fin (n + 1))
    (x : Fin (n + 1) → G) (t : Fin n) :
    deletedFaceTuple j (deleteCoordinate x j) t =
      x (j.succAbove t) :=
  rfl

noncomputable def canonicalEdgeFunction
    {G : Type*} {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) :
    (Fin n → G) → ℝ :=
  fun y => H.edgeWeight j (finTupleToDeletedVector j y)

abbrev SimplexRegularitySystem
    (G : Type*) (n : ℕ)
    [Fintype G] [DecidableEq G] :=
  (j : Fin (n + 1)) →
    FaceRegularityState (Fin n → G)

noncomputable def regularizedSimplexSystem
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) :
    WeightedSimplexSystem (fun _ : Fin (n + 1) => G) where
  edgeWeight j x :=
    (S j).structured (canonicalEdgeFunction H j)
      (deletedFaceTuple j x)

@[simp]
theorem regularizedSimplexSystem_edge_finTuple
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    (j : Fin (n + 1)) (y : Fin n → G) :
    (regularizedSimplexSystem H S).edgeWeight j
        (finTupleToDeletedVector j y) =
      (S j).structured (canonicalEdgeFunction H j) y := by
  simp [regularizedSimplexSystem]

theorem canonicalEdgeFunction_nonneg
    {G : Type*} {n : ℕ}
    {H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G)}
    (hH : EdgeWeightsInUnitInterval H)
    (j : Fin (n + 1)) (y : Fin n → G) :
    0 ≤ canonicalEdgeFunction H j y :=
  (hH j (finTupleToDeletedVector j y)).1

theorem canonicalEdgeFunction_le_one
    {G : Type*} {n : ℕ}
    {H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G)}
    (hH : EdgeWeightsInUnitInterval H)
    (j : Fin (n + 1)) (y : Fin n → G) :
    canonicalEdgeFunction H j y ≤ 1 :=
  (hH j (finTupleToDeletedVector j y)).2

theorem regularizedSimplexSystem_unitInterval
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    {H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G)}
    (hH : EdgeWeightsInUnitInterval H)
    (S : SimplexRegularitySystem G n) :
    EdgeWeightsInUnitInterval (regularizedSimplexSystem H S) := by
  intro j x
  constructor
  · exact
      (S j).structured_nonneg
        (canonicalEdgeFunction_nonneg hH j)
        (deletedFaceTuple j x)
  · exact
      (S j).structured_le_one
        (canonicalEdgeFunction_le_one hH j)
        (deletedFaceTuple j x)

def orderedSimplexEdgeFactor
    {G : Type*} {k : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin k => G))
    (j i : Fin k) (x : Fin k → G) : ℝ :=
  (if i < j then H.edgeWeight i (deleteCoordinate x i) else 1) *
  (if j < i then K.edgeWeight i (deleteCoordinate x i) else 1)

@[simp]
theorem orderedSimplexEdgeFactor_self
    {G : Type*} {k : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin k => G))
    (j : Fin k) (x : Fin k → G) :
    orderedSimplexEdgeFactor H K j j x = 1 := by
  simp [orderedSimplexEdgeFactor]

def insertErasedCoordinate
    {G : Type*} {n : ℕ} (t : Fin n) (a : G)
    (z : Fin (n - 1) → G) :
    Fin n → G := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ m => exact Fin.insertNth t a z

@[simp]
theorem insertErasedCoordinate_eraseCoordinate
    {G : Type*} {n : ℕ}
    (t : Fin n) (a : G) (y : Fin n → G) :
    insertErasedCoordinate t a (eraseCoordinate t y) =
      Function.update y t a := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ m =>
      exact insertNth_eraseCoordinate_eq_update t a y

def simplexMixedCutTest
    {G : Type*} {n : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) (a : G) :
    CutTestFamily G n :=
  fun t z =>
    orderedSimplexEdgeFactor H K j (j.succAbove t)
      (Fin.insertNth j a (insertErasedCoordinate t a z))

theorem simplexMixedCutTest_eraseCoordinate
    {G : Type*} {n : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) (a : G)
    (t : Fin n) (y : Fin n → G) :
    simplexMixedCutTest H K j a t (eraseCoordinate t y) =
      orderedSimplexEdgeFactor H K j (j.succAbove t)
        (Fin.insertNth j a y) := by
  rw [simplexMixedCutTest,
    insertErasedCoordinate_eraseCoordinate,
    Fin.insertNth_update]
  unfold orderedSimplexEdgeFactor
  simp only [deleteCoordinate_update_same]

theorem simplexMixedCutTest_bounded
    {G : Type*} {n : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (hH : EdgeWeightsInUnitInterval H)
    (hK : EdgeWeightsInUnitInterval K)
    (j : Fin (n + 1)) (a : G) :
    IsBoundedCutTest (simplexMixedCutTest H K j a) := by
  constructor
  · intro t z
    unfold simplexMixedCutTest orderedSimplexEdgeFactor
    by_cases htj : j.succAbove t < j
    · have hjt : ¬j < j.succAbove t :=
        not_lt_of_ge (le_of_lt htj)
      simp [htj, hjt, (hH _ _).1]
    · by_cases hjt : j < j.succAbove t
      · simp [htj, hjt, (hK _ _).1]
      · exact
          (Fin.succAbove_ne j t
            (le_antisymm (not_lt.mp hjt)
              (not_lt.mp htj))).elim
  · intro t z
    unfold simplexMixedCutTest orderedSimplexEdgeFactor
    by_cases htj : j.succAbove t < j
    · have hjt : ¬j < j.succAbove t :=
        not_lt_of_ge (le_of_lt htj)
      simpa [htj, hjt] using
        (hH (j.succAbove t)
          (deleteCoordinate
            (Fin.insertNth j a (insertErasedCoordinate t a z))
            (j.succAbove t))).2
    · by_cases hjt : j < j.succAbove t
      · simpa [htj, hjt] using
          (hK (j.succAbove t)
            (deleteCoordinate
              (Fin.insertNth j a (insertErasedCoordinate t a z))
              (j.succAbove t))).2
      · exact
          (Fin.succAbove_ne j t
            (le_antisymm (not_lt.mp hjt)
              (not_lt.mp htj))).elim

theorem prod_orderedSimplexEdgeFactor
    {G : Type*} {k : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin k => G))
    (j : Fin k) (x : Fin k → G) :
    (∏ i : Fin k, orderedSimplexEdgeFactor H K j i x) =
      (∏ i ∈ (Finset.univ : Finset (Fin k)) with i < j,
        H.edgeWeight i (deleteCoordinate x i)) *
      ∏ i ∈ (Finset.univ : Finset (Fin k)) with j < i,
        K.edgeWeight i (deleteCoordinate x i) := by
  rw [Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  rfl

theorem prod_simplexMixedCutTest_eraseCoordinate
    {G : Type*} {n : ℕ}
    (H K : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) (a : G)
    (y : Fin n → G) :
    (∏ t : Fin n,
        simplexMixedCutTest H K j a t
          (eraseCoordinate t y)) =
      (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))) with i < j,
        H.edgeWeight i
          (deleteCoordinate (Fin.insertNth j a y) i)) *
      ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))) with j < i,
        K.edgeWeight i
          (deleteCoordinate (Fin.insertNth j a y) i) := by
  simp_rw [simplexMixedCutTest_eraseCoordinate]
  calc
    (∏ t : Fin n,
        orderedSimplexEdgeFactor H K j (j.succAbove t)
          (Fin.insertNth j a y)) =
        ∏ i : Fin (n + 1),
          orderedSimplexEdgeFactor H K j i
            (Fin.insertNth j a y) := by
      symm
      calc
        (∏ i : Fin (n + 1),
            orderedSimplexEdgeFactor H K j i
              (Fin.insertNth j a y)) =
            orderedSimplexEdgeFactor H K j j
                (Fin.insertNth j a y) *
              ∏ t : Fin n,
                orderedSimplexEdgeFactor H K j
                  (j.succAbove t) (Fin.insertNth j a y) :=
          Fin.prod_univ_succAbove _ j
        _ =
            ∏ t : Fin n,
              orderedSimplexEdgeFactor H K j
                (j.succAbove t) (Fin.insertNth j a y) := by
          rw [orderedSimplexEdgeFactor_self, one_mul]
    _ = _ :=
      prod_orderedSimplexEdgeFactor H K j
        (Fin.insertNth j a y)

theorem mixedSimplexTerm_regularized_insertNth
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    (j : Fin (n + 1)) (a : G) (y : Fin n → G) :
    mixedSimplexTerm H (regularizedSimplexSystem H S) j
        (Fin.insertNth j a y) =
      (S j).residual (canonicalEdgeFunction H j) y *
        cutTestProduct
          (simplexMixedCutTest H
            (regularizedSimplexSystem H S) j a) y := by
  have hHj :
      H.edgeWeight j
          (deleteCoordinate (Fin.insertNth j a y) j) =
        canonicalEdgeFunction H j y := by
    simp [canonicalEdgeFunction,
      deleteCoordinate_eq_finTupleToDeletedVector]
  have hKj :
      (regularizedSimplexSystem H S).edgeWeight j
          (deleteCoordinate (Fin.insertNth j a y) j) =
        (S j).structured (canonicalEdgeFunction H j) y := by
    simp [regularizedSimplexSystem,
      deleteCoordinate_eq_finTupleToDeletedVector]
  unfold mixedSimplexTerm FaceRegularityState.residual
  rw [hHj, hKj]
  rw [show
      cutTestProduct
          (simplexMixedCutTest H
            (regularizedSimplexSystem H S) j a) y =
        (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))) with i < j,
          H.edgeWeight i
            (deleteCoordinate (Fin.insertNth j a y) i)) *
        ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))) with j < i,
          (regularizedSimplexSystem H S).edgeWeight i
            (deleteCoordinate (Fin.insertNth j a y) i) by
      exact prod_simplexMixedCutTest_eraseCoordinate
        H (regularizedSimplexSystem H S) j a y]
  ring

theorem mixedSimplexCorrelation_regularized_eq_mean
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    (j : Fin (n + 1)) :
    mixedSimplexCorrelation H (regularizedSimplexSystem H S) j =
      mean (fun a : G =>
        (S j).faceCutCorrelation
          (canonicalEdgeFunction H j)
          (simplexMixedCutTest H
            (regularizedSimplexSystem H S) j a)) := by
  unfold mixedSimplexCorrelation
  rw [mean_insertNth n j]
  unfold mean₂
  apply congrArg mean
  funext a
  unfold FaceRegularityState.faceCutCorrelation
  apply congrArg mean
  funext y
  exact mixedSimplexTerm_regularized_insertNth H S j a y

theorem abs_mixedSimplexCorrelation_regularized_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (hH : EdgeWeightsInUnitInterval H)
    (S : SimplexRegularitySystem G n)
    {ε : ℝ}
    (hregular :
      ∀ j, (S j).IsFaceCutRegular
        (canonicalEdgeFunction H j) ε)
    (j : Fin (n + 1)) :
    |mixedSimplexCorrelation H
        (regularizedSimplexSystem H S) j| ≤ ε := by
  rw [mixedSimplexCorrelation_regularized_eq_mean]
  let K := regularizedSimplexSystem H S
  have hK : EdgeWeightsInUnitInterval K :=
    regularizedSimplexSystem_unitInterval hH S
  calc
    |mean (fun a : G =>
        (S j).faceCutCorrelation
          (canonicalEdgeFunction H j)
          (simplexMixedCutTest H K j a))| ≤
        mean (fun a : G =>
          |(S j).faceCutCorrelation
            (canonicalEdgeFunction H j)
            (simplexMixedCutTest H K j a)|) :=
      Finset.abs_expect_le Finset.univ _
    _ ≤ mean (fun _a : G => ε) := by
      apply mean_mono
      intro a
      exact hregular j
        (simplexMixedCutTest H K j a)
        (simplexMixedCutTest_bounded H K hH hK j a)
    _ = ε := mean_const _

theorem regularizedSimplexSystem_mixedCorrelationLe
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (hH : EdgeWeightsInUnitInterval H)
    (S : SimplexRegularitySystem G n)
    {ε : ℝ}
    (hregular :
      ∀ j, (S j).IsFaceCutRegular
        (canonicalEdgeFunction H j) ε) :
    MixedSimplexCorrelationLe H
      (regularizedSimplexSystem H S) ε := by
  intro j
  exact abs_mixedSimplexCorrelation_regularized_le
    H hH S hregular j

theorem simplexCount_abs_sub_regularized_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (hH : EdgeWeightsInUnitInterval H)
    (S : SimplexRegularitySystem G n)
    {ε : ℝ}
    (hregular :
      ∀ j, (S j).IsFaceCutRegular
        (canonicalEdgeFunction H j) ε) :
    |H.simplexCount -
        (regularizedSimplexSystem H S).simplexCount| ≤
      ((n + 1 : ℕ) : ℝ) * ε :=
  simplexCount_abs_sub_le_of_mixedCorrelation
    H (regularizedSimplexSystem H S)
    (regularizedSimplexSystem_mixedCorrelationLe
      H hH S hregular)

theorem exists_regularizedSimplexSystem_count_close
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : WeightedSimplexSystem
      (fun _ : Fin (n + 1) => G))
    (hH : EdgeWeightsInUnitInterval H)
    (S₀ : SimplexRegularitySystem G n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : SimplexRegularitySystem G n,
      (∀ j, (S j).partition ≤ (S₀ j).partition) ∧
      (∀ j, (S j).IsFaceCutRegular
        (canonicalEdgeFunction H j) ε) ∧
      |H.simplexCount -
          (regularizedSimplexSystem H S).simplexCount| ≤
        ((n + 1 : ℕ) : ℝ) * ε ∧
      ∀ j, ∃ m i : ℕ,
        1 < (m : ℝ) * ε ^ 2 ∧
        i < m ∧
        FacePartition.complexity (S j).partition ≤
          2 ^ i *
            FacePartition.complexity (S₀ j).partition := by
  classical
  have hj (j : Fin (n + 1)) :
      ∃ T : FaceRegularityState (Fin n → G),
        T.partition ≤ (S₀ j).partition ∧
        T.IsFaceCutRegular (canonicalEdgeFunction H j) ε ∧
        ∃ m i : ℕ,
          1 < (m : ℝ) * ε ^ 2 ∧
          i < m ∧
          FacePartition.complexity T.partition ≤
            2 ^ i *
              FacePartition.complexity (S₀ j).partition := by
    obtain ⟨m, i, T, hlong, hi, hTS, hregular, hcomplexity⟩ :=
      (S₀ j).exists_faceCutRegular_refinement
        (canonicalEdgeFunction H j)
        (canonicalEdgeFunction_nonneg hH j)
        (canonicalEdgeFunction_le_one hH j) hε
    exact
      ⟨T, hTS, hregular, m, i,
        hlong, hi, hcomplexity⟩
  choose S hS using hj
  refine
    ⟨S, fun j => (hS j).1, fun j => (hS j).2.1,
      ?_, fun j => (hS j).2.2⟩
  exact simplexCount_abs_sub_regularized_le
    H hH S (fun j => (hS j).2.1)

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable local instance orderedFaceLinearOrder
    (k r : ℕ) : LinearOrder (OrderedFace k r) := by
  classical
  exact (Fintype.equivFin (OrderedFace k r)).linearOrder

abbrev OrderedRegularitySystem
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) :=
  (e : OrderedFace k r) →
    FaceRegularityState (Fin r → G)

noncomputable def regularizedOrderedPattern
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r) :
    WeightedOrderedPattern G k r where
  edgeWeight e :=
    (S e).structured (H.edgeWeight e)

@[simp]
theorem regularizedOrderedPattern_edgeWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (e : OrderedFace k r) (y : Fin r → G) :
    (regularizedOrderedPattern H S).edgeWeight e y =
      (S e).structured (H.edgeWeight e) y :=
  rfl

theorem regularizedOrderedPattern_unitInterval
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {H : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (S : OrderedRegularitySystem G k r) :
    (regularizedOrderedPattern H S).EdgeWeightsInUnitInterval := by
  intro e y
  exact
    ⟨(S e).structured_nonneg
        (fun z => (hH e z).1) y,
      (S e).structured_le_one
        (fun z => (hH e z).2) y⟩

theorem orderedFaceTuple_split_update_eq
    {G : Type*} {k r : ℕ}
    (e f : OrderedFace k r) (i : Fin r)
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) =
      orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  funext t
  by_cases hfe : f t ∈ Set.range e
  · obtain ⟨q, hq⟩ := hfe
    have hqi : q ≠ i := by
      intro h
      apply hmissing
      exact ⟨t, (h ▸ hq).symm⟩
    have hleft :=
      congrFun
        (orderedFaceTuple_splitOrderedFaceEquiv_symm
          e (Function.update y i a) z) q
    have hright :=
      congrFun
        (orderedFaceTuple_splitOrderedFaceEquiv_symm
          e y z) q
    change
      ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) (e q) =
        Function.update y i a q at hleft
    change
      ((splitOrderedFaceEquiv e).symm (y, z)) (e q) =
        y q at hright
    change
      ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) (f t) =
        ((splitOrderedFaceEquiv e).symm (y, z)) (f t)
    rw [← hq]
    rw [hleft, hright]
    simp [hqi]
  · let v : OrderedFaceComplement e := ⟨f t, hfe⟩
    have hleft :=
      congrFun
        (orderedFaceComplementTuple_splitOrderedFaceEquiv_symm
          e (Function.update y i a) z) v
    have hright :=
      congrFun
        (orderedFaceComplementTuple_splitOrderedFaceEquiv_symm
          e y z) v
    exact hleft.trans hright.symm

theorem orderedFaceTuple_split_insertErased_eq
    {G : Type*} {k r : ℕ}
    (e f : OrderedFace k r) (i : Fin r)
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm
          (insertErasedCoordinate i a
            (eraseCoordinate i y), z)) =
      orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  rw [insertErasedCoordinate_eraseCoordinate]
  exact orderedFaceTuple_split_update_eq
    e f i hmissing a y z

noncomputable def orderedPatternEdgeFactor
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e f : OrderedFace k r) (x : Fin k → G) : ℝ :=
  (if f < e then
      H.edgeWeight f (orderedFaceTuple f x)
    else 1) *
    (if e < f then
      K.edgeWeight f (orderedFaceTuple f x)
    else 1)

@[simp]
theorem orderedPatternEdgeFactor_self
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) (x : Fin k → G) :
    orderedPatternEdgeFactor H K e e x = 1 := by
  simp [orderedPatternEdgeFactor]

theorem prod_orderedPatternEdgeFactor
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) (x : Fin k → G) :
    (∏ f : OrderedFace k r,
        orderedPatternEdgeFactor H K e f x) =
      (∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
          with f < e,
        H.edgeWeight f (orderedFaceTuple f x)) *
      ∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
          with e < f,
        K.edgeWeight f (orderedFaceTuple f x) := by
  rw [Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  rfl

theorem orderedPatternEdgeFactor_split_insertErased_eq
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e f : OrderedFace k r) (i : Fin r)
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    orderedPatternEdgeFactor H K e f
        ((splitOrderedFaceEquiv e).symm
          (insertErasedCoordinate i a
            (eraseCoordinate i y), z)) =
      orderedPatternEdgeFactor H K e f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  unfold orderedPatternEdgeFactor
  rw [orderedFaceTuple_split_insertErased_eq
    e f i hmissing a y z]

theorem orderedPatternEdgeFactor_nonneg
    {G : Type*} {k r : ℕ}
    {H K : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (hK : K.EdgeWeightsInUnitInterval)
    (e f : OrderedFace k r) (x : Fin k → G) :
    0 ≤ orderedPatternEdgeFactor H K e f x := by
  by_cases hfe : f < e
  · have hef : ¬e < f :=
      not_lt_of_ge (le_of_lt hfe)
    simpa [orderedPatternEdgeFactor, hfe, hef] using
      (hH f (orderedFaceTuple f x)).1
  · by_cases hef : e < f
    · simpa [orderedPatternEdgeFactor, hfe, hef] using
        (hK f (orderedFaceTuple f x)).1
    · simp [orderedPatternEdgeFactor, hfe, hef]

theorem orderedPatternEdgeFactor_le_one
    {G : Type*} {k r : ℕ}
    {H K : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (hK : K.EdgeWeightsInUnitInterval)
    (e f : OrderedFace k r) (x : Fin k → G) :
    orderedPatternEdgeFactor H K e f x ≤ 1 := by
  by_cases hfe : f < e
  · have hef : ¬e < f :=
      not_lt_of_ge (le_of_lt hfe)
    simpa [orderedPatternEdgeFactor, hfe, hef] using
      (hH f (orderedFaceTuple f x)).2
  · by_cases hef : e < f
    · simpa [orderedPatternEdgeFactor, hfe, hef] using
        (hK f (orderedFaceTuple f x)).2
    · simp [orderedPatternEdgeFactor, hfe, hef]

noncomputable def orderedPatternMixedCutTest
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) (a : G)
    (z : OrderedFaceComplement e → G) :
    CutTestFamily G r :=
  fun i y =>
    ∏ f : OrderedFace k r,
      if hfe : f = e then 1
      else if
          orderedFaceMissingCoordinate e f
              (Ne.symm hfe) = i
        then
          orderedPatternEdgeFactor H K e f
            ((splitOrderedFaceEquiv e).symm
              (insertErasedCoordinate i a y, z))
        else 1

theorem orderedPatternMixedCutTest_bounded
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (hH : H.EdgeWeightsInUnitInterval)
    (hK : K.EdgeWeightsInUnitInterval)
    (e : OrderedFace k r) (a : G)
    (z : OrderedFaceComplement e → G) :
    IsBoundedCutTest
      (orderedPatternMixedCutTest H K e a z) := by
  constructor
  · intro i y
    unfold orderedPatternMixedCutTest
    apply Finset.prod_nonneg
    intro f _hf
    split_ifs
    · positivity
    · exact orderedPatternEdgeFactor_nonneg
        hH hK e f _
    · positivity
  · intro i y
    unfold orderedPatternMixedCutTest
    apply Finset.prod_le_one₀
    · intro f _hf
      split_ifs
      · positivity
      · exact orderedPatternEdgeFactor_nonneg
          hH hK e f _
      · positivity
    · intro f _hf
      split_ifs
      · exact le_rfl
      · exact orderedPatternEdgeFactor_le_one
          hH hK e f _
      · exact le_rfl

theorem cutTestProduct_orderedPatternMixedCutTest
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) (a : G)
    (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    cutTestProduct
        (orderedPatternMixedCutTest H K e a z) y =
      ∏ f : OrderedFace k r,
        orderedPatternEdgeFactor H K e f
          ((splitOrderedFaceEquiv e).symm (y, z)) := by
  classical
  unfold cutTestProduct orderedPatternMixedCutTest
  rw [Finset.prod_comm]
  apply Fintype.prod_congr
  intro f
  by_cases hfe : f = e
  · subst f
    simp
  · let i :=
      orderedFaceMissingCoordinate e f (Ne.symm hfe)
    have hmissing :
        e i ∉ Set.range f := by
      exact orderedFaceMissingCoordinate_not_mem_range
        e f (Ne.symm hfe)
    calc
      (∏ j : Fin r,
          if hfe' : f = e then 1
          else if
              orderedFaceMissingCoordinate e f
                  (Ne.symm hfe') = j
            then
              orderedPatternEdgeFactor H K e f
                ((splitOrderedFaceEquiv e).symm
                  (insertErasedCoordinate j a
                    (eraseCoordinate j y), z))
            else 1) =
          (if hfe' : f = e then 1
          else if
              orderedFaceMissingCoordinate e f
                  (Ne.symm hfe') = i
            then
              orderedPatternEdgeFactor H K e f
                ((splitOrderedFaceEquiv e).symm
                  (insertErasedCoordinate i a
                    (eraseCoordinate i y), z))
            else 1) := by
        apply Fintype.prod_eq_single i
        intro j hji
        have hne :
            orderedFaceMissingCoordinate e f
                (Ne.symm hfe) ≠ j := by
          intro h
          exact hji h.symm
        simp [hfe, hne]
      _ =
          orderedPatternEdgeFactor H K e f
            ((splitOrderedFaceEquiv e).symm
              (insertErasedCoordinate i a
                (eraseCoordinate i y), z)) := by
        simp [hfe, i]
      _ =
          orderedPatternEdgeFactor H K e f
            ((splitOrderedFaceEquiv e).symm (y, z)) :=
        orderedPatternEdgeFactor_split_insertErased_eq
          H K e f i hmissing a y z

noncomputable def mixedOrderedPatternTerm
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) (x : Fin k → G) : ℝ :=
  (H.edgeWeight e (orderedFaceTuple e x) -
      K.edgeWeight e (orderedFaceTuple e x)) *
    (∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
        with f < e,
      H.edgeWeight f (orderedFaceTuple f x)) *
    ∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
        with e < f,
      K.edgeWeight f (orderedFaceTuple f x)

theorem patternWeight_sub_eq_sum_mixedOrderedPatternTerm
    {G : Type*} {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (x : Fin k → G) :
    H.patternWeight x - K.patternWeight x =
      ∑ e : OrderedFace k r,
        mixedOrderedPatternTerm H K e x := by
  unfold WeightedOrderedPattern.patternWeight
  simpa [mixedOrderedPatternTerm] using
    prod_sub_prod_eq_sum_ordered
      (Finset.univ : Finset (OrderedFace k r))
      (fun e => H.edgeWeight e (orderedFaceTuple e x))
      (fun e => K.edgeWeight e (orderedFaceTuple e x))

noncomputable def mixedOrderedPatternCorrelation
    {G : Type*} [Fintype G] {k r : ℕ}
    (H K : WeightedOrderedPattern G k r)
    (e : OrderedFace k r) : ℝ :=
  mean (mixedOrderedPatternTerm H K e)

theorem patternCount_sub_eq_sum_mixedOrderedPatternCorrelation
    {G : Type*} [Fintype G] {k r : ℕ}
    (H K : WeightedOrderedPattern G k r) :
    H.patternCount - K.patternCount =
      ∑ e : OrderedFace k r,
        mixedOrderedPatternCorrelation H K e := by
  rw [WeightedOrderedPattern.patternCount,
    WeightedOrderedPattern.patternCount, ← mean_sub]
  calc
    mean (fun x => H.patternWeight x - K.patternWeight x) =
        mean (fun x =>
          ∑ e : OrderedFace k r,
            mixedOrderedPatternTerm H K e x) := by
      apply congrArg mean
      funext x
      exact
        patternWeight_sub_eq_sum_mixedOrderedPatternTerm
          H K x
    _ =
        ∑ e : OrderedFace k r,
          mean (mixedOrderedPatternTerm H K e) :=
      mean_finset_sum Finset.univ
        (fun e => mixedOrderedPatternTerm H K e)
    _ = _ := by
      rfl

theorem abs_patternCount_sub_le_sum_mixedOrderedPatternCorrelation
    {G : Type*} [Fintype G] {k r : ℕ}
    (H K : WeightedOrderedPattern G k r) :
    |H.patternCount - K.patternCount| ≤
      ∑ e : OrderedFace k r,
        |mixedOrderedPatternCorrelation H K e| := by
  rw [patternCount_sub_eq_sum_mixedOrderedPatternCorrelation]
  exact Finset.abs_sum_le_sum_abs _ _

theorem mixedOrderedPatternTerm_regularized_split
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (e : OrderedFace k r) (a : G)
    (y : Fin r → G)
    (z : OrderedFaceComplement e → G) :
    mixedOrderedPatternTerm H
        (regularizedOrderedPattern H S) e
        ((splitOrderedFaceEquiv e).symm (y, z)) =
      (S e).residual (H.edgeWeight e) y *
        cutTestProduct
          (orderedPatternMixedCutTest H
            (regularizedOrderedPattern H S) e a z) y := by
  have hprod :=
    prod_orderedPatternEdgeFactor
      H (regularizedOrderedPattern H S) e
        ((splitOrderedFaceEquiv e).symm (y, z))
  have hcut :=
    cutTestProduct_orderedPatternMixedCutTest
      H (regularizedOrderedPattern H S) e a y z
  simp only [regularizedOrderedPattern_edgeWeight] at hprod
  unfold mixedOrderedPatternTerm FaceRegularityState.residual
  simp only [
    orderedFaceTuple_splitOrderedFaceEquiv_symm,
    regularizedOrderedPattern_edgeWeight]
  rw [mul_assoc, ← hprod, ← hcut]

theorem mixedOrderedPatternCorrelation_regularized_eq_mean
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (e : OrderedFace k r) :
    mixedOrderedPatternCorrelation H
        (regularizedOrderedPattern H S) e =
      mean (fun z : OrderedFaceComplement e → G =>
        (S e).faceCutCorrelation
          (H.edgeWeight e)
          (orderedPatternMixedCutTest H
            (regularizedOrderedPattern H S) e
            (Classical.choice inferInstance) z)) := by
  unfold mixedOrderedPatternCorrelation
  rw [mean_splitOrderedFace e]
  rw [mean₂_comm]
  unfold mean₂
  apply congrArg mean
  funext z
  unfold FaceRegularityState.faceCutCorrelation
  apply congrArg mean
  funext y
  exact mixedOrderedPatternTerm_regularized_split
    H S e (Classical.choice inferInstance) y z

theorem abs_mixedOrderedPatternCorrelation_regularized_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (hH : H.EdgeWeightsInUnitInterval)
    (S : OrderedRegularitySystem G k r)
    {ε : ℝ}
    (hregular :
      ∀ e, (S e).IsFaceCutRegular
        (H.edgeWeight e) ε)
    (e : OrderedFace k r) :
    |mixedOrderedPatternCorrelation H
        (regularizedOrderedPattern H S) e| ≤ ε := by
  rw [mixedOrderedPatternCorrelation_regularized_eq_mean]
  let K := regularizedOrderedPattern H S
  have hK : K.EdgeWeightsInUnitInterval :=
    regularizedOrderedPattern_unitInterval hH S
  calc
    |mean (fun z : OrderedFaceComplement e → G =>
        (S e).faceCutCorrelation
          (H.edgeWeight e)
          (orderedPatternMixedCutTest H K e
            (Classical.choice inferInstance) z))| ≤
        mean (fun z : OrderedFaceComplement e → G =>
          |(S e).faceCutCorrelation
            (H.edgeWeight e)
            (orderedPatternMixedCutTest H K e
              (Classical.choice inferInstance) z)|) :=
      Finset.abs_expect_le Finset.univ _
    _ ≤ mean
        (fun _z : OrderedFaceComplement e → G => ε) := by
      apply mean_mono
      intro z
      exact hregular e
        (orderedPatternMixedCutTest H K e
          (Classical.choice inferInstance) z)
        (orderedPatternMixedCutTest_bounded
          H K hH hK e (Classical.choice inferInstance) z)
    _ = ε := mean_const _

theorem patternCount_abs_sub_regularizedOrderedPattern_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (hH : H.EdgeWeightsInUnitInterval)
    (S : OrderedRegularitySystem G k r)
    {ε : ℝ}
    (hregular :
      ∀ e, (S e).IsFaceCutRegular
        (H.edgeWeight e) ε) :
    |H.patternCount -
        (regularizedOrderedPattern H S).patternCount| ≤
      (Fintype.card (OrderedFace k r) : ℝ) * ε := by
  calc
    |H.patternCount -
        (regularizedOrderedPattern H S).patternCount| ≤
        ∑ e : OrderedFace k r,
          |mixedOrderedPatternCorrelation H
            (regularizedOrderedPattern H S) e| :=
      abs_patternCount_sub_le_sum_mixedOrderedPatternCorrelation
        H (regularizedOrderedPattern H S)
    _ ≤ ∑ _e : OrderedFace k r, ε :=
      Finset.sum_le_sum fun e _ =>
        abs_mixedOrderedPatternCorrelation_regularized_le
          H hH S hregular e
    _ = (Fintype.card (OrderedFace k r) : ℝ) * ε := by
      simp

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedRegularizedCells
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

def indiscreteOrderedRegularitySystem
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) :
    OrderedRegularitySystem G k r :=
  fun _ => ⟨FacePartition.indiscrete⟩

@[simp]
theorem indiscreteOrderedRegularitySystem_partition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (e : OrderedFace k r) :
    (indiscreteOrderedRegularitySystem G k r e).partition =
      FacePartition.indiscrete :=
  rfl

structure GeneratedOrderedPatternRegularization
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (H : WeightedOrderedPattern G k r)
    (ε : ℝ) where
  state : OrderedRegularitySystem G k r
  generators :
    (e : OrderedFace k r) →
      Finset (BooleanCutTest (Fin r → G))
  budgetLength : OrderedFace k r → ℕ
  stepIndex : OrderedFace k r → ℕ
  budget_large :
    ∀ e, 1 < (budgetLength e : ℝ) * ε ^ 2
  step_lt_budget :
    ∀ e, stepIndex e < budgetLength e
  partition_eq_generated :
    ∀ e, (state e).partition =
      FacePartition.generatedBy (generators e)
  generators_supported :
    ∀ e, generators e ⊆ booleanFaceCutSupports G r
  generator_card_le :
    ∀ e, (generators e).card ≤ stepIndex e
  regular :
    ∀ e, (state e).IsFaceCutRegular
      (H.edgeWeight e) ε
  count_close :
    |H.patternCount -
        (regularizedOrderedPattern H state).patternCount| ≤
      (Fintype.card (OrderedFace k r) : ℝ) * ε
  complexity_le :
    ∀ e, FacePartition.complexity (state e).partition ≤
      2 ^ stepIndex e

theorem exists_generatedOrderedPatternRegularization
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} (hr : 0 < r)
    (H : WeightedOrderedPattern G k r)
    (hH : H.EdgeWeightsInUnitInterval)
    {ε : ℝ} (hε : 0 < ε) :
    Nonempty
      (GeneratedOrderedPatternRegularization
        G k r H ε) := by
  classical
  let S₀ :=
    indiscreteOrderedRegularitySystem G k r
  have he (e : OrderedFace k r) :
      ∃ m i : ℕ,
        ∃ T : FaceRegularityState (Fin r → G),
        ∃ F : Finset (BooleanCutTest (Fin r → G)),
          1 < (m : ℝ) * ε ^ 2 ∧
          i < m ∧
          T.partition =
            FacePartition.join (S₀ e).partition
              (FacePartition.generatedBy F) ∧
          F ⊆ booleanFaceCutSupports G r ∧
          F.card ≤ i ∧
          T.IsFaceCutRegular (H.edgeWeight e) ε ∧
          FacePartition.complexity T.partition ≤
            2 ^ i *
              FacePartition.complexity
                (S₀ e).partition := by
    exact
      (S₀ e).exists_faceCutRegular_refinement_with_generators
        hr (H.edgeWeight e)
        (fun y => (hH e y).1)
        (fun y => (hH e y).2) hε
  choose m i S F hdata using he
  have hbudget :
      ∀ e, 1 < (m e : ℝ) * ε ^ 2 :=
    fun e => (hdata e).1
  have hstep :
      ∀ e, i e < m e :=
    fun e => (hdata e).2.1
  have hpartition :
      ∀ e, (S e).partition =
        FacePartition.generatedBy (F e) := by
    intro e
    have h := (hdata e).2.2.1
    simpa [S₀, indiscreteOrderedRegularitySystem,
      FacePartition.join, FacePartition.indiscrete] using h
  have hsupported :
      ∀ e, F e ⊆ booleanFaceCutSupports G r :=
    fun e => (hdata e).2.2.2.1
  have hcard :
      ∀ e, (F e).card ≤ i e :=
    fun e => (hdata e).2.2.2.2.1
  have hregular :
      ∀ e, (S e).IsFaceCutRegular
        (H.edgeWeight e) ε :=
    fun e => (hdata e).2.2.2.2.2.1
  have hcomplexity :
      ∀ e, FacePartition.complexity (S e).partition ≤
        2 ^ i e := by
    intro e
    have h := (hdata e).2.2.2.2.2.2
    simpa [S₀, indiscreteOrderedRegularitySystem] using h
  exact
    ⟨{
      state := S
      generators := F
      budgetLength := m
      stepIndex := i
      budget_large := hbudget
      step_lt_budget := hstep
      partition_eq_generated := hpartition
      generators_supported := hsupported
      generator_card_le := hcard
      regular := hregular
      count_close :=
        patternCount_abs_sub_regularizedOrderedPattern_le
          H hH S hregular
      complexity_le := hcomplexity
    }⟩

theorem exists_generatedOrderedPatternRegularization_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} (hr : 0 < r)
    (H : WeightedOrderedPattern G k r)
    (hH : H.EdgeWeightsInUnitInterval)
    {ε : ℝ} {m : ℕ}
    (hε : 0 ≤ ε)
    (hlong : 1 < (m : ℝ) * ε ^ 2) :
    ∃ R : GeneratedOrderedPatternRegularization
        G k r H ε,
      ∀ e, R.stepIndex e < m := by
  classical
  let S₀ :=
    indiscreteOrderedRegularitySystem G k r
  have he (e : OrderedFace k r) :
      ∃ i : ℕ,
        ∃ T : FaceRegularityState (Fin r → G),
        ∃ F : Finset (BooleanCutTest (Fin r → G)),
          i < m ∧
          T.partition =
            FacePartition.join (S₀ e).partition
              (FacePartition.generatedBy F) ∧
          F ⊆ booleanFaceCutSupports G r ∧
          F.card ≤ i ∧
          T.IsFaceCutRegular (H.edgeWeight e) ε ∧
          FacePartition.complexity T.partition ≤
            2 ^ i *
              FacePartition.complexity
                (S₀ e).partition := by
    exact
      (S₀ e).exists_faceCutRegular_refinement_with_generators_before
        hr (H.edgeWeight e)
        (fun y => (hH e y).1)
        (fun y => (hH e y).2)
        hε hlong
  choose i S F hdata using he
  have hpartition :
      ∀ e, (S e).partition =
        FacePartition.generatedBy (F e) := by
    intro e
    have h := (hdata e).2.1
    simpa [S₀, indiscreteOrderedRegularitySystem,
      FacePartition.join, FacePartition.indiscrete] using h
  have hsupported :
      ∀ e, F e ⊆ booleanFaceCutSupports G r :=
    fun e => (hdata e).2.2.1
  have hcard :
      ∀ e, (F e).card ≤ i e :=
    fun e => (hdata e).2.2.2.1
  have hregular :
      ∀ e, (S e).IsFaceCutRegular
        (H.edgeWeight e) ε :=
    fun e => (hdata e).2.2.2.2.1
  have hcomplexity :
      ∀ e, FacePartition.complexity (S e).partition ≤
        2 ^ i e := by
    intro e
    have h := (hdata e).2.2.2.2.2
    simpa [S₀, indiscreteOrderedRegularitySystem] using h
  let R : GeneratedOrderedPatternRegularization
      G k r H ε := {
    state := S
    generators := F
    budgetLength := fun _ => m
    stepIndex := i
    budget_large := fun _ => hlong
    step_lt_budget := fun e => (hdata e).1
    partition_eq_generated := hpartition
    generators_supported := hsupported
    generator_card_le := hcard
    regular := hregular
    count_close :=
      patternCount_abs_sub_regularizedOrderedPattern_le
        H hH S hregular
    complexity_le := hcomplexity
  }
  exact ⟨R, fun e => (hdata e).1⟩

namespace GeneratedOrderedPatternRegularization

theorem exists_refinement_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε η : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r)
    (hH : H.EdgeWeightsInUnitInterval)
    {m : ℕ} (hη : 0 ≤ η)
    (hlong : 1 < (m : ℝ) * η ^ 2) :
    ∃ T : GeneratedOrderedPatternRegularization
        G k r H η,
      (∀ e, (T.state e).partition ≤
        (R.state e).partition) ∧
      (∀ e, R.generators e ⊆ T.generators e) ∧
      ∀ e, T.stepIndex e < R.stepIndex e + m := by
  classical
  have he (e : OrderedFace k r) :
      ∃ i : ℕ,
        ∃ S : FaceRegularityState (Fin r → G),
        ∃ F : Finset (BooleanCutTest (Fin r → G)),
          i < m ∧
          S.partition =
            FacePartition.join (R.state e).partition
              (FacePartition.generatedBy F) ∧
          F ⊆ booleanFaceCutSupports G r ∧
          F.card ≤ i ∧
          S.IsFaceCutRegular (H.edgeWeight e) η ∧
          FacePartition.complexity S.partition ≤
            2 ^ i *
              FacePartition.complexity
                (R.state e).partition := by
    exact
      (R.state e).exists_faceCutRegular_refinement_with_generators_before
        hr (H.edgeWeight e)
        (fun y => (hH e y).1)
        (fun y => (hH e y).2)
        hη hlong
  choose i S F hdata using he
  let U :
      (e : OrderedFace k r) →
        Finset (BooleanCutTest (Fin r → G)) :=
    fun e => R.generators e ∪ F e
  have hbudget :
      ∀ e,
        1 <
          ((R.stepIndex e + m : ℕ) : ℝ) * η ^ 2 := by
    intro e
    have hm :
        (m : ℝ) ≤ ((R.stepIndex e + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left m (R.stepIndex e)
    exact hlong.trans_le
      (mul_le_mul_of_nonneg_right hm (sq_nonneg η))
  have hstep :
      ∀ e,
        R.stepIndex e + i e <
          R.stepIndex e + m :=
    fun e => Nat.add_lt_add_left (hdata e).1 _
  have hpartition :
      ∀ e, (S e).partition =
        FacePartition.generatedBy (U e) := by
    intro e
    calc
      (S e).partition =
          FacePartition.join (R.state e).partition
            (FacePartition.generatedBy (F e)) :=
        (hdata e).2.1
      _ =
          FacePartition.join
            (FacePartition.generatedBy (R.generators e))
            (FacePartition.generatedBy (F e)) := by
        rw [R.partition_eq_generated e]
      _ = FacePartition.generatedBy (U e) := by
        exact
          (FacePartition.generatedBy_union
            (R.generators e) (F e)).symm
  have hsupported :
      ∀ e, U e ⊆ booleanFaceCutSupports G r := by
    intro e
    exact Finset.union_subset
      (R.generators_supported e)
      (hdata e).2.2.1
  have hcard :
      ∀ e, (U e).card ≤ R.stepIndex e + i e := by
    intro e
    calc
      (U e).card ≤
          (R.generators e).card + (F e).card :=
        by
          change
            (R.generators e ∪ F e).card ≤
              (R.generators e).card + (F e).card
          exact Finset.card_union_le
            (R.generators e) (F e)
      _ ≤ R.stepIndex e + i e :=
        Nat.add_le_add
          (R.generator_card_le e)
          (hdata e).2.2.2.1
  have hregular :
      ∀ e, (S e).IsFaceCutRegular
        (H.edgeWeight e) η :=
    fun e => (hdata e).2.2.2.2.1
  have hcomplexity :
      ∀ e, FacePartition.complexity (S e).partition ≤
        2 ^ (R.stepIndex e + i e) := by
    intro e
    calc
      FacePartition.complexity (S e).partition ≤
          2 ^ i e *
            FacePartition.complexity
              (R.state e).partition :=
        (hdata e).2.2.2.2.2
      _ ≤ 2 ^ i e * 2 ^ R.stepIndex e :=
        Nat.mul_le_mul_left _ (R.complexity_le e)
      _ = 2 ^ (R.stepIndex e + i e) := by
        simp [pow_add, Nat.mul_comm]
  let T : GeneratedOrderedPatternRegularization
      G k r H η := {
    state := S
    generators := U
    budgetLength := fun e => R.stepIndex e + m
    stepIndex := fun e => R.stepIndex e + i e
    budget_large := hbudget
    step_lt_budget := hstep
    partition_eq_generated := hpartition
    generators_supported := hsupported
    generator_card_le := hcard
    regular := hregular
    count_close :=
      patternCount_abs_sub_regularizedOrderedPattern_le
        H hH S hregular
    complexity_le := hcomplexity
  }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro e
    change (S e).partition ≤ (R.state e).partition
    rw [(hdata e).2.1]
    exact FacePartition.join_le_left _ _
  · intro e
    change R.generators e ⊆ U e
    exact Finset.subset_union_left
  · intro e
    change R.stepIndex e + i e <
      R.stepIndex e + m
    exact hstep e

abbrev BranchSystem
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :=
  (e : OrderedFace k r) →
    GeneratorBranch (R.generators e)

@[simp]
theorem card_branchSystem
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :
    Fintype.card R.BranchSystem =
      ∏ e : OrderedFace k r,
        r ^ (R.generators e).card := by
  simp [BranchSystem]

theorem card_branchSystem_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r) :
    Fintype.card R.BranchSystem ≤
      ∏ e : OrderedFace k r,
        r ^ R.stepIndex e := by
  rw [R.card_branchSystem]
  apply Finset.prod_le_prod₀
  · intro e _he
    exact Nat.zero_le _
  · intro e _he
    exact
      Nat.pow_le_pow_right hr
        (R.generator_card_le e)

abbrev TopAtomChoice
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :=
  (e : OrderedFace k r) →
    (R.state e).partition.parts

@[simp]
theorem card_topAtomChoice
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :
    Fintype.card R.TopAtomChoice =
      ∏ e : OrderedFace k r,
        FacePartition.complexity
          (R.state e).partition := by
  simp [TopAtomChoice, FacePartition.complexity]

theorem card_topAtomChoice_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :
    Fintype.card R.TopAtomChoice ≤
      ∏ e : OrderedFace k r,
        2 ^ R.stepIndex e := by
  rw [R.card_topAtomChoice]
  apply Finset.prod_le_prod₀
  · intro e _he
    exact Nat.zero_le _
  · intro e _he
    exact R.complexity_le e

noncomputable def topAtomChoiceOf
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (x : Fin k → G) :
    R.TopAtomChoice :=
  fun e =>
    ⟨(R.state e).partition.part
        (orderedFaceTuple e x),
      (R.state e).partition.part_mem.2
        (Finset.mem_univ _)⟩

theorem mem_topAtomChoiceOf
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (x : Fin k → G) (e : OrderedFace k r) :
    orderedFaceTuple e x ∈
      (R.topAtomChoiceOf x e).1 :=
  (R.state e).partition.mem_part
    (Finset.mem_univ _)

def IsInCell
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (reference : Fin k → G)
    (w : R.BranchSystem)
    (x : Fin k → G) : Prop :=
  ∀ e i,
    eraseCoordinate i (orderedFaceTuple e x) ∈
      lowerGeneratorCell (R.generators e)
        (orderedFaceTuple e reference)
        (w e) i

theorem mem_state_part_iff_exists_lowerGeneratorCells
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r) (e : OrderedFace k r)
    (y x : Fin r → G) :
    x ∈ (R.state e).partition.part y ↔
      ∃ w : GeneratorBranch (R.generators e),
        ∀ i,
          eraseCoordinate i x ∈
            lowerGeneratorCell
              (R.generators e) y w i := by
  rw [R.partition_eq_generated e]
  exact
    mem_generatedBy_part_iff_exists_lowerGeneratorCells
      hr (R.generators e)
        (R.generators_supported e) y x

theorem same_top_atoms_iff_exists_branchSystem
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r)
    (reference x : Fin k → G) :
    (∀ e,
      orderedFaceTuple e x ∈
        (R.state e).partition.part
          (orderedFaceTuple e reference)) ↔
      ∃ w : R.BranchSystem,
        R.IsInCell reference w x := by
  classical
  constructor
  · intro hsame
    have he (e : OrderedFace k r) :
        ∃ w : GeneratorBranch (R.generators e),
          ∀ i,
            eraseCoordinate i
                (orderedFaceTuple e x) ∈
              lowerGeneratorCell (R.generators e)
                (orderedFaceTuple e reference)
                w i :=
      (R.mem_state_part_iff_exists_lowerGeneratorCells
        hr e _ _).1 (hsame e)
    choose w hw using he
    exact ⟨w, fun e i => hw e i⟩
  · rintro ⟨w, hcell⟩
    intro e
    exact
      (R.mem_state_part_iff_exists_lowerGeneratorCells
        hr e _ _).2 ⟨w e, hcell e⟩

theorem regularized_edgeWeight_eq_of_mem_state_part
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (e : OrderedFace k r)
    (reference x : Fin k → G)
    (hmem :
      orderedFaceTuple e x ∈
        (R.state e).partition.part
          (orderedFaceTuple e reference)) :
    (regularizedOrderedPattern H R.state).edgeWeight e
        (orderedFaceTuple e x) =
      (regularizedOrderedPattern H R.state).edgeWeight e
        (orderedFaceTuple e reference) := by
  exact
    conditionalMean_eq_of_mem_part
      (R.state e).partition (H.edgeWeight e) hmem

theorem regularized_patternWeight_eq_of_isInCell
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r)
    (reference x : Fin k → G)
    (w : R.BranchSystem)
    (hcell : R.IsInCell reference w x) :
    (regularizedOrderedPattern H R.state).patternWeight x =
      (regularizedOrderedPattern H R.state).patternWeight
        reference := by
  have hsame :=
    (R.same_top_atoms_iff_exists_branchSystem
      hr reference x).2 ⟨w, hcell⟩
  apply Finset.prod_congr rfl
  intro e _he
  exact
    R.regularized_edgeWeight_eq_of_mem_state_part
      e reference x (hsame e)

end GeneratedOrderedPatternRegularization

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.StructuredCleaning
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def IsZeroOneValued {Ω : Type*} (f : Ω → ℝ) : Prop :=
  ∀ x, f x = 0 ∨ f x = 1

namespace FaceRegularityState

noncomputable def structuredSublevel
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ) :
    BooleanCutTest Ω := by
  classical
  exact Finset.univ.filter fun x => S.structured f x < τ

@[simp]
theorem mem_structuredSublevel
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ)
    (x : Ω) :
    x ∈ S.structuredSublevel f τ ↔
      S.structured f x < τ := by
  simp [structuredSublevel]

theorem structuredSublevel_measurable
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ) :
    IsPartitionMeasurable S.partition
      (S.structuredSublevel f τ).eval := by
  intro x y hy
  have hstructured :
      S.structured f y = S.structured f x :=
    conditionalMean_eq_of_mem_part S.partition f hy
  by_cases hx : S.structured f x < τ
  · have hy' : S.structured f y < τ := by
      simpa [hstructured] using hx
    have hmy : y ∈ S.structuredSublevel f τ :=
      mem_structuredSublevel S f τ y |>.2 hy'
    have hmx : x ∈ S.structuredSublevel f τ :=
      mem_structuredSublevel S f τ x |>.2 hx
    rw [BooleanCutTest.eval_of_mem _ hmy,
      BooleanCutTest.eval_of_mem _ hmx]
  · have hy' : ¬S.structured f y < τ := by
      simpa [hstructured] using hx
    have hmy : y ∉ S.structuredSublevel f τ :=
      fun hmem =>
        hy' (mem_structuredSublevel S f τ y |>.1 hmem)
    have hmx : x ∉ S.structuredSublevel f τ :=
      fun hmem =>
        hx (mem_structuredSublevel S f τ x |>.1 hmem)
    rw [BooleanCutTest.eval_of_not_mem _ hmy,
      BooleanCutTest.eval_of_not_mem _ hmx]

theorem mean_mul_structuredSublevel_eq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ) :
    mean (fun x =>
        f x * (S.structuredSublevel f τ).eval x) =
      mean (fun x =>
        S.structured f x *
          (S.structuredSublevel f τ).eval x) := by
  exact
    mean_mul_eq_mean_conditionalMean_mul
      S.partition f (S.structuredSublevel f τ).eval
      (S.structuredSublevel_measurable f τ)

noncomputable def lowStructuredOneFinset
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ) :
    Finset Ω := by
  classical
  exact Finset.univ.filter fun x =>
    f x = 1 ∧ S.structured f x < τ

@[simp]
theorem mem_lowStructuredOneFinset
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) (f : Ω → ℝ) (τ : ℝ)
    (x : Ω) :
    x ∈ S.lowStructuredOneFinset f τ ↔
      f x = 1 ∧ S.structured f x < τ := by
  simp [lowStructuredOneFinset]

theorem indicator_lowStructuredOneFinset
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω) {f : Ω → ℝ}
    (hf : IsZeroOneValued f) (τ : ℝ) (x : Ω) :
    finsetIndicator (S.lowStructuredOneFinset f τ) x =
      f x * (S.structuredSublevel f τ).eval x := by
  rcases hf x with hzero | hone
  · rw [hzero, zero_mul]
    apply finsetIndicator_of_not_mem
    intro hx
    exact zero_ne_one
      (hzero.symm.trans
        (mem_lowStructuredOneFinset S f τ x |>.1 hx).1)
  · rw [hone, one_mul]
    by_cases hx : S.structured f x < τ
    · rw [finsetIndicator_of_mem,
        BooleanCutTest.eval_of_mem]
      · exact mem_structuredSublevel S f τ x |>.2 hx
      · exact mem_lowStructuredOneFinset S f τ x |>.2
          ⟨hone, hx⟩
    · rw [finsetIndicator_of_not_mem,
        BooleanCutTest.eval_of_not_mem]
      · exact fun hmem =>
          hx (mem_structuredSublevel S f τ x |>.1 hmem)
      · exact fun hmem =>
          hx (mem_lowStructuredOneFinset S f τ x |>.1 hmem).2

theorem mean_indicator_lowStructuredOneFinset_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (S : FaceRegularityState Ω) {f : Ω → ℝ}
    (hf01 : IsZeroOneValued f)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mean (finsetIndicator
      (S.lowStructuredOneFinset f τ)) ≤ τ := by
  rw [show
      finsetIndicator (S.lowStructuredOneFinset f τ) =
        fun x =>
          f x * (S.structuredSublevel f τ).eval x by
    funext x
    exact S.indicator_lowStructuredOneFinset hf01 τ x]
  rw [S.mean_mul_structuredSublevel_eq f τ]
  calc
    mean (fun x =>
        S.structured f x *
          (S.structuredSublevel f τ).eval x) ≤
        mean (fun _x : Ω => τ) := by
      apply mean_mono
      intro x
      by_cases hx : S.structured f x < τ
      · rw [BooleanCutTest.eval_of_mem]
        · simpa using hx.le
        · exact mem_structuredSublevel S f τ x |>.2 hx
      · rw [BooleanCutTest.eval_of_not_mem, mul_zero]
        · exact hτ
        · exact fun hmem =>
            hx (mem_structuredSublevel S f τ x |>.1 hmem)
    _ = τ := mean_const _

end FaceRegularityState

noncomputable def deletedFaceEquiv
    {G : Type*} {n : ℕ} (j : Fin (n + 1)) :
    DeletedVector (fun _ : Fin (n + 1) => G) j ≃
      (Fin n → G) where
  toFun := deletedFaceTuple j
  invFun := finTupleToDeletedVector j
  left_inv := finTupleToDeletedVector_deletedFaceTuple j
  right_inv := deletedFaceTuple_finTupleToDeletedVector j

theorem canonicalEdgeFunction_toWeighted_zeroOne
    {G : Type*} {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (j : Fin (n + 1)) :
    IsZeroOneValued
      (canonicalEdgeFunction H.toWeighted j) := by
  intro y
  classical
  by_cases hy :
      H.edge j (finTupleToDeletedVector j y)
  · right
    exact H.toWeighted_edgeWeight_of_edge hy
  · left
    exact H.toWeighted_edgeWeight_of_not_edge hy

noncomputable def lowStructuredDeletion
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) (τ : ℝ) :
    SimplexHypergraph.DeletionFamily
      (fun _ : Fin (n + 1) => G) :=
  fun j =>
    ((S j).lowStructuredOneFinset
      (canonicalEdgeFunction H.toWeighted j) τ).map
        (deletedFaceEquiv j).symm.toEmbedding

@[simp]
theorem card_lowStructuredDeletion
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) (τ : ℝ)
    (j : Fin (n + 1)) :
    (lowStructuredDeletion H S τ j).card =
      ((S j).lowStructuredOneFinset
        (canonicalEdgeFunction H.toWeighted j) τ).card := by
  classical
  simp [lowStructuredDeletion]

@[simp]
theorem mem_lowStructuredDeletion_iff
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) (τ : ℝ)
    (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j) :
    x ∈ lowStructuredDeletion H S τ j ↔
      deletedFaceTuple j x ∈
        (S j).lowStructuredOneFinset
          (canonicalEdgeFunction H.toWeighted j) τ := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    have heq :
        y = deletedFaceTuple j x := by
      change y = (deletedFaceEquiv j) x
      calc
        y =
            (deletedFaceEquiv j)
              ((deletedFaceEquiv j).symm y) :=
          ((deletedFaceEquiv j).apply_symm_apply y).symm
        _ = (deletedFaceEquiv j) x :=
          congrArg (deletedFaceEquiv j) hyx
    simpa [heq] using hy
  · intro hx
    apply Finset.mem_map.mpr
    refine ⟨deletedFaceTuple j x, hx, ?_⟩
    exact (deletedFaceEquiv j).symm_apply_apply x

theorem lowStructuredDeletion_isEdgeDeletion
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) (τ : ℝ) :
    H.IsEdgeDeletion (lowStructuredDeletion H S τ) := by
  intro j x hx
  apply (H.mem_edgeFinset j x).2
  have hlow :=
    (mem_lowStructuredDeletion_iff H S τ j x).1 hx
  have hone :=
    ((S j).mem_lowStructuredOneFinset
      (canonicalEdgeFunction H.toWeighted j) τ
      (deletedFaceTuple j x)).1 hlow |>.1
  by_contra hedge
  have hzero :
      H.toWeighted.edgeWeight j x = 0 :=
    H.toWeighted_edgeWeight_of_not_edge hedge
  have hcanonical :
      canonicalEdgeFunction H.toWeighted j
          (deletedFaceTuple j x) =
        H.toWeighted.edgeWeight j x := by
    simp [canonicalEdgeFunction]
  rw [hcanonical, hzero] at hone
  norm_num at hone

theorem colorDeletionDensity_lowStructuredDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (j : Fin (n + 1)) :
    SimplexHypergraph.colorDeletionDensity
        (lowStructuredDeletion H S τ) j ≤ τ := by
  have hmean :=
    (S j).mean_indicator_lowStructuredOneFinset_le
      (canonicalEdgeFunction_toWeighted_zeroOne H j) hτ
  rw [mean_finsetIndicator] at hmean
  rw [SimplexHypergraph.colorDeletionDensity,
    card_lowStructuredDeletion]
  have hcard :
      Fintype.card
          (DeletedVector
            (fun _ : Fin (n + 1) => G) j) =
        Fintype.card (Fin n → G) :=
    Fintype.card_congr (deletedFaceEquiv j)
  rw [hcard]
  exact hmean

theorem normalizedDeletionCost_lowStructuredDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    SimplexHypergraph.normalizedDeletionCost
        (lowStructuredDeletion H S τ) ≤ τ := by
  let M : ℕ := Fintype.card (Fin n → G)
  have hM : 0 < M := Fintype.card_pos
  have hface (j : Fin (n + 1)) :
      Fintype.card
          (DeletedVector
            (fun _ : Fin (n + 1) => G) j) = M := by
    exact Fintype.card_congr (deletedFaceEquiv j)
  have hcard (j : Fin (n + 1)) :
      ((lowStructuredDeletion H S τ j).card : ℝ) ≤
        τ * M := by
    have hdensity :=
      colorDeletionDensity_lowStructuredDeletion_le
        H S hτ j
    rw [SimplexHypergraph.colorDeletionDensity,
      hface] at hdensity
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    exact (div_le_iff₀ hMR).mp hdensity
  have hcount :
      (SimplexHypergraph.deletionCount
          (lowStructuredDeletion H S τ) : ℝ) ≤
        (n + 1 : ℝ) * (τ * M) := by
    calc
      (SimplexHypergraph.deletionCount
          (lowStructuredDeletion H S τ) : ℝ) =
          ∑ j : Fin (n + 1),
            ((lowStructuredDeletion H S τ j).card : ℝ) := by
        simp [SimplexHypergraph.deletionCount]
      _ ≤ ∑ _j : Fin (n + 1), τ * M :=
        Finset.sum_le_sum fun j _ => hcard j
      _ = (n + 1 : ℝ) * (τ * M) := by
        simp
  have hcapacity :
      SimplexHypergraph.deletionCapacity
          (fun _ : Fin (n + 1) => G) =
        (n + 1) * M := by
    unfold SimplexHypergraph.deletionCapacity
    simp_rw [hface]
    simp
  rw [SimplexHypergraph.normalizedDeletionCost,
    hcapacity]
  have hdenom :
      (0 : ℝ) < ((n + 1) * M : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) hM
  apply (div_le_iff₀ hdenom).2
  calc
    (SimplexHypergraph.deletionCount
        (lowStructuredDeletion H S τ) : ℝ) ≤
        (n + 1 : ℝ) * (τ * M) := hcount
    _ = τ * (((n + 1) * M : ℕ) : ℝ) := by
      push_cast
      ring

theorem regularized_edgeWeight_ge_of_not_mem_lowDeletion
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n) (τ : ℝ)
    (j : Fin (n + 1))
    (x : DeletedVector (fun _ : Fin (n + 1) => G) j)
    (hx : H.edge j x)
    (hnot : x ∉ lowStructuredDeletion H S τ j) :
    τ ≤
      (regularizedSimplexSystem H.toWeighted S).edgeWeight j x := by
  have hone :
      canonicalEdgeFunction H.toWeighted j
          (deletedFaceTuple j x) = 1 := by
    rw [canonicalEdgeFunction]
    have hface :
        finTupleToDeletedVector j (deletedFaceTuple j x) = x :=
      finTupleToDeletedVector_deletedFaceTuple j x
    rw [hface]
    exact H.toWeighted_edgeWeight_of_edge hx
  have hnlow :
      deletedFaceTuple j x ∉
        (S j).lowStructuredOneFinset
          (canonicalEdgeFunction H.toWeighted j) τ := by
    exact fun hmem =>
      hnot ((mem_lowStructuredDeletion_iff H S τ j x).2 hmem)
  have hnotlt :
      ¬(S j).structured
          (canonicalEdgeFunction H.toWeighted j)
          (deletedFaceTuple j x) < τ := by
    intro hlt
    apply hnlow
    exact
      ((S j).mem_lowStructuredOneFinset
        (canonicalEdgeFunction H.toWeighted j) τ
        (deletedFaceTuple j x)).2
        ⟨hone, hlt⟩
  exact not_lt.mp hnotlt

theorem pow_le_regularized_simplexWeight_of_avoids_lowDeletion
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (x : Fin (n + 1) → G)
    (hx : x ∈ H.simplexFinset)
    (havoid :
      ∀ j, deleteCoordinate x j ∉
        lowStructuredDeletion H S τ j) :
    τ ^ (n + 1) ≤
      (regularizedSimplexSystem H.toWeighted S).simplexWeight x := by
  change
    τ ^ (n + 1) ≤
      ∏ j : Fin (n + 1),
        (regularizedSimplexSystem H.toWeighted S).edgeWeight j
          (deleteCoordinate x j)
  calc
    τ ^ (n + 1) = ∏ _j : Fin (n + 1), τ := by
      simp
    _ ≤
        ∏ j : Fin (n + 1),
          (regularizedSimplexSystem H.toWeighted S).edgeWeight j
            (deleteCoordinate x j) := by
      apply Finset.prod_le_prod₀
      · intro _ _
        exact hτ
      · intro j _
        exact regularized_edgeWeight_ge_of_not_mem_lowDeletion
          H S τ j (deleteCoordinate x j)
          ((H.mem_simplexFinset x).1 hx j) (havoid j)

theorem lowStructuredDeletion_isSimplexCover_of_count_lt
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {n : ℕ}
    (H : SimplexHypergraph
      (fun _ : Fin (n + 1) => G))
    (S : SimplexRegularitySystem G n)
    {τ : ℝ} (hτ : 0 < τ)
    (hcount :
      (regularizedSimplexSystem H.toWeighted S).simplexCount <
        τ ^ (n + 1) /
          Fintype.card (Fin (n + 1) → G)) :
    H.IsSimplexCover (lowStructuredDeletion H S τ) := by
  classical
  by_contra hcover
  unfold SimplexHypergraph.IsSimplexCover at hcover
  push Not at hcover
  obtain ⟨x, hx, havoid⟩ := hcover
  let K := regularizedSimplexSystem H.toWeighted S
  have hK :
      EdgeWeightsInUnitInterval K :=
    regularizedSimplexSystem_unitInterval
      (fun j y => ⟨H.toWeighted_edgeWeight_nonneg j y,
        by
          classical
          by_cases hy : H.edge j y
          · rw [H.toWeighted_edgeWeight_of_edge hy]
          · rw [H.toWeighted_edgeWeight_of_not_edge hy]
            norm_num⟩)
      S
  have hpoint :
      τ ^ (n + 1) ≤ K.simplexWeight x :=
    pow_le_regularized_simplexWeight_of_avoids_lowDeletion
      H S hτ.le x hx havoid
  have hsingle :
      K.simplexWeight x ≤ ∑ y, K.simplexWeight y := by
    apply Finset.single_le_sum
    · intro y _
      exact K.simplexWeight_nonneg
        (fun j z => (hK j z).1) y
    · exact Finset.mem_univ x
  have hmean :
      τ ^ (n + 1) /
          Fintype.card (Fin (n + 1) → G) ≤
        K.simplexCount := by
    rw [WeightedSimplexSystem.simplexCount, mean,
      Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right
      (hpoint.trans hsingle) (Nat.cast_nonneg _)
  exact (not_lt_of_ge hmean) hcount

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.CountExtraction
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def cyclicAPMass (k N : ℕ) [NeZero N]
    (f : ZMod N → ℝ) : ℝ :=
  ∑ a : ZMod N, ∑ d : ZMod N, cyclicAPProduct k N f a d

noncomputable def cyclicAPDiagonalMass (k N : ℕ) [NeZero N]
    (f : ZMod N → ℝ) : ℝ :=
  ∑ a : ZMod N, cyclicAPProduct k N f a 0

noncomputable def cyclicAPOffDiagMass (k N : ℕ) [NeZero N]
    (f : ZMod N → ℝ) : ℝ :=
  ∑ a : ZMod N,
    ∑ d ∈ (Finset.univ.filter fun d : ZMod N => d ≠ 0),
      cyclicAPProduct k N f a d

@[simp]
theorem cyclicAPProduct_zero_difference
    (k N : ℕ) (f : ZMod N → ℝ) (a : ZMod N) :
    cyclicAPProduct k N f a 0 = f a ^ k := by
  simp [cyclicAPProduct, cyclicAPTerm]

theorem cyclicAPDiagonalMass_eq_sum_pow
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    cyclicAPDiagonalMass k N f = ∑ a : ZMod N, f a ^ k := by
  simp [cyclicAPDiagonalMass]

theorem pow_le_pow_pred_mul
    {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    {k : ℕ} (hk : 1 ≤ k) :
    x ^ k ≤ B ^ (k - 1) * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hB0 : 0 ≤ B := hx0.trans hxB
  have hpow : x ^ m ≤ B ^ m :=
    pow_le_pow_left₀ hx0 hxB m
  simpa [Nat.add_comm, pow_succ', Nat.add_sub_cancel, mul_comm] using
    (mul_le_mul_of_nonneg_right hpow hx0)

theorem cyclicAPDiagonalMass_le
    {k N : ℕ} [NeZero N] {f : ZMod N → ℝ} {B : ℝ}
    (hk : 1 ≤ k)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfB : ∀ x, f x ≤ B) :
    cyclicAPDiagonalMass k N f ≤
      B ^ (k - 1) * (N : ℝ) * mean f := by
  rw [cyclicAPDiagonalMass_eq_sum_pow]
  calc
    ∑ a : ZMod N, f a ^ k ≤
        ∑ a : ZMod N, B ^ (k - 1) * f a := by
      exact Finset.sum_le_sum fun a _ =>
        pow_le_pow_pred_mul (hf0 a) (hfB a) hk
    _ = B ^ (k - 1) * ∑ a : ZMod N, f a := by
      rw [Finset.mul_sum]
    _ = B ^ (k - 1) * ((N : ℝ) * mean f) := by
      rw [← Fintype.card_mul_expect]
      simp [mean, ZMod.card]
    _ = B ^ (k - 1) * (N : ℝ) * mean f := by ring

theorem cyclicAPMass_eq_diagonal_add_offDiagMass
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    cyclicAPMass k N f =
      cyclicAPDiagonalMass k N f + cyclicAPOffDiagMass k N f := by
  classical
  rw [cyclicAPMass, cyclicAPDiagonalMass, cyclicAPOffDiagMass,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hdiagonal :
      ∑ d ∈ (Finset.univ.filter fun d : ZMod N => d = 0),
        cyclicAPProduct k N f a d =
          cyclicAPProduct k N f a 0 := by
    apply Finset.sum_eq_single 0
    · intro d hd hd0
      exact (hd0 (Finset.mem_filter.mp hd).2).elim
    · simp
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun d : ZMod N => d = 0)
    (f := fun d => cyclicAPProduct k N f a d)]
  rw [hdiagonal]

theorem cyclicAPOffDiagMass_pos_of_diagonal_lt_mass
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ)
    (h :
      cyclicAPDiagonalMass k N f <
        cyclicAPMass k N f) :
    0 < cyclicAPOffDiagMass k N f := by
  rw [cyclicAPMass_eq_diagonal_add_offDiagMass] at h
  linarith

theorem cyclicAPCount_eq_mass_div_div
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    cyclicAPCount k N f =
      cyclicAPMass k N f / (N : ℝ) / (N : ℝ) := by
  simp [cyclicAPCount, cyclicAPMass, mean₂, mean,
    Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_div]

theorem cyclicAPMass_eq_mul_mul_count
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    cyclicAPMass k N f =
      (N : ℝ) * (N : ℝ) * cyclicAPCount k N f := by
  rw [cyclicAPCount_eq_mass_div_div]
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne N)
  field_simp

theorem cyclicAPCount_eq_diagonal_add_offDiagMass_div_div
    (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    cyclicAPCount k N f =
      (cyclicAPDiagonalMass k N f + cyclicAPOffDiagMass k N f) /
        (N : ℝ) / (N : ℝ) := by
  rw [cyclicAPCount_eq_mass_div_div,
    cyclicAPMass_eq_diagonal_add_offDiagMass]

theorem cyclicAPOffDiagMass_nonneg
    {k N : ℕ} [NeZero N] {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cyclicAPOffDiagMass k N f := by
  classical
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro d _
  exact cyclicAPProduct_nonneg hf a d

theorem cyclicAPOffDiagMass_pos_of_count
    {k N : ℕ} [NeZero N] {f : ZMod N → ℝ} {B : ℝ}
    (hk : 1 ≤ k)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfB : ∀ x, f x ≤ B)
    (hcount :
      B ^ (k - 1) * mean f <
        (N : ℝ) * cyclicAPCount k N f) :
    0 < cyclicAPOffDiagMass k N f := by
  apply cyclicAPOffDiagMass_pos_of_diagonal_lt_mass
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast NeZero.pos N
  calc
    cyclicAPDiagonalMass k N f ≤
        B ^ (k - 1) * (N : ℝ) * mean f :=
      cyclicAPDiagonalMass_le hk hf0 hfB
    _ = (N : ℝ) * (B ^ (k - 1) * mean f) := by ring
    _ < (N : ℝ) *
        ((N : ℝ) * cyclicAPCount k N f) :=
      mul_lt_mul_of_pos_left hcount hN
    _ = cyclicAPMass k N f := by
      rw [cyclicAPMass_eq_mul_mul_count]
      ring

theorem cyclicAPProduct_pos_iff_of_nonneg
    {k N : ℕ} {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (a d : ZMod N) :
    0 < cyclicAPProduct k N f a d ↔
      ∀ j : Fin k, 0 < f (cyclicAPTerm a d j) := by
  constructor
  · intro hprod j
    have hprod_ne :
        (∏ i : Fin k, f (cyclicAPTerm a d i)) ≠ 0 := by
      simpa only [cyclicAPProduct] using ne_of_gt hprod
    have hfactor_ne : f (cyclicAPTerm a d j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
    exact lt_of_le_of_ne (hf _) (Ne.symm hfactor_ne)
  · intro hfactor
    rw [cyclicAPProduct]
    exact Finset.prod_pos fun j _ => hfactor j

theorem exists_cyclicAP_of_offDiagMass_pos
    {k N : ℕ} [NeZero N] {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x)
    (hmass : 0 < cyclicAPOffDiagMass k N f) :
    ∃ a d : ZMod N, d ≠ 0 ∧
      ∀ j : Fin k, 0 < f (cyclicAPTerm a d j) := by
  classical
  rw [cyclicAPOffDiagMass] at hmass
  have houter_nonneg :
      ∀ a ∈ (Finset.univ : Finset (ZMod N)),
        0 ≤
          ∑ d ∈ (Finset.univ.filter fun d : ZMod N => d ≠ 0),
            cyclicAPProduct k N f a d := by
    intro a _
    exact Finset.sum_nonneg fun d _ => cyclicAPProduct_nonneg hf a d
  obtain ⟨a, _, ha⟩ :=
    (Finset.sum_pos_iff_of_nonneg houter_nonneg).mp hmass
  have hinner_nonneg :
      ∀ d ∈ (Finset.univ.filter fun d : ZMod N => d ≠ 0),
        0 ≤ cyclicAPProduct k N f a d := by
    intro d _
    exact cyclicAPProduct_nonneg hf a d
  obtain ⟨d, hdmem, hdpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg hinner_nonneg).mp ha
  refine ⟨a, d, (Finset.mem_filter.mp hdmem).2, ?_⟩
  exact (cyclicAPProduct_pos_iff_of_nonneg hf a d).mp hdpos

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.ShortInterval
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

def cyclicAPVal {N : ℕ} [NeZero N] (a d : ZMod N) (j : ℕ) : ℕ :=
  (a + (j : ZMod N) * d).val

@[simp]
theorem cyclicAPVal_cast {N : ℕ} [NeZero N]
    (a d : ZMod N) (j : ℕ) :
    (cyclicAPVal a d j : ZMod N) = a + (j : ZMod N) * d :=
  ZMod.natCast_zmod_val _

theorem abs_secondDifference_le {L U z₀ z₁ z₂ : ℤ}
    (hz₀ : L ≤ z₀ ∧ z₀ ≤ U)
    (hz₁ : L ≤ z₁ ∧ z₁ ≤ U)
    (hz₂ : L ≤ z₂ ∧ z₂ ≤ U) :
    |z₂ - 2 * z₁ + z₀| ≤ 2 * (U - L) := by
  rw [abs_le]
  constructor <;> linarith

theorem cyclicAPVal_secondDifference_eq_zero {k N : ℕ} [NeZero N]
    (a d : ZMod N) (L U : ℤ)
    (hmem :
      ∀ i : ℕ, i < k →
        L ≤ cyclicAPVal a d i ∧ cyclicAPVal a d i ≤ U)
    (hwidth : 2 * (U - L) < (N : ℤ))
    (j : ℕ) (hj : j + 2 < k) :
    (cyclicAPVal a d (j + 2) : ℤ) -
        2 * cyclicAPVal a d (j + 1) +
        cyclicAPVal a d j = 0 := by
  let z : ℤ :=
    (cyclicAPVal a d (j + 2) : ℤ) -
      2 * cyclicAPVal a d (j + 1) +
      cyclicAPVal a d j
  apply Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) (x := z)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [z]
    push_cast
    simp only [cyclicAPVal_cast, Nat.cast_add, Nat.cast_ofNat]
    ring
  · exact lt_of_le_of_lt
      (abs_secondDifference_le
        (hmem j (by omega))
        (hmem (j + 1) (by omega))
        (hmem (j + 2) hj))
      hwidth

theorem eq_affine_of_secondDifference_zero
    (z : ℕ → ℤ) (k : ℕ)
    (hsecond :
      ∀ j : ℕ, j + 2 < k →
        z (j + 2) - 2 * z (j + 1) + z j = 0) :
    ∀ j : ℕ, j < k →
      z j = z 0 + (j : ℤ) * (z 1 - z 0) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
      intro
      ring
  | one =>
      intro
      ring
  | more j ihj ihj₁ =>
      intro hj
      have hj₀ : j < k := by omega
      have hj₁ : j + 1 < k := by omega
      have hs := hsecond j hj
      rw [ihj hj₀, ihj₁ hj₁] at hs
      push_cast at hs ⊢
      linarith

theorem cyclicAPVal_eq_affine {k N : ℕ} [NeZero N]
    (a d : ZMod N) (L U : ℤ)
    (hmem :
      ∀ j : ℕ, j < k →
        L ≤ cyclicAPVal a d j ∧ cyclicAPVal a d j ≤ U)
    (hwidth : 2 * (U - L) < (N : ℤ)) :
    ∀ j : ℕ, j < k →
      (cyclicAPVal a d j : ℤ) =
        cyclicAPVal a d 0 +
          (j : ℤ) *
            ((cyclicAPVal a d 1 : ℤ) - cyclicAPVal a d 0) := by
  apply eq_affine_of_secondDifference_zero
  intro j hj
  exact cyclicAPVal_secondDifference_eq_zero a d L U hmem hwidth j hj

theorem cyclicAPVal_one_sub_zero_ne_zero {N : ℕ} [NeZero N]
    (a d : ZMod N) (hd : d ≠ 0) :
    (cyclicAPVal a d 1 : ℤ) - cyclicAPVal a d 0 ≠ 0 := by
  intro hzero
  have hval : cyclicAPVal a d 1 = cyclicAPVal a d 0 := by
    exact_mod_cast sub_eq_zero.mp hzero
  have had : a + d = a := by
    apply ZMod.val_injective N
    simpa [cyclicAPVal] using hval
  apply hd
  apply add_left_cancel (a := a)
  simpa using had

theorem cyclicAPVal_isIntegerAP {k N : ℕ} [NeZero N]
    (a d : ZMod N) (hd : d ≠ 0) (L U : ℤ)
    (hmem :
      ∀ j : ℕ, j < k →
        L ≤ cyclicAPVal a d j ∧ cyclicAPVal a d j ≤ U)
    (hwidth : 2 * (U - L) < (N : ℤ)) :
    ∃ s : ℤ, s ≠ 0 ∧
      ∀ j : ℕ, j < k →
        (cyclicAPVal a d j : ℤ) =
          cyclicAPVal a d 0 + (j : ℤ) * s := by
  refine ⟨(cyclicAPVal a d 1 : ℤ) - cyclicAPVal a d 0,
    cyclicAPVal_one_sub_zero_ne_zero a d hd, ?_⟩
  exact cyclicAPVal_eq_affine a d L U hmem hwidth

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Results.Reciprocal
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem reciprocalTerm_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ reciprocalTerm A n := by
  classical
  unfold reciprocalTerm
  split_ifs <;> positivity

@[simp] theorem reciprocalTerm_zero (A : Set ℕ) : reciprocalTerm A 0 = 0 := by
  classical
  simp [reciprocalTerm]

theorem dyadic_sum_le {k m : ℕ} {S : Finset ℕ}
    (hS : APFree (S : Set ℕ) k)
    (hSm : ∀ n ∈ S, 2 ^ m ≤ n ∧ n < 2 ^ (m + 1)) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have hinterval : S ⊆ Finset.Icc (2 ^ m - 1 + 1) (2 ^ m - 1 + 2 ^ m) := by
    intro n hn
    have h := hSm n hn
    rw [pow_succ] at h
    apply Finset.mem_Icc.mpr
    omega
  have hcard := card_le_extremalNumber_of_interval hinterval hS
  calc
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ _n ∈ S, ((2 : ℝ) ^ m)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      apply inv_anti₀ (by positivity)
      exact_mod_cast (hSm n hn).1
    _ = (S.card : ℝ) / 2 ^ m := by simp [div_eq_mul_inv]
    _ ≤ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard

theorem reciprocal_sum_le_dyadic_tsum {k : ℕ}
    (hseries : Summable fun m : ℕ ↦ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m)
    {S : Finset ℕ} (hS : APFree (S : Set ℕ) k) (hpos : ∀ n ∈ S, n ≠ 0) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤
      ∑' m : ℕ, (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m := by
  classical
  calc
    (∑ n ∈ S, (n : ℝ)⁻¹) =
        ∑ m ∈ S.image (Nat.log 2), ∑ n ∈ S with Nat.log 2 n = m, (n : ℝ)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to (s := S) (g := Nat.log 2)
        (fun n hn ↦ Finset.mem_image.mpr ⟨n, hn, rfl⟩)
        (fun n : ℕ ↦ (n : ℝ)⁻¹)).symm
    _ ≤ ∑ m ∈ S.image (Nat.log 2), (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      apply dyadic_sum_le (hS.mono (by intro n hn; exact (Finset.mem_filter.mp hn).1))
      intro n hn
      obtain ⟨hn, heq⟩ := Finset.mem_filter.mp hn
      rw [← heq]
      exact ⟨Nat.pow_log_le_self 2 (hpos n hn), Nat.lt_pow_succ_log_self (by omega) n⟩
    _ ≤ ∑' m : ℕ, (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m :=
      hseries.sum_le_tsum _ (fun _ _ ↦ by positivity)

theorem summable_reciprocal_of_APFree {k : ℕ}
    (hseries : Summable fun m : ℕ ↦ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m)
    {A : Set ℕ} (hA : APFree A k) : Summable (reciprocalTerm A) := by
  classical
  apply summable_of_sum_le (fun n ↦ reciprocalTerm_nonneg A n)
    (c := ∑' m : ℕ, (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m)
  intro S
  let T := S.filter (fun n ↦ n ∈ A ∧ n ≠ 0)
  have hT : APFree (T : Set ℕ) k :=
    hA.mono (by intro n hn; exact (Finset.mem_filter.mp hn).2.1)
  have hpos : ∀ n ∈ T, n ≠ 0 := fun n hn ↦ (Finset.mem_filter.mp hn).2.2
  have heq : (∑ n ∈ S, reciprocalTerm A n) = ∑ n ∈ T, (n : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hmem : n ∈ A <;> by_cases hn0 : n = 0 <;>
      simp [reciprocalTerm, hmem, hn0]
  rw [heq]
  exact reciprocal_sum_le_dyadic_tsum hseries hT hpos

theorem hasAP_of_not_summable_reciprocal {k : ℕ}
    (hseries : Summable fun m : ℕ ↦ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m)
    {A : Set ℕ} (hA : ¬ Summable (reciprocalTerm A)) : HasAP A k := by
  by_contra hfree
  exact hA (summable_reciprocal_of_APFree hseries hfree)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Results.Statements
noncomputable section
namespace OAI

section

namespace Erdos3

end Erdos3

end

end OAI
end

