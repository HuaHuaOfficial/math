import Conjectures.Erdos.ProgressionsPort.G0015
import Conjectures.Erdos.ProgressionsPort.G0016

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.ScaledInputProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

theorem scaledInputWeightSum_pos (f : (J → ℝ) × (I → ℝ) → ℝ) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) (hM : 0 < scaledInputMass f S T) :
    0 < scaledInputWeightSum f S T := by
  have hp : 0 < (∏ i, S i) * (∏ j, T j) :=
    mul_pos (Finset.prod_pos fun i _ => hS i) (Finset.prod_pos fun j _ => hT j)
  have h := mul_pos hM hp
  rwa [scaledInputMass, div_mul_cancel₀ _ hp.ne'] at h

noncomputable def scaledInputPMF (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) :
    PMF ((I → ℤ) × (J → ℤ)) :=
  realWeightPMF (scaledIntegerWeight f S T) (fun _ => hf0 _)
    (scaledIntegerWeight_summable f S T hS hT hsupport) (scaledInputWeightSum_pos f S T hS hT hM)

theorem scaledInputPMF_apply (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T)
    (p : (I → ℤ) × (J → ℤ)) :
    (scaledInputPMF f hf0 S T hS hT hsupport hM p).toReal =
      scaledIntegerWeight f S T p / scaledInputWeightSum f S T :=
  realWeightPMF_apply _ _ _ _ p

noncomputable def integerImagePMF (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) :
    PMF (I → ℤ) :=
  (scaledInputPMF f hf0 S T hS hT hsupport hM).map (fun p => A *ᵥ p.1 + B *ᵥ p.2)

theorem integerImagePMF_apply (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) (v : I → ℤ) :
    (integerImagePMF A B f hf0 S T hS hT hsupport hM v).toReal =
      (∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v},
        scaledIntegerWeight f S T p.val) / scaledInputWeightSum f S T :=
  realWeightPMF_map_fiber _ _ _ _ _ v

theorem integerImagePMF_scaled (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) (v : I → ℤ) :
    (∏ i, P i) * (integerImagePMF A B f hf0 S T hS hT hsupport hM v).toReal =
      scaledIntegerFiberOutputMass A B S P T f v / scaledInputMass f S T := by
  rw [integerImagePMF_apply]
  have hSp : (∏ i, S i) ≠ 0 := (Finset.prod_pos fun i _ => hS i).ne'
  have hTp : (∏ j, T j) ≠ 0 := (Finset.prod_pos fun j _ => hT j).ne'
  have hZ : (∑' p, scaledIntegerWeight f S T p) ≠ 0 :=
    (scaledInputWeightSum_pos f S T hS hT hM).ne'
  unfold scaledIntegerFiberOutputMass scaledInputMass scaledInputWeightSum
  field_simp [hSp, hTp, hZ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CubeResidueSupport
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

def integerScalarCubeValue {I : Type*} [Fintype I] (x : Option I → ℤ) (t : Finset I) : ℤ :=
  x none + ∑ i ∈ t, x (some i)

def IntegerScalarCube {I : Type*} [Fintype I] (L : ℕ) (x : Option I → ℤ) : Prop :=
  ∀ t : Finset I, 0 ≤ integerScalarCubeValue x t ∧ integerScalarCubeValue x t < L

abbrev IntegerScalarCubeBox (I : Type*) (L : ℕ) :=
  Option I → Finset.Ico (-(L : ℤ)) (L : ℤ)

noncomputable def integerScalarCubeSet (I : Type*) [Fintype I] (L : ℕ) :
    Finset (IntegerScalarCubeBox I L) := by
  classical
  exact Finset.univ.filter (fun x => IntegerScalarCube L (fun i => (x i : ℤ)))

theorem mem_integerScalarCubeSet {I : Type*} [Fintype I] (L : ℕ)
    (x : IntegerScalarCubeBox I L) :
    x ∈ integerScalarCubeSet I L ↔ IntegerScalarCube L (fun i => (x i : ℤ)) := by
  classical
  simp [integerScalarCubeSet]

theorem integerScalarCube_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} {x : Option I → ℤ} (hx : IntegerScalarCube L x) (i : Option I) :
    -(L : ℤ) < x i ∧ x i < L := by
  have h0 := hx ∅
  simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at h0
  cases i with
  | none => omega
  | some i =>
    have h1 := hx {i}
    simp only [integerScalarCubeValue, Finset.sum_singleton] at h1
    omega

theorem integerScalarCubeValue_cast {I : Type*} [Fintype I] [DecidableEq I]
    (x : Option I → ℤ) (t : Finset I) :
    scalarCubeValue (fun i => (x i : ℝ)) t = (integerScalarCubeValue x t : ℝ) := by
  simp [scalarCubeValue, integerScalarCubeValue, Fintype.sum_option, booleanFeature, ite_mul]

theorem integerScalarCube_small_positive {I : Type*} [Fintype I] {L H : ℕ}
    (hH : 0 < H) (hHL : (Fintype.card I + 1) * H ≤ L) (x : Option I → Fin H) :
    IntegerScalarCube L (fun i => ((x i).val : ℤ)) := by
  intro t
  have ht : t.card ≤ Fintype.card I := Finset.card_le_univ t
  have hx (i : Option I) : (0 : ℤ) ≤ (x i).val ∧ ((x i).val : ℤ) ≤ (H : ℤ) - 1 := by
    exact ⟨Nat.cast_nonneg _, by have := (x i).isLt; omega⟩
  have hsum0 : (0 : ℤ) ≤ ∑ i ∈ t, ((x (some i)).val : ℤ) :=
    Finset.sum_nonneg (fun i _ => (hx (some i)).1)
  have hsum : (∑ i ∈ t, ((x (some i)).val : ℤ)) ≤ (t.card : ℤ) * ((H : ℤ) - 1) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ t) => (hx (some i)).2))
  have hHL' : ((Fintype.card I : ℤ) + 1) * H ≤ L := by exact_mod_cast hHL
  have ht' : (t.card : ℤ) ≤ Fintype.card I := by exact_mod_cast ht
  have hH' : (1 : ℤ) ≤ H := by exact_mod_cast hH
  dsimp [integerScalarCubeValue]
  constructor
  · exact add_nonneg (hx none).1 hsum0
  · have h0 := (hx none).2
    have hmul := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hH')
    nlinarith [show (0 : ℤ) ≤ Fintype.card I from Nat.cast_nonneg _]

end Erdos3


namespace Erdos3

def integerScalarCubeBoxZero (I : Type*) (L : ℕ) (hL : 0 < L) : IntegerScalarCubeBox I L :=
  fun _ => ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast hL⟩⟩

theorem integerScalarCubeSet_nonempty (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L) :
    (integerScalarCubeSet I L).Nonempty := by
  refine ⟨integerScalarCubeBoxZero I L hL, (mem_integerScalarCubeSet L _).mpr ?_⟩
  intro t
  simp only [integerScalarCubeValue, integerScalarCubeBoxZero, Finset.sum_const_zero, add_zero]
  exact ⟨le_rfl, by exact_mod_cast hL⟩

theorem integerScalarCubeBox_card (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) :
    Fintype.card (IntegerScalarCubeBox I L) = (2 * L) ^ (Fintype.card I + 1) := by
  change Fintype.card (Option I → Finset.Ico (-(L : ℤ)) (L : ℤ)) = _
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Int.card_Ico]
  congr 1
  omega

theorem integerScalarCubeSet_card_lower (I : Type*) [Fintype I] [DecidableEq I] (L H : ℕ)
    (hH : 0 < H) (hHL : (Fintype.card I + 1) * H ≤ L) :
    H ^ (Fintype.card I + 1) ≤ (integerScalarCubeSet I L).card := by
  classical
  have hHL' : H ≤ L := by nlinarith
  let point (x : Option I → Fin H) : IntegerScalarCubeBox I L := fun i =>
    ⟨((x i).val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by have := (x i).isLt; omega⟩⟩
  have hpoint (x : Option I → Fin H) : point x ∈ integerScalarCubeSet I L :=
    (mem_integerScalarCubeSet L _).mpr (integerScalarCube_small_positive hH hHL x)
  let e : (Option I → Fin H) → ↥(integerScalarCubeSet I L) := fun x => ⟨point x, hpoint x⟩
  have he : Function.Injective e := by
    intro x y h
    funext i
    apply Fin.ext
    have hi := congrArg (fun z : ↥(integerScalarCubeSet I L) => (z.val i : ℤ)) h
    change ((x i).val : ℤ) = ((y i).val : ℤ) at hi
    exact_mod_cast hi
  have hc := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] using hc

theorem nat_div_half_lower {L n : ℕ} (hn : 0 < n) (hL : n ≤ L) :
    L ≤ 2 * n * (L / n) := by
  have hd : 0 < L / n := Nat.div_pos hL hn
  have hm := Nat.mod_lt L hn
  have he := Nat.div_add_mod L n
  nlinarith


theorem integerScalarCube_iff_supported (q L : ℕ) (x : Option (Fin q) → ℤ) :
    IntegerScalarCube L x ↔ ∀ ω : Fin q → Bool,
      x none + cubeShift (fun i => x (some i)) ω ∈ Set.Ico (0 : ℤ) (L : ℤ) := by
  classical
  constructor
  · intro h ω
    have hx := h (Finset.univ.filter (fun i => ω i))
    simpa only [integerScalarCubeValue, Finset.sum_filter, cubeShift, Set.mem_Ico] using hx
  · intro h t
    have hx := h (fun i => decide (i ∈ t))
    simpa [integerScalarCubeValue, cubeShift] using hx

noncomputable def integerScalarCubeEquiv (q L : ℕ) :
    ↥(integerScalarCubeSet (Fin q) L) ≃ SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ)) where
  toFun x := ⟨(fun i => (x.val (some i) : ℤ), (x.val none : ℤ)),
    (integerScalarCube_iff_supported q L _).mp ((mem_integerScalarCubeSet L _).mp x.property)⟩
  invFun p := by
    let v : Option (Fin q) → ℤ := fun | none => p.val.2 | some i => p.val.1 i
    have hv : IntegerScalarCube L v := (integerScalarCube_iff_supported q L v).mpr p.property
    let x : IntegerScalarCubeBox (Fin q) L := fun i =>
      ⟨v i, Finset.mem_Ico.mpr ⟨(integerScalarCube_coordinates hv i).1.le,
        (integerScalarCube_coordinates hv i).2⟩⟩
    exact ⟨x, (mem_integerScalarCubeSet L x).mpr hv⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    cases i <;> rfl
  right_inv p := by
    apply Subtype.ext
    rfl


noncomputable def integerScalarCubeReference (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L) :
    FiniteProbabilityWeights (IntegerScalarCubeBox I L) := by
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  exact FiniteProbabilityWeights.uniform _

theorem integerScalarCubeReference_mass (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L) :
    (integerScalarCubeReference I L hL).mass (integerScalarCubeSet I L) =
      ((integerScalarCubeSet I L).card : ℝ) / Fintype.card (IntegerScalarCubeBox I L) := by
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  unfold integerScalarCubeReference
  exact FiniteProbabilityWeights.uniform_mass _

theorem integerScalarCubeReference_mass_pos (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L) :
    0 < (integerScalarCubeReference I L hL).mass (integerScalarCubeSet I L) := by
  rw [integerScalarCubeReference_mass, integerScalarCubeBox_card]
  exact div_pos (by exact_mod_cast (integerScalarCubeSet_nonempty I L hL).card_pos)
    (by positivity)

noncomputable def integerScalarCubeDensityCap (I : Type*) [Fintype I] : ℝ :=
  (4 * (Fintype.card I + 1 : ℕ) : ℝ) ^ (Fintype.card I + 1)

theorem integerScalarCubeDensityCap_pos (I : Type*) [Fintype I] :
    0 < integerScalarCubeDensityCap I := by
  unfold integerScalarCubeDensityCap
  positivity

theorem integerScalarCubeReference_mass_lower (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L)
    (hsize : Fintype.card I + 1 ≤ L) :
    (integerScalarCubeDensityCap I)⁻¹ ≤
      (integerScalarCubeReference I L hL).mass (integerScalarCubeSet I L) := by
  let n := Fintype.card I + 1
  let H := L / n
  have hn : 0 < n := by dsimp [n]; omega
  have hH : 0 < H := Nat.div_pos hsize hn
  have hHL : n * H ≤ L := Nat.mul_div_le L n
  have hc := integerScalarCubeSet_card_lower I L H hH hHL
  have hfloor : (L : ℝ) ≤ 2 * (n : ℝ) * (H : ℝ) := by
    exact_mod_cast nat_div_half_lower hn hsize
  have hratio : 1 / (4 * (n : ℝ)) ≤ (H : ℝ) / (2 * (L : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  calc
    _ = (1 / (4 * (n : ℝ))) ^ n := by
      simp only [integerScalarCubeDensityCap, n, one_div, inv_pow]
    _ ≤ ((H : ℝ) / (2 * (L : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hratio n
    _ = (H : ℝ) ^ n / (2 * (L : ℝ)) ^ n := div_pow _ _ _
    _ ≤ _ := by
      rw [integerScalarCubeReference_mass, integerScalarCubeBox_card]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

noncomputable def integerScalarCubeWeights (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L) :
    FiniteProbabilityWeights (IntegerScalarCubeBox I L) := by
  classical
  exact (integerScalarCubeReference I L hL).condition (integerScalarCubeSet I L)
    (integerScalarCubeReference_mass_pos I L hL)

theorem integerScalarCubeWeights_weight_le (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) (hL : 0 < L)
    (hsize : Fintype.card I + 1 ≤ L) (x : IntegerScalarCubeBox I L) :
    (integerScalarCubeWeights I L hL).weight x ≤
      integerScalarCubeDensityCap I * (Fintype.card (IntegerScalarCubeBox I L) : ℝ)⁻¹ := by
  classical
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  have h := FiniteProbabilityWeights.uniform_condition_weight_le (integerScalarCubeSet I L)
    (integerScalarCubeReference_mass_pos I L hL) ((integerScalarCubeDensityCap I)⁻¹)
    (inv_pos.mpr (integerScalarCubeDensityCap_pos I))
    (integerScalarCubeReference_mass_lower I L hL hsize) x
  simpa only [integerScalarCubeWeights, integerScalarCubeReference, inv_inv] using h


noncomputable def scalarCubeResidueSet (I : Type*) [Fintype I] (L : ℕ)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) : Finset (IntegerScalarCubeBox I L) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, ((x i : ℤ) : ZMod (m i)) = r i)

theorem mem_scalarCubeResidueSet {I : Type*} [Fintype I] (L : ℕ)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (x : IntegerScalarCubeBox I L) :
    x ∈ scalarCubeResidueSet I L m r ↔ ∀ i, ((x i : ℤ) : ZMod (m i)) = r i := by
  classical
  simp only [scalarCubeResidueSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem scalarResiduePoint_bound (m H : ℕ) (hm : 0 < m) (r : ZMod m) (x : Fin H) :
    r.val + m * x.val < m * H := by
  let : NeZero m := ⟨hm.ne'⟩
  have hr := ZMod.val_lt r
  have hx := x.isLt
  nlinarith

theorem scalarResiduePoint_cast (m : ℕ) (hm : 0 < m) (r : ZMod m) (x : ℕ) :
    ((r.val + m * x : ℕ) : ZMod m) = r := by
  let : NeZero m := ⟨hm.ne'⟩
  simp

theorem scalarCubeResidueSet_card_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L M H : ℕ) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hH : 0 < H)
    (hbudget : (Fintype.card I + 1) * (M * H) ≤ L) :
    H ^ (Fintype.card I + 1) ≤ ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r).card := by
  classical
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hML : M * H ≤ L := by nlinarith
  let point (x : Option I → Fin H) (i : Option I) : Fin (M * H) :=
    ⟨(r i).val + m i * (x i).val,
      (scalarResiduePoint_bound (m i) H (hm i) (r i) (x i)).trans_le (Nat.mul_le_mul_right H (hmM i))⟩
  let tuple (x : Option I → Fin H) : IntegerScalarCubeBox I L := fun i =>
    ⟨((point x i).val : ℤ), Finset.mem_Ico.mpr
      ⟨by omega, by have := (point x i).isLt; omega⟩⟩
  have hmem (x : Option I → Fin H) :
      tuple x ∈ (integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r := by
    apply Finset.mem_inter.mpr
    constructor
    · exact (mem_integerScalarCubeSet L _).mpr
        (integerScalarCube_small_positive (Nat.mul_pos hM hH) hbudget (point x))
    · apply (mem_scalarCubeResidueSet L m r _).mpr
      intro i
      change ((((r i).val + m i * (x i).val : ℕ) : ℤ) : ZMod (m i)) = r i
      simpa only [Int.cast_natCast] using scalarResiduePoint_cast (m i) (hm i) (r i) (x i).val
  let e : (Option I → Fin H) → ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) :=
    fun x => ⟨tuple x, hmem x⟩
  have he : Function.Injective e := by
    intro x y h
    funext i
    apply Fin.ext
    have hi := congrArg (fun z : ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) =>
      (z.val i : ℤ)) h
    change (((r i).val + m i * (x i).val : ℕ) : ℤ) = (((r i).val + m i * (y i).val : ℕ) : ℤ) at hi
    have hi' : (r i).val + m i * (x i).val = (r i).val + m i * (y i).val := by exact_mod_cast hi
    exact mul_left_cancel₀ (hm i).ne' (Nat.add_left_cancel hi')
  have hc := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] using hc


open scoped BigOperators Classical

theorem integerScalarCubeWeights_root_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {H : ℕ} (hH : 0 < H) (z : IntegerScalarCubeBox α H)
    (hz : (integerScalarCubeWeights α H hH).weight z ≠ 0) :
    0 ≤ (z none : ℤ) ∧ (z none : ℤ) ≤ ((H - 1 : ℕ) : ℤ) := by
  have hmem : z ∈ integerScalarCubeSet α H := by
    by_contra hn
    apply hz
    simp only [integerScalarCubeWeights, FiniteProbabilityWeights.condition,
      hn, ite_false, zero_div]
  have hr := ((mem_integerScalarCubeSet H z).mp hmem) ∅
  simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at hr
  exact ⟨hr.1, by omega⟩

theorem integerScalarCubePi_root_bounds {G : Type*} [Fintype G]
    (H : G → ℕ) (hH : ∀ g, 0 < H g)
    (z : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hz : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight z ≠ 0)
    (g : G) :
    0 ≤ (z g none : ℤ) ∧ (z g none : ℤ) ≤ ((H g - 1 : ℕ) : ℤ) := by
  apply integerScalarCubeWeights_root_bounds (hH g) (z g)
  change (∏ g, (integerScalarCubeWeights Empty (H g) (hH g)).weight (z g)) ≠ 0 at hz
  exact Finset.prod_ne_zero_iff.mp hz g (Finset.mem_univ g)

theorem integerScalarCubePi_root_real_bounds {G : Type*} [Fintype G]
    (H : G → ℕ) (hH : ∀ g, 0 < H g)
    (z : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hz : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight z ≠ 0)
    (g : G) :
    0 ≤ ((z g none : ℤ) : ℝ) ∧ ((z g none : ℤ) : ℝ) ≤ ((H g - 1 : ℕ) : ℝ) := by
  have hb := integerScalarCubePi_root_bounds H hH z hz g
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem affineKernelEndpoint_error {H S step z : ℝ} (lower : ℝ)
    (hH : 0 < H) (hS : 0 < S) (hz0 : 0 ≤ z) (hzH : z ≤ H - 1)
    (hstep : 0 ≤ step) (hwidth : step * (H - 1) ≤ S) :
    |(lower + step * z) / S - (lower + step * (H - 1) * (z / H)) / S| ≤ 1 / H := by
  have he : (lower + step * z) / S - (lower + step * (H - 1) * (z / H)) / S =
      (step * z / S) / H := by
    field_simp
    ring
  rw [he, abs_of_nonneg (div_nonneg (div_nonneg (mul_nonneg hstep hz0) hS.le) hH.le)]
  apply div_le_div_of_nonneg_right _ hH.le
  apply (div_le_one hS).mpr
  exact (mul_le_mul_of_nonneg_left hzH hstep).trans hwidth

theorem affineKernelEndpoint_error_nat {H : ℕ} {S step z : ℝ} (lower : ℝ)
    (hH : 0 < H) (hS : 0 < S) (hz0 : 0 ≤ z) (hzH : z ≤ ((H - 1 : ℕ) : ℝ))
    (hstep : 0 ≤ step) (hwidth : step * ((H - 1 : ℕ) : ℝ) ≤ S) :
    |(lower + step * z) / S -
      (lower + step * ((H - 1 : ℕ) : ℝ) * (z / H)) / S| ≤ 1 / H := by
  have hcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
  rw [hcast] at hzH hwidth ⊢
  exact affineKernelEndpoint_error lower (Nat.cast_pos.mpr hH) hS hz0 hzH hstep hwidth

end Erdos3


namespace Erdos3

def scalarCubeDifferenceMatrix {I J : Type*} {L : ℕ}
    (x : J → IntegerScalarCubeBox I L) : Matrix I J ℤ :=
  sampledColumnMatrix (fun _j y i => (y (some i) : ℤ)) x

def scalarCubeLargeCokernelEvent {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {L : ℕ} (B : ℕ) (x : J → IntegerScalarCubeBox I L) : Prop :=
  (∃ s : I → J, ((scalarCubeDifferenceMatrix x).submatrix id s).det ≠ 0) ∧
    B < integerCokernelExponent (scalarCubeDifferenceMatrix x).mulVecLin.range

theorem scalarCube_largeCokernel_probability_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (L B : ℕ) (hL : 0 < L) (hsize : Fintype.card I + 1 ≤ L) (hB : 0 < B)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (scalarCubeLargeCokernelEvent B) ≤
      (integerScalarCubeDensityCap I * (1 + ((Fintype.card I).factorial : ℝ))) ^
        Fintype.card J / (B : ℝ) := by
  let R := (Fintype.card I).factorial * L ^ Fintype.card I
  have hbound := boxCokernel_probability_le
    (I := I) (J := J) (K := Option I) Option.some (Option.some_injective I)
    (fun _ => -(L : ℤ)) (fun _ => (L : ℤ)) (fun _ => by omega)
    (fun _ => integerScalarCubeWeights I L hL) B R hB
    (integerScalarCubeDensityCap I) ((Fintype.card I).factorial : ℝ)
    (integerScalarCubeDensityCap_pos I).le (Nat.cast_nonneg _) hJ
    (fun _ x => integerScalarCubeWeights_weight_le I L hL hsize x) (fun _ => ?_)
  · apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans hbound
    intro x hx
    apply nonzeroMinor_largeCokernelEvent _ x B L _ hx.1 hx.2
    intro i j
    have h := Finset.mem_Ico.mp (x j (some i)).property
    have ha : |(x j (some i) : ℤ)| ≤ (L : ℤ) := abs_le.mpr ⟨h.1, h.2.le⟩
    have hn : (((x j (some i) : ℤ).natAbs : ℕ) : ℤ) ≤ (L : ℤ) := by
      simpa only [Int.natCast_natAbs] using ha
    exact_mod_cast hn
  · have h := nat_monomial_root_le (Fintype.card I) (Fintype.card I).factorial L
      Fintype.card_pos (Nat.factorial_pos _)
    apply h.trans
    push_cast
    nlinarith [show (0 : ℝ) ≤ (Fintype.card I).factorial from Nat.cast_nonneg _]


open scoped BigOperators

theorem integerScalarCubeWeights_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L : ℕ) (hL : 0 < L) (f : IntegerScalarCubeBox I L → ℝ) :
    (integerScalarCubeWeights I L hL).mean f = 𝔼 x : integerScalarCubeSet I L, f x := by
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  exact FiniteProbabilityWeights.uniform_condition_mean (integerScalarCubeSet I L)
    (integerScalarCubeReference_mass_pos I L hL) f

theorem integerScalarCubeWeights_supported_mean (q L : ℕ) (hL : 0 < L)
    (f : ((Fin q → ℤ) × ℤ) → ℝ) :
    (integerScalarCubeWeights (Fin q) L hL).mean
        (fun x => f (fun i => (x (some i) : ℤ), (x none : ℤ))) =
      𝔼 p : SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ)), f p.val := by
  rw [integerScalarCubeWeights_mean]
  exact Fintype.expect_equiv (integerScalarCubeEquiv q L) _ _ (fun _ => rfl)

end Erdos3


namespace Erdos3

noncomputable def scalarCubeResidueDensityCap (I : Type*) [Fintype I] (M : ℕ) : ℝ :=
  (4 * (Fintype.card I + 1 : ℕ) * (M : ℝ)) ^ (Fintype.card I + 1)

theorem scalarCubeResidueDensityCap_pos (I : Type*) [Fintype I] (M : ℕ) (hM : 0 < M) :
    0 < scalarCubeResidueDensityCap I M := by
  unfold scalarCubeResidueDensityCap
  positivity

theorem scalarCubeResidueReference_mass_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    (scalarCubeResidueDensityCap I M)⁻¹ ≤
      (integerScalarCubeReference I L hL).mass
        ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) := by
  let n := Fintype.card I + 1
  let H := L / (n * M)
  have hn : 0 < n := by dsimp [n]; omega
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hH : 0 < H := Nat.div_pos hsize (Nat.mul_pos hn hM)
  have hHL : n * (M * H) ≤ L := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le L (n * M)
  have hc := scalarCubeResidueSet_card_lower I L M H m r hm hmM hH hHL
  have hfloor : (L : ℝ) ≤ 2 * ((n : ℝ) * M) * (H : ℝ) := by
    exact_mod_cast nat_div_half_lower (Nat.mul_pos hn hM) hsize
  have hratio : 1 / (4 * (n : ℝ) * M) ≤ (H : ℝ) / (2 * (L : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  calc
    _ = (1 / (4 * (n : ℝ) * M)) ^ n := by
      simp only [scalarCubeResidueDensityCap, n, one_div, inv_pow]
    _ ≤ ((H : ℝ) / (2 * (L : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hratio n
    _ = (H : ℝ) ^ n / (2 * (L : ℝ)) ^ n := div_pow _ _ _
    _ ≤ _ := by
      unfold integerScalarCubeReference
      rw [FiniteProbabilityWeights.uniform_mass, integerScalarCubeBox_card]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

theorem scalarCubeResidue_mass_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    (scalarCubeResidueDensityCap I M)⁻¹ ≤
      (integerScalarCubeWeights I L hL).mass (scalarCubeResidueSet I L m r) := by
  exact (scalarCubeResidueReference_mass_lower I L M hL m r hm hmM hsize).trans
    (FiniteProbabilityWeights.mass_inter_le_condition_mass _ _ _ _)

theorem scalarCubeResidue_mass_pos (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    0 < (integerScalarCubeWeights I L hL).mass (scalarCubeResidueSet I L m r) :=
  (inv_pos.mpr (scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none)))).trans_le
    (scalarCubeResidue_mass_lower I L M hL m r hm hmM hsize)


open scoped BigOperators

noncomputable def scalarCubeResidueWeights (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    FiniteProbabilityWeights (IntegerScalarCubeBox I L) := by
  classical
  exact (integerScalarCubeWeights I L hL).condition (scalarCubeResidueSet I L m r)
    (scalarCubeResidue_mass_pos I L M hL m r hm hmM hsize)

theorem scalarCubeResidueWeights_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) (f : IntegerScalarCubeBox I L → ℝ) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean f =
      𝔼 x : ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r), f x := by
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  exact FiniteProbabilityWeights.uniform_condition_condition_mean _ _
    (integerScalarCubeReference_mass_pos I L hL)
    (scalarCubeResidue_mass_pos I L M hL m r hm hmM hsize) f

theorem scalarCubeResidueWeights_weight_le (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) (x : IntegerScalarCubeBox I L) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).weight x ≤
      scalarCubeResidueDensityCap I M * (integerScalarCubeWeights I L hL).weight x := by
  have hcap := scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none))
  have h := FiniteProbabilityWeights.condition_weight_le _ _
    (scalarCubeResidue_mass_pos I L M hL m r hm hmM hsize)
    (scalarCubeResidueDensityCap I M)⁻¹ (inv_pos.mpr hcap)
    (scalarCubeResidue_mass_lower I L M hL m r hm hmM hsize) x
  simpa only [scalarCubeResidueWeights, inv_inv] using h

theorem scalarCubeResidue_pi_eventProbability_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (L M : ℕ) (hL : 0 < L) (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) (E : (J → IntegerScalarCubeBox I L) → Prop) :
    (FiniteProbabilityWeights.pi (fun j =>
      scalarCubeResidueWeights I L M hL (m j) (r j) (hm j) (hmM j) hsize)).eventProbability E ≤
      (scalarCubeResidueDensityCap I M) ^ Fintype.card J *
        (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability E := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    FiniteProbabilityWeights.pi_eventProbability_le
      (fun j => scalarCubeResidueWeights I L M hL (m j) (r j) (hm j) (hmM j) hsize)
      (fun _ : J => integerScalarCubeWeights I L hL) (fun _ => scalarCubeResidueDensityCap I M)
      (fun j x => scalarCubeResidueWeights_weight_le I L M hL (m j) (r j) (hm j) (hmM j) hsize x) E

end Erdos3


namespace Erdos3

theorem scalarCubeResidueWeights_support (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I+1)*M ≤ L)
    (x : IntegerScalarCubeBox I L)
    (hx : (scalarCubeResidueWeights I L M hL m r hm hmM hsize).weight x ≠ 0) :
    ∀ i, ((x i : ℤ) : ZMod (m i)) = r i := by
  classical
  apply (mem_scalarCubeResidueSet L m r x).mp
  by_contra hnot
  apply hx
  simp only [scalarCubeResidueWeights, FiniteProbabilityWeights.condition, hnot, ite_false, zero_div]

theorem scalarCubeResiduePi_support {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I+1)*M j ≤ L j)
    (x : ∀ j, IntegerScalarCubeBox I (L j))
    (hx : (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).weight x ≠ 0) :
    ∀ j i, ((x j i : ℤ) : ZMod (m j i)) = r j i := by
  intro j
  apply scalarCubeResidueWeights_support I (L j) (M j) (hL j) (m j) (r j) (hm j) (hmM j) (hsize j) (x j)
  intro hz
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) hz

theorem scalarCubeResiduePi_condition {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I+1)*M j ≤ L j) :
    FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j)) =
      (FiniteProbabilityWeights.pi (fun j => integerScalarCubeWeights I (L j) (hL j))).condition
        (FiniteProbabilityWeights.piRestrictionSet (fun j => scalarCubeResidueSet I (L j) (m j) (r j)))
        (FiniteProbabilityWeights.piRestriction_mass_pos _ _
          (fun j => scalarCubeResidue_mass_pos I (L j) (M j) (hL j) (m j) (r j) (hm j) (hmM j) (hsize j))) :=
  FiniteProbabilityWeights.pi_condition _ _ _

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ScalarCubeGridCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def scalarCubeGrid {I J : Type*} {N L : ℕ} (e : J × Option I ≃ Fin N)
    (x : J → IntegerScalarCubeBox I L) : Fin N → ℤ :=
  fun i => (x (e.symm i).1 (e.symm i).2 : ℤ)

theorem scalarCubeGrid_injective {I J : Type*} {N L : ℕ} (e : J × Option I ≃ Fin N) :
    Function.Injective (scalarCubeGrid (L := L) e) := by
  intro x y h
  funext j i
  apply Subtype.ext
  have hi := congrFun h (e (j, i))
  simpa only [scalarCubeGrid, e.symm_apply_apply] using hi

theorem scalarCubeGrid_bounds {I J : Type*} {N L : ℕ} (e : J × Option I ≃ Fin N)
    (x : J → IntegerScalarCubeBox I L) (i : Fin N) :
    -(L : ℤ) ≤ scalarCubeGrid e x i ∧ scalarCubeGrid e x i < L :=
  Finset.mem_Ico.mp (x (e.symm i).1 (e.symm i).2).property

theorem scalarCubeGrid_weight_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {N : ℕ}
    (e : J × Option I ≃ Fin N) (L : ℕ) (hL : 0 < L) (hsize : Fintype.card I + 1 ≤ L)
    (x : J → IntegerScalarCubeBox I L) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).weight x ≤
      (integerScalarCubeDensityCap I) ^ Fintype.card J * ((L : ℝ) ^ N)⁻¹ := by
  have hN : (Fintype.card I + 1) * Fintype.card J = N := by
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.mul_comm] using
      Fintype.card_congr e
  have hs (j : J) : (integerScalarCubeWeights I L hL).weight (x j) ≤
      integerScalarCubeDensityCap I * ((L : ℝ) ^ (Fintype.card I + 1))⁻¹ := by
    have h := integerScalarCubeWeights_weight_le I L hL hsize (x j)
    rw [integerScalarCubeBox_card] at h
    push_cast at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (integerScalarCubeDensityCap_pos I).le
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg L)
    nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
  change (∏ j, (integerScalarCubeWeights I L hL).weight (x j)) ≤ _
  calc
    _ ≤ ∏ _j : J, integerScalarCubeDensityCap I * ((L : ℝ) ^ (Fintype.card I + 1))⁻¹ :=
      Finset.prod_le_prod₀ (fun j _ => (integerScalarCubeWeights I L hL).nonneg (x j))
        (fun j _ => hs j)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, mul_pow, ← inv_pow, ← pow_mul, hN]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedJetColumns
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def frozenTupleCoordinate {Z P : Type*} (z : Z → ℝ) : Z ⊕ P → MvPolynomial P ℝ
  | .inl j => MvPolynomial.C (z j)
  | .inr i => MvPolynomial.X i

theorem frozenTupleCoordinate_eval {Z P : Type*} (z : Z → ℝ) (x : P → ℝ) (i : Z ⊕ P) :
    MvPolynomial.eval x (frozenTupleCoordinate z i) = Sum.elim z x i := by
  cases i <;> simp [frozenTupleCoordinate]

theorem frozenTupleCoordinate_mass_le {Z P : Type*} (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1) (i : Z ⊕ P) :
    realPolynomialMass (frozenTupleCoordinate z i) ≤ 1 := by
  cases i with
  | inl j => exact (realPolynomialMass_C (z j)).le.trans (hz j)
  | inr i => exact (realPolynomialMass_X i).le

theorem frozenTupleCoordinate_degree_le {Z P : Type*} (z : Z → ℝ) (i : Z ⊕ P) :
    (frozenTupleCoordinate z i).totalDegree ≤ 1 := by
  cases i <;> simp [frozenTupleCoordinate]

noncomputable def normalizedJetColumn {Z P K α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (s : Finset α) : MvPolynomial P ℝ :=
  booleanJetColumnPolynomial e (fun k r => frozenTupleCoordinate z (input k r)) s

theorem normalizedJetColumn_degree_le {Z P K α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (s : Finset α)
    {d : ℕ} (hd : e.sum (fun _ n => n) ≤ d) : (normalizedJetColumn e input z s).totalDegree ≤ d := by
  simpa only [normalizedJetColumn, Nat.mul_one] using booleanJetColumnPolynomial_degree_le e _ s hd
    (fun k r => frozenTupleCoordinate_degree_le z (input k r))

theorem normalizedJetColumn_mass_le {Z P K α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (s : Finset α) {d : ℕ} (hd : e.sum (fun _ n => n) ≤ d) :
    realPolynomialMass (normalizedJetColumn e input z s) ≤
      (2 : ℝ)^Fintype.card α * ((Fintype.card α : ℝ)+1)^d := by
  have he := booleanJetColumnPolynomial_mass_le e _ s hd (A := 1) (by simp)
    (fun k r => frozenTupleCoordinate_mass_le z hz (input k r))
  simp only [mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_le_univ s)) (by positivity))

theorem normalizedJetColumns_apply_coefficients {Z P K α O J : Type*}
    [Fintype α] [DecidableEq α] [Fintype O] [Fintype J]
    (e : J → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (rows : O → Finset α)
    (x : P → ℝ) (c : J → ℝ) (o : O) :
    polynomialColumns (fun o j => normalizedJetColumn (e j) input z (rows o)) x c o =
      booleanCoefficient (fun t => ∑ j, c j * ∏ k ∈ (e j).support,
        (normalizedCubeTuple input z x t k)^e j k) (rows o) := by
  simpa only [normalizedJetColumn, frozenTupleCoordinate_eval, normalizedCubeTuple] using
    booleanJetColumns_apply_coefficients e (fun k r => frozenTupleCoordinate z (input k r)) rows x c o

noncomputable def normalizedJetMass (α : Type*) [Fintype α] (d : ℕ) : ℝ≥0 :=
  2^Fintype.card α * (Fintype.card α+1)^d

theorem normalizedJetColumns_lipschitzOn_box {Z P K α O J : Type*}
    [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype O] [Fintype J]
    (e : J → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : O → Finset α) {d : ℕ} (hd : ∀ j, (e j).sum (fun _ n => n) ≤ d) :
    LipschitzOnWith (Fintype.card J * polynomialBoxLip (Fintype.card P) d (normalizedJetMass α d))
      (polynomialColumns (fun o j => normalizedJetColumn (e j) input z (rows o))) (Metric.closedBall 0 1) := by
  apply polynomialColumns_lipschitzOn_box _ (fun o j => normalizedJetColumn_degree_le (e j) input z (rows o) (hd j))
  intro o j
  change realPolynomialMass (normalizedJetColumn (e j) input z (rows o)) ≤
    (2 : ℝ)^Fintype.card α * (Fintype.card α+1)^d
  exact normalizedJetColumn_mass_le (e j) input z hz (rows o) (hd j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScalarCubeMinorPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarCubeMinorPolynomial {I J : Type*} [Fintype I] [DecidableEq I]
    {N : ℕ} (e : J × Option I ≃ Fin N) (s : I → J) : MvPolynomial (Fin N) ℝ :=
  (coordinateMatrixPolynomial (fun i j => e (s j, some i))).det

noncomputable def scalarCubeMinorTestPoint {I J : Type*} [DecidableEq J]
    {N : ℕ} (e : J × Option I ≃ Fin N) (s : I → J) : Fin N → ℝ := fun k =>
  match (e.symm k).2 with
  | none => 0
  | some i => if (e.symm k).1 = s i then 1 else 0

theorem scalarCubeMinorTestPoint_bound {I J : Type*} [DecidableEq J]
    {N : ℕ} (e : J × Option I ≃ Fin N) (s : I → J) (k : Fin N) :
    |scalarCubeMinorTestPoint e s k| ≤ 1 := by
  unfold scalarCubeMinorTestPoint
  split
  · norm_num
  · split_ifs <;> norm_num

theorem scalarCubeMinorPolynomial_test_value {I J : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq J] {N : ℕ}
    (e : J × Option I ≃ Fin N) (s : I → J) (hs : Function.Injective s) :
    MvPolynomial.eval (scalarCubeMinorTestPoint e s) (scalarCubeMinorPolynomial e s) = 1 := by
  rw [scalarCubeMinorPolynomial, coordinateMatrixPolynomial_eval]
  have hm : ((fun i j => scalarCubeMinorTestPoint e s (e (s j, some i))) : Matrix I I ℝ) =
      (1 : Matrix I I ℝ) := by
    ext i j
    simp [scalarCubeMinorTestPoint, Matrix.one_apply, hs.eq_iff, eq_comm]
  rw [hm, Matrix.det_one]

noncomputable def normalizedScalarCubeMinor {I J : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (s : I → J) (x : J → IntegerScalarCubeBox I L) : ℝ :=
  (((scalarCubeDifferenceMatrix x).submatrix id s).det : ℝ) / (L : ℝ) ^ Fintype.card I

theorem scalarCubeMinorPolynomial_grid_eval {I J : Type*} [Fintype I] [DecidableEq I]
    {N L : ℕ} (e : J × Option I ≃ Fin N) (s : I → J) (x : J → IntegerScalarCubeBox I L) :
    MvPolynomial.eval (fun i => (scalarCubeGrid e x i : ℝ) / L) (scalarCubeMinorPolynomial e s) =
      normalizedScalarCubeMinor s x := by
  rw [scalarCubeMinorPolynomial, coordinateMatrixPolynomial_eval]
  let A := (scalarCubeDifferenceMatrix x).submatrix id s
  have hm : ((fun i j => (scalarCubeGrid e x (e (s j, some i)) : ℝ) / L) : Matrix I I ℝ) =
      (L : ℝ)⁻¹ • A.map (Int.castRingHom ℝ) := by
    ext i j
    simp [A, scalarCubeGrid, scalarCubeDifferenceMatrix, sampledColumnMatrix,
      Matrix.submatrix_apply, div_eq_mul_inv, mul_comm]
  have hcast : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [hm, Matrix.det_smul, hcast, inv_pow]
  change ((L : ℝ) ^ Fintype.card I)⁻¹ * (A.det : ℝ) = (A.det : ℝ) / (L : ℝ) ^ Fintype.card I
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DenseProductDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem dense_product_approximation_density (e : ℕ)
    {X : Fin e → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (v : ∀ i, X i → ℤ) (hv : ∀ i, Function.Injective (v i)) (N : Fin e → ℕ)
    {η θ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : ∀ i, denseProductDensityBudget e η ≤ N i)
    (hcard : ∀ i, N i ≤ Fintype.card (X i))
    (hbound : ∀ i x, |v i x| ≤ (N i : ℤ))
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/denseProductDensityBudget e η)
    (hdensity : η ≤ nearIntegerDensity
      (fun x : ∀ i, X i => θ * ∏ i, (v i (x i) : ℝ)) ε) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ denseProductDensityBudget e η ∧
      NearInteger (denseProductDensityBudget e η*ε / ∏ i, (N i : ℝ)) ((q : ℝ)*θ) := by
  obtain ⟨hB, hBη, _⟩ := reciprocal_density_ceil hη hη1
  have hKB := denseProductBudget_ceil_le e hη hη1
  have hKN : ∀ i, denseProductBudget e ⌈1/η⌉₊ ≤ N i := by
    intro i
    exact_mod_cast hKB.trans (hN i)
  have hKp : (0 : ℝ) < denseProductBudget e ⌈1/η⌉₊ := by
    exact_mod_cast denseProductBudget_pos e ⌈1/η⌉₊ hB
  have hsmall' : ε ≤ 1/(denseProductBudget e ⌈1/η⌉₊ : ℝ) :=
    hsmall.trans (one_div_le_one_div_of_le hKp hKB)
  obtain ⟨q, hq, hqK, hnear⟩ := dense_product_approximation e ⌈1/η⌉₊ hB
    v hv N hKN hcard hbound hε hsmall' (hBη.trans hdensity)
  refine ⟨q, hq, (Nat.cast_le.mpr hqK).trans hKB, nearInteger_mono hnear ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKB hε)
    (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (N i)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeCokernelCutoff
noncomputable section
namespace OAI


namespace Erdos3

open scoped Matrix

theorem integerMatrix_scaled_period {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (m a : ℤ)
    (hperiod : integerScalarLattice I a ≤ A.mulVecLin.range) :
    integerScalarLattice I (m * a) ≤ (m • A).mulVecLin.range := by
  rintro y ⟨z, rfl⟩
  change (m * a) • z ∈ (m • A).mulVecLin.range
  obtain ⟨u, hu⟩ := hperiod ((integerScalarLattice_mem a _).mpr ⟨z, rfl⟩)
  refine ⟨u, ?_⟩
  change (m • A) *ᵥ u = (m * a) • z
  change A *ᵥ u = a • z at hu
  rw [Matrix.smul_mulVec, hu, smul_smul]

theorem integerCokernelExponent_scaled_le {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (m : ℕ) (hm : 0 < m)
    (hA : 0 < integerCokernelExponent A.mulVecLin.range) :
    integerCokernelExponent ((m : ℤ) • A).mulVecLin.range ≤
      m * integerCokernelExponent A.mulVecLin.range := by
  have hp := integerMatrix_scaled_period A (m : ℤ) (integerCokernelExponent A.mulVecLin.range : ℤ)
    (integerCokernelExponent_period A.mulVecLin.range)
  have hp' : integerScalarLattice I ((m * integerCokernelExponent A.mulVecLin.range : ℕ) : ℤ) ≤
      ((m : ℤ) • A).mulVecLin.range := by simpa only [Nat.cast_mul] using hp
  exact Nat.le_of_dvd (Nat.mul_pos hm hA)
    (integerCokernelExponent_dvd_period _ _ hp')

theorem scaled_nonzeroMinor {I J : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I J ℤ) (m : ℤ) (s : I → J)
    (h : (((m • A).submatrix id s).det) ≠ 0) :
    (A.submatrix id s).det ≠ 0 := by
  intro hz
  apply h
  change (m • A.submatrix id s).det = 0
  rw [Matrix.det_smul, hz, mul_zero]

theorem scaled_largeCokernel_implies {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (m B : ℕ) (hm : 0 < m)
    (hminor : ∃ s : I → J, (((m : ℤ) • A).submatrix id s).det ≠ 0)
    (hB : m * B < integerCokernelExponent ((m : ℤ) • A).mulVecLin.range) :
    (∃ s : I → J, (A.submatrix id s).det ≠ 0) ∧
      B < integerCokernelExponent A.mulVecLin.range := by
  obtain ⟨s, hs⟩ := hminor
  have hs' := scaled_nonzeroMinor A (m : ℤ) s hs
  have hpos := (integerCokernelExponent_le_det A.mulVecLin.range (A.submatrix id s) hs'
    (integerColumnMinor_range_le A s)).1
  have hle := integerCokernelExponent_scaled_le A m hm hpos
  exact ⟨⟨s, hs'⟩, (Nat.mul_lt_mul_left hm).mp (hB.trans_le hle)⟩

end Erdos3


namespace Erdos3

def HasBoundedScalarPeriod {I : Type*} [Fintype I] (L : Submodule ℤ (I → ℤ)) (B : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a ≤ B ∧ integerScalarLattice I (a : ℤ) ≤ L

theorem hasBoundedScalarPeriod_iff {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (hL : 0 < integerCokernelExponent L) (B : ℕ) :
    HasBoundedScalarPeriod L B ↔ integerCokernelExponent L ≤ B := by
  constructor
  · rintro ⟨a, ha, haB, hperiod⟩
    exact (Nat.le_of_dvd ha (integerCokernelExponent_dvd_period L a hperiod)).trans haB
  · intro hB
    exact ⟨integerCokernelExponent L, hL, hB, integerCokernelExponent_period L⟩

theorem scalarCube_no_bounded_period_iff {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] {L : ℕ}
    (B : ℕ) (x : J → IntegerScalarCubeBox I L) :
    ((∃ s : I → J, ((scalarCubeDifferenceMatrix x).submatrix id s).det ≠ 0) ∧
      ¬ HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range B) ↔
        scalarCubeLargeCokernelEvent B x := by
  have hpos (h : ∃ s : I → J, ((scalarCubeDifferenceMatrix x).submatrix id s).det ≠ 0) :
      0 < integerCokernelExponent (scalarCubeDifferenceMatrix x).mulVecLin.range := by
    obtain ⟨s, hs⟩ := h
    exact (integerCokernelExponent_le_det _ _ hs (integerColumnMinor_range_le _ s)).1
  constructor
  · rintro ⟨hminor, hperiod⟩
    exact ⟨hminor, Nat.lt_of_not_ge (hperiod ∘ (hasBoundedScalarPeriod_iff _ (hpos hminor) B).mpr)⟩
  · rintro ⟨hminor, hB⟩
    exact ⟨hminor, fun hp => (Nat.not_le_of_lt hB) ((hasBoundedScalarPeriod_iff _ (hpos hminor) B).mp hp)⟩


def stridedScalarCubeLargeCokernelEvent {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] {L : ℕ}
    (m B : ℕ) (x : J → IntegerScalarCubeBox I L) : Prop :=
  (∃ s : I → J, (((m : ℤ) • scalarCubeDifferenceMatrix x).submatrix id s).det ≠ 0) ∧
    B < integerCokernelExponent ((m : ℤ) • scalarCubeDifferenceMatrix x).mulVecLin.range

theorem stridedScalarCube_largeCokernel_probability_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (L m B : ℕ) (hL : 0 < L) (hsize : Fintype.card I + 1 ≤ L) (hm : 0 < m) (hB : 0 < B)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (stridedScalarCubeLargeCokernelEvent m (m * B)) ≤
      (integerScalarCubeDensityCap I * (1 + ((Fintype.card I).factorial : ℝ))) ^
        Fintype.card J / (B : ℝ) := by
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ (scalarCubeLargeCokernelEvent B) ?_).trans
    (scalarCube_largeCokernel_probability_le L B hL hsize hB hJ)
  intro x hx
  exact scaled_largeCokernel_implies (scalarCubeDifferenceMatrix x) m B hm hx.1 hx.2


theorem exists_scalarCube_cokernel_cutoff (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (L m : ℕ) (hL : 0 < L), Fintype.card I + 1 ≤ L → 0 < m →
      (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (stridedScalarCubeLargeCokernelEvent m (m * B)) ≤ ε := by
  let C := (integerScalarCubeDensityCap I * (1 + ((Fintype.card I).factorial : ℝ))) ^ Fintype.card J
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (C / ε))
  have hBpos : 0 < B := by
    have h : (1 : ℝ) < B := (le_max_left _ _).trans_lt hB
    exact_mod_cast (zero_lt_one.trans h)
  have hbound : C / (B : ℝ) ≤ ε := by
    apply (div_le_iff₀ (by exact_mod_cast hBpos)).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hB)
    linarith
  refine ⟨B, hBpos, fun L m hL hsize hm => ?_⟩
  exact (stridedScalarCube_largeCokernel_probability_le L m B hL hsize hm hBpos hJ).trans hbound

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DiscreteMinorThreshold
noncomputable section
namespace OAI


namespace Erdos3

theorem discrete_scalarCube_minor_probability_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {N : ℕ} (e : J × Option I ≃ Fin N) (hN : 0 < N)
    (s : I → J) (hs : Function.Injective s) (L : ℕ) (hL : 0 < L)
    (hsize : Fintype.card I + 1 ≤ L) (u : ℝ) (hu : 0 < u) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => |normalizedScalarCubeMinor s x| ≤ u) ≤
      (integerScalarCubeDensityCap I) ^ Fintype.card J *
        (multivariateSublevelConstant N (Fintype.card I) *
          ((u + coordinateDeterminantVariation I (Fin N) / L) *
            (Fintype.card I + 1 : ℝ) ^ N) ^ (((N * Fintype.card I : ℕ) : ℝ)⁻¹)) := by
  have h := polynomial_grid_sublevel_bound_of_value hN Fintype.card_pos
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL))
    (scalarCubeGrid e) (scalarCubeGrid_injective e) L hL (scalarCubeGrid_bounds e)
    (scalarCubeMinorPolynomial e s)
    (coordinateMatrixPolynomial_degree (fun i j => e (s j, some i)))
    ((integerScalarCubeDensityCap I) ^ Fintype.card J)
    (coordinateDeterminantVariation I (Fin N)) u
    (pow_nonneg (integerScalarCubeDensityCap_pos I).le _) (coordinateDeterminantVariation_nonneg I (Fin N)) hu
    (scalarCubeGrid_weight_le e L hL hsize)
    (coordinateMatrixPolynomial_variation (fun i j => e (s j, some i)))
    (scalarCubeMinorTestPoint e s) (scalarCubeMinorTestPoint_bound e s)
    (by rw [scalarCubeMinorPolynomial_test_value e s hs]; norm_num)
  simpa only [scalarCubeMinorPolynomial_grid_eval] using h


noncomputable def discreteScalarMinorThreshold (I J : Type*) [Fintype I] [Fintype J]
    (N : ℕ) (η : ℝ) : ℝ :=
  polynomialSublevelThreshold (N * Fintype.card I) 1
    ((integerScalarCubeDensityCap I) ^ Fintype.card J * multivariateSublevelConstant N (Fintype.card I))
    ((Fintype.card I + 1 : ℝ) ^ N) η

theorem discreteScalarMinorThreshold_pos (I J : Type*) [Fintype I] [Fintype J]
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    0 < discreteScalarMinorThreshold I J N η := by
  apply polynomialSublevelThreshold_pos
  · exact mul_nonneg (pow_nonneg (integerScalarCubeDensityCap_pos I).le _)
      (multivariateSublevelConstant_pos hN _).le
  · positivity
  · exact hη

theorem discrete_minor_threshold_probability {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {N : ℕ} (e : J × Option I ≃ Fin N) (hN : 0 < N)
    (s : I → J) (hs : Function.Injective s) (L : ℕ) (hL : 0 < L)
    (hsize : Fintype.card I + 1 ≤ L) (η : ℝ) (hη : 0 < η)
    (hmesh : coordinateDeterminantVariation I (Fin N) / L ≤ discreteScalarMinorThreshold I J N η) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => |normalizedScalarCubeMinor s x| ≤ discreteScalarMinorThreshold I J N η) ≤ η / 2 := by
  let C := (integerScalarCubeDensityCap I) ^ Fintype.card J * multivariateSublevelConstant N (Fintype.card I)
  let S := (Fintype.card I + 1 : ℝ) ^ N
  let κ := discreteScalarMinorThreshold I J N η
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (integerScalarCubeDensityCap_pos I).le _)
    (multivariateSublevelConstant_pos hN _).le
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hκ : 0 < κ := discreteScalarMinorThreshold_pos I J hN hη
  have h := discrete_scalarCube_minor_probability_le e hN s hs L hL hsize κ hκ
  calc
    _ ≤ C * ((κ + coordinateDeterminantVariation I (Fin N) / L) * S) ^
        (((N * Fintype.card I : ℕ) : ℝ)⁻¹) := by simpa only [C, S, mul_assoc] using h
    _ ≤ C * (2 * κ * S) ^ (((N * Fintype.card I : ℕ) : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow
      · exact mul_nonneg (add_nonneg hκ.le
          (div_nonneg (coordinateDeterminantVariation_nonneg I (Fin N)) (Nat.cast_nonneg L))) hS
      · apply mul_le_mul_of_nonneg_right _ hS
        dsimp [κ]
        linarith
      · positivity
    _ ≤ η / 2 := by
      have ht := polynomialSublevelThreshold_total_bound (m := 1)
        (Nat.mul_pos hN (Fintype.card_pos (α := I))) hC hS hη
      simpa only [Nat.cast_one, one_mul, κ, discreteScalarMinorThreshold, C, S] using ht

theorem exists_discrete_minor_length (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {N : ℕ} (e : J × Option I ≃ Fin N) (hN : 0 < N)
    (s : I → J) (hs : Function.Injective s) (η : ℝ) (hη : 0 < η) :
    ∃ L₀ : ℕ, Fintype.card I + 1 ≤ L₀ ∧ ∀ (L : ℕ) (hL : 0 < L), L₀ ≤ L →
      (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (fun x => |normalizedScalarCubeMinor s x| ≤ discreteScalarMinorThreshold I J N η) ≤ η / 2 := by
  let κ := discreteScalarMinorThreshold I J N η
  let K := coordinateDeterminantVariation I (Fin N)
  have hκ : 0 < κ := discreteScalarMinorThreshold_pos I J hN hη
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (max (Fintype.card I + 1 : ℝ) (K / κ))
  have hsize : Fintype.card I + 1 ≤ L₀ := by exact_mod_cast (le_max_left _ _).trans hL₀
  refine ⟨L₀, hsize, fun L hL hlarge => ?_⟩
  apply discrete_minor_threshold_probability e hN s hs L hL (hsize.trans hlarge) η hη
  change K / (L : ℝ) ≤ κ
  apply (div_le_iff₀ (by exact_mod_cast hL)).mpr
  have hlarge' : (L₀ : ℝ) ≤ L := by exact_mod_cast hlarge
  have h := (div_le_iff₀ hκ).mp ((le_max_right _ _).trans (hL₀.trans hlarge'))
  simpa only [mul_comm] using h

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.IntervalBoxDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

abbrev SymmetricIntegerInterval (N : ℕ) :=
  ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))

instance symmetricIntegerInterval_inhabited (N : ℕ) : Inhabited (SymmetricIntegerInterval N) :=
  ⟨⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩

theorem symmetricIntegerInterval_card (N : ℕ) :
    Fintype.card (SymmetricIntegerInterval N) = 2*N+1 := by
  simpa only [Fintype.card_coe] using symmetricInterval_card N

theorem symmetricIntegerInterval_abs_le (N : ℕ) (x : SymmetricIntegerInterval N) :
    |(x : ℤ)| ≤ (N : ℤ) :=
  abs_le.mpr (Finset.mem_Icc.mp x.property)

theorem dense_product_signed_box (e : ℕ) (N : Fin e → ℕ)
    {η θ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : ∀ i, denseProductDensityBudget e η ≤ N i)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/denseProductDensityBudget e η)
    (hdensity : η ≤ nearIntegerDensity
      (fun x : ∀ i, SymmetricIntegerInterval (N i) => θ * ∏ i, ((x i : ℤ) : ℝ)) ε) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ denseProductDensityBudget e η ∧
      NearInteger (denseProductDensityBudget e η*ε / ∏ i, (N i : ℝ)) ((q : ℝ)*θ) := by
  apply dense_product_approximation_density e (X := fun i => SymmetricIntegerInterval (N i))
    (fun _ x => (x : ℤ))
    (fun _ => Subtype.val_injective) N hη hη1 hN
  · intro i
    rw [symmetricIntegerInterval_card]
    omega
  · exact fun i => symmetricIntegerInterval_abs_le (N i)
  · exact hε
  · exact hsmall
  · exact hdensity

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def intervalDifference (N : ℕ) (y x : Fin N) : SymmetricIntegerInterval N :=
  ⟨(x.val : ℤ)-y.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem intervalDifference_injective (N : ℕ) (y : Fin N) :
    Function.Injective (intervalDifference N y) := by
  intro x x' h
  have he := congrArg Subtype.val h
  dsimp [intervalDifference] at he
  apply Fin.ext
  omega

def intervalBoxDifference {ι : Type*} (N : ι → ℕ)
    (y x : ∀ i, Fin (N i)) : ∀ i, SymmetricIntegerInterval (N i) :=
  fun i => intervalDifference (N i) (y i) (x i)

theorem intervalBoxDifference_injective {ι : Type*} (N : ι → ℕ)
    (y : ∀ i, Fin (N i)) : Function.Injective (intervalBoxDifference N y) := by
  intro x x' h
  funext i
  exact intervalDifference_injective (N i) (y i) (congrFun h i)

theorem intervalBox_card_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    (1 : ℝ)/3^Fintype.card ι ≤
      (Fintype.card (∀ i, Fin (N i)) : ℝ) /
        Fintype.card (∀ i, SymmetricIntegerInterval (N i)) := by
  have hden : (0 : ℝ) < Fintype.card (∀ i, SymmetricIntegerInterval (N i)) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ (by positivity) hden).mpr
  simp only [Fintype.card_pi, Fintype.card_fin, symmetricIntegerInterval_card,
    Nat.cast_prod, one_mul]
  calc
    (∏ i, ((2*N i+1 : ℕ) : ℝ)) ≤ ∏ i, (N i : ℝ)*3 := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        have hi : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
        push_cast
        linarith
    _ = (∏ i, (N i : ℝ))*3^Fintype.card ι := by
      rw [Finset.prod_mul_distrib]
      simp

theorem nearIntegerDensity_interval_differences {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (a : (∀ i, SymmetricIntegerInterval (N i)) → ℝ) (ε : ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hdensity : η ≤ 𝔼 y : ∀ i, Fin (N i),
      nearIntegerDensity (fun x => a (intervalBoxDifference N y x)) ε) :
    η/3^Fintype.card ι ≤ nearIntegerDensity a ε := by
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hN i⟩⟩
  have hd := nearIntegerDensity_fiber_injections a ε (intervalBoxDifference N)
    (intervalBoxDifference_injective N) hdensity
  have hr := mul_le_mul_of_nonneg_left (intervalBox_card_ratio N hN) hη
  apply (le_trans ?_ hd)
  simpa only [← mul_div_assoc, mul_one] using hr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelPrimitiveBudget
noncomputable section
namespace OAI


namespace Erdos3

def GoodScalarKernelTuple {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {L : ℕ} (s : I → J) (κ : ℝ) (B : ℕ) (x : J → IntegerScalarCubeBox I L) : Prop :=
  κ < |normalizedScalarCubeMinor s x| ∧
    HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range B

theorem scalarKernel_bad_event_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {L : ℕ}
    (p : FiniteProbabilityWeights (J → IntegerScalarCubeBox I L))
    (s : I → J) (κ : ℝ) (B : ℕ) (hκ : 0 < κ) :
    p.eventProbability (fun x => ¬ GoodScalarKernelTuple s κ B x) ≤
      p.eventProbability (fun x => |normalizedScalarCubeMinor s x| ≤ κ) +
        p.eventProbability (scalarCubeLargeCokernelEvent B) := by
  apply (p.eventProbability_mono _
    (fun x => |normalizedScalarCubeMinor s x| ≤ κ ∨ scalarCubeLargeCokernelEvent B x) ?_).trans
    (p.eventProbability_or_le _ _)
  intro x hx
  by_cases hsmall : |normalizedScalarCubeMinor s x| ≤ κ
  · exact Or.inl hsmall
  · apply Or.inr
    have hminor : ((scalarCubeDifferenceMatrix x).submatrix id s).det ≠ 0 := by
      intro hz
      apply hsmall
      simpa only [normalizedScalarCubeMinor, hz, Int.cast_zero, zero_div, abs_zero] using hκ.le
    have hp : ¬ HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range B :=
      fun hp => hx ⟨lt_of_not_ge hsmall, hp⟩
    exact (scalarCube_no_bounded_period_iff B x).mp ⟨⟨s, hminor⟩, hp⟩

theorem exists_uniform_good_scalar_kernel_tuples (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    ∃ s : I ↪ J, ∀ η : ℝ, 0 < η → ∃ (κ : ℝ) (B L₀ : ℕ),
      0 < κ ∧ 0 < B ∧ Fintype.card I + 1 ≤ L₀ ∧ ∀ (L : ℕ) (hL : 0 < L), L₀ ≤ L →
        (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
          (fun x => ¬ GoodScalarKernelTuple s κ B x) ≤ η := by
  classical
  have hcard : Fintype.card I ≤ Fintype.card J := by rw [hJ]; nlinarith
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hcard
  let : Nonempty J := ⟨s (Classical.choice (inferInstance : Nonempty I))⟩
  let N := Fintype.card (J × Option I)
  let e : J × Option I ≃ Fin N := Fintype.equivFin _
  have hN : 0 < N := Fintype.card_pos
  refine ⟨s, fun η hη => ?_⟩
  let κ := discreteScalarMinorThreshold I J N η
  have hκ : 0 < κ := discreteScalarMinorThreshold_pos I J hN hη
  obtain ⟨L₀, hsize, hreal⟩ := exists_discrete_minor_length I J e hN s s.injective η hη
  obtain ⟨B, hB, hperiod⟩ := exists_scalarCube_cokernel_cutoff I J hJ (η / 2) (half_pos hη)
  refine ⟨κ, B, L₀, hκ, hB, hsize, fun L hL hlarge => ?_⟩
  apply (scalarKernel_bad_event_le _ s κ B hκ).trans
  have hr := hreal L hL hlarge
  have hp : (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (scalarCubeLargeCokernelEvent B) ≤ η / 2 := by
    have hevents : stridedScalarCubeLargeCokernelEvent (I := I) (J := J) (L := L) 1 (1 * B) =
        scalarCubeLargeCokernelEvent B := by
      funext x
      simp only [stridedScalarCubeLargeCokernelEvent, scalarCubeLargeCokernelEvent,
        Nat.cast_one, one_smul, one_mul]
    have hp := hperiod L 1 hL (hsize.trans hlarge) Nat.zero_lt_one
    rwa [hevents] at hp
  exact (add_le_add hr hp).trans_eq (by ring)


noncomputable def scalarKernelConditioningConstant (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) : ℝ := (scalarCubeResidueDensityCap I (M * D)) ^ Fintype.card J

noncomputable def scalarKernelTailConstant (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  (integerScalarCubeDensityCap I * (1 + ((Fintype.card I).factorial : ℝ))) ^ Fintype.card J

noncomputable def scalarKernelAdjustedAccuracy (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) (η : ℝ) : ℝ := η / scalarKernelConditioningConstant I J M D

noncomputable def scalarKernelThreshold (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) (η : ℝ) : ℝ :=
  discreteScalarMinorThreshold I J (Fintype.card (J × Option I))
    (scalarKernelAdjustedAccuracy I J M D η)

noncomputable def scalarKernelCutoff (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) (η : ℝ) : ℕ :=
  jointKernelCutoff (Fintype.card I + 1) (D * ((Fintype.card I + 1) * M))
    (coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))))
    (scalarKernelTailConstant I J) (scalarKernelAdjustedAccuracy I J M D η)
    (scalarKernelThreshold I J M D η)

theorem scalarKernelConditioningConstant_pos (I J : Type*) [Fintype I] [Fintype J]
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D) : 0 < scalarKernelConditioningConstant I J M D :=
  pow_pos (scalarCubeResidueDensityCap_pos I (M * D) (Nat.mul_pos hM hD)) _

theorem scalarKernelTailConstant_pos (I J : Type*) [Fintype I] [Fintype J] :
    0 < scalarKernelTailConstant I J := by
  unfold scalarKernelTailConstant
  exact pow_pos (mul_pos (integerScalarCubeDensityCap_pos I) (by positivity)) _

theorem scalarKernelAdjustedAccuracy_pos (I J : Type*) [Fintype I] [Fintype J]
    {M D : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) :
    0 < scalarKernelAdjustedAccuracy I J M D η :=
  div_pos hη (scalarKernelConditioningConstant_pos I J hM hD)

theorem scalarKernelThreshold_pos (I J : Type*) [Fintype I] [Fintype J]
    {M D : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) :
    0 < scalarKernelThreshold I J M D η := by
  unfold scalarKernelThreshold discreteScalarMinorThreshold
  apply polynomialSublevelThreshold_pos
  · apply mul_nonneg (pow_nonneg (integerScalarCubeDensityCap_pos I).le _)
    unfold multivariateSublevelConstant
    exact mul_nonneg (by positivity) (univariateSublevelConstant_pos _).le
  · positivity
  · exact scalarKernelAdjustedAccuracy_pos I J hM hD hη

theorem scalarKernelCutoff_bounds (I J : Type*) [Fintype I] [Fintype J]
    {M D : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) :
    0 < scalarKernelCutoff I J M D η ∧
    Fintype.card I + 1 ≤ scalarKernelCutoff I J M D η ∧
    D * ((Fintype.card I + 1) * M) ≤ scalarKernelCutoff I J M D η ∧
    1 / scalarKernelThreshold I J M D η ≤ (scalarKernelCutoff I J M D η : ℝ) ∧
    coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))) /
        scalarKernelThreshold I J M D η ≤ (scalarKernelCutoff I J M D η : ℝ) ∧
    2 * scalarKernelTailConstant I J / scalarKernelAdjustedAccuracy I J M D η ≤
      (scalarKernelCutoff I J M D η : ℝ) :=
  jointKernelCutoff_bounds _ _ (coordinateDeterminantVariation_nonneg _ _)
    (scalarKernelTailConstant_pos I J).le (scalarKernelAdjustedAccuracy_pos I J hM hD hη)
    (scalarKernelThreshold_pos I J hM hD hη)


noncomputable def normalizedScalarCubePivot {I J : Type*} {L : ℕ}
    (s : I → J) (x : J → IntegerScalarCubeBox I L) : Matrix I I ℝ :=
  fun i j => (x (s j) (some i) : ℤ) / (L : ℝ)

theorem normalizedScalarCubePivot_det {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {L : ℕ}
    (s : I → J) (x : J → IntegerScalarCubeBox I L) :
    (normalizedScalarCubePivot s x).det = normalizedScalarCubeMinor s x := by
  let e := Fintype.equivFin (J × Option I)
  have h := scalarCubeMinorPolynomial_grid_eval e s x
  rw [scalarCubeMinorPolynomial, coordinateMatrixPolynomial_eval] at h
  change Matrix.det (fun i j => ((x (s j) (some i) : ℤ) : ℝ) / (L : ℝ)) = _
  simpa only [scalarCubeGrid, e.symm_apply_apply] using h

theorem normalizedScalarCubePivot_entry_bound {I J : Type*} {L : ℕ}
    (hL : 0 < L) (s : I → J) (x : J → IntegerScalarCubeBox I L) (i j : I) :
    |normalizedScalarCubePivot s x i j| ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hx := Finset.mem_Ico.mp (x (s j) (some i)).property
  change |((x (s j) (some i) : ℤ) : ℝ) / (L : ℝ)| ≤ 1
  rw [abs_div, abs_of_pos hL']
  apply (div_le_one hL').mpr
  exact_mod_cast abs_le.mpr ⟨hx.1, hx.2.le⟩

theorem goodScalarKernelTuple_pivot_inverse {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {L : ℕ}
    (hL : 0 < L) (s : I → J) (κ : ℝ) (B : ℕ) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple s κ B x) :
    (matrixSupCLM (normalizedScalarCubePivot s x)).IsInvertible ∧
      ‖(matrixSupCLM (normalizedScalarCubePivot s x)).inverse‖ ≤
        Fintype.card I * ((Fintype.card I).factorial : ℝ) / κ := by
  have hd : κ ≤ |(normalizedScalarCubePivot s x).det| := by
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have h := matrixSupCLM_inverse_norm_le (normalizedScalarCubePivot s x) zero_le_one
    (normalizedScalarCubePivot_entry_bound hL s x) hκ hd
  simpa only [one_pow, mul_one, mul_div_assoc] using h


theorem hasBoundedScalarPeriod_mono {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) {B B' : ℕ} (hB : B ≤ B')
    (h : HasBoundedScalarPeriod L B) : HasBoundedScalarPeriod L B' := by
  obtain ⟨a, ha, haB, hperiod⟩ := h
  exact ⟨a, ha, haB.trans hB, hperiod⟩

theorem hasBoundedScalarPeriod_index_le {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (B : ℕ) (h : HasBoundedScalarPeriod L B) :
    L.toAddSubgroup.index ≤ B ^ Fintype.card I := by
  obtain ⟨a, ha, haB, hperiod⟩ := h
  let : NeZero a := ⟨ha.ne'⟩
  exact (residueLatticeImage_index_le L a hperiod).trans (Nat.pow_le_pow_left haB _)

theorem goodScalarKernelTuple_mono {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] {L : ℕ}
    (s : I → J) {κ κ' : ℝ} {B B' : ℕ} (hκ : κ' ≤ κ) (hB : B ≤ B')
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple s κ B x) :
    GoodScalarKernelTuple s κ' B' x :=
  ⟨hκ.trans_lt hx.1, hasBoundedScalarPeriod_mono _ hB hx.2⟩

theorem exists_uniform_good_scalar_kernel_bound (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    ∃ s : I ↪ J, ∀ η : ℝ, 0 < η → ∃ B L₀ : ℕ,
      0 < B ∧ Fintype.card I + 1 ≤ L₀ ∧ ∀ (L : ℕ) (hL : 0 < L), L₀ ≤ L →
        (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
          (fun x => ¬ GoodScalarKernelTuple s (1 / (B : ℝ)) B x) ≤ η := by
  obtain ⟨s, hs⟩ := exists_uniform_good_scalar_kernel_tuples I J hJ
  refine ⟨s, fun η hη => ?_⟩
  obtain ⟨κ, B, L₀, hκ, hB, hL₀, hprob⟩ := hs η hη
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 (1 / κ))
  let B' := max B C
  have hBB' : B ≤ B' := Nat.le_max_left _ _
  have hB' : 0 < B' := hB.trans_le hBB'
  have hbound : 1 / κ ≤ (B' : ℝ) :=
    ((le_max_right _ _).trans hC.le).trans (by exact_mod_cast Nat.le_max_right B C)
  have hsmall : 1 / (B' : ℝ) ≤ κ := by
    apply (div_le_iff₀ (by exact_mod_cast hB')).mpr
    have h := (div_le_iff₀ hκ).mp hbound
    nlinarith
  refine ⟨B', L₀, hB', hL₀, fun L hL hlarge => ?_⟩
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans (hprob L hL hlarge)
  intro x hx hold
  exact hx (goodScalarKernelTuple_mono s hsmall hBB' x hold)


noncomputable def scalarKernelCutoffLogBudget (I J : Type*) [Fintype I] [Fintype J] (P : ℝ) : ℝ :=
  2 * ((4 + 3 * ((Fintype.card (J × Option I) * Fintype.card I : ℕ) : ℝ)) * (P + 2)) + 8

theorem scalarKernelCutoff_le_exp_of_bounds (I J : Type*) [Fintype I] [Fintype J]
    {M D : ℕ} {η P : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hP : 1 ≤ P)
    (hnP : (Fintype.card I + 1 : ℝ) ≤ Real.exp P)
    (hbP : (D * ((Fintype.card I + 1) * M) : ℕ) ≤ Real.exp P)
    (hKP : coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))) ≤ Real.exp P)
    (hTP : scalarKernelTailConstant I J ≤ Real.exp P)
    (hεP : (scalarKernelAdjustedAccuracy I J M D η)⁻¹ ≤ Real.exp P)
    (hCP : (integerScalarCubeDensityCap I) ^ Fintype.card J *
      multivariateSublevelConstant (Fintype.card (J × Option I)) (Fintype.card I) ≤ Real.exp P)
    (hSP : (Fintype.card I + 1 : ℝ) ^ Fintype.card (J × Option I) ≤ Real.exp P) :
    (scalarKernelCutoff I J M D η : ℝ) ≤ Real.exp (scalarKernelCutoffLogBudget I J P) := by
  let a : ℝ := ((Fintype.card (J × Option I) * Fintype.card I : ℕ) : ℝ)
  let Q := (4 + 3 * a) * (P + 2)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hPQ : P ≤ Q := by dsimp [Q]; nlinarith
  have hQ : 0 ≤ Q := hP0.trans hPQ
  have hκ := scalarKernelThreshold_pos I J hM hD hη
  have hε := scalarKernelAdjustedAccuracy_pos I J hM hD hη
  have hC : 0 ≤ (integerScalarCubeDensityCap I) ^ Fintype.card J *
      multivariateSublevelConstant (Fintype.card (J × Option I)) (Fintype.card I) := by
    apply mul_nonneg (pow_nonneg (integerScalarCubeDensityCap_pos I).le _)
    unfold multivariateSublevelConstant
    exact mul_nonneg (by positivity) (univariateSublevelConstant_pos _).le
  have hS : 0 ≤ (Fintype.card I + 1 : ℝ) ^ Fintype.card (J × Option I) := by positivity
  have h2 : (1 + 1 : ℝ) ≤ Real.exp P := by linarith [Real.add_one_le_exp P]
  have ht := polynomialSublevelThreshold_log_budget
    (Fintype.card (J × Option I) * Fintype.card I) 1 hC hS hε hP0 hCP hSP
    (by simpa only [Nat.cast_one] using h2) hεP
  have hlog : Real.log (scalarKernelThreshold I J M D η)⁻¹ ≤
      (1 + 3 * a) * P + 2 * Real.log 2 + a * Real.log 3 := ht
  have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hκQ : (scalarKernelThreshold I J M D η)⁻¹ ≤ Real.exp Q := by
    apply (Real.log_le_iff_le_exp (inv_pos.mpr hκ)).mp
    apply hlog.trans
    have h3 := mul_le_mul_of_nonneg_left hlog3 ha
    dsimp [Q]
    nlinarith
  have hexp : Real.exp P ≤ Real.exp Q := Real.exp_le_exp.mpr hPQ
  exact jointKernelCutoff_le_exp _ _ (coordinateDeterminantVariation_nonneg _ _)
    (scalarKernelTailConstant_pos I J).le hε hκ hQ
    (by simpa only [Nat.cast_add, Nat.cast_one] using hnP.trans hexp)
    (hbP.trans hexp) (hKP.trans hexp) (hTP.trans hexp) (hεP.trans hexp) hκQ


theorem univariateSublevelConstant_le_exp (q : ℕ) (hq : 0 < q) :
    univariateSublevelConstant q ≤ Real.exp ((q + 1 : ℝ) + q * (8 + (q + 1 : ℝ))) := by
  have hn : (q + 1 : ℝ) ≤ Real.exp (q + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (q + 1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hbase : 1 ≤ (q + 1 : ℝ) * (8 * (q + 1 : ℝ)) ^ q := by
    have hp : 1 ≤ (8 * (q + 1 : ℝ)) ^ q := one_le_pow₀ (by have := Nat.cast_nonneg q (α := ℝ); linarith)
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hi : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hm : 8 * (q + 1 : ℝ) ≤ Real.exp (8 + (q + 1 : ℝ)) := by
    rw [Real.exp_add]
    exact mul_le_mul h8 hn (by positivity) (Real.exp_pos _).le
  calc
    _ ≤ (q + 1 : ℝ) * (8 * (q + 1 : ℝ)) ^ q := by
      simpa only [univariateSublevelConstant, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hbase hi
    _ ≤ Real.exp (q + 1 : ℝ) * Real.exp (8 + (q + 1 : ℝ)) ^ q := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem multivariateSublevelConstant_le_exp (N q : ℕ) (hq : 0 < q) :
    multivariateSublevelConstant N q ≤
      Real.exp (3 * (N : ℝ) + (q + 1 : ℝ) + q * (8 + (q + 1 : ℝ))) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hN : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hu0 := (univariateSublevelConstant_pos q).le
  have hu := univariateSublevelConstant_le_exp q hq
  unfold multivariateSublevelConstant
  calc
    _ ≤ (Real.exp 2) ^ N * Real.exp N *
        Real.exp ((q + 1 : ℝ) + q * (8 + (q + 1 : ℝ))) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem integerScalarCubeDensityCap_le_exp (I : Type*) [Fintype I] :
    integerScalarCubeDensityCap I ≤
      Real.exp ((Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ))) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hn : (Fintype.card I + 1 : ℝ) ≤ Real.exp (Fintype.card I + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I + 1 : ℝ)]
  unfold integerScalarCubeDensityCap
  push_cast
  calc
    _ ≤ (Real.exp 4 * Real.exp (Fintype.card I + 1 : ℝ)) ^ (Fintype.card I + 1) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; push_cast; rfl

theorem scalarKernelTailConstant_le_exp (I J : Type*) [Fintype I] [Fintype J] :
    scalarKernelTailConstant I J ≤ Real.exp ((Fintype.card J : ℝ) *
      ((Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ)) + (Fintype.card I : ℝ)^2 + 1)) := by
  have hf := factorial_le_exp_sq (Fintype.card I)
  have hA0 := (integerScalarCubeDensityCap_pos I).le
  have hA := integerScalarCubeDensityCap_le_exp I
  have hE : 1 ≤ Real.exp ((Fintype.card I : ℝ)^2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : 1 + ((Fintype.card I).factorial : ℝ) ≤ Real.exp ((Fintype.card I : ℝ)^2 + 1) := by
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((Fintype.card I : ℝ)^2)).le]
  unfold scalarKernelTailConstant
  calc
    _ ≤ (Real.exp ((Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ))) *
        Real.exp ((Fintype.card I : ℝ)^2 + 1)) ^ Fintype.card J := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring

theorem coordinateDeterminantVariation_le_exp (I : Type*) [Fintype I] (N : ℕ) :
    coordinateDeterminantVariation I (Fin N) ≤
      Real.exp ((N : ℝ) + (Fintype.card I : ℝ)^2 + Fintype.card I) := by
  have hN : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hq : (Fintype.card I : ℝ) ≤ Real.exp (Fintype.card I : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I : ℝ)]
  simp only [coordinateDeterminantVariation, Fintype.card_fin]
  calc
    _ ≤ Real.exp N * (Real.exp ((Fintype.card I : ℝ)^2) * Real.exp (Fintype.card I : ℝ)) := by
      gcongr
      exact factorial_le_exp_sq _
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring


theorem scalarKernel_explicit_probability_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) (s : I ↪ J)
    {M D L : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hL : 0 < L)
    (hlarge : scalarKernelCutoff I J M D η ≤ L) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
        (scalarKernelCutoff I J M D η) x) ≤ scalarKernelAdjustedAccuracy I J M D η := by
  let B := scalarKernelCutoff I J M D η
  let κ := scalarKernelThreshold I J M D η
  let ε := scalarKernelAdjustedAccuracy I J M D η
  obtain ⟨hB, hsize, _, hinv, hmesh, htail⟩ := scalarKernelCutoff_bounds I J hM hD hη
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hκ : 0 < κ := scalarKernelThreshold_pos I J hM hD hη
  have hε : 0 < ε := scalarKernelAdjustedAccuracy_pos I J hM hD hη
  have hsizeL : Fintype.card I + 1 ≤ L := hsize.trans hlarge
  have hsmall : 1 / (B : ℝ) ≤ κ := by
    apply (div_le_iff₀ hB').mpr
    have h := (div_le_iff₀ hκ).mp hinv
    nlinarith
  have hmeshL : coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))) / L ≤ κ := by
    apply (div_le_iff₀ hL').mpr
    have hBL : (scalarKernelCutoff I J M D η : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlarge
    have h := (div_le_iff₀ hκ).mp (hmesh.trans hBL)
    nlinarith
  have htailB : scalarKernelTailConstant I J / B ≤ ε / 2 := by
    apply (div_le_iff₀ hB').mpr
    have h := (div_le_iff₀ hε).mp htail
    nlinarith
  have hJpos : 0 < Fintype.card J := by
    rw [hJ]
    exact Nat.mul_pos Fintype.card_pos (by omega)
  have hN : 0 < Fintype.card (J × Option I) := by
    rw [Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_pos hJpos (by omega)
  have hreal := discrete_minor_threshold_probability (Fintype.equivFin (J × Option I)) hN
    s s.injective L hL hsizeL ε hε hmeshL
  have hminor : (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => |normalizedScalarCubeMinor s x| ≤ 1 / (B : ℝ)) ≤ ε / 2 := by
    apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans hreal
    intro x hx
    exact hx.trans hsmall
  have hcoker := scalarCube_largeCokernel_probability_le (I := I) (J := J) L B hL hsizeL hB hJ
  apply (scalarKernel_bad_event_le _ s (1 / (B : ℝ)) B (one_div_pos.mpr hB')).trans
  exact (add_le_add hminor (hcoker.trans htailB)).trans_eq (by ring)


theorem scalarKernelConditioningConstant_le_exp (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) {R : ℝ} (hM : (M : ℝ) ≤ Real.exp R) (hD : (D : ℝ) ≤ Real.exp R) :
    scalarKernelConditioningConstant I J M D ≤ Real.exp ((Fintype.card J : ℝ) *
      (Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ) + 2 * R)) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hn : (Fintype.card I + 1 : ℝ) ≤ Real.exp (Fintype.card I + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I + 1 : ℝ)]
  have hbase : 4 * (Fintype.card I + 1 : ℝ) * ((M : ℝ) * D) ≤
      Real.exp (4 + (Fintype.card I + 1 : ℝ) + 2 * R) := by
    calc
      _ ≤ Real.exp 4 * Real.exp (Fintype.card I + 1 : ℝ) * (Real.exp R * Real.exp R) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold scalarKernelConditioningConstant scalarCubeResidueDensityCap
  push_cast
  calc
    _ ≤ (Real.exp (4 + (Fintype.card I + 1 : ℝ) + 2 * R) ^ (Fintype.card I + 1)) ^ Fintype.card J := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

theorem scalarKernelAdjustedAccuracy_inv_le_exp (I J : Type*) [Fintype I] [Fintype J]
    (M D : ℕ) {R η : ℝ} (hη : 0 < η) (hM : (M : ℝ) ≤ Real.exp R)
    (hD : (D : ℝ) ≤ Real.exp R) (hηR : η⁻¹ ≤ Real.exp R) :
    (scalarKernelAdjustedAccuracy I J M D η)⁻¹ ≤ Real.exp ((Fintype.card J : ℝ) *
      (Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ) + 2 * R) + R) := by
  rw [scalarKernelAdjustedAccuracy, inv_div, div_eq_mul_inv, Real.exp_add]
  exact mul_le_mul (scalarKernelConditioningConstant_le_exp I J M D hM hD) hηR
    (inv_nonneg.mpr hη.le) (Real.exp_pos _).le

theorem scalarKernelMinorConstant_le_exp (I J : Type*) [Fintype I] [Nonempty I] [Fintype J] (N : ℕ) :
    (integerScalarCubeDensityCap I) ^ Fintype.card J * multivariateSublevelConstant N (Fintype.card I) ≤
      Real.exp ((Fintype.card J : ℝ) * ((Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ))) +
        3 * (N : ℝ) + (Fintype.card I + 1 : ℝ) + Fintype.card I * (8 + (Fintype.card I + 1 : ℝ))) := by
  have hA := integerScalarCubeDensityCap_le_exp I
  have hA0 := (integerScalarCubeDensityCap_pos I).le
  have hC := multivariateSublevelConstant_le_exp N (Fintype.card I) Fintype.card_pos
  have hC0 : 0 ≤ multivariateSublevelConstant N (Fintype.card I) := by
    unfold multivariateSublevelConstant
    exact mul_nonneg (by positivity) (univariateSublevelConstant_pos _).le
  calc
    _ ≤ Real.exp ((Fintype.card I + 1 : ℝ) * (4 + (Fintype.card I + 1 : ℝ))) ^ Fintype.card J *
        Real.exp (3 * (N : ℝ) + (Fintype.card I + 1 : ℝ) + Fintype.card I * (8 + (Fintype.card I + 1 : ℝ))) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem scalarKernelMinorScale_le_exp (I : Type*) [Fintype I] (N : ℕ) :
    (Fintype.card I + 1 : ℝ) ^ N ≤ Real.exp ((N : ℝ) * (Fintype.card I + 1 : ℝ)) := by
  have hn : (Fintype.card I + 1 : ℝ) ≤ Real.exp (Fintype.card I + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I + 1 : ℝ)]
  calc
    _ ≤ Real.exp (Fintype.card I + 1 : ℝ) ^ N := by gcongr
    _ = _ := (Real.exp_nat_mul _ _).symm


noncomputable def scalarKernelInputBudget (I J : Type*) [Fintype I] [Fintype J] (R : ℝ) : ℝ :=
  16 * (10 + (Fintype.card I : ℝ) + Fintype.card J + Fintype.card (J × Option I) + R)^3

theorem scalarKernelInputBudget_bounds (I J : Type*)
    [Fintype I] [Nonempty I] [Fintype J] (M D : ℕ) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hM : (M : ℝ) ≤ Real.exp R)
    (hD : (D : ℝ) ≤ Real.exp R) (hηR : η⁻¹ ≤ Real.exp R) :
    1 ≤ scalarKernelInputBudget I J R ∧
    (Fintype.card I + 1 : ℝ) ≤ Real.exp (scalarKernelInputBudget I J R) ∧
    (D * ((Fintype.card I + 1) * M) : ℕ) ≤ Real.exp (scalarKernelInputBudget I J R) ∧
    coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))) ≤ Real.exp (scalarKernelInputBudget I J R) ∧
    scalarKernelTailConstant I J ≤ Real.exp (scalarKernelInputBudget I J R) ∧
    (scalarKernelAdjustedAccuracy I J M D η)⁻¹ ≤ Real.exp (scalarKernelInputBudget I J R) ∧
    (integerScalarCubeDensityCap I)^Fintype.card J *
      multivariateSublevelConstant (Fintype.card (J × Option I)) (Fintype.card I) ≤
        Real.exp (scalarKernelInputBudget I J R) ∧
    (Fintype.card I + 1 : ℝ)^Fintype.card (J × Option I) ≤ Real.exp (scalarKernelInputBudget I J R) := by
  let Q : ℝ := 10 + (Fintype.card I : ℝ) + Fintype.card J + Fintype.card (J × Option I) + R
  have hq0 : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Fintype.card (J × Option I) := Nat.cast_nonneg _
  obtain ⟨hP, hn, hb, hK, hT, hε, hC, hS⟩ := scalarKernel_polynomial_envelope (Q := Q)
    hq0 hj0 hN0 hR (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
    (by dsimp [Q]; linarith) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
  have hPE : 16 * Q^3 ≤ Real.exp (16 * Q^3) := by linarith [Real.add_one_le_exp (16 * Q^3)]
  have hnE : (Fintype.card I + 1 : ℝ) ≤ Real.exp (Fintype.card I + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I + 1 : ℝ)]
  have hbE : ((D * ((Fintype.card I + 1) * M) : ℕ) : ℝ) ≤
      Real.exp (2 * R + (Fintype.card I + 1 : ℝ)) := by
    push_cast
    calc
      _ ≤ Real.exp R * (Real.exp (Fintype.card I + 1 : ℝ) * Real.exp R) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨hP, hn.trans hPE, hbE.trans (Real.exp_le_exp.mpr hb), ?_, ?_, ?_, ?_, ?_⟩
  · exact (coordinateDeterminantVariation_le_exp I _).trans (Real.exp_le_exp.mpr hK)
  · exact (scalarKernelTailConstant_le_exp I J).trans (Real.exp_le_exp.mpr hT)
  · exact (scalarKernelAdjustedAccuracy_inv_le_exp I J M D hη hM hD hηR).trans (Real.exp_le_exp.mpr hε)
  · exact (scalarKernelMinorConstant_le_exp I J _).trans (Real.exp_le_exp.mpr hC)
  · exact (scalarKernelMinorScale_le_exp I _).trans (Real.exp_le_exp.mpr hS)


noncomputable def scalarKernelLogarithmicBudget (I J : Type*) [Fintype I] [Fintype J] (R : ℝ) : ℝ :=
  scalarKernelCutoffLogBudget I J (scalarKernelInputBudget I J R)

theorem scalarKernelCutoff_le_exp (I J : Type*) [Fintype I] [Nonempty I] [Fintype J]
    {M D : ℕ} {R η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hR : 0 ≤ R)
    (hMR : (M : ℝ) ≤ Real.exp R) (hDR : (D : ℝ) ≤ Real.exp R) (hηR : η⁻¹ ≤ Real.exp R) :
    (scalarKernelCutoff I J M D η : ℝ) ≤ Real.exp (scalarKernelLogarithmicBudget I J R) := by
  obtain ⟨hP, hn, hb, hK, hT, hε, hC, hS⟩ := scalarKernelInputBudget_bounds I J M D hR hη hMR hDR hηR
  exact scalarKernelCutoff_le_exp_of_bounds I J hM hD hη hP hn hb hK hT hε hC hS

theorem scalarKernelLogarithmicBudget_eq (I J : Type*) [Fintype I] [Fintype J] (R : ℝ) :
    scalarKernelLogarithmicBudget I J R =
      2 * ((4 + 3 * ((Fintype.card J : ℝ) * (Fintype.card I + 1) * Fintype.card I)) *
        (16 * (10 + (Fintype.card I : ℝ) + Fintype.card J + Fintype.card J * (Fintype.card I + 1) + R)^3 + 2)) + 8 := by
  simp only [scalarKernelLogarithmicBudget, scalarKernelCutoffLogBudget, scalarKernelInputBudget,
    Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end Erdos3


namespace Erdos3.VectorPolynomial

noncomputable def allocatedKernelPrimitiveBudget {A : Type*} [Semiring A]
    (p E T : A) : A :=
  let r := p + E + T + 1
  r + 2 * ((4 + 3 * (r * (r + 1) * r)) *
    (16 * (10 + r + r + r * (r + 1) + r)^3 + 2)) + 8

theorem allocatedKernelPrimitiveBudget_bounds {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    let Q := allocatedKernelPrimitiveBudget p E T
    0 ≤ Q ∧ p ≤ Q ∧ E ≤ Q ∧ T ≤ Q ∧ p + E + T + 1 ≤ Q := by
  have hr : 0 ≤ p + E + T + 1 := by positivity
  have hrest : 0 ≤ 2 * ((4 + 3 * ((p + E + T + 1) * (p + E + T + 1 + 1) *
      (p + E + T + 1))) * (16 * (10 + (p + E + T + 1) + (p + E + T + 1) +
      (p + E + T + 1) * (p + E + T + 1 + 1) + (p + E + T + 1))^3 + 2)) := by positivity
  dsimp only [allocatedKernelPrimitiveBudget]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem allocatedKernelPrimitiveBudget_mono {p E T p' E' T' : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hpp : p ≤ p') (hEE : E ≤ E') (hTT : T ≤ T') :
    allocatedKernelPrimitiveBudget p E T ≤ allocatedKernelPrimitiveBudget p' E' T' := by
  have hr : 0 ≤ p + E + T + 1 := by positivity
  have hrr : p + E + T + 1 ≤ p' + E' + T' + 1 := by linarith
  have hr' : 0 ≤ p' + E' + T' + 1 := hr.trans hrr
  dsimp only [allocatedKernelPrimitiveBudget]
  gcongr

theorem scalarKernelLogarithmicBudget_le_allocatedPrimitive
    (I G : Type*) [Fintype I] [Fintype G] {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hI : (Fintype.card I : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p) :
    scalarKernelLogarithmicBudget I G (p + E + T + 1) ≤ allocatedKernelPrimitiveBudget p E T := by
  let r := p + E + T + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hIr : (Fintype.card I : ℝ) ≤ r := by dsimp [r]; linarith
  have hGr : (Fintype.card G : ℝ) ≤ r := by dsimp [r]; linarith
  rw [scalarKernelLogarithmicBudget_eq]
  change 2 * ((4 + 3 * ((Fintype.card G : ℝ) * (Fintype.card I + 1) * Fintype.card I)) *
    (16 * (10 + (Fintype.card I : ℝ) + Fintype.card G + Fintype.card G * (Fintype.card I + 1) + r)^3 + 2)) + 8 ≤ _
  have hcore : 2 * ((4 + 3 * ((Fintype.card G : ℝ) * (Fintype.card I + 1) * Fintype.card I)) *
      (16 * (10 + (Fintype.card I : ℝ) + Fintype.card G + Fintype.card G * (Fintype.card I + 1) + r)^3 + 2)) ≤
      2 * ((4 + 3 * (r * (r + 1) * r)) * (16 * (10 + r + r + r * (r + 1) + r)^3 + 2)) := by
    gcongr
  dsimp only [allocatedKernelPrimitiveBudget]
  change _ ≤ r + 2 * ((4 + 3 * (r * (r + 1) * r)) *
    (16 * (10 + r + r + r * (r + 1) + r)^3 + 2)) + 8
  linarith

theorem exists_allocatedKernelThreshold_bound (A : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E T : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ T →
      (allocatedKernelPrimitiveBudget p E T + (E + 1) + (T + 1) + A)^A ≤
        (p + E + T + a)^a := by
  let poly : Polynomial ℕ :=
    (allocatedKernelPrimitiveBudget Polynomial.X Polynomial.X Polynomial.X +
      (Polynomial.X + 1) + (Polynomial.X + 1) + (A : Polynomial ℕ))^A
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p E T hp hE hT
  have hpq : p ≤ p + E + T := by linarith
  have hEq : E ≤ p + E + T := by linarith
  have hTq : T ≤ p + E + T := by linarith
  have hQ := allocatedKernelPrimitiveBudget_mono hp hE hT hpq hEq hTq
  have hbase : allocatedKernelPrimitiveBudget p E T + (E + 1) + (T + 1) + A ≤
      allocatedKernelPrimitiveBudget (p + E + T) (p + E + T) (p + E + T) +
        (p + E + T + 1) + (p + E + T + 1) + A := by linarith
  have hnonneg := (allocatedKernelPrimitiveBudget_bounds hp hE hT).1
  apply (pow_le_pow_left₀ (by positivity) hbase A).trans
  simpa [poly, allocatedKernelPrimitiveBudget, Polynomial.eval₂_pow] using
    hbound (p + E + T) (by positivity)

end Erdos3.VectorPolynomial

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductDifferenceBias
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem product_difference_bias_approximation (e : ℕ) (N : Fin e → ℕ) (M : ℕ)
    (hM : 0 < M) {a θ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hN : ∀ i, denseProductDensityBudget e (a/(2*3^e)) ≤ N i)
    (hMlarge : denseProductDensityBudget e (a/(2*3^e)) ≤ (M : ℝ)*a)
    (hbias : a ≤ 𝔼 y : (∀ i : Fin e, Fin (N i)), 𝔼 x : (∀ i : Fin e, Fin (N i)),
      ‖geometricCharacterMean M
        ((θ * (∏ i : Fin e, (((x i).val : ℝ)-((y i).val : ℝ))) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ denseProductDensityBudget e (a/(2*3^e)) ∧
      NearInteger
        (denseProductDensityBudget e (a/(2*3^e))/((M : ℝ)*a*∏ i, (N i : ℝ)))
        ((q : ℝ)*θ) := by
  let η := a/(2*3^e)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    have hp : (1 : ℝ) ≤ 3^e := one_le_pow₀ (by norm_num)
    apply (div_le_one (by positivity : (0 : ℝ) < 2*3^e)).mpr
    linarith
  have hNp : ∀ i, 0 < N i := by
    intro i
    have h := (denseProductDensityBudget_pos e hη).trans_le (hN i)
    exact_mod_cast h
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hNp i⟩⟩
  let f := fun (y x : ∀ i, Fin (N i)) =>
    θ * (∏ i : Fin e, (((x i).val : ℝ)-((y i).val : ℝ)))
  have hsplit : (𝔼 p : (∀ i, Fin (N i)) × (∀ i, Fin (N i)),
      ‖geometricCharacterMean M (f p.1 p.2 : CircleFourier.Circle)‖) =
      𝔼 y, 𝔼 x, ‖geometricCharacterMean M (f y x : CircleFourier.Circle)‖ := by
    simpa using (Finset.expect_product' Finset.univ Finset.univ
      (fun y x => ‖geometricCharacterMean M (f y x : CircleFourier.Circle)‖))
  have hpair := nearIntegerDensity_of_geometric_mean
    (fun p : (∀ i, Fin (N i)) × (∀ i, Fin (N i)) => f p.1 p.2) hM ha
    (hbias.trans_eq hsplit.symm)
  rw [nearIntegerDensity_product f] at hpair
  have hdiff : a/2/3^e ≤ nearIntegerDensity
      (fun x : ∀ i, SymmetricIntegerInterval (N i) => θ * ∏ i, ((x i : ℤ) : ℝ))
      (1/((M : ℝ)*a)) := by
    simpa only [Fintype.card_fin] using nearIntegerDensity_interval_differences N hNp
      (fun x => θ * ∏ i, ((x i : ℤ) : ℝ)) (1/((M : ℝ)*a)) (by positivity : 0 ≤ a/2)
      (by simpa only [f, intervalBoxDifference, intervalDifference, Int.cast_sub,
        Int.cast_natCast] using hpair)
  have hsmall : 1/((M : ℝ)*a) ≤ 1/denseProductDensityBudget e η :=
    one_div_le_one_div_of_le (denseProductDensityBudget_pos e hη) hMlarge
  obtain ⟨q, hq, hqB, hnear⟩ := dense_product_signed_box e N hη hη1 hN
    (by positivity : 0 ≤ 1/((M : ℝ)*a)) hsmall
    (by simpa only [η, div_div] using hdiff)
  refine ⟨q, hq, hqB, ?_⟩
  convert hnear using 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RootDifferencePeriod
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem rootDifferenceMatrix_period {I J : Type*} [Fintype I] [Fintype J]
    (root : J → ℤ) (D : Matrix I J ℤ) (a : ℤ)
    (hperiod : integerScalarLattice I a ≤ D.mulVecLin.range) :
    integerScalarLattice (Unit ⊕ I) a ≤ (rootDifferenceMatrix root D).mulVecLin.range := by
  rintro y ⟨z, rfl⟩
  have hz : a • (fun i => z (Sum.inr i)) ∈ integerScalarLattice I a :=
    ⟨fun i => z (Sum.inr i), rfl⟩
  obtain ⟨v, hv⟩ := hperiod hz
  refine ⟨Sum.elim (fun _ : Unit => a * z (Sum.inl ()) - ∑ j, root j * v j) v, ?_⟩
  change rootDifferenceMatrix root D *ᵥ _ = a • z
  rw [rootDifferenceMatrix_mulVec]
  funext i
  cases i with
  | inl i => cases i; simp
  | inr i => exact congrFun hv i

theorem rootDifferenceMatrix_bounded_period {I J : Type*} [Fintype I] [Fintype J]
    (root : J → ℤ) (D : Matrix I J ℤ) {B : ℕ}
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B) :
    HasBoundedScalarPeriod (rootDifferenceMatrix root D).mulVecLin.range B := by
  obtain ⟨a, ha, haB, hp⟩ := hperiod
  exact ⟨a, ha, haB, rootDifferenceMatrix_period root D (a : ℤ) hp⟩

theorem rootDifferenceMatrix_index_le {I J : Type*} [Fintype I] [Fintype J]
    (root : J → ℤ) (D : Matrix I J ℤ) {B : ℕ}
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B) :
    (rootDifferenceMatrix root D).mulVecLin.range.toAddSubgroup.index ≤ B^(Fintype.card I + 1) := by
  simpa only [Fintype.card_sum, Fintype.card_unit, Nat.add_comm] using
    hasBoundedScalarPeriod_index_le _ B (rootDifferenceMatrix_bounded_period root D hperiod)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MultiaffineBiasBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def multiaffineBiasBudget (n : ℕ) (ζ : ℝ) : ℝ :=
  denseProductDensityBudget n (ζ^(2^n)/(2*3^n))/ζ^(2^n)

theorem multiaffineBiasBudget_pos (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < multiaffineBiasBudget n ζ := by
  have h := denseProductDensityBudget_pos n
    (show 0 < ζ^(2^n)/(2*3^n) by positivity)
  exact div_pos h (pow_pos hζ _)

theorem multiaffineBiasBudget_bounds (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    denseProductDensityBudget n (ζ^(2^n)/(2*3^n)) ≤ multiaffineBiasBudget n ζ ∧
    multiaffineBiasBudget n ζ * ζ^(2^n) = denseProductDensityBudget n (ζ^(2^n)/(2*3^n)) := by
  have hp : 0 < ζ^(2^n) := pow_pos hζ _
  have hp1 : ζ^(2^n) ≤ 1 := pow_le_one₀ hζ.le hζ1
  have hL := denseProductDensityBudget_pos n
    (show 0 < ζ^(2^n)/(2*3^n) by positivity)
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact mul_le_of_le_one_right hL.le hp1
  · exact div_mul_cancel₀ _ hp.ne'

theorem multiaffineBiasBudget_eq_power (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    multiaffineBiasBudget n ζ =
      ((denseProductDensityConstant n : ℝ)*(2*3^n)^denseProductExponent n) /
        ζ^(2^n*(denseProductExponent n+1)) := by
  unfold multiaffineBiasBudget denseProductDensityBudget
  rw [div_pow, div_div, mul_add, mul_one, pow_add, pow_mul]
  field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FiniteCharacterOrderTail
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {I H : Type*} [Fintype I]
  [AddCommGroup H] [Fintype H]

theorem finiteCharacter_exactOrder_card_le
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π) (q : ℕ) (hq : 0 < q) :
    (Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ = q)).card ≤ q ^ Fintype.card I := by
  let : NeZero q := ⟨hq.ne'⟩
  let f : {χ : AddChar H ℂ // orderOf χ = q} → TorsionLatticeCharacter I q :=
    fun χ => ⟨characterPullback π χ.val, by
      simpa only [map_pow, map_one, χ.property] using
        congrArg (characterPullback π) (pow_orderOf_eq_one χ.val)⟩
  have hf : Function.Injective f := by
    intro χ ψ h
    apply Subtype.ext
    exact AddChar.compAddMonoidHom_injective_left π hπ (congrArg Subtype.val h)
  have hc := (Fintype.card_le_of_injective f hf).trans (torsionLatticeCharacter_card_le I q)
  simpa only [Fintype.card_subtype] using hc

theorem finiteCharacter_boundedOrder_card_le
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π) (T : ℕ) :
    (Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)).card ≤
      T ^ (Fintype.card I + 1) := by
  let S := Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)
  have hmap : (S : Set (AddChar H ℂ)).MapsTo orderOf (Finset.Icc 1 T) := by
    intro χ hχ
    exact Finset.mem_Icc.mpr ⟨(isOfFinOrder_of_finite χ).orderOf_pos,
      (Finset.mem_filter.mp hχ).2⟩
  change S.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 T, T ^ Fintype.card I := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hc := finiteCharacter_exactOrder_card_le π hπ q hq0
      have hsub : S.filter (fun χ => orderOf χ = q) ⊆
          Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ = q) := by
        intro χ hχ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2⟩
      exact (Finset.card_le_card hsub).trans
        (hc.trans (Nat.pow_le_pow_left (Finset.mem_Icc.mp hq).2 _))
    _ = T ^ (Fintype.card I + 1) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ]
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_comm _ _

theorem finiteImage_boundedOrder_coefficient_mass {X : Type*} [Fintype X]
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    (p : FiniteProbabilityWeights X) (Y : X → H) (T : ℕ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T),
      ‖finiteImageCharacteristic p Y χ‖) ≤ (T : ℝ) ^ (Fintype.card I + 1) := by
  calc
    _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T), (1 : ℝ) :=
      Finset.sum_le_sum (fun χ _ => finiteImageCharacteristic_norm_le_one p Y χ)
    _ = ((Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast finiteCharacter_boundedOrder_card_le π hπ T

theorem finiteCharacter_order_tail
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    (f : AddChar H ℂ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ χ, f χ ≤ C / (orderOf χ : ℝ) ^ (Fintype.card I + 2))
    (T : ℕ) (hT : 0 < T) :
    spectrumTail (Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)) f ≤ C / T := by
  let S := Finset.univ.filter (fun χ : AddChar H ℂ => T < orderOf χ)
  let orders := S.image (fun χ => orderOf χ)
  have heq : spectrumTail (Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)) f =
      ∑ χ ∈ S, f χ := by
    simp only [spectrumTail, S, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases h : orderOf χ ≤ T <;> simp [h, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  rw [heq, ← Finset.sum_fiberwise_of_maps_to (fun χ hχ => Finset.mem_image_of_mem (fun ψ => orderOf ψ) hχ) f]
  change (∑ q ∈ orders, ∑ χ ∈ S with orderOf χ = q, f χ) ≤ _
  have horders (q) (hq : q ∈ orders) : T < q := by
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hχ).2
  have hinner (q) (hq : q ∈ orders) :
      (∑ χ ∈ S with orderOf χ = q, f χ) ≤ C / (q : ℝ) ^ 2 := by
    have hqpos : 0 < q := hT.trans (horders q hq)
    have hqreal : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
    have hc : (S.filter (fun χ => orderOf χ = q)).card ≤ q ^ Fintype.card I :=
      (Finset.card_le_card (by
        intro χ hχ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2⟩)).trans
          (finiteCharacter_exactOrder_card_le π hπ q hqpos)
    calc
      _ ≤ ∑ _χ ∈ S with orderOf _χ = q, C / (q : ℝ) ^ (Fintype.card I + 2) := by
        apply Finset.sum_le_sum
        intro χ hχ
        simpa only [(Finset.mem_filter.mp hχ).2] using hdecay χ
      _ = (S.filter (fun χ => orderOf χ = q)).card *
          (C / (q : ℝ) ^ (Fintype.card I + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) ^ Fintype.card I * (C / (q : ℝ) ^ (Fintype.card I + 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = C / (q : ℝ) ^ 2 := by rw [pow_add]; field_simp
  calc
    _ ≤ ∑ q ∈ orders, C / (q : ℝ) ^ 2 := Finset.sum_le_sum hinner
    _ = C * ∑ q ∈ orders, 1 / (q : ℝ) ^ 2 := by simp only [Finset.mul_sum, mul_one_div]
    _ ≤ C * (1 / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (finite_reciprocal_square_tail orders hT horders) hC
    _ = C / T := mul_one_div _ _

theorem finiteImage_density_order_truncation {X : Type*} [Fintype X] [DecidableEq H]
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    (p : FiniteProbabilityWeights X) (Y : X → H) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ χ, ‖finiteImageCharacteristic p Y χ‖ ≤
      C / (orderOf χ : ℝ) ^ (Fintype.card I + 2)) (T : ℕ) (hT : 0 < T) (z : H) :
    ‖(Fintype.card H : ℂ) * finiteImageMass p Y z -
      ∑ χ ∈ Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T),
        finiteImageCharacteristic p Y χ * star (χ z)‖ ≤ C / T := by
  have he := finiteImageFourier_truncation p Y
    (Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ T)) z (Nat.cast_nonneg (Fintype.card H))
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardC : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Complex.ofReal_natCast, div_self hcard, div_self hcardC, one_mul] at he
  exact he.trans (finiteCharacter_order_tail π hπ _ hC hdecay T hT)

theorem finiteImage_density_bound_of_order_decay {X : Type*} [Fintype X] [DecidableEq H]
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    (p : FiniteProbabilityWeights X) (Y : X → H) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ χ, ‖finiteImageCharacteristic p Y χ‖ ≤
      C / (orderOf χ : ℝ) ^ (Fintype.card I + 2)) (z : H) :
    (Fintype.card H : ℝ) * finiteImageMass p Y z ≤ 1 + C := by
  have hset : Finset.univ.filter (fun χ : AddChar H ℂ => orderOf χ ≤ 1) = {1} := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact orderOf_eq_one_iff.mp (Nat.le_antisymm h (isOfFinOrder_of_finite χ).orderOf_pos)
    · intro h
      subst χ
      simp
  have he := finiteImage_density_order_truncation π hπ p Y hC hdecay 1 zero_lt_one z
  rw [hset] at he
  simp only [Finset.sum_singleton, finiteImageCharacteristic, AddChar.one_apply,
    FiniteProbabilityWeights.complexMean_const, star_one, mul_one, Nat.cast_one, div_one] at he
  have hre : |(Fintype.card H : ℝ) * finiteImageMass p Y z - 1| ≤ C := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he
  linarith [(abs_le.mp hre).2]

theorem finiteCharacter_integer_decay_of_rpow {C P : ℝ} (hC : 0 ≤ C)
    (hP : ((Fintype.card I + 2 : ℕ) : ℝ) ≤ P) (f : AddChar H ℂ → ℝ)
    (hf : ∀ χ, f χ ≤ C * (orderOf χ : ℝ) ^ (-P)) :
    ∀ χ, f χ ≤ C / (orderOf χ : ℝ) ^ (Fintype.card I + 2) := by
  intro χ
  have hq : (1 : ℝ) ≤ orderOf χ := by
    exact_mod_cast (isOfFinOrder_of_finite χ).orderOf_pos
  have hq0 : 0 < (orderOf χ : ℝ) := lt_of_lt_of_le zero_lt_one hq
  have hpow : (orderOf χ : ℝ) ^ (Fintype.card I + 2) ≤ (orderOf χ : ℝ) ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq hP
  apply (hf χ).trans
  rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC (pow_pos hq0 _) hpow

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TaggedZModOrderBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def taggedIntegerResidue {Tag : Type*} (J : Tag → Type*) (N : ℕ) :
    ((Sigma J) → ℤ) →+ (∀ h : Tag, J h → ZMod N) where
  toFun x h j := (x ⟨h, j⟩ : ZMod N)
  map_zero' := by ext h j; simp
  map_add' := by intro x y; ext h j; simp

theorem taggedIntegerResidue_surjective {Tag : Type*} (J : Tag → Type*) (N : ℕ) :
    Function.Surjective (taggedIntegerResidue J N) := by
  intro y
  choose x hx using fun s : Sigma J => ZMod.intCast_surjective (y s.1 s.2)
  exact ⟨x, funext fun h => funext fun j => hx ⟨h, j⟩⟩

variable {Tag X : Type*} [Fintype Tag] [Fintype X]
  (J : Tag → Type*) [∀ h, Fintype (J h)] (N : ℕ) [NeZero N]

theorem taggedZMod_boundedOrder_card_le (T : ℕ) :
    (Finset.univ.filter
      (fun χ : AddChar (∀ h : Tag, J h → ZMod N) ℂ => orderOf χ ≤ T)).card ≤
        T ^ (Fintype.card (Sigma J) + 1) :=
  finiteCharacter_boundedOrder_card_le (taggedIntegerResidue J N)
    (taggedIntegerResidue_surjective J N) T

theorem taggedZModImage_boundedOrder_coefficient_mass (p : FiniteProbabilityWeights X)
    (Y : X → ∀ h : Tag, J h → ZMod N) (T : ℕ) :
    (∑ χ ∈ Finset.univ.filter
      (fun χ : AddChar (∀ h : Tag, J h → ZMod N) ℂ => orderOf χ ≤ T),
      ‖finiteImageCharacteristic p Y χ‖) ≤ (T : ℝ) ^ (Fintype.card (Sigma J) + 1) :=
  finiteImage_boundedOrder_coefficient_mass (taggedIntegerResidue J N)
    (taggedIntegerResidue_surjective J N) p Y T

theorem taggedZModImage_order_bounds (p : FiniteProbabilityWeights X)
    (Y : X → ∀ h : Tag, J h → ZMod N)
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (∀ h : Tag, J h → ZMod N) ℂ,
      ‖finiteImageCharacteristic p Y χ‖ ≤ C * (orderOf χ : ℝ) ^ (-P))
    (T : ℕ) (hT : 0 < T) :
    let S := Finset.univ.filter
      (fun χ : AddChar (∀ h : Tag, J h → ZMod N) ℂ => orderOf χ ≤ T)
    (∀ z, (Fintype.card (∀ h : Tag, J h → ZMod N) : ℝ) * finiteImageMass p Y z ≤ 1 + C) ∧
    S.card ≤ T ^ (Fintype.card (Sigma J) + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic p Y χ‖) ≤
      (T : ℝ) ^ (Fintype.card (Sigma J) + 1) ∧
    ∀ z, ‖(Fintype.card (∀ h : Tag, J h → ZMod N) : ℂ) * finiteImageMass p Y z -
      ∑ χ ∈ S, finiteImageCharacteristic p Y χ * star (χ z)‖ ≤ C / T := by
  have hd := finiteCharacter_integer_decay_of_rpow (I := Sigma J) hC hP _ hdecay
  let π := taggedIntegerResidue J N
  have hπ : Function.Surjective π := taggedIntegerResidue_surjective J N
  exact ⟨fun z => finiteImage_density_bound_of_order_decay π hπ p Y hC hd z,
    finiteCharacter_boundedOrder_card_le π hπ T,
    finiteImage_boundedOrder_coefficient_mass π hπ p Y T,
    fun z => finiteImage_density_order_truncation π hπ p Y hC hd T hT z⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.TruncatedProjectionError
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem complexMean_sum {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (f : J → X → ℂ) :
    p.complexMean (fun x => ∑ j, f j x) = ∑ j, p.complexMean (f j) := by
  simp only [complexMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem norm_weighted_complexMean_sub_le_mean_norm {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (w f g : X → ℂ) {ρ : ℝ}
    (he : ∀ x, p.weight x ≠ 0 → ‖f x - g x‖ ≤ ρ) :
    ‖p.complexMean (fun x => w x * f x) - p.complexMean (fun x => w x * g x)‖ ≤
      ρ * p.mean (fun x => ‖w x‖) := by
  apply (p.norm_complexMean_sub_le _ _ (fun x => ρ * ‖w x‖) ?_).trans_eq
    (p.mean_const_mul ρ _)
  intro x hx
  rw [← mul_sub, norm_mul, mul_comm ρ]
  exact mul_le_mul_of_nonneg_left (he x hx) (norm_nonneg _)

theorem complexMean_weighted_expansion {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (w : X → ℂ) (c : J → ℂ) (u : J → X → ℂ) :
    p.complexMean (fun x => w x * ∑ j, c j * u j x) =
      ∑ j, c j * p.complexMean (fun x => w x * u j x) := by
  simp only [Finset.mul_sum]
  rw [p.complexMean_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← p.complexMean_mul_left]
  congr 1
  funext x
  ring

theorem weighted_expansion_discard_error {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (w : X → ℂ) (c : J → ℂ) (u : J → X → ℂ)
    (keep : J → Prop) [DecidablePred keep] {C τ : ℝ}
    (hc : (∑ j, ‖c j‖) ≤ C) (hτ : 0 ≤ τ)
    (hdiscard : ∀ j, ¬ keep j → ‖p.complexMean (fun x => w x * u j x)‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * ∑ j, c j * u j x) -
      p.complexMean (fun x => w x * ∑ j, if keep j then c j * u j x else 0)‖ ≤ C * τ := by
  have he : (fun x => w x * ∑ j, if keep j then c j * u j x else 0) =
      (fun x => w x * ∑ j, (if keep j then c j else 0) * u j x) := by
    funext x
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : keep j <;> simp [hj]
  rw [he, p.complexMean_weighted_expansion, p.complexMean_weighted_expansion,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, ‖c j‖ * τ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : keep j
      · simp only [hj, ite_true, sub_self, norm_zero]
        exact mul_nonneg (norm_nonneg _) hτ
      · simp only [hj, ite_false, zero_mul, sub_zero, norm_mul]
        exact mul_le_mul_of_nonneg_left (hdiscard j hj) (norm_nonneg _)
    _ = (∑ j, ‖c j‖) * τ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * τ := mul_le_mul_of_nonneg_right hc hτ

theorem weighted_projection_tested_error {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (w f projected : X → ℂ)
    (c : J → ℂ) (u : J → X → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B C ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hw : p.mean (fun x => ‖w x‖) ≤ B) (hc : (∑ j, ‖c j‖) ≤ C)
    (hfull : ∀ x, p.weight x ≠ 0 → ‖f x - ∑ j, c j * u j x‖ ≤ ρ)
    (hprojected : ∀ x, p.weight x ≠ 0 → ‖(∑ j, if keep j then c j * u j x else 0) - projected x‖ ≤ ρ)
    (hdiscard : ∀ j, ¬ keep j → ‖p.complexMean (fun x => w x * u j x)‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * f x) - p.complexMean (fun x => w x * projected x)‖ ≤
      2 * B * ρ + C * τ := by
  have hfirst := (p.norm_weighted_complexMean_sub_le_mean_norm w f (fun x => ∑ j, c j * u j x) hfull).trans
    (mul_le_mul_of_nonneg_left hw hρ)
  have hlast := (p.norm_weighted_complexMean_sub_le_mean_norm w
    (fun x => ∑ j, if keep j then c j * u j x else 0) projected hprojected).trans
      (mul_le_mul_of_nonneg_left hw hρ)
  have hmid := p.weighted_expansion_discard_error w c u keep hc hτ hdiscard
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * f x))
    (p.complexMean (fun x => w x * ∑ j, c j * u j x))
    (p.complexMean (fun x => w x * projected x))
  have htri' := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * ∑ j, c j * u j x))
    (p.complexMean (fun x => w x * ∑ j, if keep j then c j * u j x else 0))
    (p.complexMean (fun x => w x * projected x))
  linarith

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

noncomputable def projectionApproxTolerance (W δ : ℝ) : ℝ := min 1 (δ / (2 * (W + 1)))

noncomputable def projectionModeTolerance (C δ : ℝ) : ℝ := δ / (2 * (C + 1))

theorem projectionErrorBudget_spec {W C δ : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hδ : 0 < δ) :
    0 < projectionApproxTolerance W δ ∧ projectionApproxTolerance W δ ≤ 1 ∧
      0 < projectionModeTolerance C δ ∧
      W * projectionApproxTolerance W δ + C * projectionModeTolerance C δ ≤ δ := by
  have hWp : 0 < 2 * (W + 1) := by positivity
  have hCp : 0 < 2 * (C + 1) := by positivity
  have hρ : 0 < projectionApproxTolerance W δ := lt_min (by norm_num) (div_pos hδ hWp)
  have hρ1 : projectionApproxTolerance W δ ≤ 1 := min_le_left _ _
  have hρδ : projectionApproxTolerance W δ * (2 * (W + 1)) ≤ δ :=
    (le_div_iff₀ hWp).mp (min_le_right _ _)
  have hτ : 0 < projectionModeTolerance C δ := div_pos hδ hCp
  have hτδ : projectionModeTolerance C δ * (2 * (C + 1)) = δ := by
    unfold projectionModeTolerance
    exact div_mul_cancel₀ _ hCp.ne'
  refine ⟨hρ, hρ1, hτ, ?_⟩
  nlinarith

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

theorem weighted_projection_comparison {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (w f F G g : X → ℂ) {B η ε : ℝ}
    (hη : 0 ≤ η) (hw : p.mean (fun x => ‖w x‖) ≤ B)
    (hF : ∀ x, p.weight x ≠ 0 → ‖f x - F x‖ ≤ η)
    (hG : ∀ x, p.weight x ≠ 0 → ‖G x - g x‖ ≤ η)
    (hprojection : ‖p.complexMean (fun x => w x * F x) -
      p.complexMean (fun x => w x * G x)‖ ≤ ε) :
    ‖p.complexMean (fun x => w x * f x) - p.complexMean (fun x => w x * g x)‖ ≤
      2 * B * η + ε := by
  have hfirst := (p.norm_weighted_complexMean_sub_le_mean_norm w f F hF).trans
    (mul_le_mul_of_nonneg_left hw hη)
  have hlast := (p.norm_weighted_complexMean_sub_le_mean_norm w G g hG).trans
    (mul_le_mul_of_nonneg_left hw hη)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * f x)) (p.complexMean (fun x => w x * F x))
    (p.complexMean (fun x => w x * g x))
  have htri' := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * F x)) (p.complexMean (fun x => w x * G x))
    (p.complexMean (fun x => w x * g x))
  linarith

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteAverageMap {H X : Type*} [Fintype H]
    (p : FiniteProbabilityWeights H) (T : H → X → X) (f : X → ℂ) (x : X) : ℂ :=
  p.complexMean (fun h => f (T h x))

theorem finiteAverageMap_sub_norm_le {H X : Type*} [Fintype H]
    (p : FiniteProbabilityWeights H) (T : H → X → X) (f g : X → ℂ) {ρ : ℝ}
    (he : ∀ x, ‖f x - g x‖ ≤ ρ) (x : X) :
    ‖finiteAverageMap p T f x - finiteAverageMap p T g x‖ ≤ ρ := by
  exact (p.norm_complexMean_sub_le _ _ (fun _ => ρ) (fun h _ => he (T h x))).trans_eq (p.mean_const ρ)

theorem finiteAverageMap_ofReal {H X : Type*} [Fintype H]
    (p : FiniteProbabilityWeights H) (T : H → X → X) (f : X → ℝ) (x : X) :
    finiteAverageMap p T (fun y => (f y : ℂ)) x = (p.mean (fun h => f (T h x)) : ℂ) :=
  p.complexMean_ofReal _

theorem finiteAverageMap_real_unit_interval {H X : Type*} [Fintype H]
    (p : FiniteProbabilityWeights H) (T : H → X → X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    (finiteAverageMap p T (fun y => (f y : ℂ)) x).im = 0 ∧
      (finiteAverageMap p T (fun y => (f y : ℂ)) x).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [finiteAverageMap_ofReal]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, Set.mem_Icc]
  exact ⟨p.mean_nonneg (fun h => (hf (T h x)).1),
    (p.mean_mono (fun h => (hf (T h x)).2)).trans_eq (p.mean_const 1)⟩

theorem finiteAverageMap_expansion {H X J : Type*} [Fintype H] [Fintype J]
    (p : FiniteProbabilityWeights H) (T : H → X → X) (c : J → ℂ) (u : J → X → ℂ)
    (χ : J → H → ℂ) (keep : J → Prop) [DecidablePred keep]
    (heigen : ∀ j h x, u j (T h x) = χ j h * u j x)
    (hχ : ∀ j, p.complexMean (χ j) = if keep j then 1 else 0) (x : X) :
    finiteAverageMap p T (fun y => ∑ j, c j * u j y) x =
      ∑ j, if keep j then c j * u j x else 0 := by
  unfold finiteAverageMap
  rw [p.complexMean_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun h => c j * u j (T h x)) = (fun h => (c j * u j x) * χ j h) := by
    funext h
    rw [heigen]
    ring
  rw [he, p.complexMean_mul_left, hχ]
  by_cases hj : keep j <;> simp [hj]

theorem finiteAverageMap_tested_error {H X G J : Type*} [Fintype H] [Fintype G] [Fintype J]
    (p : FiniteProbabilityWeights G) (q : FiniteProbabilityWeights H) (T : H → X → X)
    (f : X → ℂ) (path : G → X) (w : G → ℂ) (c : J → ℂ) (u : J → X → ℂ)
    (χ : J → H → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B C ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hw : p.mean (fun x => ‖w x‖) ≤ B) (hc : (∑ j, ‖c j‖) ≤ C)
    (happrox : ∀ x, ‖f x - ∑ j, c j * u j x‖ ≤ ρ)
    (heigen : ∀ j h x, u j (T h x) = χ j h * u j x)
    (hχ : ∀ j, q.complexMean (χ j) = if keep j then 1 else 0)
    (hdiscard : ∀ j, ¬ keep j → ‖p.complexMean (fun x => w x * u j (path x))‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * f (path x)) -
      p.complexMean (fun x => w x * finiteAverageMap q T f (path x))‖ ≤ 2 * B * ρ + C * τ := by
  apply p.weighted_projection_tested_error w (fun x => f (path x))
    (fun x => finiteAverageMap q T f (path x)) c (fun j x => u j (path x)) keep hρ hτ hw hc
    (fun x _ => happrox (path x)) _ hdiscard
  intro x _
  rw [← finiteAverageMap_expansion q T c u χ keep heigen hχ (path x), norm_sub_rev]
  exact finiteAverageMap_sub_norm_le q T f (fun y => ∑ j, c j * u j y) happrox (path x)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem uniform_complexMean_addChar {H : Type*} [AddGroup H] [Fintype H] (χ : AddChar H ℂ) :
    (FiniteProbabilityWeights.uniform H).complexMean χ = if χ = 1 then 1 else 0 := by
  rw [FiniteProbabilityWeights.uniform_complexMean, Fintype.expect_eq_sum_div_card]
  by_cases hχ : χ = 1
  · simp only [hχ, ite_true, AddChar.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card H : ℂ) ≠ 0)
  · rw [ite_eq_right hχ, AddChar.sum_eq_zero_of_ne_one hχ, zero_div]

noncomputable def finiteCosetAverage {H X : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup X]
    (ι : H →+ X) (f : X → ℂ) : X → ℂ :=
  finiteAverageMap (FiniteProbabilityWeights.uniform H) (fun h x => x + ι h) f

theorem finiteCosetAverage_invariant {H X : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup X]
    (ι : H →+ X) (f : X → ℂ) (h₀ : H) (x : X) :
    finiteCosetAverage ι f (x + ι h₀) = finiteCosetAverage ι f x := by
  unfold finiteCosetAverage finiteAverageMap
  rw [FiniteProbabilityWeights.uniform_complexMean, FiniteProbabilityWeights.uniform_complexMean]
  apply Fintype.expect_equiv (Equiv.addLeft h₀)
  intro h
  change f ((x + ι h₀) + ι h) = f (x + ι (h₀ + h))
  rw [map_add, add_assoc]

theorem finiteCosetAverage_idempotent {H X : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup X]
    (ι : H →+ X) (f : X → ℂ) (x : X) :
    finiteCosetAverage ι (finiteCosetAverage ι f) x = finiteCosetAverage ι f x := by
  change (FiniteProbabilityWeights.uniform H).complexMean
    (fun h => finiteCosetAverage ι f (x + ι h)) = _
  simp_rw [finiteCosetAverage_invariant]
  exact (FiniteProbabilityWeights.uniform H).complexMean_const _

theorem finiteCosetAverage_character {H X : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup X]
    (ι : H →+ X) (χ : AddChar X ℂ) (x : X) :
    finiteCosetAverage ι χ x = if χ.compAddMonoidHom ι = 1 then χ x else 0 := by
  change (FiniteProbabilityWeights.uniform H).complexMean (fun h => χ (x + ι h)) = _
  simp only [AddChar.map_add_eq_mul]
  rw [FiniteProbabilityWeights.complexMean_mul_left]
  change χ x * (FiniteProbabilityWeights.uniform H).complexMean (χ.compAddMonoidHom ι) = _
  rw [uniform_complexMean_addChar]
  split_ifs <;> simp

theorem finiteCosetAverage_expansion {H X J : Type*}
    [AddCommGroup H] [Fintype H] [AddCommGroup X] [Fintype J]
    (ι : H →+ X) (c : J → ℂ) (χ : J → AddChar X ℂ) (x : X) :
    finiteCosetAverage ι (fun y => ∑ j, c j * χ j y) x =
      ∑ j, if (χ j).compAddMonoidHom ι = 1 then c j * χ j x else 0 := by
  apply finiteAverageMap_expansion (FiniteProbabilityWeights.uniform H)
    (fun h x => x + ι h) c (fun j x => χ j x)
    (fun j h => χ j (ι h)) (fun j => (χ j).compAddMonoidHom ι = 1) _ _ x
  · intro j h y
    rw [AddChar.map_add_eq_mul, mul_comm]
  · intro j
    exact uniform_complexMean_addChar ((χ j).compAddMonoidHom ι)

theorem finiteCosetAverage_tested_error {H X G J : Type*}
    [AddCommGroup H] [Fintype H] [AddCommGroup X] [Fintype G] [Fintype J]
    (p : FiniteProbabilityWeights G) (ι : H →+ X) (f : X → ℂ) (path : G → X)
    (w : G → ℂ) (c : J → ℂ) (χ : J → AddChar X ℂ) {B C ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hw : p.mean (fun x => ‖w x‖) ≤ B)
    (hc : (∑ j, ‖c j‖) ≤ C) (happrox : ∀ x, ‖f x - ∑ j, c j * χ j x‖ ≤ ρ)
    (hdiscard : ∀ j, (χ j).compAddMonoidHom ι ≠ 1 →
      ‖p.complexMean (fun x => w x * χ j (path x))‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * f (path x)) -
      p.complexMean (fun x => w x * finiteCosetAverage ι f (path x))‖ ≤ 2 * B * ρ + C * τ := by
  apply finiteAverageMap_tested_error p (FiniteProbabilityWeights.uniform H) (fun h x => x + ι h)
    f path w c (fun j x => χ j x) (fun j h => χ j (ι h))
    (fun j => (χ j).compAddMonoidHom ι = 1) hρ hτ hw hc happrox _ _ hdiscard
  · intro j h x
    rw [AddChar.map_add_eq_mul, mul_comm]
  · intro j
    exact uniform_complexMean_addChar ((χ j).compAddMonoidHom ι)

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def finiteKernelAverage {X Y : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup Y]
    (E : X →+ Y) (f : X → ℂ) : X → ℂ := finiteCosetAverage E.ker.subtype f

theorem finiteKernelAverage_eq_of_map_eq {X Y : Type*}
    [AddCommGroup X] [Fintype X] [AddCommGroup Y]
    (E : X →+ Y) (f : X → ℂ) (x y : X) (hxy : E x = E y) :
    finiteKernelAverage E f x = finiteKernelAverage E f y := by
  have hz : y - x ∈ E.ker := by
    change E (y - x) = 0
    rw [map_sub, hxy, sub_self]
  have h := finiteCosetAverage_invariant E.ker.subtype f ⟨y - x, hz⟩ x
  change finiteKernelAverage E f (x + (y - x)) = finiteKernelAverage E f x at h
  have he : x + (y - x) = y := by abel
  rw [he] at h
  exact h.symm

theorem finiteKernelAverage_factors {X Y : Type*}
    [AddCommGroup X] [Fintype X] [AddCommGroup Y] (E : X →+ Y) (f : X → ℂ) :
    ∃ g : Set.range E → ℂ, ∀ x,
      finiteKernelAverage E f x = g ⟨E x, x, rfl⟩ := by
  refine ⟨fun y => finiteKernelAverage E f (Classical.choose y.property), ?_⟩
  intro x
  apply finiteKernelAverage_eq_of_map_eq E f
  exact (Classical.choose_spec (show E x ∈ Set.range E from ⟨x, rfl⟩)).symm

theorem character_trivial_on_kernel_iff {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (E : X →+ Y) (χ : AddChar X ℂ) :
    χ.compAddMonoidHom E.ker.subtype = 1 ↔ ∀ x, E x = 0 → χ x = 1 := by
  rw [AddChar.eq_one_iff]
  constructor
  · intro h x hx
    exact h ⟨x, hx⟩
  · intro h x
    exact h x.val x.property

theorem finiteKernelAverage_character {X Y : Type*}
    [AddCommGroup X] [Fintype X] [AddCommGroup Y] (E : X →+ Y) (χ : AddChar X ℂ) (x : X) :
    finiteKernelAverage E χ x = if ∀ y, E y = 0 → χ y = 1 then χ x else 0 := by
  simp only [finiteKernelAverage, finiteCosetAverage_character, character_trivial_on_kernel_iff]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem FiniteProbabilityWeights.weighted_projection_truncation_error {X J : Type*}
    [Fintype X] [Fintype J] (p : FiniteProbabilityWeights X)
    (w f : X → ℂ) (c : J → ℂ) (u : J → X → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B C ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hw : p.mean (fun x => ‖w x‖) ≤ B) (hc : (∑ j, ‖c j‖) ≤ C)
    (happrox : ∀ x, p.weight x ≠ 0 → ‖f x - ∑ j, c j * u j x‖ ≤ ρ)
    (hdiscard : ∀ j, ¬ keep j → ‖p.complexMean (fun x => w x * u j x)‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * f x) -
      p.complexMean (fun x => w x * ∑ j, if keep j then c j * u j x else 0)‖ ≤ B * ρ + C * τ := by
  have hfirst := (p.norm_weighted_complexMean_sub_le_mean_norm w f (fun x => ∑ j, c j * u j x) happrox).trans
    (mul_le_mul_of_nonneg_left hw hρ)
  have hmid := p.weighted_expansion_discard_error w c u keep hc hτ hdiscard
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * f x))
    (p.complexMean (fun x => w x * ∑ j, c j * u j x))
    (p.complexMean (fun x => w x * ∑ j, if keep j then c j * u j x else 0))
  linarith

theorem finiteCosetAverage_truncation_tested_error {H X G J : Type*}
    [AddCommGroup H] [Fintype H] [AddCommGroup X] [Fintype G] [Fintype J]
    (p : FiniteProbabilityWeights G) (ι : H →+ X) (f : G → ℂ) (path : G → X)
    (w : G → ℂ) (c : J → ℂ) (χ : J → AddChar X ℂ) {B C ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hw : p.mean (fun x => ‖w x‖) ≤ B)
    (hc : (∑ j, ‖c j‖) ≤ C)
    (happrox : ∀ x, p.weight x ≠ 0 → ‖f x - ∑ j, c j * χ j (path x)‖ ≤ ρ)
    (hdiscard : ∀ j, (χ j).compAddMonoidHom ι ≠ 1 →
      ‖p.complexMean (fun x => w x * χ j (path x))‖ ≤ τ) :
    ‖p.complexMean (fun x => w x * f x) -
      p.complexMean (fun x => w x * finiteCosetAverage ι (fun y => ∑ j, c j * χ j y) (path x))‖ ≤
        B * ρ + C * τ := by
  simp_rw [finiteCosetAverage_expansion]
  exact p.weighted_projection_truncation_error w f c (fun j x => χ j (path x))
    (fun j => (χ j).compAddMonoidHom ι = 1) hρ hτ hw hc happrox hdiscard

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteDensityMassBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_supported_weight_sum_tsum {X R : Type*} [Fintype R]
    (w : R → X → ℝ) (S : Finset X) (hw : ∀ r x, x ∉ S → w r x = 0) :
    (∑' x, ∑ r, w r x) = ∑ r, ∑' x, w r x := by
  have hcut (v : X → ℝ) (hv : ∀ x ∉ S, v x = 0) : (∑' x, v x) = ∑ x ∈ S, v x :=
    (hasSum_sum_of_ne_finset_zero hv).tsum_eq
  have hsum (x : X) (hx : x ∉ S) : (∑ r, w r x) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact hw r x hx
  have hcutEach (r : R) := hcut (w r) (hw r)
  rw [hcut (fun x => ∑ r, w r x) hsum]
  simp_rw [hcutEach]
  exact Finset.sum_comm

theorem finite_normalized_test_sum {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (Z : ℝ) (φ : X → ℂ) :
    (∑' x, ((w x / Z : ℝ) : ℂ) * φ x) = ∑ x ∈ S, ((w x / Z : ℝ) : ℂ) * φ x := by
  apply (hasSum_sum_of_ne_finset_zero (s := S) _).tsum_eq
  intro x hx
  simp only [hw x hx, zero_div, Complex.ofReal_zero, zero_mul]

theorem finite_supported_normalized_mixture {X R : Type*} [Fintype R]
    (w : R → X → ℝ) (S : Finset X) (hw : ∀ r x, x ∉ S → w r x = 0)
    (hZr : ∀ r, 0 < ∑' x, w r x) (hZ : 0 < ∑ r, ∑' x, w r x) (φ : X → ℂ) :
    (∑' x, (((∑ r, w r x) / (∑ r, ∑' y, w r y) : ℝ) : ℂ) * φ x) =
      ∑ r, (((∑' y, w r y) / (∑ s, ∑' y, w s y) : ℝ) : ℂ) *
        (∑' x, ((w r x / (∑' y, w r y) : ℝ) : ℂ) * φ x) := by
  have hsum (x : X) (hx : x ∉ S) : (∑ r, w r x) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact hw r x hx
  have hcut := finite_normalized_test_sum (fun x => ∑ r, w r x) S hsum
    (∑ r, ∑' y, w r y) φ
  rw [hcut]
  simp_rw [finite_normalized_test_sum _ S (hw _) _ φ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hc r : (((∑' y, w r y) / (∑ s, ∑' y, w s y) : ℝ) : ℂ) *
      (((w r x / (∑' y, w r y) : ℝ) : ℂ) * φ x) =
      ((w r x / (∑ s, ∑' y, w s y) : ℝ) : ℂ) * φ x := by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp [hZ.ne', (hZr r).ne']
  simp_rw [hc]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]

theorem finite_supported_normalized_mixture_bound {X R : Type*} [Fintype R]
    (w : R → X → ℝ) (S : Finset X) (hw : ∀ r x, x ∉ S → w r x = 0)
    (hZr : ∀ r, 0 < ∑' x, w r x) (hZ : 0 < ∑ r, ∑' x, w r x)
    (φ : X → ℂ) {ε : ℝ}
    (hφ : ∀ r, ‖∑' x, ((w r x / (∑' y, w r y) : ℝ) : ℂ) * φ x‖ ≤ ε) :
    ‖∑' x, (((∑ r, w r x) / (∑ r, ∑' y, w r y) : ℝ) : ℂ) * φ x‖ ≤ ε := by
  rw [finite_supported_normalized_mixture w S hw hZr hZ φ]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, ((∑' y, w r y) / (∑ s, ∑' y, w s y)) * ε := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (hZr r) hZ).le]
      exact mul_le_mul_of_nonneg_left (hφ r) (div_pos (hZr r) hZ).le
    _ = ε := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hZ.ne', one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sum_support_eq_tsum {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) : (∑ x : S, w x.val) = ∑' x, w x := by
  calc
    _ = ∑ x ∈ S, w x := Finset.sum_coe_sort S w
    _ = _ := (hasSum_sum_of_ne_finset_zero hw).tsum_eq.symm

noncomputable def finiteSupportProbability {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∉ S, w x = 0) (hZ : 0 < ∑' x, w x) :
    FiniteProbabilityWeights S where
  weight x := w x.val / ∑' y, w y
  nonneg x := div_nonneg (hw0 x.val) hZ.le
  total := by
    rw [← Finset.sum_div, sum_support_eq_tsum w S hw, div_self hZ.ne']

theorem finiteSupportProbability_complexMean {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∉ S, w x = 0) (hZ : 0 < ∑' x, w x)
    (f : X → ℂ) :
    (finiteSupportProbability w S hw0 hw hZ).complexMean (fun x => f x.val) =
      ∑' x, ((w x / (∑' y, w y) : ℝ) : ℂ) * f x := by
  change (∑ x : S, ((w x.val / (∑' y, w y) : ℝ) : ℂ) * f x.val) = _
  calc
    _ = ∑ x ∈ S, ((w x / (∑' y, w y) : ℝ) : ℂ) * f x :=
      Finset.sum_coe_sort S _
    _ = _ := (finite_normalized_test_sum w S hw _ f).symm

theorem normalized_finite_weight_discard_error {X J : Type*} [Fintype J]
    (v : X → ℝ) (S : Finset X) (hv0 : ∀ x, 0 ≤ v x)
    (hv : ∀ x ∉ S, v x = 0) (hZ : 0 < ∑' x, v x)
    (w : X → ℂ) (c : J → ℂ) (u : J → X → ℂ)
    (keep : J → Prop) [DecidablePred keep] {C τ : ℝ}
    (hc : (∑ j, ‖c j‖) ≤ C) (hτ : 0 ≤ τ)
    (hdiscard : ∀ j, ¬keep j →
      ‖∑' x, ((v x / (∑' y, v y) : ℝ) : ℂ) * (w x * u j x)‖ ≤ τ) :
    ‖(∑' x, ((v x / (∑' y, v y) : ℝ) : ℂ) * (w x * ∑ j, c j * u j x)) -
      ∑' x, ((v x / (∑' y, v y) : ℝ) : ℂ) * (w x * ∑ j, if keep j then c j * u j x else 0)‖ ≤ C * τ := by
  have hdiscard' (j) (hj : ¬keep j) :
      ‖(finiteSupportProbability v S hv0 hv hZ).complexMean (fun x => w x.val * u j x.val)‖ ≤ τ := by
    rw [finiteSupportProbability_complexMean v S hv0 hv hZ (fun x => w x * u j x)]
    exact hdiscard j hj
  have h := (finiteSupportProbability v S hv0 hv hZ).weighted_expansion_discard_error
    (fun x => w x.val) c (fun j x => u j x.val) keep hc hτ hdiscard'
  rw [finiteSupportProbability_complexMean v S hv0 hv hZ (fun x => w x * ∑ j, c j * u j x),
    finiteSupportProbability_complexMean v S hv0 hv hZ
      (fun x => w x * ∑ j, if keep j then c j * u j x else 0)] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteDensityMass {X : Type*} (w D : X → ℝ) : ℝ :=
  ∑' x, (w x / ∑' y, w y) * D x

theorem finiteDensityMass_eq_div {X : Type*} (w D : X → ℝ) :
    finiteDensityMass w D = (∑' x, w x * D x) / ∑' x, w x := by
  simp only [finiteDensityMass, div_mul_eq_mul_div, tsum_div_const]

theorem finiteDensityMass_complex {X : Type*} (w D : X → ℝ) :
    (finiteDensityMass w D : ℂ) = ∑' x, ((w x / ∑' y, w y : ℝ) : ℂ) * (D x : ℂ) := by
  simp only [finiteDensityMass, Complex.ofReal_tsum, Complex.ofReal_mul]

theorem finiteDensityMass_raw_pos {X : Type*} (w D : X → ℝ)
    (hw : 0 < ∑' x, w x) (hD : 0 < finiteDensityMass w D) :
    0 < ∑' x, w x * D x := by
  have he := (eq_div_iff hw.ne').mp (finiteDensityMass_eq_div w D)
  rw [← he]
  exact mul_pos hD hw

noncomputable def finiteDensityTiltPMF {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∉ S, w x = 0) (hZ : 0 < ∑' x, w x)
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < finiteDensityMass w D) : PMF X :=
  realWeightPMF (fun x => w x * D x) (fun x => mul_nonneg (hw0 x) (hD0 x))
    (hasSum_sum_of_ne_finset_zero (s := S) (fun x hx => by rw [hw x hx, zero_mul])).summable
    (finiteDensityMass_raw_pos w D hZ hD)

theorem finiteDensityTiltPMF_toReal {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∉ S, w x = 0) (hZ : 0 < ∑' x, w x)
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < finiteDensityMass w D) (x : X) :
    (finiteDensityTiltPMF w S hw0 hw hZ D hD0 hD x).toReal =
      (w x / ∑' y, w y) * D x / finiteDensityMass w D := by
  rw [finiteDensityTiltPMF, realWeightPMF_apply]
  have he := (eq_div_iff hZ.ne').mp (finiteDensityMass_eq_div w D)
  rw [← he]
  field_simp

theorem finiteDensityTiltPMF_complexMean {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∉ S, w x = 0) (hZ : 0 < ∑' x, w x)
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < finiteDensityMass w D) (f : X → ℂ) :
    (∑' x, ((finiteDensityTiltPMF w S hw0 hw hZ D hD0 hD x).toReal : ℂ) * f x) =
      (∑' x, ((w x / ∑' y, w y : ℝ) : ℂ) * ((D x : ℂ) * f x)) /
        (finiteDensityMass w D : ℂ) := by
  simp only [finiteDensityTiltPMF_toReal, Complex.ofReal_div, Complex.ofReal_mul,
    div_mul_eq_mul_div, mul_assoc, tsum_div_const]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteDensityMass_sum_le_of_weight_lower {X : Type*}
    (w D : X → ℝ) (support window : Finset X)
    (hw : ∀ x, 0 ≤ w x) (hoff : ∀ x ∉ support, w x = 0)
    (hD : ∀ x, 0 ≤ D x) (hZ : 0 < ∑' x, w x)
    {b : ℝ} (hb : 0 < b) (hlower : ∀ x ∈ window, b ≤ w x) :
    (∑ x ∈ window, D x) ≤ ((∑' x, w x) / b) * finiteDensityMass w D := by
  classical
  have hsub : window ⊆ support := by
    intro x hx
    by_contra h
    have hh := hlower x hx
    rw [hoff x h] at hh
    exact (not_le_of_gt hb) hh
  have hsum : (∑' x, w x * D x) = ∑ x ∈ support, w x * D x :=
    tsum_eq_sum (fun x hx => by rw [hoff x hx, zero_mul])
  have hbound : b * (∑ x ∈ window, D x) ≤ ∑' x, w x * D x := by
    rw [hsum, Finset.mul_sum]
    apply (Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (hlower x hx) (hD x))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => mul_nonneg (hw x) (hD x))
  have he : finiteDensityMass w D * (∑' x, w x) = ∑' x, w x * D x :=
    (eq_div_iff hZ.ne').mp (finiteDensityMass_eq_div w D)
  rw [← he] at hbound
  calc
    (∑ x ∈ window, D x) ≤ (finiteDensityMass w D * (∑' x, w x)) / b :=
      (le_div_iff₀ hb).mpr (by simpa only [mul_comm b] using hbound)
    _ = ((∑' x, w x) / b) * finiteDensityMass w D := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteSupportApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem normalized_finite_weight_approximation {X : Type*}
    (v : X → ℝ) (S : Finset X) (hv0 : ∀ x, 0 ≤ v x)
    (hv : ∀ x ∉ S, v x = 0) (hZ : 0 < ∑' x, v x)
    (w f g : X → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ x ∈ S, ‖w x‖ ≤ 1) (he : ∀ x ∈ S, ‖f x - g x‖ ≤ η) :
    ‖(∑' x, ((v x / (∑' y, v y) : ℝ) : ℂ) * (w x * f x)) -
      ∑' x, ((v x / (∑' y, v y) : ℝ) : ℂ) * (w x * g x)‖ ≤ η := by
  let p := finiteSupportProbability v S hv0 hv hZ
  have hm : p.mean (fun x => ‖w x.val‖) ≤ 1 :=
    (p.mean_mono (fun x => hw x.val x.property)).trans_eq (p.mean_const 1)
  have h := (p.norm_weighted_complexMean_sub_le_mean_norm (fun x => w x.val)
    (fun x => f x.val) (fun x => g x.val) (fun x _ => he x.val x.property)).trans
      ((mul_le_mul_of_nonneg_left hm hη).trans_eq (mul_one η))
  change ‖(finiteSupportProbability v S hv0 hv hZ).complexMean (fun x => w x.val * f x.val) -
    (finiteSupportProbability v S hv0 hv hZ).complexMean (fun x => w x.val * g x.val)‖ ≤ η at h
  rw [finiteSupportProbability_complexMean v S hv0 hv hZ (fun x => w x * f x),
    finiteSupportProbability_complexMean v S hv0 hv hZ (fun x => w x * g x)] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InteriorIntervalCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

theorem abs_sub_le_of_circle_dist_on_interior {x y η δ : ℝ}
    (hx : η ≤ x ∧ x ≤ 1 - η) (hy : η ≤ y ∧ y ≤ 1 - η)
    (hδ : δ < 2 * η) (hdist : dist (x : CircleFourier.Circle) (y : CircleFourier.Circle) ≤ δ) :
    |x - y| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxy : |x - y| ≤ 1 - 2 * η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - y) : ℝ)| ≤ |x - y - (round (x - y) : ℝ)| + |x - y| := by
    calc
      _ = |((round (x - y) : ℝ) - (x - y)) + (x - y)| := by ring_nf
      _ ≤ |(round (x - y) : ℝ) - (x - y)| + |x - y| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - y) : ℝ) (x - y)]
  have hzlt : |(round (x - y) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - y) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - y) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - y) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem same_side_of_cut_of_small_displacement {x y c ρ : ℝ}
    (hxy : |x - y| ≤ ρ) (hgap : ρ < |x - c|) : (c ≤ x ↔ c ≤ y) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hxy
  by_cases hcx : c ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hcx)] at hgap
    have hcy : c ≤ y := by linarith
    simp only [hcx, hcy]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hcx))] at hgap
    have hcy : ¬c ≤ y := by linarith
    simp only [hcx, hcy]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem abs_sub_positive_sum_le {A : Type*} [Fintype A]
    (w c : A → ℝ) (t error : ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (herr : ∀ a, 0 < w a → |t - c a| ≤ error) :
    |t - ∑ a, w a * c a| ≤ error := by
  have hid : t - ∑ a, w a * c a = ∑ a, w a * (t - c a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hid]
  calc
    _ ≤ ∑ a, |w a * (t - c a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, w a * error := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (hw a)]
      rcases (hw a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (herr a ha) (hw a)
    _ = error := by rw [← Finset.sum_mul, hsum, one_mul]

theorem sum_pair_partition_weights {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    (∑ ij : I × J, a ij.1 * b ij.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hb, mul_one]
  exact ha

end Erdos3

end

section

namespace Erdos3

theorem abs_sub_le_of_circle_dist_from_interior_center {x c δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (x : UnitAddCircle) (c : UnitAddCircle) ≤ δ) :
    |x - c| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxc : |x - c| < 1 - δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - c) : ℝ)| ≤ |x - c - (round (x - c) : ℝ)| + |x - c| := by
    calc
      _ = |((round (x - c) : ℝ) - (x - c)) + (x - c)| := by ring_nf
      _ ≤ |(round (x - c) : ℝ) - (x - c)| + |x - c| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - c) : ℝ) (x - c)]
  have hzlt : |(round (x - c) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - c) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - c) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - c) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem residue_fraction_mem_unit_interval {N : ℕ} [NeZero N] (x : ZMod N) :
    0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩

theorem residue_fraction_close_to_interior_center {N : ℕ} [NeZero N]
    (x : ZMod N) {c δ : ℝ} (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (ZMod.toAddCircle x) (c : UnitAddCircle) ≤ δ) :
    |(x.val : ℝ) / N - c| ≤ δ := by
  rw [ZMod.toAddCircle_apply] at hdist
  exact abs_sub_le_of_circle_dist_from_interior_center (residue_fraction_mem_unit_interval x) hc hdist

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

def frozenRealSection {Z Ξ : Type*} (F : Z → Ξ → ℝ) (a : Option Ξ) (z : Z) : ℝ :=
  a.elim 0 (F z)

theorem frozenRealSection_unit_interval {Z Ξ : Type*} (F : Z → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (a : Option Ξ) (z : Z) :
    0 ≤ frozenRealSection F a z ∧ frozenRealSection F a z ≤ 1 := by
  cases a with
  | none => simp [frozenRealSection]
  | some a => exact hF z a

noncomputable def positiveCellParameter {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A) : Option Ξ := by
  classical
  exact if h : ∃ x, x ∉ E ∧ 0 < w a x then some (xi h.choose) else none

theorem positiveCellParameter_of_empty {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A)
    (h : ¬∃ x, x ∉ E ∧ 0 < w a x) : positiveCellParameter w E xi a = none := by
  simp [positiveCellParameter, h]

theorem positiveCellParameter_of_positive {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A)
    {x : X} (hx : x ∉ E) (hpos : 0 < w a x) :
    ∃ y, y ∉ E ∧ 0 < w a y ∧ positiveCellParameter w E xi a = some (xi y) := by
  classical
  unfold positiveCellParameter
  split_ifs with h
  · exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact (h ⟨x, hx, hpos⟩).elim

theorem positive_discretization_error {A X Z Ξ : Type*} [Fintype A] [PseudoMetricSpace Ξ]
    (w : A → X → ℝ) (E : Set X) (z : X → Z) (xi : X → Ξ)
    (F : Z → Ξ → ℝ) (T : X → ℝ) {L : ℝ≥0} {rho : ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (hsum : ∀ x, ∑ a, w a x = 1)
    (hT : ∀ x, x ∉ E → T x = F (z x) (xi x))
    (hLip : ∀ q, LipschitzWith L (F q))
    (hdiam : ∀ a x y, x ∉ E → y ∉ E → 0 < w a x → 0 < w a y →
      dist (xi x) (xi y) ≤ rho) (x : X) (hx : x ∉ E) :
    |T x - ∑ a, w a x * frozenRealSection F (positiveCellParameter w E xi a) (z x)| ≤ L * rho := by
  apply abs_sub_positive_sum_le (fun a => w a x) _ _ _ (fun a => hw a x) (hsum x)
  intro a ha
  obtain ⟨y, hy, hwy, heq⟩ := positiveCellParameter_of_positive w E xi a hx ha
  rw [heq, hT x hx]
  change |F (z x) (xi x) - F (z x) (xi y)| ≤ (L : ℝ) * rho
  simpa only [Real.dist_eq] using (hLip (z x)).dist_le_mul_of_le (hdiam a x y hx hy ha hwy)

theorem exists_positive_shift_discretization
    {I J G Ξ : Type*} [Fintype I] [Fintype J] [Add G] [PseudoMetricSpace Ξ]
    {Z : G → Type*}
    (A : I → G → ℝ) (B : J → G → ℝ) (E : G → Set G)
    (z : ∀ h, G → Z h) (xi : G → G → Ξ) (F : ∀ h, Z h → Ξ → ℝ) (T : G → G → ℝ)
    {L : ℝ≥0} {rho : ℝ}
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hT : ∀ h n, n ∉ E h → T h n = F h (z h n) (xi h n))
    (hLip : ∀ h q, LipschitzWith L (F h q))
    (hdiam : ∀ i j h n n', n ∉ E h → n' ∉ E h →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
      dist (xi h n) (xi h n') ≤ rho) :
    ∃ a : I → J → G → Option Ξ,
      (∀ i j h, (¬∃ n, n ∉ E h ∧ 0 < A i n * B j (n + h)) → a i j h = none) ∧
      ∀ h n, n ∉ E h →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) * frozenRealSection (F h) (a i j h) (z h n)|
          ≤ L * rho := by
  classical
  let w : G → I × J → G → ℝ := fun h ij n => A ij.1 n * B ij.2 (n + h)
  let a : I → J → G → Option Ξ := fun i j h => positiveCellParameter (w h) (E h) (xi h) (i, j)
  refine ⟨a, ?_, ?_⟩
  · intro i j h hempty
    exact positiveCellParameter_of_empty (w h) (E h) (xi h) (i, j) hempty
  · intro h n hn
    have he := positive_discretization_error (w h) (E h) (z h) (xi h) (F h) (T h)
      (fun ij n => mul_nonneg (hA ij.1 n) (hB ij.2 (n + h)))
      (fun n => sum_pair_partition_weights (fun i => A i n) (fun j => B j (n + h))
        (hAsum n) (hBsum (n + h))) (hT h) (hLip h)
      (fun ij n n' => hdiam ij.1 ij.2 h n n') n hn
    simpa only [Fintype.sum_prod_type, w, a] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positive_partition_sum_unit_interval {I : Type*} [Fintype I]
    (w c : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    0 ≤ ∑ i, w i * c i ∧ ∑ i, w i * c i ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hc i).1), ?_⟩
  calc
    _ ≤ ∑ i, w i := Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (hc i).2)
    _ = 1 := hsum

theorem expect_abs_le_of_exceptional_set {X : Type*} [Fintype X] [Nonempty X]
    (E : Finset X) (f : X → ℝ) {M ε : ℝ} (hε : 0 ≤ ε)
    (hcap : ∀ x, |f x| ≤ M) (hgood : ∀ x, x ∉ E → |f x| ≤ ε) :
    (𝔼 x, |f x|) ≤ ε + M * (E.card : ℝ) / Fintype.card X := by
  classical
  have hbound (x : X) : |f x| ≤ ε + if x ∈ E then M else 0 := by
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte]
      exact (hcap x).trans (le_add_of_nonneg_left hε)
    · simpa only [hx, ↓reduceIte, add_zero] using hgood x hx
  calc
    _ ≤ (𝔼 x : X, (ε + if x ∈ E then M else 0)) := Finset.expect_le_expect (fun x _ => hbound x)
    _ = ε + M * (E.card : ℝ) / Fintype.card X := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, mul_comm]

theorem positive_partition_approximation_mean_error {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (E : Finset X) (w c : I → X → ℝ) (T : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ x, ∑ i, w i x = 1)
    (hc : ∀ i x, 0 ≤ c i x ∧ c i x ≤ 1) (hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1)
    (hgood : ∀ x, x ∉ E → |T x - ∑ i, w i x * c i x| ≤ ε) :
    (𝔼 x, |T x - ∑ i, w i x * c i x|) ≤ ε + (E.card : ℝ) / Fintype.card X := by
  have hcap (x : X) : |T x - ∑ i, w i x * c i x| ≤ 1 := by
    have hc' := positive_partition_sum_unit_interval (fun i => w i x) (fun i => c i x)
      (fun i => hw i x) (hsum x) (fun i => hc i x)
    exact abs_le.mpr ⟨by linarith [(hT x).1], by linarith [(hT x).2]⟩
  simpa only [one_mul] using expect_abs_le_of_exceptional_set E _ hε hcap hgood

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem cellwise_positive_discretization_error {A X Z Ξ : Type*} [Fintype A] [PseudoMetricSpace Ξ]
    (w : A → X → ℝ) (E : Set X) (z : X → Z) (xi : X → Ξ)
    (F : A → Z → Ξ → ℝ) (T : X → ℝ) {L : ℝ≥0} {rho delta : ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (hsum : ∀ x, ∑ a, w a x = 1)
    (hT : ∀ a x, x ∉ E → 0 < w a x → |T x - F a (z x) (xi x)| ≤ delta)
    (hLip : ∀ a q, LipschitzWith L (F a q))
    (hdiam : ∀ a x y, x ∉ E → y ∉ E → 0 < w a x → 0 < w a y →
      dist (xi x) (xi y) ≤ rho) (x : X) (hx : x ∉ E) :
    |T x - ∑ a, w a x * frozenRealSection (F a) (positiveCellParameter w E xi a) (z x)| ≤
      delta + L * rho := by
  apply abs_sub_positive_sum_le (fun a => w a x) _ _ _ (fun a => hw a x) (hsum x)
  intro a ha
  obtain ⟨y, hy, hwy, heq⟩ := positiveCellParameter_of_positive w E xi a hx ha
  rw [heq]
  change |T x - F a (z x) (xi y)| ≤ delta + (L : ℝ) * rho
  apply (abs_sub_le (T x) (F a (z x) (xi x)) (F a (z x) (xi y))).trans
  apply add_le_add (hT a x hx ha)
  simpa only [Real.dist_eq] using (hLip a (z x)).dist_le_mul_of_le (hdiam a x y hx hy ha hwy)

theorem exists_cellwise_positive_shift_discretization
    {I J G Ξ : Type*} [Fintype I] [Fintype J] [Add G] [PseudoMetricSpace Ξ]
    {Z : G → Type*} (A : I → G → ℝ) (B : J → G → ℝ) (E : G → Set G)
    (z : ∀ h, G → Z h) (xi : G → G → Ξ) (F : I → ∀ h, Z h → Ξ → ℝ) (T : G → G → ℝ)
    {L : ℝ≥0} {rho delta : ℝ}
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hT : ∀ i h n, n ∉ E h → 0 < A i n → |T h n - F i h (z h n) (xi h n)| ≤ delta)
    (hLip : ∀ i h q, LipschitzWith L (F i h q))
    (hdiam : ∀ i j h n n', n ∉ E h → n' ∉ E h →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
      dist (xi h n) (xi h n') ≤ rho) :
    ∃ a : I → J → G → Option Ξ,
      (∀ i j h, (¬∃ n, n ∉ E h ∧ 0 < A i n * B j (n + h)) → a i j h = none) ∧
      ∀ h n, n ∉ E h →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) * frozenRealSection (F i h) (a i j h) (z h n)| ≤
          delta + L * rho := by
  classical
  let w : G → I × J → G → ℝ := fun h ij n => A ij.1 n * B ij.2 (n + h)
  let a : I → J → G → Option Ξ := fun i j h => positiveCellParameter (w h) (E h) (xi h) (i, j)
  refine ⟨a, ?_, ?_⟩
  · intro i j h hempty
    exact positiveCellParameter_of_empty (w h) (E h) (xi h) (i, j) hempty
  · intro h n hn
    have herror (ij : I × J) (x : G) (hx : x ∉ E h) (hpos : 0 < w h ij x) :
        |T h x - F ij.1 h (z h x) (xi h x)| ≤ delta := by
      apply hT ij.1 h x hx
      by_contra hnot
      exact not_le_of_gt hpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) (hB ij.2 (x + h)))
    have he := cellwise_positive_discretization_error (w h) (E h) (z h) (xi h)
      (fun ij => F ij.1 h) (T h)
      (fun ij n => mul_nonneg (hA ij.1 n) (hB ij.2 (n + h)))
      (fun n => sum_pair_partition_weights (fun i => A i n) (fun j => B j (n + h))
        (hAsum n) (hBsum (n + h))) herror (fun ij => hLip ij.1 h)
      (fun ij n n' => hdiam ij.1 ij.2 h n n') n hn
    simpa only [Fintype.sum_prod_type, w, a] using he

end Erdos3

end

section

namespace Erdos3

noncomputable def cyclicWrapExceptional {N : ℕ} [NeZero N] (h : ZMod N) (ρ : ℝ) : Finset (ZMod N) :=
  cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ) ∪
    cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ)

theorem cyclicWrapExceptional_card_le {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((cyclicWrapExceptional h ρ).card : ℝ) ≤ 6 * N * ρ + 3 := by
  have hδ : 0 ≤ (N : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have h0 := cyclicCutNeighborhood_card_le N 0 hδ
  have hN := cyclicCutNeighborhood_card_le N N hδ
  have hw := cyclicCutNeighborhood_card_le N ((N - h.val : ℕ) : ℤ) hδ
  have hu := Finset.card_union_le (cyclicCutNeighborhood N 0 (N * ρ))
    (cyclicCutNeighborhood N N (N * ρ))
  have hv := Finset.card_union_le
    (cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ))
    (cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ))
  have hu' : ((cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ)).card : ℝ) ≤
      (cyclicCutNeighborhood N 0 (N * ρ)).card + (cyclicCutNeighborhood N N (N * ρ)).card := by
    exact_mod_cast hu
  have hv' : ((cyclicWrapExceptional h ρ).card : ℝ) ≤
      (cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ)).card +
        (cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ)).card := by
    exact_mod_cast hv
  linarith

theorem cyclicWrapExceptional_density_le {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    _ ≤ (6 * (N : ℝ) * ρ + 3) / N :=
      div_le_div_of_nonneg_right (cyclicWrapExceptional_card_le h hρ) (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem outside_cyclicWrapExceptional {N : ℕ} [NeZero N] (h x : ZMod N) {ρ : ℝ}
    (hx : x ∉ cyclicWrapExceptional h ρ) :
    ρ < (x.val : ℝ) / N ∧ (x.val : ℝ) / N < 1 - ρ ∧
      (N : ℝ) * ρ < |(x.val : ℝ) - ((N - h.val : ℕ) : ℝ)| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) < N := Nat.cast_lt.mpr x.val_lt
  simp only [cyclicWrapExceptional, Finset.mem_union, not_or, mem_cyclicCutNeighborhood] at hx
  have h0 : (N : ℝ) * ρ < (x.val : ℝ) := by
    simpa only [Int.cast_zero, sub_zero,
      abs_of_nonneg (show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _)] using lt_of_not_ge hx.1.1
  have h1 : (N : ℝ) * ρ < (N : ℝ) - x.val := by
    simpa only [Int.cast_natCast, abs_of_neg (sub_neg.mpr hxN), neg_sub] using lt_of_not_ge hx.1.2
  refine ⟨(lt_div_iff₀ hN).mpr (by nlinarith), (div_lt_iff₀ hN).mpr (by nlinarith), ?_⟩
  simpa only [Int.cast_natCast] using lt_of_not_ge hx.2

end Erdos3

end

section

namespace Erdos3

theorem good_circle_observations_control_representatives {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    |(x.val : ℝ) / N - (y.val : ℝ) / N| ≤ ρ := by
  have hx' := outside_cyclicWrapExceptional h x hx
  have hy' := outside_cyclicWrapExceptional h y hy
  apply abs_sub_le_of_circle_dist_on_interior ⟨hx'.1.le, hx'.2.1.le⟩ ⟨hy'.1.le, hy'.2.1.le⟩
    (by linarith)
  simpa only [ZMod.toAddCircle_apply] using hdist

theorem cyclic_wrap_branch_eq_of_good_circle {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    (N - h.val ≤ x.val ↔ N - h.val ≤ y.val) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd := good_circle_observations_control_representatives h x y hρ hx hy hdist
  rw [← sub_div, abs_div, abs_of_pos hN] at hd
  have hdiff : |(x.val : ℝ) - y.val| ≤ (N : ℝ) * ρ := by
    have h := (div_le_iff₀ hN).mp hd
    nlinarith
  have hgap := (outside_cyclicWrapExceptional h x hx).2.2
  have hb := same_side_of_cut_of_small_displacement hdiff hgap
  exact_mod_cast hb

theorem cyclic_representative_difference_of_good_circle {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    ((h + x).val : ℤ) - ((h + y).val : ℤ) = (x.val : ℤ) - (y.val : ℤ) := by
  have hb := cyclic_wrap_branch_eq_of_good_circle h x y hρ hx hy hdist
  rw [cyclic_representative_add h x, cyclic_representative_add h y]
  simp only [← hb]
  ring

end Erdos3

end

section

namespace Erdos3

theorem cyclicCutNeighborhood_mono (N : ℕ) [NeZero N] (a : ℤ)
    {ρ δ : ℝ} (h : ρ ≤ δ) : cyclicCutNeighborhood N a ρ ⊆ cyclicCutNeighborhood N a δ := by
  intro x hx
  exact (mem_cyclicCutNeighborhood N a δ x).mpr
    (((mem_cyclicCutNeighborhood N a ρ x).mp hx).trans h)

theorem cyclicWrapExceptional_mono {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ δ : ℝ} (hscale : ρ ≤ δ) : cyclicWrapExceptional h ρ ⊆ cyclicWrapExceptional h δ := by
  have hmul := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  exact Finset.union_subset_union
    (Finset.union_subset_union (cyclicCutNeighborhood_mono N 0 hmul)
      (cyclicCutNeighborhood_mono N N hmul))
    (cyclicCutNeighborhood_mono N ((N - h.val : ℕ) : ℤ) hmul)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def interiorIntervalCutoff (eta : ℝ≥0) (x : ℝ) : ℝ :=
  linearCutoff (1 / 2 - 2 * eta) eta |x - 1 / 2|

theorem interiorIntervalCutoff_range (eta : ℝ≥0) (x : ℝ) :
    0 ≤ interiorIntervalCutoff eta x ∧ interiorIntervalCutoff eta x ≤ 1 :=
  linearCutoff_range _ _ _

theorem interiorIntervalCutoff_one (eta : ℝ≥0) (heta : 0 < eta) {x : ℝ}
    (hx : 2 * (eta : ℝ) ≤ x ∧ x ≤ 1 - 2 * eta) : interiorIntervalCutoff eta x = 1 := by
  apply linearCutoff_eq_one _ _ heta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem interiorIntervalCutoff_support (eta : ℝ≥0) {x : ℝ}
    (hx : interiorIntervalCutoff eta x ≠ 0) : (eta : ℝ) < x ∧ x < 1 - eta := by
  have h : |x - 1 / 2| < 1 / 2 - eta := by
    by_contra h
    apply hx
    exact linearCutoff_eq_zero _ _ (by linarith [le_of_not_gt h])
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem interiorIntervalCutoff_lipschitz (eta : ℝ≥0) (heta : 0 < eta) :
    LipschitzWith eta⁻¹ (interiorIntervalCutoff eta) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply ((linearCutoff_lipschitz _ eta heta).dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right]; rfl)

theorem interiorIntervalCutoff_cyclic_loss {N : ℕ} [NeZero N]
    (eta : ℝ≥0) (heta : 0 < eta) :
    (𝔼 x : ZMod N, |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)|) ≤
      12 * (eta : ℝ) + 3 / N := by
  let E := cyclicWrapExceptional (0 : ZMod N) (2 * eta)
  have hcap (x : ZMod N) : |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)| ≤ 1 := by
    have h := interiorIntervalCutoff_range eta ((x.val : ℝ) / N)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgood (x : ZMod N) (hx : x ∉ E) :
      |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)| ≤ 0 := by
    obtain ⟨h0, h1, _⟩ := outside_cyclicWrapExceptional (0 : ZMod N) x hx
    rw [interiorIntervalCutoff_one eta heta ⟨h0.le, h1.le⟩]
    norm_num
  have h := expect_abs_le_of_exceptional_set E _ (by norm_num : (0 : ℝ) ≤ 0) hcap hgood
  simp only [zero_add, one_mul, ZMod.card] at h
  apply h.trans
  calc
    _ ≤ 6 * (2 * (eta : ℝ)) + 3 / N :=
      cyclicWrapExceptional_density_le (0 : ZMod N) (show 0 ≤ 2 * (eta : ℝ) by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTProgressionVanishing
noncomputable section
namespace OAI

section

namespace Erdos3

theorem progression_window_radius_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (16 * (k : ℝ)) ∧ 1 / (16 * (k : ℝ)) ≤ 1 / 16 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem residue_base_window_bound {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (x : ZMod N)
    (hx : dist (ZMod.toAddCircle x) ((1 / 4 : ℝ) : UnitAddCircle) ≤ 1 / (16 * (k : ℝ))) :
    2 * x.val < N := by
  obtain ⟨_, hr⟩ := progression_window_radius_bounds hk
  have hc : 1 / (16 * (k : ℝ)) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 - 1 / (16 * (k : ℝ)) := by
    constructor <;> linarith
  have he := residue_fraction_close_to_interior_center x hc hx
  have hfrac : (x.val : ℝ) / N < 1 / 2 := by linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hmul : 2 * (x.val : ℝ) < N := by linarith [(div_lt_iff₀ hNR).mp hfrac]
  exact_mod_cast hmul

theorem residue_step_window_bounds {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (d : ZMod N)
    (hd : dist (ZMod.toAddCircle d) ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) ≤
      1 / (16 * (k : ℝ))) :
    0 < d.val ∧ 2 * k * d.val < N := by
  obtain ⟨hr0, hr⟩ := progression_window_radius_bounds hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have heq : 1 / (4 * (k : ℝ)) = 4 * (1 / (16 * (k : ℝ))) := by ring
  have hc : 1 / (16 * (k : ℝ)) < 1 / (4 * (k : ℝ)) ∧
      1 / (4 * (k : ℝ)) < 1 - 1 / (16 * (k : ℝ)) := by
    rw [heq]
    constructor <;> linarith
  have he := residue_fraction_close_to_interior_center d hc hd
  have hf0 : 0 < (d.val : ℝ) / N := by rw [heq] at he; linarith [(abs_le.mp he).1]
  have heq' : 1 / (2 * (k : ℝ)) = 8 * (1 / (16 * (k : ℝ))) := by ring
  have hf1 : (d.val : ℝ) / N < 1 / (2 * (k : ℝ)) := by
    rw [heq] at he
    rw [heq']
    linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  constructor
  · have h := (lt_div_iff₀ hNR).mp hf0
    simpa only [zero_mul, Nat.cast_pos] using h
  · have h := (div_lt_div_iff₀ hNR (by positivity : 0 < 2 * (k : ℝ))).mp hf1
    have hh : 2 * (k : ℝ) * d.val < N := by nlinarith
    exact_mod_cast hh

theorem residue_progression_val_of_windows {N k : ℕ} [NeZero N]
    (x d : ZMod N) (hx : 2 * x.val < N) (hd : 2 * k * d.val < N)
    {i : ℕ} (hi : i < k) :
    (x + (i : ZMod N) * d).val = x.val + i * d.val := by
  have hid : i * d.val ≤ k * d.val := Nat.mul_le_mul_right _ hi.le
  have hsum : x.val + i * d.val < N := by nlinarith
  have he : x + (i : ZMod N) * d = ((x.val + i * d.val : ℕ) : ZMod N) := by simp
  rw [he, ZMod.val_natCast_of_lt hsum]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def progressionTorusCenter {J : Type*} (k : ℕ) : J × Bool → UnitAddCircle :=
  fun t => if t.2 then ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) else ((1 / 4 : ℝ) : UnitAddCircle)

noncomputable def progressionTorusCutoff {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) : ℝ :=
  centeredTorusTent (64 * k) (progressionTorusCenter k) w

theorem progressionTorusCutoff_range {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) :
    0 ≤ progressionTorusCutoff k w ∧ progressionTorusCutoff k w ≤ 1 :=
  centeredTorusTent_range _ _ _

theorem progressionTorusCutoff_lipschitz {J : Type*} [Fintype J] (k : ℕ) :
    LipschitzWith (((64 * k : ℕ) : ℝ≥0) / 4) (progressionTorusCutoff (J := J) k) :=
  centeredTorusTent_lipschitz _ _

theorem progressionTorusCutoff_residue_support {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k)
    (u : (t : J × Bool) → ZMod (N t.1))
    (hu : progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)) ≠ 0) (j : J) :
    2 * (u (j, false)).val < N j ∧
      0 < (u (j, true)).val ∧ 2 * k * (u (j, true)).val < N j := by
  have hk0 : 0 < 64 * k := by omega
  have hr : 4 / ((64 * k : ℕ) : ℝ) = 1 / (16 * (k : ℝ)) := by push_cast; ring
  have hx := centeredTorusTent_coordinate_support hk0 (progressionTorusCenter k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, false)
  have hd := centeredTorusTent_coordinate_support hk0 (progressionTorusCenter k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, true)
  rw [hr] at hx hd
  simp only [progressionTorusCenter, Bool.false_eq_true, ↓reduceIte] at hx
  simp only [progressionTorusCenter, ↓reduceIte] at hd
  exact ⟨residue_base_window_bound hk _ hx.le, residue_step_window_bounds hk _ hd.le⟩

theorem progressionTorusCutoff_residue_mean {J : Type*} [Fintype J] [DecidableEq J]
    (N : J → ℕ) [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k) (hN : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 u : (t : J × Bool) → ZMod (N t.1),
        progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)) := by
  have h := centeredTorusTent_residue_mean (fun t : J × Bool => N t.1)
    (show 0 < 64 * k by omega) (fun t => hN t.1) (progressionTorusCenter k)
  simpa only [progressionTorusCutoff, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, show (2 : ℝ) * (64 * (k : ℝ)) = 128 * k by ring] using h

noncomputable def crtProgressionWeight {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (k : ℕ)
    (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)) : ℝ :=
  progressionTorusCutoff k (crtConfigurationTorus N hN z)

theorem crtProgressionWeight_range {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (k : ℕ)
    (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)) :
    0 ≤ crtProgressionWeight N hN k z ∧ crtProgressionWeight N hN k z ≤ 1 :=
  progressionTorusCutoff_range _ _

theorem crtProgressionWeight_mean {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    {k : ℕ} (hk : 1 ≤ k) (hsize : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 z, crtProgressionWeight N hN k z := by
  classical
  have he := crt_configuration_expect N hN
    (fun u => progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)))
  change (𝔼 z, crtProgressionWeight N hN k z) = _ at he
  rw [he]
  exact progressionTorusCutoff_residue_mean N hk hsize

theorem crtProgressionWeight_support {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {k : ℕ} (hk : 1 ≤ k)
    (x d : ZMod (∏ j, N j)) (h : crtProgressionWeight N hN k (x, d) ≠ 0) :
    (∀ j, 0 < (ZMod.prodEquivPi N hN d j).val) ∧
    ∀ i : ℕ, i < k → ∀ j,
      (ZMod.prodEquivPi N hN (x + (i : ZMod (∏ j, N j)) * d) j).val =
        (ZMod.prodEquivPi N hN x j).val + i * (ZMod.prodEquivPi N hN d j).val := by
  have hb (j : J) := progressionTorusCutoff_residue_support N hk
    (crtConfigurationEquiv N hN (x, d)) h j
  change ∀ j, 2 * (ZMod.prodEquivPi N hN x j).val < N j ∧
    0 < (ZMod.prodEquivPi N hN d j).val ∧
      2 * k * (ZMod.prodEquivPi N hN d j).val < N j at hb
  refine ⟨fun j => (hb j).2.1, fun i hi j => ?_⟩
  have hv := residue_progression_val_of_windows (ZMod.prodEquivPi N hN x j)
    (ZMod.prodEquivPi N hN d j) (hb j).1 (hb j).2.2 hi
  simpa only [map_add, map_mul, map_natCast, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply] using hv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def IntegerVectorAPFree {J : Type*} (A : Set (J → ℤ)) (k : ℕ) : Prop :=
  ∀ a d : J → ℤ, d ≠ 0 → ∃ i : Fin k, a + (i.val : ℤ) • d ∉ A

noncomputable def residueBoxIntegerPoint {J : Type*} (N : J → ℕ)
    (u : (j : J) → ZMod (N j)) : J → ℤ := fun j => (u j).val

theorem crtProgressionWeight_mul_prod_eq_zero {J : Type*} [Fintype J] [Nonempty J]
    (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    {k : ℕ} (hk : 1 ≤ k) (f : ((j : J) → ZMod (N j)) → ℝ)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k)
    (x d : ZMod (∏ j, N j)) :
    crtProgressionWeight N hN k (x, d) *
      (∏ i : Fin k, f (ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d))) = 0 := by
  classical
  by_cases hw : crtProgressionWeight N hN k (x, d) = 0
  · rw [hw, zero_mul]
  obtain ⟨hstep, hval⟩ := crtProgressionWeight_support N hN hk x d hw
  let a := residueBoxIntegerPoint N (ZMod.prodEquivPi N hN x)
  let b := residueBoxIntegerPoint N (ZMod.prodEquivPi N hN d)
  have hb : b ≠ 0 := by
    intro h
    let j : J := Classical.choice inferInstance
    have hj : b j = 0 := congrFun h j
    have hpos : (0 : ℤ) < b j := by
      dsimp [b, residueBoxIntegerPoint]
      exact_mod_cast hstep j
    omega
  obtain ⟨i, hi⟩ := hfree a b hb
  have hzero : f (ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d)) = 0 := by
    by_contra h
    apply hi
    refine ⟨ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d), h, ?_⟩
    funext j
    change ((ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d) j).val : ℤ) =
      ((ZMod.prodEquivPi N hN x j).val : ℤ) + (i.val : ℤ) * (ZMod.prodEquivPi N hN d j).val
    exact_mod_cast hval i.val i.isLt j
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

theorem crtProgressionWeight_product_mean_eq_zero {J : Type*} [Fintype J] [Nonempty J]
    (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {k : ℕ} (hk : 1 ≤ k)
    (f : ((j : J) → ZMod (N j)) → ℝ)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k) :
    (𝔼 x, 𝔼 d, crtProgressionWeight N hN k (x, d) *
      (∏ i : Fin k, f (ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d)))) = 0 := by
  simp only [crtProgressionWeight_mul_prod_eq_zero N hN hk f hfree, Fintype.expect_const]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalBoxPartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def comparableBoxPartitions {I : Type*} (N H : I → ℕ)
    (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) : ∀ i, FiniteProgressionPartition (N i) :=
  fun i => FiniteProgressionPartition.mergedIntervals (N i) (H i) (hH i) (hHN i)

theorem comparableBoxPartitions_step {I : Type*} (N H : I → ℕ)
    (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) (i : I)
    (k : (comparableBoxPartitions N H hH hHN i).Label) :
    (comparableBoxPartitions N H hH hHN i).step k = 1 := rfl

theorem comparableBoxPartitions_length {I : Type*} (N H : I → ℕ)
    (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) (i : I)
    (k : (comparableBoxPartitions N H hH hHN i).Label) :
    H i ≤ (comparableBoxPartitions N H hH hHN i).length k ∧
      (comparableBoxPartitions N H hH hHN i).length k < 2 * H i :=
  FiniteProgressionPartition.mergedIntervals_length_bounds (N i) (H i) (hH i) (hHN i) k

theorem comparableBoxPartitions_nonempty {I : Type*} (N H : I → ℕ)
    (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) :
    Nonempty (∀ i, (comparableBoxPartitions N H hH hHN i).Label) :=
  ⟨fun i => ⟨0, Nat.div_pos (hHN i) (hH i)⟩⟩

theorem comparableBoxPartitions_card {I : Type*} [Fintype I] [DecidableEq I]
    (N H : I → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) :
    Fintype.card (∀ i, (comparableBoxPartitions N H hH hHN i).Label) = ∏ i, N i / H i := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact FiniteProgressionPartition.mergedIntervals_card (N i) (H i) (hH i) (hHN i)

theorem intervalCell_width (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N) (k : P.Label) :
    intervalCellUpper a P k - intervalCellLower a P k = P.length k := by
  dsimp only [intervalCellLower, intervalCellUpper]
  omega

theorem comparableBoxPartitions_ratio_le {I : Type*} [Fintype I]
    (a : I → ℤ) (N H : I → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i)
    (r : I → ℤ) (hr : ∀ i, 0 ≤ r i)
    (k : ∀ i, (comparableBoxPartitions N H hH hHN i).Label) :
    (∑ i, (r i : ℝ) /
      ((intervalCellUpper (a i) (comparableBoxPartitions N H hH hHN i) (k i) -
        intervalCellLower (a i) (comparableBoxPartitions N H hH hHN i) (k i) : ℤ) : ℝ)) ≤
      ∑ i, (r i : ℝ) / (H i : ℝ) := by
  apply Finset.sum_le_sum
  intro i _
  rw [intervalCell_width]
  have hlen : (H i : ℝ) ≤ (comparableBoxPartitions N H hH hHN i).length (k i) := by
    exact_mod_cast (comparableBoxPartitions_length N H hH hHN i (k i)).1
  simp only [Int.cast_natCast]
  exact div_le_div_of_nonneg_left (by exact_mod_cast hr i) (by exact_mod_cast hH i) hlen

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem translatedIntegerBox_eq_piFinset (lo : I → ℤ) (N : I → ℕ) :
    translatedIntegerBox lo N = Fintype.piFinset (fun i => Finset.Ico (lo i) (lo i + N i)) := by
  ext x
  simp only [mem_translatedIntegerBox, Fintype.mem_piFinset, Finset.mem_Ico]

noncomputable def physicalBoxUnitResidueEquiv (lo : I → ℤ) (N : I → ℕ) :
    translatedIntegerBox lo N ≃ IntegerResidueBox lo (fun i => lo i + N i) (fun _ => 1) (fun _ => 0) where
  toFun x i := ⟨x.val i, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ((mem_translatedIntegerBox lo N x.val).mp x.property i), Int.modEq_one⟩⟩
  invFun x := ⟨fun i => (x i).val, (mem_translatedIntegerBox lo N _).mpr
    (fun i => Finset.mem_Ico.mp (Finset.mem_filter.mp (x i).property).1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def physicalBoxCell (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (x : translatedIntegerBox lo N) : ∀ i, (P i).Label :=
  boxIntervalResidueCell lo N P (fun _ => 1) (fun _ => 0) (physicalBoxUnitResidueEquiv lo N x)

theorem physicalBoxCell_eq_iff (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (x : translatedIntegerBox lo N) (c : ∀ i, (P i).Label) :
    physicalBoxCell lo N P x = c ↔ ∀ i,
      intervalCellLower (lo i) (P i) (c i) ≤ x.val i ∧ x.val i < intervalCellUpper (lo i) (P i) (c i) := by
  change (fun i => intervalResidueCell (lo i) (P i) 1 0 ((physicalBoxUnitResidueEquiv lo N x) i)) = c ↔ _
  rw [funext_iff]
  exact forall_congr' (fun i => intervalResidueCell_eq_iff (lo i) (P i) (hstep i) 1 0 _ (c i))

noncomputable def physicalBoxCellEquiv (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (c : ∀ i, (P i).Label) :
    {x : translatedIntegerBox lo N // physicalBoxCell lo N P x = c} ≃
      IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun _ => 1) (fun _ => 0) := by
  let e : {x : translatedIntegerBox lo N // physicalBoxCell lo N P x = c} ≃
      ↥(partitionCell (boxIntervalResidueCell lo N P (fun _ => 1) (fun _ => 0)) c) :=
    (physicalBoxUnitResidueEquiv lo N).subtypeEquiv (fun x =>
      (mem_partitionCell (boxIntervalResidueCell lo N P (fun _ => 1) (fun _ => 0)) c
        (physicalBoxUnitResidueEquiv lo N x)).symm)
  exact e.trans (boxIntervalResidueCellEquiv lo N P hstep hpos (fun _ => 1) (fun _ => 0) c)

theorem physicalBoxCellEquiv_val (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (c : ∀ i, (P i).Label)
    (x : {x : translatedIntegerBox lo N // physicalBoxCell lo N P x = c}) (i : I) :
    (physicalBoxCellEquiv lo N P hstep hpos c x i).val = x.val.val i := rfl

omit [Fintype I] [DecidableEq I] in
theorem physicalBoxCell_nonempty (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) :
    Nonempty (IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
      (fun _ => 1) (fun _ => 0)) := by
  refine ⟨fun i => ⟨intervalCellLower (lo i) (P i) (c i), Finset.mem_filter.mpr ⟨?_, Int.modEq_one⟩⟩⟩
  exact Finset.mem_Ico.mpr ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hpos i (c i))⟩

theorem physicalBoxCell_subset (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (c : ∀ i, (P i).Label) :
    translatedIntegerBox (fun i => intervalCellLower (lo i) (P i) (c i)) (fun i => (P i).length (c i)) ⊆
      translatedIntegerBox lo N := by
  intro x hx
  apply (mem_translatedIntegerBox lo N x).mpr
  intro i
  have hi := (mem_translatedIntegerBox _ _ x).mp hx i
  have hend : ((P i).start (c i) : ℤ) + (P i).length (c i) ≤ N i := by
    exact_mod_cast (P i).end_le_of_step_one (hstep i) (c i) (hpos i (c i))
  have hstart : (0 : ℤ) ≤ (P i).start (c i) := Int.natCast_nonneg _
  dsimp only [intervalCellLower] at hi
  constructor <;> omega

theorem physicalBoxCell_distance_lower (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (x : translatedIntegerBox lo N) (i : I) :
    |(x.val i : ℝ) - (intervalCellLower (lo i) (P i) (physicalBoxCell lo N P x i) : ℝ)| ≤
      ((P i).length (physicalBoxCell lo N P x i) : ℝ) := by
  have hi := (physicalBoxCell_eq_iff lo N P hstep x _).mp rfl i
  have hlo : (intervalCellLower (lo i) (P i) (physicalBoxCell lo N P x i) : ℝ) ≤ x.val i := by
    exact_mod_cast hi.1
  have hhi : (x.val i : ℝ) < (intervalCellLower (lo i) (P i) (physicalBoxCell lo N P x i) : ℝ) +
      ((P i).length (physicalBoxCell lo N P x i) : ℝ) := by exact_mod_cast hi.2
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalBoundaryLabels
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem integer_cut_side_stable {a u v : ℤ} {r : ℕ}
    (hmove : |u - v| ≤ (r : ℤ)) (hfar : (r : ℤ) < |u - a|) :
    a ≤ u ↔ a ≤ v := by
  have hm := abs_le.mp hmove
  by_cases h : a ≤ u
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hfar
    have hv : a ≤ v := by omega
    exact ⟨fun _ => hv, fun _ => h⟩
  · have hu : u ≤ a := by omega
    rw [abs_of_nonpos (sub_nonpos.mpr hu)] at hfar
    have hv : ¬ a ≤ v := by omega
    exact ⟨fun h' => (h h').elim, fun h' => (hv h').elim⟩

theorem integer_interval_membership_stable {a b u v : ℤ} {r : ℕ}
    (hmove : |u - v| ≤ (r : ℤ))
    (hleft : (r : ℤ) < |u - a|) (hright : (r : ℤ) < |u - b|) :
    (a ≤ u ∧ u < b) ↔ (a ≤ v ∧ v < b) := by
  have hl := integer_cut_side_stable hmove hleft
  have hr := integer_cut_side_stable hmove hright
  constructor <;> intro h <;> constructor <;> omega

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def physicalBoxClassify (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (x : I → ℤ) : Option (∀ i, (P i).Label) :=
  if hx : x ∈ translatedIntegerBox lo N then some (physicalBoxCell lo N P ⟨x, hx⟩) else none

def physicalBoundaryNear (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (r : I → ℕ) (x : I → ℤ) : Prop :=
  ∃ i c, |x i - intervalCellLower (lo i) (P i) c| ≤ (r i : ℤ) ∨
    |x i - intervalCellUpper (lo i) (P i) c| ≤ (r i : ℤ)

theorem physicalBoxClassify_eq_some_iff (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (x : I → ℤ) (c : ∀ i, (P i).Label) :
    physicalBoxClassify lo N P x = some c ↔ ∀ i,
      intervalCellLower (lo i) (P i) (c i) ≤ x i ∧ x i < intervalCellUpper (lo i) (P i) (c i) := by
  constructor
  · intro h
    by_cases hx : x ∈ translatedIntegerBox lo N
    · simp only [physicalBoxClassify, dite_eq_left hx, Option.some.injEq] at h
      exact (physicalBoxCell_eq_iff lo N P hstep ⟨x, hx⟩ c).mp h
    · simp only [physicalBoxClassify, dite_eq_right hx] at h
      cases h
  · intro h
    have hxcell : x ∈ translatedIntegerBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) := by
      apply (mem_translatedIntegerBox _ _ x).mpr
      intro i
      exact h i
    have hx := physicalBoxCell_subset lo N P hstep hpos c hxcell
    have hc := (physicalBoxCell_eq_iff lo N P hstep ⟨x, hx⟩ c).mpr h
    simp only [physicalBoxClassify, dite_eq_left hx, Option.some.injEq]
    exact hc

theorem physicalBoxClassify_stable (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (r : I → ℕ) (u v : I → ℤ)
    (hmove : ∀ i, |u i - v i| ≤ (r i : ℤ)) (hfar : ¬ physicalBoundaryNear lo N P r u) :
    physicalBoxClassify lo N P u = physicalBoxClassify lo N P v := by
  have hi (i : I) (c : (P i).Label) :
      (intervalCellLower (lo i) (P i) c ≤ u i ∧ u i < intervalCellUpper (lo i) (P i) c) ↔
      (intervalCellLower (lo i) (P i) c ≤ v i ∧ v i < intervalCellUpper (lo i) (P i) c) := by
    apply integer_interval_membership_stable (hmove i)
    · exact lt_of_not_ge (fun h => hfar ⟨i, c, Or.inl h⟩)
    · exact lt_of_not_ge (fun h => hfar ⟨i, c, Or.inr h⟩)
  have hc (c : ∀ i, (P i).Label) :
      physicalBoxClassify lo N P u = some c ↔ physicalBoxClassify lo N P v = some c := by
    rw [physicalBoxClassify_eq_some_iff lo N P hstep hpos u c,
      physicalBoxClassify_eq_some_iff lo N P hstep hpos v c]
    exact forall_congr' (fun i => hi i (c i))
  cases hu : physicalBoxClassify lo N P u with
  | some c => exact ((hc c).mp hu).symm
  | none =>
      cases hv : physicalBoxClassify lo N P v with
      | none => rfl
      | some c =>
          have h := (hc c).mpr hv
          rw [hu] at h
          cases h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FiniteUnchargedPrimeDensity
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

private theorem finite_prime_depth_mass {p : ℕ} (hp : 2 ≤ p) (A : ℕ) :
    (∑ a ∈ Finset.range A, 1 / ((p : ℝ) ^ (a + 1)) ^ 2) ≤ 2 / (p : ℝ) ^ 2 := by
  let r : ℝ := 1 / (p : ℝ) ^ 2
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr : r ≤ 1 / 2 := by
    dsimp only [r]
    apply (div_le_div_iff₀ (pow_pos hp0 2) (by norm_num)).mpr
    nlinarith
  calc
    _ = r * ∑ a ∈ Finset.range A, r ^ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [r]
      simp only [one_div, inv_pow]
      rw [pow_right_comm, pow_succ' _ a, mul_inv]
    _ ≤ r * ∑ a ∈ Finset.range A, (1 / (2 : ℝ)) ^ a := by
      apply mul_le_mul_of_nonneg_left _ hr0
      exact Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ hr0 hr a)
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le A) hr0
    _ = _ := by dsimp only [r]; ring

theorem finiteCharacter_order_dvd_of_annihilation {H : Type*} [AddCommGroup H]
    (N : ℕ) (hN : ∀ x : H, N • x = 0) (χ : AddChar H ℂ) : orderOf χ ∣ N := by
  apply orderOf_dvd_of_pow_eq_one
  ext x
  rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, hN x]
  exact χ.map_zero_eq_one

theorem finiteCharacter_uncharged_prime_mass {I H : Type*} [Fintype I]
    [AddCommGroup H] [Fintype H] (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    {p A : ℕ} (hp : p.Prime) (hann : ∀ x : H, (p ^ A) • x = 0)
    (f : AddChar H ℂ → ℝ)
    (hdecay : ∀ χ, χ ≠ 1 → f χ ≤ 1 / (orderOf χ : ℝ) ^ (Fintype.card I + 2)) :
    (∑ χ : AddChar H ℂ with χ ≠ 1, f χ) ≤ 2 / (p : ℝ) ^ 2 := by
  let S := Finset.univ.filter (fun χ : AddChar H ℂ => χ ≠ 1)
  let orders := (Finset.range A).image (fun a => p ^ (a + 1))
  have hmap : (S : Set (AddChar H ℂ)).MapsTo orderOf orders := by
    intro χ hχ
    obtain ⟨a, ha, heq⟩ := (Nat.dvd_prime_pow hp).mp
      (finiteCharacter_order_dvd_of_annihilation (p ^ A) hann χ)
    have ha0 : 0 < a := by
      by_contra hz
      have haZ : a = 0 := by omega
      have ho : orderOf χ = 1 := by simpa only [haZ, pow_zero] using heq
      exact (Finset.mem_filter.mp hχ).2 (orderOf_eq_one_iff.mp ho)
    exact Finset.mem_image.mpr ⟨a - 1, Finset.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel ha0]; exact heq.symm⟩
  change (∑ χ ∈ S, f χ) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  have hinner (q : ℕ) (hq : q ∈ orders) :
      (∑ χ ∈ S with orderOf χ = q, f χ) ≤ 1 / (q : ℝ) ^ 2 := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    have hq0 : 0 < p ^ (a + 1) := pow_pos hp.pos _
    have hqR : (0 : ℝ) < ((p ^ (a + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq0
    have hc : (S.filter (fun χ => orderOf χ = p ^ (a + 1))).card ≤
        (p ^ (a + 1)) ^ Fintype.card I :=
      (Finset.card_le_card (by
        intro χ hχ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2⟩)).trans
          (finiteCharacter_exactOrder_card_le π hπ _ hq0)
    calc
      _ ≤ ∑ _χ ∈ S with orderOf _χ = p ^ (a + 1),
          1 / ((p ^ (a + 1) : ℕ) : ℝ) ^ (Fintype.card I + 2) := by
        apply Finset.sum_le_sum
        intro χ hχ
        simpa only [(Finset.mem_filter.mp hχ).2] using
          hdecay χ (Finset.mem_filter.mp (Finset.mem_filter.mp hχ).1).2
      _ = (S.filter (fun χ => orderOf χ = p ^ (a + 1))).card *
          (1 / ((p ^ (a + 1) : ℕ) : ℝ) ^ (Fintype.card I + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p ^ (a + 1) : ℕ) : ℝ) ^ Fintype.card I *
          (1 / ((p ^ (a + 1) : ℕ) : ℝ) ^ (Fintype.card I + 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by
        rw [pow_add (((p ^ (a + 1) : ℕ) : ℝ)) (Fintype.card I) 2]
        field_simp
  calc
    _ ≤ ∑ q ∈ orders, 1 / (q : ℝ) ^ 2 := Finset.sum_le_sum hinner
    _ = ∑ a ∈ Finset.range A, 1 / ((p : ℝ) ^ (a + 1)) ^ 2 := by
      rw [Finset.sum_image]
      · simp only [Nat.cast_pow]
      · intro a _ b _ hab
        exact Nat.add_right_cancel (Nat.pow_right_injective hp.two_le hab)
    _ ≤ _ := finite_prime_depth_mass hp.two_le A

theorem finiteImage_uncharged_prime_density {I H X : Type*} [Fintype I]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    {p A : ℕ} (hp : p.Prime) (hann : ∀ x : H, (p ^ A) • x = 0)
    (w : FiniteProbabilityWeights X) (Y : X → H)
    (hdecay : ∀ χ : AddChar H ℂ, χ ≠ 1 → ‖finiteImageCharacteristic w Y χ‖ ≤
      1 / (orderOf χ : ℝ) ^ (Fintype.card I + 2)) (z : H) :
    |(Fintype.card H : ℝ) * finiteImageMass w Y z - 1| ≤ 2 / (p : ℝ) ^ 2 := by
  have he := finiteImageFourier_truncation w Y {1} z (Nat.cast_nonneg (Fintype.card H))
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardC : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Complex.ofReal_natCast, div_self hcard, div_self hcardC, one_mul,
    Finset.sum_singleton, finiteImageCharacteristic, AddChar.one_apply,
    FiniteProbabilityWeights.complexMean_const, star_one, mul_one] at he
  have htail := finiteCharacter_uncharged_prime_mass π hπ hp hann _ hdecay
  have htail' : spectrumTail {1} (fun χ => ‖finiteImageCharacteristic w Y χ‖) ≤ 2 / (p : ℝ) ^ 2 := by
    simpa only [spectrumTail, Finset.mem_singleton, Finset.sum_filter, ite_not] using htail
  have hbound := he.trans htail'
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hbound

theorem finiteImage_uncharged_prime_density_rpow {I H X : Type*} [Fintype I]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]
    (π : (I → ℤ) →+ H) (hπ : Function.Surjective π)
    {p A : ℕ} (hp : p.Prime) (hann : ∀ x : H, (p ^ A) • x = 0)
    (w : FiniteProbabilityWeights X) (Y : X → H) {P : ℝ}
    (hP : ((Fintype.card I + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar H ℂ, χ ≠ 1 → ‖finiteImageCharacteristic w Y χ‖ ≤
      (orderOf χ : ℝ) ^ (-P)) (z : H) :
    |(Fintype.card H : ℝ) * finiteImageMass w Y z - 1| ≤ 2 / (p : ℝ) ^ 2 := by
  have hfull (χ : AddChar H ℂ) : ‖finiteImageCharacteristic w Y χ‖ ≤
      1 * (orderOf χ : ℝ) ^ (-P) := by
    by_cases hχ : χ = 1
    · subst χ
      simp only [finiteImageCharacteristic, AddChar.one_apply,
        FiniteProbabilityWeights.complexMean_const, norm_one, orderOf_one,
        Nat.cast_one, Real.one_rpow, mul_one, le_refl]
    · simpa only [one_mul] using hdecay χ hχ
  have hinteger := finiteCharacter_integer_decay_of_rpow (I := I)
    (show (0 : ℝ) ≤ 1 by norm_num) hP _ hfull
  exact finiteImage_uncharged_prime_density π hπ hp hann w Y (fun χ _ => hinteger χ) z

theorem finiteImage_uncharged_prime_quotient_density {I H X : Type*} [Fintype I]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]
    {p A : ℕ} (hp : p.Prime)
    (q : (I → ZMod (p ^ A)) →+ H) (hq : Function.Surjective q)
    (w : FiniteProbabilityWeights X) (Y : X → H) {P : ℝ}
    (hP : ((Fintype.card I + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar H ℂ, χ ≠ 1 → ‖finiteImageCharacteristic w Y χ‖ ≤
      (orderOf χ : ℝ) ^ (-P)) (z : H) :
    |(Fintype.card H : ℝ) * finiteImageMass w Y z - 1| ≤ 2 / (p : ℝ) ^ 2 ∧
      (Fintype.card H : ℝ) * finiteImageMass w Y z ≤ 1 + 2 / (p : ℝ) ^ 2 := by
  let reduction : (I → ℤ) →+ (I → ZMod (p ^ A)) :=
    { toFun := fun v i => (v i : ZMod (p ^ A))
      map_zero' := by ext i; simp
      map_add' := by intro v w; ext i; simp }
  have hred : Function.Surjective reduction := by
    intro v
    choose lift hlift using (fun i => ZMod.intCast_surjective (v i))
    exact ⟨lift, funext hlift⟩
  have hann (x : H) : (p ^ A) • x = 0 := by
    obtain ⟨v, rfl⟩ := hq x
    rw [← map_nsmul]
    have hz : (p ^ A) • v = 0 := by
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [hz, map_zero]
  have hdensity := finiteImage_uncharged_prime_density_rpow (q.comp reduction)
    (hq.comp hred) hp hann w Y hP hdecay z
  exact ⟨hdensity, by linarith [(abs_le.mp hdensity).2]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CyclicInteriorScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem bounded_cutoff_score_lower {X : Type*} [Fintype X]
    (f b : X → ℝ) {M epsilon sigma : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (hb : (𝔼 x, |1 - b x|) ≤ epsilon)
    (hscore : sigma ≤ 𝔼 x, f x) :
    sigma - M * epsilon ≤ 𝔼 x, f x * b x := by
  have hloss : (𝔼 x, f x * (1 - b x)) ≤ M * epsilon := by
    calc
      _ ≤ 𝔼 x, M * |1 - b x| := by
        apply Finset.expect_le_expect
        intro x _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _))
      _ = M * (𝔼 x, |1 - b x|) := (Finset.mul_expect ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hM
  have he : (𝔼 x, f x) = (𝔼 x, f x * b x) + (𝔼 x, f x * (1 - b x)) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro x _
    ring
  linarith

theorem interiorIntervalCutoff_score {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    3 * sigma / 4 ≤ 𝔼 x, f x * interiorIntervalCutoff eta ((x.val : ℝ) / N) := by
  have h := bounded_cutoff_score_lower f
    (fun x => interiorIntervalCutoff eta ((x.val : ℝ) / N)) hM.le hf
    (interiorIntervalCutoff_cyclic_loss eta heta) hscore
  have he : M * (sigma / (100 * M)) = sigma / 100 := by field_simp [hM.ne']
  have hw := mul_le_mul_of_nonneg_left hwidth hM.le
  have hrec := mul_le_mul_of_nonneg_left hN hM.le
  have hthree : (3 : ℝ) / N = 3 * (1 / N) := by ring
  rw [he] at hw hrec
  rw [hthree] at h
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeWindowDomain
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerScalarCube_mono {I : Type*} [Fintype I] {K L : ℕ}
    (hKL : K ≤ L) {x : Option I → ℤ} (hx : IntegerScalarCube K x) : IntegerScalarCube L x := by
  intro t
  exact ⟨(hx t).1, (hx t).2.trans_le (by exact_mod_cast hKL)⟩

def integerScalarCubeBoxEmbed (I : Type*) (K L : ℕ) (hKL : K ≤ L)
    (x : IntegerScalarCubeBox I K) : IntegerScalarCubeBox I L := fun i =>
  ⟨(x i : ℤ), Finset.mem_Ico.mpr (by
    have hi := Finset.mem_Ico.mp (x i).property
    constructor <;> omega)⟩

noncomputable def scalarCubeWindowResidueSet (I : Type*) [Fintype I]
    (L K : ℕ) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) :
    Finset (IntegerScalarCubeBox I L) := by
  classical
  exact Finset.univ.filter (fun x => IntegerScalarCube K (fun i => (x i : ℤ)) ∧
    ∀ i, ((x i : ℤ) : ZMod (m i)) = r i)

theorem mem_scalarCubeWindowResidueSet {I : Type*} [Fintype I]
    (L K : ℕ) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (x : IntegerScalarCubeBox I L) :
    x ∈ scalarCubeWindowResidueSet I L K m r ↔
      IntegerScalarCube K (fun i => (x i : ℤ)) ∧ ∀ i, ((x i : ℤ) : ZMod (m i)) = r i := by
  classical
  simp only [scalarCubeWindowResidueSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem scalarCubeWindowResidueSet_subset {I : Type*} [Fintype I]
    (L K : ℕ) (hKL : K ≤ L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) :
    scalarCubeWindowResidueSet I L K m r ⊆ integerScalarCubeSet I L := by
  intro x hx
  exact (mem_integerScalarCubeSet L x).mpr
    (integerScalarCube_mono hKL ((mem_scalarCubeWindowResidueSet L K m r x).mp hx).1)

noncomputable def scalarCubeWindowResidueEquiv (I : Type*) [Fintype I] [DecidableEq I]
    (L K : ℕ) (hKL : K ≤ L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) :
    ↥((integerScalarCubeSet I K) ∩ scalarCubeResidueSet I K m r) ≃
      ↥(scalarCubeWindowResidueSet I L K m r) where
  toFun x := by
    have hx := Finset.mem_inter.mp x.property
    exact ⟨integerScalarCubeBoxEmbed I K L hKL x.val,
      (mem_scalarCubeWindowResidueSet L K m r _).mpr
        ⟨(mem_integerScalarCubeSet K x.val).mp hx.1,
          (mem_scalarCubeResidueSet K m r x.val).mp hx.2⟩⟩
  invFun y := by
    have hy := (mem_scalarCubeWindowResidueSet L K m r y.val).mp y.property
    let x : IntegerScalarCubeBox I K := fun i =>
      ⟨(y.val i : ℤ), Finset.mem_Ico.mpr
        ⟨(integerScalarCube_coordinates hy.1 i).1.le, (integerScalarCube_coordinates hy.1 i).2⟩⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨(mem_integerScalarCubeSet K x).mpr hy.1,
      (mem_scalarCubeResidueSet K m r x).mpr hy.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl

theorem scalarCubeWindowResidueSet_card (I : Type*) [Fintype I] [DecidableEq I]
    (L K : ℕ) (hKL : K ≤ L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) :
    (scalarCubeWindowResidueSet I L K m r).card =
      ((integerScalarCubeSet I K) ∩ scalarCubeResidueSet I K m r).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (scalarCubeWindowResidueEquiv I L K hKL m r)).symm

theorem scalarCubeWindowResidueSet_card_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L K M H : ℕ) (hKL : K ≤ L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hH : 0 < H)
    (hbudget : (Fintype.card I + 1) * (M * H) ≤ K) :
    H ^ (Fintype.card I + 1) ≤ (scalarCubeWindowResidueSet I L K m r).card := by
  rw [scalarCubeWindowResidueSet_card I L K hKL m r]
  exact scalarCubeResidueSet_card_lower I K M H m r hm hmM hH hbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScalarCubeWindowLaw
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarCubeWindowReference_mass_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) :
    (scalarCubeResidueDensityCap I (M * D))⁻¹ ≤
      (integerScalarCubeReference I L hL).mass (scalarCubeWindowResidueSet I L K m r) := by
  let n := Fintype.card I + 1
  let H := K / (n * M)
  have hn : 0 < n := by dsimp [n]; omega
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hD : 0 < D := by nlinarith
  have hH : 0 < H := Nat.div_pos hsize (Nat.mul_pos hn hM)
  have hHK : n * (M * H) ≤ K := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le K (n * M)
  have hc := scalarCubeWindowResidueSet_card_lower I L K M H hKL m r hm hmM hH hHK
  have hfloor : (K : ℝ) ≤ 2 * ((n : ℝ) * M) * (H : ℝ) := by
    exact_mod_cast nat_div_half_lower (Nat.mul_pos hn hM) hsize
  have hlength : (L : ℝ) ≤ (D : ℝ) * K := by exact_mod_cast hDK
  have hbound := hlength.trans (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg D))
  have hratio : 1 / (4 * (n : ℝ) * (M * D : ℕ)) ≤ (H : ℝ) / (2 * (L : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  calc
    _ = (1 / (4 * (n : ℝ) * (M * D : ℕ))) ^ n := by
      simp only [scalarCubeResidueDensityCap, n, one_div, inv_pow]
    _ ≤ ((H : ℝ) / (2 * (L : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hratio n
    _ = (H : ℝ) ^ n / (2 * (L : ℝ)) ^ n := div_pow _ _ _
    _ ≤ _ := by
      unfold integerScalarCubeReference
      rw [FiniteProbabilityWeights.uniform_mass, integerScalarCubeBox_card]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

theorem scalarCubeWindow_mass_lower (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) :
    (scalarCubeResidueDensityCap I (M * D))⁻¹ ≤
      (integerScalarCubeWeights I L hL).mass (scalarCubeWindowResidueSet I L K m r) := by
  have h := FiniteProbabilityWeights.mass_inter_le_condition_mass
    (integerScalarCubeReference I L hL) (integerScalarCubeSet I L)
    (scalarCubeWindowResidueSet I L K m r) (integerScalarCubeReference_mass_pos I L hL)
  rw [Finset.inter_eq_right.mpr (scalarCubeWindowResidueSet_subset L K hKL m r)] at h
  exact (scalarCubeWindowReference_mass_lower I L K M D hL hKL hDK m r hm hmM hsize).trans h

theorem scalarCubeWindow_mass_pos (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) :
    0 < (integerScalarCubeWeights I L hL).mass (scalarCubeWindowResidueSet I L K m r) := by
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hD : 0 < D := by nlinarith
  exact (inv_pos.mpr (scalarCubeResidueDensityCap_pos I (M * D) (Nat.mul_pos hM hD))).trans_le
    (scalarCubeWindow_mass_lower I L K M D hL hKL hDK m r hm hmM hsize)

theorem scalarCubeWindow_size {D n L K : ℕ} (hD : 0 < D)
    (hlarge : D * n ≤ L) (hDK : L ≤ D * K) : n ≤ K := by
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def scalarCubeWindowWeights (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) :
    FiniteProbabilityWeights (IntegerScalarCubeBox I L) := by
  classical
  exact (integerScalarCubeWeights I L hL).condition (scalarCubeWindowResidueSet I L K m r)
    (scalarCubeWindow_mass_pos I L K M D hL hKL hDK m r hm hmM hsize)

theorem scalarCubeWindowWeights_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) (f : IntegerScalarCubeBox I L → ℝ) :
    (scalarCubeWindowWeights I L K M D hL hKL hDK m r hm hmM hsize).mean f =
      𝔼 x : scalarCubeWindowResidueSet I L K m r, f x := by
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  have h := FiniteProbabilityWeights.uniform_condition_condition_mean
    (integerScalarCubeSet I L) (scalarCubeWindowResidueSet I L K m r)
    (integerScalarCubeReference_mass_pos I L hL)
    (scalarCubeWindow_mass_pos I L K M D hL hKL hDK m r hm hmM hsize) f
  rw [Finset.inter_eq_right.mpr (scalarCubeWindowResidueSet_subset L K hKL m r)] at h
  exact h

theorem scalarCubeWindowWeights_small_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hK : 0 < K) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) (f : IntegerScalarCubeBox I L → ℝ) :
    (scalarCubeWindowWeights I L K M D hL hKL hDK m r hm hmM hsize).mean f =
      (scalarCubeResidueWeights I K M hK m r hm hmM hsize).mean
        (fun x => f (integerScalarCubeBoxEmbed I K L hKL x)) := by
  rw [scalarCubeWindowWeights_mean, scalarCubeResidueWeights_mean]
  exact (Fintype.expect_equiv (scalarCubeWindowResidueEquiv I L K hKL m r) _ _ (fun _ => rfl)).symm

theorem scalarCubeWindowWeights_weight_le (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) (x : IntegerScalarCubeBox I L) :
    (scalarCubeWindowWeights I L K M D hL hKL hDK m r hm hmM hsize).weight x ≤
      scalarCubeResidueDensityCap I (M * D) * (integerScalarCubeWeights I L hL).weight x := by
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hD : 0 < D := by nlinarith
  have hcap := scalarCubeResidueDensityCap_pos I (M * D) (Nat.mul_pos hM hD)
  have h := FiniteProbabilityWeights.condition_weight_le _ _
    (scalarCubeWindow_mass_pos I L K M D hL hKL hDK m r hm hmM hsize)
    (scalarCubeResidueDensityCap I (M * D))⁻¹ (inv_pos.mpr hcap)
    (scalarCubeWindow_mass_lower I L K M D hL hKL hDK m r hm hmM hsize) x
  simpa only [scalarCubeWindowWeights, inv_inv] using h

theorem scalarCubeWindow_pi_eventProbability_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (L M D : ℕ) (K : J → ℕ) (hL : 0 < L)
    (hKL : ∀ j, K j ≤ L) (hDK : ∀ j, L ≤ D * K j)
    (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M)
    (hsize : ∀ j, (Fintype.card I + 1) * M ≤ K j) (E : (J → IntegerScalarCubeBox I L) → Prop) :
    (FiniteProbabilityWeights.pi (fun j =>
      scalarCubeWindowWeights I L (K j) M D hL (hKL j) (hDK j) (m j) (r j) (hm j) (hmM j)
        (hsize j))).eventProbability E ≤
      (scalarCubeResidueDensityCap I (M * D)) ^ Fintype.card J *
        (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability E := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    FiniteProbabilityWeights.pi_eventProbability_le
      (fun j => scalarCubeWindowWeights I L (K j) M D hL (hKL j) (hDK j)
        (m j) (r j) (hm j) (hmM j) (hsize j))
      (fun _ : J => integerScalarCubeWeights I L hL) (fun _ => scalarCubeResidueDensityCap I (M * D))
      (fun j x => scalarCubeWindowWeights_weight_le I L (K j) M D hL (hKL j) (hDK j)
        (m j) (r j) (hm j) (hmM j) (hsize j) x) E

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.UniformScaledRetainedCharacters
noncomputable section
namespace OAI

section

namespace Erdos3

theorem unscale_grid_interval {M H d : ℕ} (hM : 0 < M) (k : Fin M) (a : ℤ)
    (h : |(k.val : ℝ) - M * ((a : ℝ) / d)| ≤ H) :
    |(k.val : ℝ) / M - (a : ℝ) / d| ≤ (H : ℝ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (k.val : ℝ) / M - (a : ℝ) / d =
      ((k.val : ℝ) - M * ((a : ℝ) / d)) / M := by field_simp
  rw [he, abs_div, abs_of_pos hM']
  exact div_le_div_of_nonneg_right h hM'.le

theorem rationalGridMajorSet_rational {M Q H : ℕ} (hM : 0 < M) (k : Fin M)
    (hk : k ∈ rationalGridMajorSet M Q H) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (Q + 1 : ℝ) ∧
      ∃ a : ℤ, |(k.val : ℝ) / M - (a : ℝ) / d| ≤ (H : ℝ) / M := by
  classical
  obtain ⟨d, hd, ha⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨a, _, hk⟩ := Finset.mem_biUnion.mp ha
  have he := (Finset.mem_filter.mp hk).2
  by_cases hd0 : d = 0
  · refine ⟨1, by omega, by exact_mod_cast (show 1 ≤ Q + 1 by omega), 0, ?_⟩
    apply unscale_grid_interval hM k 0
    simpa only [hd0, Nat.cast_zero, div_zero, Int.cast_zero, zero_div, mul_zero, sub_zero] using he
  · refine ⟨d, Nat.pos_of_ne_zero hd0, ?_, a, unscale_grid_interval hM k a he⟩
    exact_mod_cast (Finset.mem_range.mp hd).le

theorem rationalGridMajorBox_character {J : Type*} [Fintype J] [DecidableEq J]
    {M Q H : ℕ} (hM : 0 < M) (k : J → Fin M) (hk : k ∈ rationalGridMajorBox J M Q H) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (Q + 1 : ℝ) ^ Fintype.card J ∧
      ∃ (a : J → ℤ) (ξ : J → ℝ), (∀ j, |ξ j| ≤ H) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ξ j / M := by
  have hj := Fintype.mem_piFinset.mp hk
  obtain ⟨D, hD, hDQ, a, ha⟩ := exists_common_rational_approximations
    (fun j => ((k j).val : ℝ) / M) (fun j => rationalGridMajorSet_rational hM (k j) (hj j))
  let ξ j := (M : ℝ) * (((k j).val : ℝ) / M - (a j : ℝ) / D)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨D, hD, hDQ, a, ξ, ?_, ?_⟩
  · intro j
    dsimp only [ξ]
    rw [abs_mul, abs_of_pos hM']
    calc
      _ ≤ (M : ℝ) * ((H : ℝ) / M) := mul_le_mul_of_nonneg_left (ha j) hM'.le
      _ = H := by field_simp
  · intro j
    dsimp only [ξ]
    field_simp
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def lengthAwareSpectrumCover {K : Type*} [Fintype K]
    (C L : ℝ) (c : ℕ) (cover : ℝ → Finset K) (ζ : ℝ) : Finset K := by
  classical
  exact if C / ζ ^ c ≤ L then cover ζ else Finset.univ

theorem lengthAwareSpectrumCover_card {K : Type*} [Fintype K]
    (cover : ℝ → Finset K) {C L V A ζ : ℝ} {c t a : ℕ}
    (hL : 0 ≤ L) (hV : 0 ≤ V) (hA : 0 ≤ A) (hC : 0 ≤ C) (hζ : 0 < ζ)
    (hsize : (Fintype.card K : ℝ) ≤ V * L ^ t)
    (hcover : ((cover ζ).card : ℝ) ≤ A / ζ ^ a) :
    ((lengthAwareSpectrumCover C L c cover ζ).card : ℝ) ≤
      A / ζ ^ a + V * C ^ t / ζ ^ (c * t) := by
  classical
  unfold lengthAwareSpectrumCover
  split_ifs with hstart
  · exact hcover.trans (le_add_of_nonneg_right (by positivity))
  · rw [Finset.card_univ]
    have hb := length_small_grid_bound hV hL hsize (le_of_lt (lt_of_not_ge hstart))
    exact hb.trans (le_add_of_nonneg_left (by positivity))

theorem lengthAwareSpectrumCover_accuracy {B K : Type*}
    [Fintype B] [Fintype K] [DecidableEq K]
    (coeff : B → K → ℂ) (cover : ℝ → Finset K) {C L V A ζ ε : ℝ} {c t a : ℕ}
    (hC : 0 < C) (hL : 0 ≤ L) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε) (hc : 0 < c)
    (haB : a + 1 ≤ Fintype.card B) (htB : c * t + 1 ≤ Fintype.card B)
    (hsize : (Fintype.card K : ℝ) ≤ V * L ^ t)
    (hcover : ∀ δ, 0 < δ → δ ≤ 1 → ((cover δ).card : ℝ) ≤ A / δ ^ a)
    (hminor : ∀ δ, 0 < δ → δ ≤ 1 → C / δ ^ c ≤ L →
      ∀ b k, k ∉ cover δ → ‖coeff b k‖ ≤ δ)
    (haccuracy : (2 * A * 2 ^ a + V * (2 ^ c * C) ^ t) * ζ ≤ ε) :
    spectrumTail (lengthAwareSpectrumCover C L c cover ζ)
      (fun k => ‖∏ b, coeff b k‖) ≤ ε := by
  classical
  by_cases hstart : C / ζ ^ c ≤ L
  · obtain ⟨n, hn, hlast⟩ := exists_length_dyadic_cutoff hC hζ hc hstart
    have hδ (i : ℕ) : 0 < ζ / 2 ^ i ∧ ζ / 2 ^ i ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      exact (div_le_self hζ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hζ1
    have hb := length_cutoff_mass_bound hV hL (hδ n).1.le hsize hlast
    have hcount (i : ℕ) (_hi : i < n) :
        ((cover (ζ / 2 ^ (i + 1))).card : ℝ) ≤ A * (2 ^ (i + 1) / ζ) ^ a := by
      have hh := hcover (ζ / 2 ^ (i + 1)) (hδ _).1 (hδ _).2
      apply hh.trans_eq
      simp only [div_pow, div_div_eq_mul_div]
      ring
    have hsmall (i : ℕ) (hi : i ≤ n) :=
      hminor (ζ / 2 ^ i) (hδ i).1 (hδ i).2 (hn i hi)
    have ht := product_spectrumTail_le_accuracy coeff (fun i => cover (ζ / 2 ^ i))
      n a (c * t) hA (by positivity) hζ hζ1 haB htB hcount hsmall hb haccuracy
    simpa only [lengthAwareSpectrumCover, ite_eq_left hstart, pow_zero, div_one] using ht
  · simpa only [lengthAwareSpectrumCover, ite_eq_right hstart, spectrumTail,
      Finset.mem_univ, ite_true, Finset.sum_const_zero] using hε

theorem exists_lengthAwareSpectrum_accuracy {B K : Type*}
    [Fintype B] [Fintype K] [DecidableEq K]
    (coeff : B → K → ℂ) (cover : ℝ → Finset K) {C L V A ε : ℝ} {c t a : ℕ}
    (hC : 0 < C) (hL : 0 ≤ L) (hV : 0 ≤ V) (hA : 0 ≤ A) (hε : 0 < ε) (hc : 0 < c)
    (haB : a + 1 ≤ Fintype.card B) (htB : c * t + 1 ≤ Fintype.card B)
    (hsize : (Fintype.card K : ℝ) ≤ V * L ^ t)
    (hcover : ∀ δ, 0 < δ → δ ≤ 1 → ((cover δ).card : ℝ) ≤ A / δ ^ a)
    (hminor : ∀ δ, 0 < δ → δ ≤ 1 → C / δ ^ c ≤ L →
      ∀ b k, k ∉ cover δ → ‖coeff b k‖ ≤ δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧
      ((lengthAwareSpectrumCover C L c cover ζ).card : ℝ) ≤
        A / ζ ^ a + V * C ^ t / ζ ^ (c * t) ∧
      spectrumTail (lengthAwareSpectrumCover C L c cover ζ)
        (fun k => ‖∏ b, coeff b k‖) ≤ ε := by
  obtain ⟨ζ, hζ, hζ1, hacc⟩ := exists_spectrum_retained_level hA
    (show 0 ≤ V * (2 ^ c * C) ^ t by positivity) hε a
  refine ⟨ζ, hζ, hζ1, ?_, ?_⟩
  · exact lengthAwareSpectrumCover_card cover hL hV hA hC.le hζ hsize (hcover ζ hζ hζ1)
  · exact lengthAwareSpectrumCover_accuracy coeff cover hC hL hV hA hζ hζ1 hε.le hc
      haB htB hsize hcover hminor hacc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rationalGridMajorBox_scaled_character {J : Type*} [Fintype J] [DecidableEq J]
    {K M Q H : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (k : J → Fin M) (hk : k ∈ rationalGridMajorBox J M Q H) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (Q + 1 : ℝ) ^ Fintype.card J ∧
      ∃ (a : J → ℤ) (ω : J → ℝ), (∀ j, |ω j| ≤ H) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K := by
  have hM : 0 < M := lt_of_lt_of_le hK hKM
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  obtain ⟨D, hD, hDQ, a, ξ, hξ, he⟩ := rationalGridMajorBox_character hM k hk
  refine ⟨D, hD, hDQ, a, (fun j => (K : ℝ) * ξ j / M), ?_, ?_⟩
  · intro j
    simp only [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K),
      abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    calc
      (K : ℝ) * |ξ j| ≤ (K : ℝ) * H := mul_le_mul_of_nonneg_left (hξ j) (Nat.cast_nonneg K)
      _ ≤ (M : ℝ) * H := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKM) (Nat.cast_nonneg H)
      _ = (H : ℝ) * M := mul_comm _ _
  · intro j
    rw [he j]
    congr 1
    field_simp

theorem lengthAwarePolynomialGrid_character {J : Type*} [Fintype J] [DecidableEq J]
    {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    {C L V A ζ : ℝ} {c t r : ℕ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ V * L ^ t)
    (k : J → Fin M)
    (hk : k ∈ lengthAwareSpectrumCover C L c (polynomialGridCover J M A r) ζ) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ max ((⌈A / ζ ^ r⌉₊ + 1 : ℝ) ^ Fintype.card J)
        (V * C ^ t / ζ ^ (c * t)) ∧
      ∃ (a : J → ℤ) (ω : J → ℝ), (∀ j, |ω j| ≤ (⌈A / ζ ^ r⌉₊ : ℝ)) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K := by
  classical
  by_cases hstart : C / ζ ^ c ≤ L
  · have hk' : k ∈ rationalGridMajorBox J M ⌈A / ζ ^ r⌉₊ ⌈A / ζ ^ r⌉₊ := by
      simpa only [lengthAwareSpectrumCover, ite_eq_left hstart, polynomialGridCover] using hk
    obtain ⟨D, hD, hb, a, ω, hω, he⟩ := rationalGridMajorBox_scaled_character hK hKM k hk'
    exact ⟨D, hD, hb.trans (le_max_left _ _), a, ω, hω, he⟩
  · cases isEmpty_or_nonempty J with
    | inl hJ =>
      let := hJ
      refine ⟨1, Nat.zero_lt_one, ?_, (fun j => isEmptyElim j),
        (fun j => isEmptyElim j), (fun j => isEmptyElim j), (fun j => isEmptyElim j)⟩
      simpa only [Fintype.card_eq_zero, pow_zero, Nat.cast_one] using
        (le_max_left (1 : ℝ) (V * C ^ t / ζ ^ (c * t)))
    | inr hJ =>
      let := hJ
      have hM : 0 < M := lt_of_lt_of_le hK hKM
      have hpow : (M : ℝ) ≤ (M : ℝ) ^ Fintype.card J :=
        le_self_pow₀ (by exact_mod_cast hM) (Fintype.card_pos.ne')
      have hb := length_small_grid_bound hV hL hsize (le_of_lt (lt_of_not_ge hstart))
      refine ⟨M, hM, (hpow.trans hb).trans (le_max_right _ _),
        (fun j => ((k j).val : ℤ)), (fun _ => 0), ?_, ?_⟩
      · intro j
        simpa only [abs_zero] using (Nat.cast_nonneg ⌈A / ζ ^ r⌉₊ : (0 : ℝ) ≤ _)
      · intro j
        simp only [Int.cast_natCast, zero_div, add_zero]

end Erdos3

end

section

namespace Erdos3

noncomputable def localizedMajorArcBudget (n : ℕ) (U ζ : ℝ) : ℝ :=
  multiaffineBiasBudget n (localizationThreshold U ζ (n + 1))

noncomputable def localizedMajorArcLengthBudget (n : ℕ) (U ζ : ℝ) : ℝ :=
  localizationLengthBudget U (localizationThreshold U ζ (n + 1))
    (localizedMajorArcBudget n U ζ + 1)

noncomputable def localizedMajorArcErrorBudget (n : ℕ) (U ζ : ℝ) : ℝ :=
  localizedMajorArcBudget n U ζ *
    (localizationLengthBudget U (localizationThreshold U ζ (n + 1)) 1) ^ (n + 1)

theorem localizedMajorArcBudget_pos (n : ℕ) {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 < ζ) :
    0 < localizedMajorArcBudget n U ζ :=
  multiaffineBiasBudget_pos n (localizationThreshold_pos hU hζ (n + 1))

end Erdos3

end

section

namespace Erdos3

theorem localizationLengthBudget_threshold_eq (U ζ W : ℝ) (m : ℕ) :
    localizationLengthBudget U (localizationThreshold U ζ m) W =
      256 * U ^ 6 * W * (2 * U ^ 2) ^ (m * 2) / ζ ^ 2 := by
  simp only [localizationLengthBudget, localizationThreshold, div_pow, div_div_eq_mul_div, pow_mul]

theorem localizedMajorArcBudget_eq_power (n : ℕ) {U ζ : ℝ}
    (hU : 1 ≤ U) (hζ : 0 < ζ) :
    localizedMajorArcBudget n U ζ =
      ((denseProductDensityConstant n : ℝ) * (2 * 3 ^ n) ^ denseProductExponent n) *
        (2 * U ^ 2) ^ ((n + 1) * (2 ^ n * (denseProductExponent n + 1))) /
          ζ ^ (2 ^ n * (denseProductExponent n + 1)) := by
  unfold localizedMajorArcBudget
  rw [multiaffineBiasBudget_eq_power n (localizationThreshold_pos hU hζ (n + 1))]
  simp only [localizationThreshold, div_pow, div_div_eq_mul_div, pow_mul]

theorem localizedMajorArcLengthBudget_eq (n : ℕ) (U ζ : ℝ) :
    localizedMajorArcLengthBudget n U ζ =
      256 * U ^ 6 * (localizedMajorArcBudget n U ζ + 1) *
        (2 * U ^ 2) ^ ((n + 1) * 2) / ζ ^ 2 :=
  localizationLengthBudget_threshold_eq U ζ (localizedMajorArcBudget n U ζ + 1) (n + 1)

theorem localizedMajorArcErrorBudget_eq (n : ℕ) (U ζ : ℝ) :
    localizedMajorArcErrorBudget n U ζ =
      localizedMajorArcBudget n U ζ *
        (256 * U ^ 6 * (2 * U ^ 2) ^ ((n + 1) * 2) / ζ ^ 2) ^ (n + 1) := by
  unfold localizedMajorArcErrorBudget
  rw [localizationLengthBudget_threshold_eq]
  simp only [mul_one]

end Erdos3

end

section

namespace Erdos3

def majorArcBiasExponent (n : ℕ) : ℕ := 2 ^ n * (denseProductExponent n + 1)

noncomputable def majorArcBiasConstant (n : ℕ) (U : ℝ) : ℝ :=
  ((denseProductDensityConstant n : ℝ) * (2 * 3 ^ n) ^ denseProductExponent n) *
    (2 * U ^ 2) ^ ((n + 1) * majorArcBiasExponent n)

noncomputable def majorArcLocalizationConstant (n : ℕ) (U : ℝ) : ℝ :=
  256 * U ^ 6 * (2 * U ^ 2) ^ ((n + 1) * 2)

def majorArcLengthExponent (n : ℕ) : ℕ := majorArcBiasExponent n + 2

noncomputable def majorArcLengthConstant (n : ℕ) (U : ℝ) : ℝ :=
  majorArcLocalizationConstant n U * (majorArcBiasConstant n U + 1)

def majorArcErrorExponent (n : ℕ) : ℕ := majorArcBiasExponent n + 2 * (n + 1)

noncomputable def majorArcErrorConstant (n : ℕ) (U : ℝ) : ℝ :=
  majorArcBiasConstant n U * majorArcLocalizationConstant n U ^ (n + 1)

theorem majorArcBiasConstant_pos (n : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    0 < majorArcBiasConstant n U := by
  have h := localizedMajorArcBudget_pos n hU (by norm_num : (0 : ℝ) < 1)
  rw [localizedMajorArcBudget_eq_power n hU (by norm_num)] at h
  simpa only [majorArcBiasConstant, majorArcBiasExponent, one_pow, div_one] using h

theorem majorArcLocalizationConstant_pos (n : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    0 < majorArcLocalizationConstant n U := by
  have : 0 < U := lt_of_lt_of_le (by norm_num) hU
  unfold majorArcLocalizationConstant
  positivity

theorem majorArcLengthConstant_pos (n : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    0 < majorArcLengthConstant n U := by
  have := majorArcBiasConstant_pos n hU
  have := majorArcLocalizationConstant_pos n hU
  unfold majorArcLengthConstant
  positivity

theorem majorArcErrorConstant_pos (n : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    0 < majorArcErrorConstant n U := by
  have := majorArcBiasConstant_pos n hU
  have := majorArcLocalizationConstant_pos n hU
  unfold majorArcErrorConstant
  positivity

theorem localizedMajorArcBudget_constant (n : ℕ) {U ζ : ℝ}
    (hU : 1 ≤ U) (hζ : 0 < ζ) :
    localizedMajorArcBudget n U ζ = majorArcBiasConstant n U / ζ ^ majorArcBiasExponent n :=
  localizedMajorArcBudget_eq_power n hU hζ

theorem localizedMajorArcLengthBudget_le_power (n : ℕ) {U ζ : ℝ}
    (hU : 1 ≤ U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    localizedMajorArcLengthBudget n U ζ ≤
      majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n := by
  have hp : 0 < ζ ^ majorArcBiasExponent n := pow_pos hζ _
  have hp1 : ζ ^ majorArcBiasExponent n ≤ 1 := pow_le_one₀ hζ.le hζ1
  have hone : (1 : ℝ) ≤ 1 / ζ ^ majorArcBiasExponent n := (le_div_iff₀ hp).mpr (by simpa)
  have hC := (majorArcLocalizationConstant_pos n hU).le
  rw [localizedMajorArcLengthBudget_eq, localizedMajorArcBudget_constant n hU hζ]
  have he (x : ℝ) : 256 * U ^ 6 * x * (2 * U ^ 2) ^ ((n + 1) * 2) =
      majorArcLocalizationConstant n U * x := by
    unfold majorArcLocalizationConstant
    ring
  rw [he]
  calc
    _ ≤ majorArcLocalizationConstant n U *
        (majorArcBiasConstant n U / ζ ^ majorArcBiasExponent n +
          1 / ζ ^ majorArcBiasExponent n) / ζ ^ 2 := by gcongr
    _ = _ := by
      simp only [majorArcLengthConstant, majorArcLengthExponent, pow_add]
      ring

theorem localizedMajorArcErrorBudget_constant (n : ℕ) {U ζ : ℝ}
    (hU : 1 ≤ U) (hζ : 0 < ζ) :
    localizedMajorArcErrorBudget n U ζ =
      majorArcErrorConstant n U / ζ ^ majorArcErrorExponent n := by
  rw [localizedMajorArcErrorBudget_eq, localizedMajorArcBudget_constant n hU hζ]
  change (majorArcBiasConstant n U / ζ ^ majorArcBiasExponent n) *
    (majorArcLocalizationConstant n U / ζ ^ 2) ^ (n + 1) = _
  simp only [majorArcErrorConstant, majorArcErrorExponent, div_pow, pow_add, pow_mul]
  ring

end Erdos3

end

section

namespace Erdos3

def majorArcCoverExponent (n j : ℕ) : ℕ :=
  majorArcBiasExponent n * j + majorArcErrorExponent n

noncomputable def majorArcCoverConstant (n j : ℕ) (U V : ℝ) : ℝ :=
  1 + (majorArcBiasConstant n U * U ^ (n + 1)) ^ j + V * majorArcErrorConstant n U

def majorArcSpectrumExponent (n j : ℕ) : ℕ := 4 * majorArcCoverExponent n j * j

noncomputable def majorArcSpectrumConstant (n j : ℕ) (U V : ℝ) : ℝ :=
  (195 * majorArcCoverConstant n j U V ^ 4) ^ j

theorem majorArcCoverConstant_one_le (n j : ℕ) {U V : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) : 1 ≤ majorArcCoverConstant n j U V := by
  have hq := (majorArcBiasConstant_pos n hU).le
  have he := (majorArcErrorConstant_pos n hU).le
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU
  have hd : 0 ≤ (majorArcBiasConstant n U * U ^ (n + 1)) ^ j := by positivity
  unfold majorArcCoverConstant
  nlinarith only [hd, mul_nonneg hV he]

theorem majorArcSpectrumConstant_nonneg (n j : ℕ) (U V : ℝ) :
    0 ≤ majorArcSpectrumConstant n j U V := by
  unfold majorArcSpectrumConstant
  positivity

theorem majorArc_denominator_le_cover (n j : ℕ) {U V ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ j ≤
      majorArcCoverConstant n j U V / ζ ^ majorArcCoverExponent n j := by
  have he := (majorArcErrorConstant_pos n hU).le
  have hC := (majorArcCoverConstant_one_le n j hU hV).trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hle : (majorArcBiasConstant n U * U ^ (n + 1)) ^ j ≤
      majorArcCoverConstant n j U V := by
    unfold majorArcCoverConstant
    nlinarith only [mul_nonneg hV he]
  calc
    _ = (majorArcBiasConstant n U * U ^ (n + 1)) ^ j / ζ ^ (majorArcBiasExponent n * j) := by
      rw [localizedMajorArcBudget_constant n hU hζ, div_mul_eq_mul_div, div_pow, pow_mul]
    _ ≤ _ := inverse_power_mono hC hle hζ hζ1 (by unfold majorArcCoverExponent; omega)

theorem majorArc_scaled_error_le_cover (n j : ℕ) {U V ζ R P : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hscale : R / P ≤ V) :
    R * (localizedMajorArcErrorBudget n U ζ / P) ≤
      majorArcCoverConstant n j U V / ζ ^ majorArcCoverExponent n j := by
  have hE := (majorArcErrorConstant_pos n hU).le
  have hQ := (majorArcBiasConstant_pos n hU).le
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU
  have hd : 0 ≤ (majorArcBiasConstant n U * U ^ (n + 1)) ^ j := by positivity
  have hC : 0 ≤ majorArcCoverConstant n j U V :=
    le_trans (by norm_num) (majorArcCoverConstant_one_le n j hU hV)
  have hle : V * majorArcErrorConstant n U ≤ majorArcCoverConstant n j U V := by
    unfold majorArcCoverConstant
    linarith only [hd]
  rw [localizedMajorArcErrorBudget_constant n hU hζ]
  calc
    _ = (R / P) * (majorArcErrorConstant n U / ζ ^ majorArcErrorExponent n) := by ring
    _ ≤ V * (majorArcErrorConstant n U / ζ ^ majorArcErrorExponent n) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = (V * majorArcErrorConstant n U) / ζ ^ majorArcErrorExponent n := by ring
    _ ≤ _ := inverse_power_mono hC hle hζ hζ1 (by unfold majorArcCoverExponent; omega)

theorem uniformMajorArcCover_card (J : Type*) [Fintype J] [DecidableEq J]
    (M n : ℕ) {U V ζ : ℝ} (hU : 1 ≤ U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ((polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
      (majorArcCoverExponent n (Fintype.card J)) ζ).card : ℝ) ≤
      majorArcSpectrumConstant n (Fintype.card J) U V /
        ζ ^ majorArcSpectrumExponent n (Fintype.card J) :=
  polynomialGridCover_card J M _ (majorArcCoverConstant_one_le n _ hU hV) hζ hζ1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def uniformSpectrumBlockCount (n j t : ℕ) : ℕ :=
  max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) + 1

noncomputable def uniformBlockSpectrumCover (J : Type*) [Fintype J] [DecidableEq J]
    (M n : ℕ) (U V L ζ : ℝ) : Finset (J → Fin M) :=
  lengthAwareSpectrumCover (majorArcLengthConstant n U) L (majorArcLengthExponent n)
    (polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
      (majorArcCoverExponent n (Fintype.card J))) ζ

noncomputable def uniformBlockSpectrumCardBudget (n j t : ℕ) (U V W ζ : ℝ) : ℝ :=
  majorArcSpectrumConstant n j U V / ζ ^ majorArcSpectrumExponent n j +
    W * majorArcLengthConstant n U ^ t / ζ ^ (majorArcLengthExponent n * t)

noncomputable def uniformBlockSpectrumAccuracyConstant (n j t : ℕ) (U V W : ℝ) : ℝ :=
  2 * majorArcSpectrumConstant n j U V * 2 ^ majorArcSpectrumExponent n j +
    W * (2 ^ majorArcLengthExponent n * majorArcLengthConstant n U) ^ t

theorem uniformBlockSpectrumCover_card (J : Type*) [Fintype J] [DecidableEq J]
    (M n t : ℕ) {U V W L ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ((uniformBlockSpectrumCover J M n U V L ζ).card : ℝ) ≤
      uniformBlockSpectrumCardBudget n (Fintype.card J) t U V W ζ := by
  apply lengthAwareSpectrumCover_card _ hL hW (majorArcSpectrumConstant_nonneg _ _ _ _)
    (majorArcLengthConstant_pos n hU).le hζ
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hsize
  · exact uniformMajorArcCover_card J M n hU hV hζ hζ1

theorem uniformBlockSpectrum_tail {B J : Type*} [Fintype B] [Fintype J] [DecidableEq J]
    (M n t : ℕ) (coeff : B → (J → Fin M) → ℂ) {U V W L ζ ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (hB : uniformSpectrumBlockCount n (Fintype.card J) t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (hminor : ∀ δ, 0 < δ → δ ≤ 1 → majorArcLengthConstant n U / δ ^ majorArcLengthExponent n ≤ L →
      ∀ b k, k ∉ polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
        (majorArcCoverExponent n (Fintype.card J)) δ → ‖coeff b k‖ ≤ δ)
    (haccuracy : uniformBlockSpectrumAccuracyConstant n (Fintype.card J) t U V W * ζ ≤ ε) :
    spectrumTail (uniformBlockSpectrumCover J M n U V L ζ) (fun k => ‖∏ b, coeff b k‖) ≤ ε := by
  classical
  apply lengthAwareSpectrumCover_accuracy coeff _ (t := t)
    (a := majorArcSpectrumExponent n (Fintype.card J))
    (majorArcLengthConstant_pos n hU) hL hW
    (majorArcSpectrumConstant_nonneg n (Fintype.card J) U V) hζ hζ1 hε
  · unfold majorArcLengthExponent; omega
  · unfold uniformSpectrumBlockCount at hB; omega
  · unfold uniformSpectrumBlockCount at hB; omega
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hsize
  · intro δ hδ hδ1
    exact uniformMajorArcCover_card J M n hU hV hδ hδ1
  · exact hminor
  · exact haccuracy

theorem exists_uniformBlockSpectrum_level (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ uniformBlockSpectrumAccuracyConstant n j t U V W * ζ ≤ ε := by
  have hC := (majorArcLengthConstant_pos n hU).le
  exact exists_spectrum_retained_level (majorArcSpectrumConstant_nonneg n j U V)
    (show 0 ≤ W * (2 ^ majorArcLengthExponent n * majorArcLengthConstant n U) ^ t by positivity)
    hε (majorArcSpectrumExponent n j)

end Erdos3

end

section

namespace Erdos3

theorem polynomialGridCover_character {J : Type*} [Fintype J] [DecidableEq J]
    {M : ℕ} (hM : 0 < M) {C ζ : ℝ} (r : ℕ) (hC : 1 ≤ C) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (k : J → Fin M) (hk : k ∈ polynomialGridCover J M C r ζ) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (3 * C) ^ Fintype.card J / ζ ^ (r * Fintype.card J) ∧
      ∃ (a : J → ℤ) (ξ : J → ℝ), (∀ j, |ξ j| ≤ 2 * C / ζ ^ r) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ξ j / M := by
  have hX := one_le_inverse_power hC hζ hζ1 r
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ C / ζ ^ r by linarith)
  obtain ⟨D, hD, hDQ, a, ξ, hξ, he⟩ := rationalGridMajorBox_character hM k hk
  refine ⟨D, hD, ?_, a, ξ, ?_, he⟩
  · have hq : (⌈C / ζ ^ r⌉₊ : ℝ) + 1 ≤ 3 * (C / ζ ^ r) := by linarith
    apply (hDQ.trans (pow_le_pow_left₀ (by positivity) hq _)).trans_eq
    rw [← mul_div_assoc, div_pow, pow_mul]
  · intro j
    have hh := hξ j
    have heq : 2 * C / ζ ^ r = 2 * (C / ζ ^ r) := by ring
    rw [heq]
    linarith

theorem fullGrid_rational_character {J : Type*} [Fintype J]
    {M : ℕ} (hM : 0 < M) {A : ℝ} (hA : 0 ≤ A)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ A) (k : J → Fin M) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 1 + A ∧
      ∃ a : J → ℤ, ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D := by
  classical
  by_cases hj : Fintype.card J = 0
  · let : IsEmpty J := Fintype.card_eq_zero_iff.mp hj
    exact ⟨1, by omega, by norm_num; linarith, fun _ => 0, fun j => isEmptyElim j⟩
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hp : (M : ℝ) ≤ (M : ℝ) ^ Fintype.card J := by
      simpa only [pow_one] using pow_le_pow_right₀ hM1 (show 1 ≤ Fintype.card J by omega)
    refine ⟨M, hM, by linarith, fun j => (k j).val, ?_⟩
    intro j
    simp only [Int.cast_natCast]

noncomputable def uniformCharacterDenominatorBound (n j t : ℕ) (U V W ζ : ℝ) : ℝ :=
  1 + (3 * majorArcCoverConstant n j U V) ^ j / ζ ^ (majorArcCoverExponent n j * j) +
    W * majorArcLengthConstant n U ^ t / ζ ^ (majorArcLengthExponent n * t)

theorem uniformBlockSpectrumCover_character {J : Type*} [Fintype J] [DecidableEq J]
    {M : ℕ} (hM : 0 < M) (n t : ℕ) {U V W L ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (k : J → Fin M) (hk : k ∈ uniformBlockSpectrumCover J M n U V L ζ) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ uniformCharacterDenominatorBound n (Fintype.card J) t U V W ζ ∧
      ∃ (a : J → ℤ) (ξ : J → ℝ),
        (∀ j, |ξ j| ≤ 2 * majorArcCoverConstant n (Fintype.card J) U V / ζ ^ majorArcCoverExponent n (Fintype.card J)) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ξ j / M := by
  classical
  have hC := majorArcCoverConstant_one_le n (Fintype.card J) hU hV
  have hCL := (majorArcLengthConstant_pos n hU).le
  by_cases hl : majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ L
  · have hk' : k ∈ polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
        (majorArcCoverExponent n (Fintype.card J)) ζ := by
      simpa only [uniformBlockSpectrumCover, lengthAwareSpectrumCover, ite_eq_left hl] using hk
    obtain ⟨D, hD, hDb, a, ξ, hξ, he⟩ := polynomialGridCover_character hM _ hC hζ hζ1 k hk'
    refine ⟨D, hD, ?_, a, ξ, hξ, he⟩
    unfold uniformCharacterDenominatorBound
    have hs : 0 ≤ W * majorArcLengthConstant n U ^ t / ζ ^ (majorArcLengthExponent n * t) := by positivity
    linarith
  · have hb := length_small_grid_bound hW hL hsize (le_of_lt (lt_of_not_ge hl))
    obtain ⟨D, hD, hDb, a, ha⟩ := fullGrid_rational_character hM (by positivity) hb k
    refine ⟨D, hD, ?_, a, fun _ => 0, ?_, ?_⟩
    · unfold uniformCharacterDenominatorBound
      have hs : 0 ≤ (3 * majorArcCoverConstant n (Fintype.card J) U V) ^ Fintype.card J /
          ζ ^ (majorArcCoverExponent n (Fintype.card J) * Fintype.card J) := by positivity
      linarith
    · intro j
      simp only [abs_zero]
      positivity
    · intro j
      simpa only [zero_div, add_zero] using ha j

theorem grid_character_rescale {J : Type*} {R K D : ℕ} (hR : 0 < R)
    (k : J → Fin (R * K)) (a : J → ℤ) (ξ : J → ℝ) {H : ℝ}
    (hξ : ∀ j, |ξ j| ≤ H)
    (he : ∀ j, ((k j).val : ℝ) / (R * K) = (a j : ℝ) / D + ξ j / (R * K)) :
    ∃ ρ : J → ℝ, (∀ j, |ρ j| ≤ H) ∧
      ∀ j, ((k j).val : ℝ) / (R * K) = (a j : ℝ) / D + ρ j / K := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨fun j => ξ j / R, ?_, ?_⟩
  · intro j
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ R from Nat.cast_nonneg R)]
    exact (div_le_self (abs_nonneg _) hR1).trans (hξ j)
  · intro j
    simpa only [div_div] using he j

end Erdos3

end

section

namespace Erdos3

noncomputable def uniformScaledRetainedFrequencyBound (n d : ℕ) (U V ζ : ℝ) : ℝ :=
  (⌈majorArcCoverConstant n d U V / ζ ^ majorArcCoverExponent n d⌉₊ : ℝ)

noncomputable def uniformScaledRetainedDenominatorBound (n d t : ℕ) (U V W ζ : ℝ) : ℝ :=
  max ((uniformScaledRetainedFrequencyBound n d U V ζ + 1) ^ d)
    (W * majorArcLengthConstant n U ^ t / ζ ^ (majorArcLengthExponent n * t))

theorem uniformScaledRetainedFrequencyBound_nonneg (n d : ℕ) (U V ζ : ℝ) :
    0 ≤ uniformScaledRetainedFrequencyBound n d U V ζ := Nat.cast_nonneg _

theorem uniformScaledRetainedDenominatorBound_one_le (n d t : ℕ) (U V W ζ : ℝ) :
    1 ≤ uniformScaledRetainedDenominatorBound n d t U V W ζ := by
  apply (one_le_pow₀ (show 1 ≤ uniformScaledRetainedFrequencyBound n d U V ζ + 1 by
    linarith [uniformScaledRetainedFrequencyBound_nonneg n d U V ζ])).trans
  exact le_max_left _ _

theorem uniformBlockSpectrumCover_scaled_character {J : Type*} [Fintype J] [DecidableEq J]
    {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) (n t : ℕ) {U V W L ζ : ℝ}
    (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (k : J → Fin M) (hk : k ∈ uniformBlockSpectrumCover J M n U V L ζ) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ uniformScaledRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
      ∃ (a : J → ℤ) (ω : J → ℝ),
        (∀ j, |ω j| ≤ uniformScaledRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K :=
  lengthAwarePolynomialGrid_character hK hKM hL hW hsize k hk

theorem uniformBlockSpectrumCover_modes {J : Type*} [Fintype J] [DecidableEq J]
    {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) (n t : ℕ) {U V W L ζ : ℝ}
    (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ∃ (D : (J → Fin M) → ℕ) (a : (J → Fin M) → J → ℤ) (ω : (J → Fin M) → J → ℝ),
      (∀ k, 0 < D k) ∧ ∀ k ∈ uniformBlockSpectrumCover J M n U V L ζ,
        (D k : ℝ) ≤ uniformScaledRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
        (∀ j, |ω k j| ≤ uniformScaledRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a k j : ℝ) / D k + ω k j / K := by
  classical
  have hex (k : J → Fin M) : ∃ D : ℕ, 0 < D ∧ ∃ (a : J → ℤ) (ω : J → ℝ),
      k ∈ uniformBlockSpectrumCover J M n U V L ζ →
        (D : ℝ) ≤ uniformScaledRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
        (∀ j, |ω j| ≤ uniformScaledRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K := by
    by_cases hk : k ∈ uniformBlockSpectrumCover J M n U V L ζ
    · obtain ⟨D, hD, hb, a, ω, hω, he⟩ :=
        uniformBlockSpectrumCover_scaled_character hK hKM n t hL hW hsize k hk
      exact ⟨D, hD, a, ω, fun _ => ⟨hb, hω, he⟩⟩
    · exact ⟨1, Nat.zero_lt_one, 0, 0, fun h => (hk h).elim⟩
  choose D hD a ω h using hex
  exact ⟨D, a, ω, hD, h⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeRootTranslation
noncomputable section
namespace OAI

section

namespace Erdos3

def shiftScalarCube {I : Type*} (c : ℤ) (x : Option I → ℤ) : Option I → ℤ
  | none => c + x none
  | some i => x (some i)

def shiftScalarCubeResidues {I : Type*} (c : ℤ) (m : Option I → ℕ)
    (r : ∀ i, ZMod (m i)) : ∀ i, ZMod (m i)
  | none => r none - (c : ZMod (m none))
  | some i => r (some i)

theorem shiftScalarCube_value {I : Type*} [Fintype I]
    (c : ℤ) (x : Option I → ℤ) (t : Finset I) :
    integerScalarCubeValue (shiftScalarCube c x) t = c + integerScalarCubeValue x t := by
  simp only [integerScalarCubeValue, shiftScalarCube, add_assoc]

theorem shiftScalarCube_residues_iff {I : Type*} (c : ℤ) (m : Option I → ℕ)
    (r : ∀ i, ZMod (m i)) (x : Option I → ℤ) :
    (∀ i, ((shiftScalarCube c x i : ℤ) : ZMod (m i)) = r i) ↔
      ∀ i, ((x i : ℤ) : ZMod (m i)) = shiftScalarCubeResidues c m r i := by
  constructor
  · intro h i
    cases i with
    | none => simpa [shiftScalarCube, shiftScalarCubeResidues, eq_sub_iff_add_eq, add_comm] using h none
    | some i => exact h (some i)
  · intro h i
    cases i with
    | none => simpa [shiftScalarCube, shiftScalarCubeResidues, eq_sub_iff_add_eq, add_comm] using h none
    | some i => exact h (some i)

def supportedCubeCoordinates {q : ℕ} (p : (Fin q → ℤ) × ℤ) : Option (Fin q) → ℤ
  | none => p.2
  | some i => p.1 i

def supportedIntervalTranslateEquiv (q K : ℕ) (c : ℤ) :
    SupportedCube q (Set.Ico (0 : ℤ) (K : ℤ)) ≃
      SupportedCube q (Set.Ico c (c + K)) where
  toFun p := ⟨(p.val.1, c + p.val.2), fun ω => by
    have h := p.property ω
    change 0 ≤ p.val.2 + cubeShift p.val.1 ω ∧ p.val.2 + cubeShift p.val.1 ω < K at h
    change c ≤ c + p.val.2 + cubeShift p.val.1 ω ∧
      c + p.val.2 + cubeShift p.val.1 ω < c + K
    constructor <;> omega⟩
  invFun p := ⟨(p.val.1, p.val.2 - c), fun ω => by
    have h := p.property ω
    change c ≤ p.val.2 + cubeShift p.val.1 ω ∧ p.val.2 + cubeShift p.val.1 ω < c + K at h
    change 0 ≤ p.val.2 - c + cubeShift p.val.1 ω ∧
      p.val.2 - c + cubeShift p.val.1 ω < K
    constructor <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp

noncomputable def shiftedScalarCubeEquiv (q K : ℕ) (c : ℤ) :
    ↥(integerScalarCubeSet (Fin q) K) ≃ SupportedCube q (Set.Ico c (c + K)) :=
  (integerScalarCubeEquiv q K).trans (supportedIntervalTranslateEquiv q K c)

theorem shiftedScalarCubeEquiv_coordinates (q K : ℕ) (c : ℤ)
    (x : ↥(integerScalarCubeSet (Fin q) K)) :
    supportedCubeCoordinates (shiftedScalarCubeEquiv q K c x).val =
      shiftScalarCube c (fun i => (x.val i : ℤ)) := by
  funext i
  cases i <;> rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WindowGoodKernelBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_window_good_scalar_kernel_bound (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    ∃ s : I ↪ J, ∀ (M D : ℕ), 0 < M → ∀ hD : 0 < D, ∀ η : ℝ, 0 < η → ∃ B L₀ : ℕ,
      0 < B ∧ ∃ hsize : D * ((Fintype.card I + 1) * M) ≤ L₀,
      ∀ (L : ℕ) (hL : 0 < L) (hlarge : L₀ ≤ L) (K : J → ℕ)
        (hKL : ∀ j, K j ≤ L) (hDK : ∀ j, L ≤ D * K j)
        (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
        (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M),
        (FiniteProbabilityWeights.pi (fun j =>
          scalarCubeWindowWeights I L (K j) M D hL (hKL j) (hDK j)
            (m j) (r j) (hm j) (hmM j)
            (scalarCubeWindow_size hD (hsize.trans hlarge) (hDK j)))).eventProbability
              (fun x => ¬ GoodScalarKernelTuple s (1 / (B : ℝ)) B x) ≤ η := by
  obtain ⟨s, hs⟩ := exists_uniform_good_scalar_kernel_bound I J hJ
  refine ⟨s, fun M D hM hD η hη => ?_⟩
  let C := (scalarCubeResidueDensityCap I (M * D)) ^ Fintype.card J
  have hC : 0 < C := pow_pos (scalarCubeResidueDensityCap_pos I (M * D) (Nat.mul_pos hM hD)) _
  obtain ⟨B, L₁, hB, hL₁, hprob⟩ := hs (η / C) (div_pos hη hC)
  refine ⟨B, max L₁ (D * ((Fintype.card I + 1) * M)), hB, Nat.le_max_right _ _, ?_⟩
  intro L hL hlarge K hKL hDK m r hm hmM
  have hsize : ∀ j, (Fintype.card I + 1) * M ≤ K j := fun j =>
    scalarCubeWindow_size hD ((Nat.le_max_right _ _).trans hlarge) (hDK j)
  calc
    _ ≤ C * (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (fun x => ¬ GoodScalarKernelTuple s (1 / (B : ℝ)) B x) :=
      scalarCubeWindow_pi_eventProbability_le I J L M D K hL hKL hDK m r hm hmM hsize _
    _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left
      (hprob L hL ((Nat.le_max_left _ _).trans hlarge)) hC.le
    _ = η := by field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.UniformSpectrumSize
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def uniformBlockRetainedBias (n j t : ℕ) (U V W ε : ℝ) : ℝ :=
  min 1 (ε / (uniformBlockSpectrumAccuracyConstant n j t U V W + 1))

theorem uniformBlockRetainedBias_spec (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε : 0 < ε) :
    0 < uniformBlockRetainedBias n j t U V W ε ∧
      uniformBlockRetainedBias n j t U V W ε ≤ 1 ∧
      uniformBlockSpectrumAccuracyConstant n j t U V W *
        uniformBlockRetainedBias n j t U V W ε ≤ ε := by
  have hC := (majorArcLengthConstant_pos n hU).le
  have hA := majorArcSpectrumConstant_nonneg n j U V
  have hnonneg : 0 ≤ uniformBlockSpectrumAccuracyConstant n j t U V W := by
    unfold uniformBlockSpectrumAccuracyConstant
    positivity
  have hpos : 0 < uniformBlockRetainedBias n j t U V W ε :=
    lt_min (by norm_num) (div_pos hε (by linarith))
  refine ⟨hpos, min_le_left _ _, ?_⟩
  calc
    _ ≤ (uniformBlockSpectrumAccuracyConstant n j t U V W + 1) *
        uniformBlockRetainedBias n j t U V W ε :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (uniformBlockSpectrumAccuracyConstant n j t U V W + 1) *
        (ε / (uniformBlockSpectrumAccuracyConstant n j t U V W + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    _ = ε := by field_simp

theorem uniformSpectrumBlockCount_quadratic (n j s : ℕ) :
    uniformSpectrumBlockCount n j (s * j) ≤
      (4 * majorArcBiasExponent n + 4 * majorArcErrorExponent n + majorArcLengthExponent n * s + 1) *
        (j + 1) ^ 2 := by
  have hj : j ≤ (j + 1) ^ 2 := by nlinarith
  have hj2 : j ^ 2 ≤ (j + 1) ^ 2 := by nlinarith
  have h1 : 1 ≤ (j + 1) ^ 2 := by nlinarith
  unfold uniformSpectrumBlockCount majorArcSpectrumExponent majorArcCoverExponent
  have hm (x y : ℕ) : max x y ≤ x + y := max_le (by omega) (by omega)
  apply (Nat.add_le_add_right (hm _ _) 1).trans
  nlinarith [Nat.mul_le_mul_left (4 * majorArcBiasExponent n) hj2,
    Nat.mul_le_mul_left (4 * majorArcErrorExponent n) hj,
    Nat.mul_le_mul_left (majorArcLengthExponent n * s) hj]

theorem grid_size_power_bound {M K R D L : ℝ} {s j : ℕ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hMK : M ≤ R * K) (hKL : K ≤ D * L ^ s) :
    M ^ j ≤ (R * D) ^ j * L ^ (s * j) := by
  have hm : M ≤ (R * D) * L ^ s := by
    calc
      _ ≤ R * K := hMK
      _ ≤ R * (D * L ^ s) := mul_le_mul_of_nonneg_left hKL hR
      _ = _ := by ring
  calc
    _ ≤ ((R * D) * L ^ s) ^ j := pow_le_pow_left₀ hM hm j
    _ = _ := by rw [mul_pow, pow_mul]

end Erdos3

end

section

namespace Erdos3

theorem uniformBlockRetainedBias_eq (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε1 : ε ≤ 1) :
    uniformBlockRetainedBias n j t U V W ε =
      ε / (uniformBlockSpectrumAccuracyConstant n j t U V W + 1) := by
  have hC := (majorArcLengthConstant_pos n hU).le
  have hA := majorArcSpectrumConstant_nonneg n j U V
  have hnonneg : 0 ≤ uniformBlockSpectrumAccuracyConstant n j t U V W := by
    unfold uniformBlockSpectrumAccuracyConstant
    positivity
  apply min_eq_right
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

noncomputable def uniformSpectrumSizeConstant (n j t : ℕ) (U V W : ℝ) : ℝ :=
  (majorArcSpectrumConstant n j U V + W * majorArcLengthConstant n U ^ t) *
    (uniformBlockSpectrumAccuracyConstant n j t U V W + 1) ^
      max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t)

theorem uniformBlockSpectrumCardBudget_le_accuracy_power (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    uniformBlockSpectrumCardBudget n j t U V W (uniformBlockRetainedBias n j t U V W ε) ≤
      uniformSpectrumSizeConstant n j t U V W /
        ε ^ max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) := by
  obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n j t hU hW hε
  have hC := (majorArcLengthConstant_pos n hU).le
  have hA := majorArcSpectrumConstant_nonneg n j U V
  have hb : 0 ≤ W * majorArcLengthConstant n U ^ t := by positivity
  have ha := inverse_power_mono hA le_rfl hζ hζ1
    (le_max_left (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t))
  have hp := inverse_power_mono hb le_rfl hζ hζ1
    (le_max_right (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t))
  unfold uniformBlockSpectrumCardBudget
  apply (add_le_add ha hp).trans_eq
  rw [← add_div, uniformBlockRetainedBias_eq n j t hU hW hε1]
  simp only [uniformSpectrumSizeConstant, div_pow, div_div_eq_mul_div]

theorem uniformBlockSpectrumCover_polynomial_card (J : Type*) [Fintype J] [DecidableEq J]
    (M n t : ℕ) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ((uniformBlockSpectrumCover J M n U V L
      (uniformBlockRetainedBias n (Fintype.card J) t U V W ε)).card : ℝ) ≤
      uniformSpectrumSizeConstant n (Fintype.card J) t U V W /
        ε ^ max (majorArcSpectrumExponent n (Fintype.card J)) (majorArcLengthExponent n * t) := by
  obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n (Fintype.card J) t hU hW hε
  exact (uniformBlockSpectrumCover_card J M n t hU hV hW hL hζ hζ1 hsize).trans
    (uniformBlockSpectrumCardBudget_le_accuracy_power n (Fintype.card J) t hU hW hε hε1)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineWindowGoodKernelBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def integerStrideHom (m : ℤ) : ℤ →+ ℤ where
  toFun x := m * x
  map_zero' := mul_zero m
  map_add' := mul_add m

theorem integerStride_reflectsPairSums (m : ℤ) (hm : m ≠ 0) (Q : Set ℤ) :
    ReflectsPairSums (integerStrideHom m) Q := by
  intro a _ b _ c _ d _ h
  apply mul_left_cancel₀ hm
  simpa only [integerStrideHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_add] using h

noncomputable def integerProgressionSupport (c m : ℤ) (L : ℕ) : Finset ℤ :=
  translateSupport c ((Finset.Ico (0 : ℤ) (L : ℤ)).image (integerStrideHom m))

noncomputable def supportedIntervalProgressionEquiv (q L : ℕ) (c m : ℤ) (hm : m ≠ 0) :
    SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ)) ≃
      SupportedCube q (integerProgressionSupport c m L : Set ℤ) := by
  let e := supportedCubeEquiv (integerStride_reflectsPairSums m hm (Set.Ico 0 (L : ℤ))) q
  let e' : SupportedCube q (integerStrideHom m '' Set.Ico (0 : ℤ) (L : ℤ)) ≃
      SupportedCube q (((Finset.Ico (0 : ℤ) (L : ℤ)).image (integerStrideHom m)) : Set ℤ) :=
    Equiv.subtypeEquivRight (fun p => by simp only [Finset.coe_image, Finset.coe_Ico])
  exact (e.trans e').trans (supportedCubeTranslateEquiv q _ c)

theorem supportedIntervalProgressionEquiv_value (q L : ℕ) (c m : ℤ) (hm : m ≠ 0)
    (p : SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ))) :
    (supportedIntervalProgressionEquiv q L c m hm p).val =
      (fun i => m * p.val.1 i, c + m * p.val.2) := rfl

theorem integerScalarCubeWeights_progression_mean (q L : ℕ) (hL : 0 < L)
    (c m : ℤ) (hm : m ≠ 0) (f : ((Fin q → ℤ) × ℤ) → ℝ) :
    (integerScalarCubeWeights (Fin q) L hL).mean
        (fun x => f (fun i => m * (x (some i) : ℤ), c + m * (x none : ℤ))) =
      𝔼 p : SupportedCube q (integerProgressionSupport c m L : Set ℤ), f p.val := by
  calc
    _ = 𝔼 p : SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ)),
        f (fun i => m * p.val.1 i, c + m * p.val.2) :=
      integerScalarCubeWeights_supported_mean q L hL
        (fun p => f (fun i => m * p.1 i, c + m * p.2))
    _ = _ := Fintype.expect_equiv (supportedIntervalProgressionEquiv q L c m hm) _ _
      (fun _ => rfl)

end Erdos3

end

section

namespace Erdos3

abbrev TranslatedResidueSupportedCube (q K : ℕ) (c : ℤ) (m : Option (Fin q) → ℕ)
    (r : ∀ i, ZMod (m i)) :=
  {p : SupportedCube q (Set.Ico c (c + K)) //
    ∀ i, ((supportedCubeCoordinates p.val i : ℤ) : ZMod (m i)) = r i}

noncomputable def shiftedScalarCubeResidueEquiv (q K : ℕ) (c : ℤ)
    (m : Option (Fin q) → ℕ) (r : ∀ i, ZMod (m i)) :
    ↥((integerScalarCubeSet (Fin q) K) ∩
      scalarCubeResidueSet (Fin q) K m (shiftScalarCubeResidues c m r)) ≃
      TranslatedResidueSupportedCube q K c m r := by
  let e := shiftedScalarCubeEquiv q K c
  refine {
    toFun := fun x => ⟨e ⟨x.val, (Finset.mem_inter.mp x.property).1⟩, ?_⟩
    invFun := fun y => ⟨(e.symm y.val).val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change ∀ i, ((supportedCubeCoordinates (shiftedScalarCubeEquiv q K c
      ⟨x.val, (Finset.mem_inter.mp x.property).1⟩).val i : ℤ) : ZMod (m i)) = r i
    rw [shiftedScalarCubeEquiv_coordinates]
    exact (shiftScalarCube_residues_iff c m r _).mpr
      ((mem_scalarCubeResidueSet K m (shiftScalarCubeResidues c m r) x.val).mp
        (Finset.mem_inter.mp x.property).2)
  · refine Finset.mem_inter.mpr ⟨(e.symm y.val).property, ?_⟩
    apply (mem_scalarCubeResidueSet K m (shiftScalarCubeResidues c m r) _).mpr
    apply (shiftScalarCube_residues_iff c m r _).mp
    rw [← shiftedScalarCubeEquiv_coordinates]
    simpa only [e, Equiv.apply_symm_apply] using y.property
  · intro x
    apply Subtype.ext
    change (e.symm (e ⟨x.val, (Finset.mem_inter.mp x.property).1⟩)).val = x.val
    rw [e.symm_apply_apply]
  · intro y
    apply Subtype.ext
    change e (e.symm y.val) = y.val
    exact e.apply_symm_apply y.val

theorem shiftedScalarCubeResidueEquiv_coordinates (q K : ℕ) (c : ℤ)
    (m : Option (Fin q) → ℕ) (r : ∀ i, ZMod (m i))
    (x : ↥((integerScalarCubeSet (Fin q) K) ∩
      scalarCubeResidueSet (Fin q) K m (shiftScalarCubeResidues c m r))) :
    supportedCubeCoordinates (shiftedScalarCubeResidueEquiv q K c m r x).val.val =
      shiftScalarCube c (fun i => (x.val i : ℤ)) := by
  funext i
  cases i <;> rfl

end Erdos3

end

section

namespace Erdos3

theorem mem_integerProgressionSupport_iff (c : ℤ) (m H : ℕ) (hm : 0 < m) (x : ℤ) :
    x ∈ integerProgressionSupport c (m : ℤ) H ↔
      c ≤ x ∧ x < c + (m * H : ℕ) ∧ (x : ZMod m) = (c : ZMod m) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rw [integerProgressionSupport, mem_translateSupport, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' := Finset.mem_Ico.mp hy
    change (m : ℤ) * y = x - c at he
    have hx : x = c + (m : ℤ) * y := by omega
    constructor
    · nlinarith
    constructor
    · push_cast
      nlinarith
    · rw [hx]
      simp
  · rintro ⟨hlo, hhi, hr⟩
    have hz : ((x - c : ℤ) : ZMod m) = 0 := by simp [hr]
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - c) m).mp hz
    have hy0 : 0 ≤ y := by nlinarith
    have hyH : y < H := by push_cast at hhi; nlinarith
    exact ⟨y, Finset.mem_Ico.mpr ⟨hy0, hyH⟩, hy.symm⟩

def progressionCubeResidues (q m : ℕ) (c : ℤ) : Option (Fin q) → ZMod m
  | none => (c : ZMod m)
  | some _ => 0

noncomputable def progressionResidueSupportedCubeEquiv (q m H : ℕ) (c : ℤ) (hm : 0 < m) :
    SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ) ≃
      TranslatedResidueSupportedCube q (m * H) c (fun _ => m) (progressionCubeResidues q m c) where
  toFun p := by
    let p' : SupportedCube q (Set.Ico c (c + (m * H : ℕ))) := ⟨p.val, fun ω => by
      have h := (mem_integerProgressionSupport_iff c m H hm _).mp (p.property ω)
      exact ⟨h.1, h.2.1⟩⟩
    refine ⟨p', ?_⟩
    intro i
    cases i with
    | none => exact ((mem_integerProgressionSupport_iff c m H hm _).mp p.base_mem).2.2
    | some i =>
      have h0 := ((mem_integerProgressionSupport_iff c m H hm _).mp p.base_mem).2.2
      have hi := ((mem_integerProgressionSupport_iff c m H hm _).mp (p.axis_mem i)).2.2
      change (p.val.1 i : ZMod m) = 0
      push_cast at hi
      rw [h0] at hi
      exact add_left_cancel (hi.trans (add_zero _).symm)
  invFun p := by
    refine ⟨p.val.val, fun ω => ?_⟩
    apply (mem_integerProgressionSupport_iff c m H hm _).mpr
    have h := p.val.property ω
    refine ⟨h.1, h.2, ?_⟩
    have h0 : (p.val.val.2 : ZMod m) = (c : ZMod m) := p.property none
    have hi (i : Fin q) : (p.val.val.1 i : ZMod m) = 0 := p.property (some i)
    simp only [Int.cast_add, h0, cubeShift, Int.cast_sum, apply_ite, hi, Int.cast_zero, ite_self,
      Finset.sum_const_zero, add_zero]
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; apply Subtype.ext; rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def affineScalarCubeWindowWeights (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (c : ℤ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) :
    FiniteProbabilityWeights (IntegerScalarCubeBox I L) :=
  scalarCubeWindowWeights I L K M D hL hKL hDK m (shiftScalarCubeResidues c m r) hm hmM hsize

theorem affineScalarCubeWindowWeights_supported_mean (q L K M D : ℕ) (c : ℤ)
    (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option (Fin q) → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card (Fin q) + 1) * M ≤ K) (f : (Option (Fin q) → ℤ) → ℝ) :
    (affineScalarCubeWindowWeights (Fin q) L K M D c hL hKL hDK m r hm hmM hsize).mean
        (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
      𝔼 p : TranslatedResidueSupportedCube q K c m r, f (supportedCubeCoordinates p.val.val) := by
  classical
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hK : 0 < K := (Nat.mul_pos (Nat.succ_pos _) hM).trans_le hsize
  unfold affineScalarCubeWindowWeights
  rw [scalarCubeWindowWeights_small_mean (Fin q) L K M D hL hK hKL hDK,
    scalarCubeResidueWeights_mean]
  apply Fintype.expect_equiv (shiftedScalarCubeResidueEquiv q K c m r)
  intro x
  rw [shiftedScalarCubeResidueEquiv_coordinates]
  rfl

theorem affineScalarCubeWindowWeights_weight_le (I : Type*) [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (c : ℤ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) (x : IntegerScalarCubeBox I L) :
    (affineScalarCubeWindowWeights I L K M D c hL hKL hDK m r hm hmM hsize).weight x ≤
      scalarCubeResidueDensityCap I (M * D) * (integerScalarCubeWeights I L hL).weight x :=
  scalarCubeWindowWeights_weight_le I L K M D hL hKL hDK m (shiftScalarCubeResidues c m r) hm hmM hsize x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem affineScalarCubeWindowWeights_progression_mean (q L m H M D : ℕ) (c : ℤ)
    (hL : 0 < L) (hm : 0 < m) (hmM : m ≤ M) (hKL : m * H ≤ L) (hDK : L ≤ D * (m * H))
    (hsize : (Fintype.card (Fin q) + 1) * M ≤ m * H) (f : (Option (Fin q) → ℤ) → ℝ) :
    (affineScalarCubeWindowWeights (Fin q) L (m * H) M D c hL hKL hDK
      (fun _ => m) (progressionCubeResidues q m c) (fun _ => hm) (fun _ => hmM) hsize).mean
        (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
      𝔼 p : SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ),
        f (supportedCubeCoordinates p.val) := by
  rw [affineScalarCubeWindowWeights_supported_mean]
  exact (Fintype.expect_equiv (progressionResidueSupportedCubeEquiv q m H c hm) _ _
    (fun _ => rfl)).symm

end Erdos3

end

section

namespace Erdos3

theorem scalarKernelCutoff_window_size (I J : Type*) [Fintype I] [Fintype J]
    {M D L K : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η)
    (hlarge : scalarKernelCutoff I J M D η ≤ L) (hDK : L ≤ D * K) :
    (Fintype.card I + 1) * M ≤ K :=
  scalarCubeWindow_size hD ((scalarKernelCutoff_bounds I J hM hD hη).2.2.1.trans hlarge) hDK

theorem affineKernel_explicit_probability_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) (s : I ↪ J)
    {M D L : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hL : 0 < L)
    (hlarge : scalarKernelCutoff I J M D η ≤ L) (K : J → ℕ)
    (hKL : ∀ j, K j ≤ L) (hDK : ∀ j, L ≤ D * K j) (c : J → ℤ)
    (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M) :
    (FiniteProbabilityWeights.pi (fun j =>
      affineScalarCubeWindowWeights I L (K j) M D (c j) hL (hKL j) (hDK j)
        (m j) (r j) (hm j) (hmM j) (scalarKernelCutoff_window_size I J hM hD hη hlarge (hDK j)))).eventProbability
      (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
        (scalarKernelCutoff I J M D η) x) ≤ η := by
  let C := scalarKernelConditioningConstant I J M D
  have hC : 0 < C := scalarKernelConditioningConstant_pos I J hM hD
  have h := scalarCubeWindow_pi_eventProbability_le I J L M D K hL hKL hDK m
    (fun j => shiftScalarCubeResidues (c j) (m j) (r j)) hm hmM
    (fun j => scalarKernelCutoff_window_size I J hM hD hη hlarge (hDK j))
    (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
      (scalarKernelCutoff I J M D η) x)
  apply h.trans
  calc
    _ ≤ C * scalarKernelAdjustedAccuracy I J M D η := mul_le_mul_of_nonneg_left
      (scalarKernel_explicit_probability_le I J hJ s hM hD hη hL hlarge) hC.le
    _ = η := by
      change C * (η / C) = η
      field_simp

end Erdos3

end

section

namespace Erdos3

theorem exists_affine_window_good_scalar_kernel_bound (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2)) :
    ∃ s : I ↪ J, ∀ (M D : ℕ), 0 < M → ∀ hD : 0 < D, ∀ η : ℝ, 0 < η → ∃ B L₀ : ℕ,
      0 < B ∧ ∃ hsize : D * ((Fintype.card I + 1) * M) ≤ L₀,
      ∀ (L : ℕ) (hL : 0 < L) (hlarge : L₀ ≤ L) (K : J → ℕ)
        (hKL : ∀ j, K j ≤ L) (hDK : ∀ j, L ≤ D * K j) (c : J → ℤ)
        (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
        (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M),
        (FiniteProbabilityWeights.pi (fun j =>
          affineScalarCubeWindowWeights I L (K j) M D (c j) hL (hKL j) (hDK j)
            (m j) (r j) (hm j) (hmM j)
            (scalarCubeWindow_size hD (hsize.trans hlarge) (hDK j)))).eventProbability
              (fun x => ¬ GoodScalarKernelTuple s (1 / (B : ℝ)) B x) ≤ η := by
  obtain ⟨s, hs⟩ := exists_window_good_scalar_kernel_bound I J hJ
  refine ⟨s, fun M D hM hD η hη => ?_⟩
  obtain ⟨B, L₀, hB, hsize, hprob⟩ := hs M D hM hD η hη
  refine ⟨B, L₀, hB, hsize, ?_⟩
  intro L hL hlarge K hKL hDK c m r hm hmM
  exact hprob L hL hlarge K hKL hDK m (fun j => shiftScalarCubeResidues (c j) (m j) (r j)) hm hmM

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseProgressionInnerFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem balanced_product_side_power {J : Type*} [Fintype J] (L : J → ℝ)
    {K D B : ℝ} (hD : 0 ≤ D) (hL : ∀ j, 0 ≤ L j)
    (hvolume : K ≤ D * ∏ j, L j) (j : J) (hbalance : ∀ i, L i ≤ B * L j) :
    K ≤ (D * B ^ Fintype.card J) * (L j) ^ Fintype.card J := by
  calc
    _ ≤ D * ∏ i, L i := hvolume
    _ ≤ D * ∏ _i : J, B * L j := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => hL i) (fun i _ => hbalance i)) hD
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, mul_pow]; ring

theorem side_power_after_width_loss {K X L B D : ℝ} {s : ℕ}
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hK : K ≤ D * X ^ s) (hwidth : X ≤ B * L) :
    K ≤ (D * B ^ s) * L ^ s := by
  calc
    _ ≤ D * X ^ s := hK
    _ ≤ D * (B * L) ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hwidth s) hD
    _ = _ := by rw [mul_pow]; ring

theorem moderate_coefficient_side_power {A L K : ℝ} {C D h : ℕ}
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hh : 0 < h)
    (hscale : K ≤ L ^ C) (hrange : L ≤ A ^ D) (hcoefficient : A ^ h ≤ K / L ^ h) :
    K ≤ (K / L ^ h) ^ (D * C) := by
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  have hAh : A ≤ A ^ h := by
    simpa only [pow_one] using pow_le_pow_right₀ hA hh
  have ha : A ≤ K / L ^ h := hAh.trans hcoefficient
  have hl : L ≤ (K / L ^ h) ^ D :=
    hrange.trans (pow_le_pow_left₀ hA0 ha D)
  calc
    _ ≤ L ^ C := hscale
    _ ≤ ((K / L ^ h) ^ D) ^ C := pow_le_pow_left₀ hL hl C
    _ = _ := (pow_mul _ D C).symm

theorem log_scale_range_power {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (D : ℕ)
    (hrange : Real.log L ≤ D * Real.log A) : L ≤ A ^ D := by
  apply (Real.log_le_log_iff hL (pow_pos hA D)).mp
  simpa only [Real.log_pow] using hrange

theorem exists_minimum_side_power {J : Type*} [Fintype J] [Nonempty J]
    (L : J → ℕ) {K E : ℝ} {s : ℕ} (hL : ∀ j, 0 < L j)
    (hpower : ∀ j, K ≤ E * (L j : ℝ) ^ s) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ L j) ∧ K ≤ E * (m : ℝ) ^ s := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  exact ⟨L j, hL j, fun i => hj i (Finset.mem_univ i), hpower j⟩

theorem scaled_grid_volume_bound {R K P D : ℝ} (hR : 0 ≤ R) (hP : 0 < P)
    (hvolume : K ≤ D * P) : (R * K) / P ≤ R * D := by
  apply (div_le_iff₀ hP).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hvolume hR]

end Erdos3

end

section

namespace Erdos3

theorem card_integerProgressionSupport (c : ℤ) (m H : ℕ) (hm : 0 < m) :
    (integerProgressionSupport c (m : ℤ) H).card = H := by
  unfold integerProgressionSupport
  rw [card_translateSupport, Finset.card_image_of_injective]
  · simp
  · intro x y h
    apply mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
    exact h

theorem integerProgressionSupport_point (c : ℤ) (m H : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < H) :
    c + (m : ℤ) * j ∈ integerProgressionSupport c (m : ℤ) H := by
  apply (mem_integerProgressionSupport_iff c m H hm _).mpr
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hj' : (j : ℤ) < H := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg hm'.le (Int.natCast_nonneg j)
    omega
  · push_cast
    nlinarith
  · simp

theorem progression_endpoint_bounds {L m H : ℕ} {c δ : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hH : 2 ≤ H) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hlast : c + (m : ℝ) * ((H : ℝ) - 1) < L)
    (hdense : δ * L ≤ H) :
    δ * L ≤ (m * H : ℕ) ∧ ((m * H : ℕ) : ℝ) < 2 * L ∧
      m ≤ ⌈2 / δ⌉₊ ∧ |c| ≤ δ⁻¹ * (m * H : ℕ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hmlast : (m : ℝ) * ((H : ℝ) - 1) < L := by linarith
  have hmL : (m : ℝ) < L := by nlinarith
  have hwidth : (m : ℝ) * H < 2 * L := by nlinarith
  have hlower : δ * L ≤ (m : ℝ) * H := hdense.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) H])
  have hprod : ((m : ℝ) * δ) * L < 2 * L := by
    have he := mul_le_mul_of_nonneg_left hdense (Nat.cast_nonneg (α := ℝ) m)
    nlinarith only [he, hwidth]
  have hstride : (m : ℝ) < 2 / δ :=
    (lt_div_iff₀ hδ).mpr ((mul_lt_mul_iff_left₀ hL0).mp hprod)
  have hcL : c ≤ L := by nlinarith
  have hLwidth : (L : ℝ) ≤ ((m : ℝ) * H) / δ := (le_div_iff₀ hδ).mpr (by nlinarith only [hlower])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using hlower
  · simpa only [Nat.cast_mul] using hwidth
  · exact_mod_cast hstride.le.trans (Nat.le_ceil (2 / δ))
  · rw [abs_of_nonneg hc]
    simpa only [Nat.cast_mul, div_eq_mul_inv, mul_comm] using hcL.trans hLwidth

theorem progression_slice_geometry {L m H : ℕ} (c : ℤ)
    (hL : 0 < L) (hm : 0 < m) (hH : 2 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (hsubset : integerProgressionSupport c (m : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (hdense : δ * L ≤ ((integerProgressionSupport c (m : ℤ) H).card : ℝ)) :
    δ * L ≤ (m * H : ℕ) ∧ ((m * H : ℕ) : ℝ) < 2 * L ∧
      m ≤ ⌈2 / δ⌉₊ ∧ |(c : ℝ)| ≤ δ⁻¹ * (m * H : ℕ) := by
  have hbase := hsubset (integerProgressionSupport_point c m H hm 0 (by omega))
  have hlast := hsubset (integerProgressionSupport_point c m H hm (H - 1) (by omega))
  have hc0 : 0 ≤ c := by simpa only [Nat.cast_zero, mul_zero, add_zero] using (Finset.mem_Ico.mp hbase).1
  have hh : (c : ℝ) + (m : ℝ) * ((H - 1 : ℕ) : ℝ) < L := by
    exact_mod_cast (Finset.mem_Ico.mp hlast).2
  rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one] at hh
  rw [card_integerProgressionSupport c m H hm] at hdense
  exact progression_endpoint_bounds hL hm hH hδ (by exact_mod_cast hc0) hh hdense

end Erdos3

end

section

namespace Erdos3

theorem integerProgressionSupport_reindex (r m a H : ℕ) :
    integerProgressionSupport ((r : ℤ) + m * a) m H =
      (Finset.Ico (a : ℤ) (a + H)).image (fun x => (r : ℤ) + m * x) := by
  have he : Finset.Ico (a : ℤ) (a + H) =
      (Finset.Ico (0 : ℤ) H).image (fun x => (a : ℤ) + x) := by
    simpa only [add_zero] using (Finset.image_add_left_Ico (0 : ℤ) H (a : ℤ)).symm
  rw [he, Finset.image_image]
  unfold integerProgressionSupport translateSupport
  rw [Finset.image_image]
  congr 1
  funext x
  change (r : ℤ) + m * a + m * x = r + m * (a + x)
  ring

theorem exists_bounded_progression_reindex {N m H : ℕ} (c : ℤ)
    (hm : 0 < m) (hH : 0 < H) {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hsub : integerProgressionSupport c m H ⊆ Finset.Ico (0 : ℤ) N)
    (hdense : δ * N ≤ (H : ℝ)) :
    ∃ d r a : ℕ, 0 < d ∧ d ≤ ⌈2 / δ⌉₊ ∧ r < ⌈2 / δ⌉₊ ∧ a + H ≤ N ∧
      integerProgressionSupport c m H =
        (Finset.Ico (a : ℤ) (a + H)).image (fun x => (r : ℤ) + d * x) := by
  have hbase := hsub (integerProgressionSupport_point c m H hm 0 hH)
  simp only [Nat.cast_zero, mul_zero, add_zero, Finset.mem_Ico] at hbase
  have hc : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hbase.1
  have hcN : c.toNat < N := by omega
  have hN : 0 < N := by omega
  have hM : 1 ≤ ⌈2 / δ⌉₊ := by
    have h1 : (1 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  by_cases hsingle : H = 1
  · subst H
    refine ⟨1, 0, c.toNat, by omega, hM, by omega, by omega, ?_⟩
    have he := integerProgressionSupport_reindex 0 1 c.toNat 1
    simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_add, hc] at he
    simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_add, hc]
    rw [← he]
    have hz : Finset.Ico (0 : ℤ) 1 = {0} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    simp [integerProgressionSupport, translateSupport, hz, integerStrideHom]
  · have hgeom := progression_slice_geometry c hN hm (by omega) hδ hsub
      (by simpa only [card_integerProgressionSupport c m H hm] using hdense)
    let a := c.toNat / m
    let r := c.toNat % m
    have hmM := hgeom.2.2.1
    have hr : r < m := Nat.mod_lt _ hm
    have ha : a ≤ c.toNat := Nat.div_le_self _ _
    have hlast := hsub (integerProgressionSupport_point c m H hm (H - 1) (by omega))
    have hlastN : c.toNat + m * (H - 1) < N := by
      have ht := (Finset.mem_Ico.mp hlast).2
      rw [← hc] at ht
      exact_mod_cast ht
    have hmul : H - 1 ≤ m * (H - 1) := by nlinarith
    have hrepr : c = (r : ℤ) + m * a := by
      rw [← hc]
      exact_mod_cast (Nat.mod_add_div c.toNat m).symm
    refine ⟨m, r, a, hm, hmM, hr.trans_le hmM, by omega, ?_⟩
    rw [hrepr]
    exact integerProgressionSupport_reindex r m a H

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem progressionFamily_geometric_bounds {g : ℕ} (L m H : Fin g → ℕ) (c : Fin g → ℤ)
    (hL : ∀ j, 0 < L j) (hm : ∀ j, 0 < m j) (hH : ∀ j, 2 ≤ H j) {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (m j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (m j : ℤ) (H j)).card : ℝ))
    {K F D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hupper : (∏ j, (L j : ℝ)) ≤ F * K) (hlower : K ≤ D * ∏ j, (L j : ℝ))
    (p : ℕ) (hpower : ∀ j, K ≤ E * (L j : ℝ) ^ p) :
    (∀ j, m j ≤ ⌈2 / δ⌉₊) ∧
    (∀ j, |(c j : ℝ)| ≤ δ⁻¹ * (m j * H j : ℕ)) ∧
    (∏ j, ((m j * H j : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ g * F) * K ∧
    K ≤ (D * (δ⁻¹) ^ g) * (∏ j, ((m j * H j : ℕ) : ℝ)) ∧
    ∀ j, K ≤ (E * (δ⁻¹) ^ p) * ((m j * H j : ℕ) : ℝ) ^ p := by
  have hs j := progression_slice_geometry (c j) (hL j) (hm j) (hH j) hδ (hsubset j) (hdense j)
  have hside (j) : (L j : ℝ) ≤ δ⁻¹ * (m j * H j : ℕ) := by
    have hh : (L j : ℝ) ≤ ((m j * H j : ℕ) : ℝ) / δ :=
      (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using (hs j).1)
    simpa only [div_eq_mul_inv, mul_comm] using hh
  refine ⟨fun j => (hs j).2.2.1, fun j => (hs j).2.2.2, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∏ j, 2 * (L j : ℝ) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun j _ => (hs j).2.1.le)
      _ = (2 : ℝ) ^ g * ∏ j, (L j : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ g * (F * K) := mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ D * ∏ j, (L j : ℝ) := hlower
      _ ≤ D * ∏ j, δ⁻¹ * ((m j * H j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hside j)) hD
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
  · intro j
    exact side_power_after_width_loss hE (Nat.cast_nonneg _) (hpower j) (hside j)

end Erdos3

end

section

namespace Erdos3

theorem progression_slice_endpoint_geometry {L step H : ℕ} (c : ℤ)
    (hL : 0 < L) (hstep : 0 < step) (hH : 2 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (hdense : δ * L ≤ ((integerProgressionSupport c (step : ℤ) H).card : ℝ)) :
    let lower := (c : ℝ) / L
    let width := (step : ℝ) * ((H : ℝ) - 1) / L
    0 ≤ lower ∧ δ / 2 ≤ width ∧ |lower| + |width| ≤ 1 ∧
      (step : ℝ) / L ≤ 2 / ((H : ℝ) - 1) := by
  have hbase := hsubset (integerProgressionSupport_point c step H hstep 0 (by omega))
  have hlast := hsubset (integerProgressionSupport_point c step H hstep (H - 1) (by omega))
  have hc : (0 : ℝ) ≤ c := by
    have hh : 0 ≤ c := by simpa using (Finset.mem_Ico.mp hbase).1
    exact_mod_cast hh
  have hh : (c : ℝ) + (step : ℝ) * ((H : ℝ) - 1) < L := by
    have hh := (Finset.mem_Ico.mp hlast).2
    have he : (c : ℝ) + (step : ℝ) * ((H - 1 : ℕ) : ℝ) < L := by exact_mod_cast hh
    simpa only [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one] using he
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hstep1 : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  rw [card_integerProgressionSupport c step H hstep] at hdense
  have hwidth : δ / 2 ≤ (step : ℝ) * ((H : ℝ) - 1) / L := by
    apply (le_div_iff₀ hLp).mpr
    have h1 : (H : ℝ) / 2 ≤ (H : ℝ) - 1 := by linarith
    have h2 : (H : ℝ) - 1 ≤ (step : ℝ) * ((H : ℝ) - 1) := by nlinarith
    nlinarith
  have hw0 : 0 ≤ (step : ℝ) * ((H : ℝ) - 1) / L := (half_pos hδ).le.trans hwidth
  refine ⟨div_nonneg hc hLp.le, hwidth, ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg hc hLp.le), abs_of_nonneg hw0, ← add_div]
    exact (div_le_one hLp).mpr hh.le
  · apply (le_div_iff₀ (by linarith : 0 < (H : ℝ) - 1)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hLp).mpr
    linarith

theorem progression_slice_step_le_inverse_density {L step H : ℕ} (c : ℤ)
    (hL : 0 < L) (hstep : 0 < step) (hH : 2 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (hdense : δ * L ≤ ((integerProgressionSupport c (step : ℤ) H).card : ℝ)) :
    (step : ℝ) ≤ 4 / δ := by
  have hg := (progression_slice_endpoint_geometry c hL hstep hH hδ hsubset hdense).2.2.2
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hstep0 : (0 : ℝ) ≤ step := Nat.cast_nonneg _
  have he := (le_div_iff₀ (by linarith : 0 < (H : ℝ) - 1)).mp hg
  rw [div_mul_eq_mul_div] at he
  have he' := (div_le_iff₀ hLp).mp he
  rw [card_integerProgressionSupport c step H hstep] at hdense
  have hh := mul_le_mul_of_nonneg_left (show (H : ℝ) ≤ 2 * ((H : ℝ) - 1) by linarith) hstep0
  have hd := mul_le_mul_of_nonneg_left hdense hstep0
  apply (le_div_iff₀ hδ).mpr
  apply (mul_le_mul_iff_left₀ hLp).mp
  nlinarith only [he', hh, hd]

theorem progression_slice_stride_period_le_exp {L step H period : ℕ} (c : ℤ)
    (hL : 0 < L) (hstep : 0 < step) (hH : 2 ≤ H) {δ F T : ℝ} (hδ : 0 < δ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (hdense : δ * L ≤ ((integerProgressionSupport c (step : ℤ) H).card : ℝ))
    (hδF : δ⁻¹ ≤ Real.exp F) (hperiod : (period : ℝ) ≤ Real.exp T) :
    ((step * period : ℕ) : ℝ) ≤ Real.exp (F + T + 4) := by
  have hs := progression_slice_step_le_inverse_density c hL hstep hH hδ hsubset hdense
  rw [div_eq_mul_inv] at hs
  rw [Nat.cast_mul]
  calc
    _ ≤ (4 * Real.exp F) * Real.exp T := mul_le_mul
      (hs.trans (mul_le_mul_of_nonneg_left hδF (by norm_num))) hperiod
      (Nat.cast_nonneg _) (by positivity)
    _ ≤ (Real.exp 4 * Real.exp F) * Real.exp T := by
      gcongr
      linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem progression_endpoint_index_error {H : ℕ} (hH : 2 ≤ H) (j : Fin H) :
    |(j.val : ℝ) / (H : ℝ) - (j.val : ℝ) / ((H : ℝ) - 1)| ≤ 1 / (H : ℝ) := by
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hH1 : 0 < (H : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hj : (j.val : ℝ) ≤ (H : ℝ) - 1 := by
    have he : j.val + 1 ≤ H := j.isLt
    have he' : (j.val : ℝ) + 1 ≤ H := by exact_mod_cast he
    linarith
  have he : (j.val : ℝ) / (H : ℝ) - (j.val : ℝ) / ((H : ℝ) - 1) =
      -(j.val : ℝ) / ((H : ℝ) * ((H : ℝ) - 1)) := by field_simp; ring
  rw [he, abs_div, abs_neg, abs_of_nonneg hj0, abs_of_pos (mul_pos hH0 hH1)]
  apply (div_le_div_iff₀ (mul_pos hH0 hH1) hH0).mpr
  nlinarith

theorem progression_slice_endpoint_evaluation {L step H : ℕ} (hH : 2 ≤ H) (c : ℤ) (j : Fin H) :
    (c : ℝ) / L + ((step : ℝ) * ((H : ℝ) - 1) / L) *
      ((j.val : ℝ) / ((H : ℝ) - 1)) = ((c : ℝ) + (step : ℝ) * j.val) / L := by
  have hH1 : (H : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  field_simp

end Erdos3

end

section

namespace Erdos3

theorem integerProgressionSupport_singleton (c m : ℤ) :
    integerProgressionSupport c m 1 = {c} := by
  have hz : Finset.Ico (0 : ℤ) 1 = {0} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simp [integerProgressionSupport, translateSupport, hz, integerStrideHom]

theorem exists_same_stride_progression_reindex {N m H : ℕ} (c : ℤ)
    (hm : 0 < m) (hH : 0 < H)
    (hsub : integerProgressionSupport c m H ⊆ Finset.Ico (0 : ℤ) N) :
    ∃ r a : ℕ, r < m ∧ a + H ≤ N ∧
      integerProgressionSupport c m H =
        (Finset.Ico (a : ℤ) (a + H)).image (fun x => (r : ℤ) + m * x) := by
  have hbase := hsub (integerProgressionSupport_point c m H hm 0 hH)
  simp only [Nat.cast_zero, mul_zero, add_zero, Finset.mem_Ico] at hbase
  have hc : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hbase.1
  let a := c.toNat / m
  let r := c.toNat % m
  have ha : a ≤ c.toNat := Nat.div_le_self _ _
  have hlast := hsub (integerProgressionSupport_point c m H hm (H - 1) (by omega))
  have hlastN : c.toNat + m * (H - 1) < N := by
    have ht := (Finset.mem_Ico.mp hlast).2
    rw [← hc] at ht
    exact_mod_cast ht
  have hmul : H - 1 ≤ m * (H - 1) := by nlinarith
  have hrepr : c = (r : ℤ) + m * a := by
    rw [← hc]
    exact_mod_cast (Nat.mod_add_div c.toNat m).symm
  refine ⟨r, a, Nat.mod_lt _ hm, by omega, ?_⟩
  rw [hrepr]
  exact integerProgressionSupport_reindex r m a H

theorem exists_bounded_common_stride_reindex {I : Type*} (N H : I → ℕ) (c : I → ℤ)
    {m : ℕ} (hm : 0 < m) (hH : ∀ i, 0 < H i) {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hsub : ∀ i, integerProgressionSupport (c i) m (H i) ⊆ Finset.Ico (0 : ℤ) (N i))
    (hdense : ∀ i, δ * N i ≤ (H i : ℝ)) :
    ∃ d : ℕ, ∃ r a : I → ℕ, 0 < d ∧ d ≤ ⌈2 / δ⌉₊ ∧
      ∀ i, r i < ⌈2 / δ⌉₊ ∧ a i + H i ≤ N i ∧
        integerProgressionSupport (c i) m (H i) =
          (Finset.Ico (a i : ℤ) (a i + H i)).image (fun x => (r i : ℤ) + d * x) := by
  classical
  by_cases hlong : ∃ i, 2 ≤ H i
  · obtain ⟨i, hi⟩ := hlong
    have hbase := hsub i (integerProgressionSupport_point (c i) m (H i) hm 0 (hH i))
    have hNi : 0 < N i := by
      simp only [Nat.cast_zero, mul_zero, add_zero, Finset.mem_Ico] at hbase
      omega
    have hgeom := progression_slice_geometry (c i) hNi hm hi hδ (hsub i)
      (by simpa only [card_integerProgressionSupport (c i) m (H i) hm] using hdense i)
    choose r a hr ha he using fun i => exists_same_stride_progression_reindex (c i) hm (hH i) (hsub i)
    exact ⟨m, r, a, hm, hgeom.2.2.1, fun i => ⟨(hr i).trans_le hgeom.2.2.1, ha i, he i⟩⟩
  · have hsingle (i : I) : H i = 1 := by have := hH i; have := not_exists.mp hlong i; omega
    have he (i : I) : integerProgressionSupport (c i) m (H i) =
        integerProgressionSupport (c i) 1 (H i) := by simp only [hsingle i, integerProgressionSupport_singleton]
    have hsub1 (i : I) : integerProgressionSupport (c i) 1 (H i) ⊆ Finset.Ico (0 : ℤ) (N i) :=
      he i ▸ hsub i
    choose r a hr ha he' using fun i => exists_same_stride_progression_reindex (m := 1)
      (c i) zero_lt_one (hH i) (hsub1 i)
    have hM : 1 ≤ ⌈2 / δ⌉₊ := by
      have h1 : (1 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      exact_mod_cast h1.trans (Nat.le_ceil _)
    exact ⟨1, r, a, zero_lt_one, hM, fun i => ⟨(hr i).trans_le hM, ha i, (he i).trans (he' i)⟩⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_dense_progression_inner_family {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∃ D : Finset (Finset ℤ),
      (D.card : ℝ) ≤ Real.exp (6 * p + 22) ∧
      (∀ A ∈ D, ∃ c : ℤ, ∃ m H : ℕ, 0 < m ∧ A = integerProgressionSupport c m H) ∧
      ∀ (c : ℤ) (m H : ℕ), 0 < m → 0 < H →
        integerProgressionSupport c m H ⊆ Finset.Ico (0 : ℤ) N →
        Real.exp (-p) * N ≤ (H : ℝ) →
        ∃ A ∈ D, A.Nonempty ∧ A ⊆ integerProgressionSupport c m H ∧
          (H : ℝ) ≤ 2 * A.card ∧
          2 * (1 - (A.card : ℝ) / H) ≤ Real.exp (-p) := by
  obtain ⟨D, hcount, hshape, hcover⟩ :=
    exists_finite_inner_progression_family hp N ⌈2 / Real.exp (-p)⌉₊
  have hM : (⌈2 / Real.exp (-p)⌉₊ : ℝ) ≤ Real.exp (p + 2) := by
    rw [Real.exp_neg, div_inv_eq_mul]
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 / Real.exp (-p) by positivity)).le
    rw [Real.exp_neg, div_inv_eq_mul] at hceil
    have h1 := Real.one_le_exp hp
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      _ ≤ 3 * Real.exp p := by linarith
      _ ≤ Real.exp 2 * Real.exp p := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  refine ⟨D, ?_, ?_, ?_⟩
  · apply hcount.trans
    calc
      _ ≤ Real.exp (p + 2) ^ 2 * Real.exp (4 * p + 18) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2) (Real.exp_nonneg _)
      _ = _ := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · intro A hA
    obtain ⟨m, r, a, b, hm, _, _, rfl⟩ := hshape A hA
    refine ⟨(r : ℤ) + m * a, m, b - a, hm, ?_⟩
    by_cases hab : a ≤ b
    · have he : (a : ℤ) + (b - a : ℕ) = b := by omega
      rw [integerProgressionSupport_reindex, he]
    · have hi : Finset.Ico (a : ℤ) (b : ℤ) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simp [Nat.sub_eq_zero_of_le (by omega : b ≤ a), hi, integerProgressionSupport,
        translateSupport]
  · intro c m H hm hH hsub hdense
    obtain ⟨d, r, a, hd, hdM, hr, hend, he⟩ := exists_bounded_progression_reindex c hm hH
      (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) hsub hdense
    obtain ⟨A, hA, hAn, hAS, hhalf, herr⟩ := hcover a H d r hend hH hd hdM hr hdense
    exact ⟨A, hA, hAn, he.symm ▸ hAS, hhalf, herr⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PositiveModerateBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def positiveModerateLengthExponent (n : ℕ) : ℕ :=
  majorArcLengthExponent n + majorArcLengthExponent (n + 1)

noncomputable def positiveModerateLengthConstant (n : ℕ) (U : ℝ) : ℝ :=
  1 + majorArcLengthConstant n U + majorArcLengthConstant (n + 1) U

def positiveModerateCoverExponent (n j : ℕ) : ℕ :=
  majorArcLengthExponent (n + 1) + majorArcCoverExponent n j +
    majorArcCoverExponent (n + 1) j

noncomputable def positiveModerateCoverConstant (n j : ℕ) (U V : ℝ) : ℝ :=
  (1 + majorArcLengthConstant (n + 1) U) * majorArcCoverConstant n j U (4 * V) +
    majorArcCoverConstant (n + 1) j U V

theorem positiveModerateLengthConstant_pos (n : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    0 < positiveModerateLengthConstant n U := by
  have h0 := majorArcLengthConstant_pos n hU
  have h1 := majorArcLengthConstant_pos (n + 1) hU
  unfold positiveModerateLengthConstant
  positivity

theorem positiveModerateLengthExponent_pos (n : ℕ) :
    0 < positiveModerateLengthExponent n := by
  unfold positiveModerateLengthExponent majorArcLengthExponent
  omega

theorem positiveModerateLengthBudget_bounds (n : ℕ) {U ζ : ℝ}
    (hU : 1 ≤ U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤
      positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n ∧
    majorArcLengthConstant (n + 1) U / ζ ^ majorArcLengthExponent (n + 1) ≤
      positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n := by
  have h0 := majorArcLengthConstant_pos n hU
  have h1 := majorArcLengthConstant_pos (n + 1) hU
  have hC := (positiveModerateLengthConstant_pos n hU).le
  constructor
  · exact inverse_power_mono hC (by unfold positiveModerateLengthConstant; linarith)
      hζ hζ1 (by unfold positiveModerateLengthExponent; omega)
  · exact inverse_power_mono hC (by unfold positiveModerateLengthConstant; linarith)
      hζ hζ1 (by unfold positiveModerateLengthExponent; omega)

theorem positiveModerateCoverConstant_one_le (n j : ℕ) {U V : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) : 1 ≤ positiveModerateCoverConstant n j U V := by
  have hL := majorArcLengthConstant_pos (n + 1) hU
  have hS := majorArcCoverConstant_one_le n j hU (show 0 ≤ 4 * V by positivity)
  have hT := majorArcCoverConstant_one_le (n + 1) j hU hV
  unfold positiveModerateCoverConstant
  nlinarith

theorem positiveModerateCoverBudget_bounds (n j : ℕ) {U V ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    majorArcCoverConstant n j U (4 * V) / ζ ^ majorArcCoverExponent n j ≤
      positiveModerateCoverConstant n j U V / ζ ^ positiveModerateCoverExponent n j ∧
    majorArcCoverConstant (n + 1) j U V / ζ ^ majorArcCoverExponent (n + 1) j ≤
      positiveModerateCoverConstant n j U V / ζ ^ positiveModerateCoverExponent n j ∧
    (majorArcLengthConstant (n + 1) U / ζ ^ majorArcLengthExponent (n + 1)) *
        (majorArcCoverConstant n j U (4 * V) / ζ ^ majorArcCoverExponent n j) ≤
      positiveModerateCoverConstant n j U V / ζ ^ positiveModerateCoverExponent n j := by
  have hL := majorArcLengthConstant_pos (n + 1) hU
  have hS := majorArcCoverConstant_one_le n j hU (show 0 ≤ 4 * V by positivity)
  have hT := majorArcCoverConstant_one_le (n + 1) j hU hV
  have hC := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (positiveModerateCoverConstant_one_le n j hU hV)
  refine ⟨?_, ?_, ?_⟩
  · exact inverse_power_mono hC (by unfold positiveModerateCoverConstant; nlinarith)
      hζ hζ1 (by unfold positiveModerateCoverExponent; omega)
  · exact inverse_power_mono hC (by unfold positiveModerateCoverConstant; nlinarith)
      hζ hζ1 (by unfold positiveModerateCoverExponent; omega)
  · rw [div_mul_div_comm, ← pow_add]
    exact inverse_power_mono hC (by unfold positiveModerateCoverConstant; nlinarith)
      hζ hζ1 (by unfold positiveModerateCoverExponent; omega)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AmbientTentMass
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory CircleFourier
open scoped BigOperators Classical

theorem ambientTorusTent_integrable {G J : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Fintype J]
    (μ : Measure G) [IsFiniteMeasure μ] (f : G → J → UnitAddCircle) (hf : Continuous f) (q : ℕ) :
    Integrable (fun x => ambientTorusTent q (f x)) μ := by
  apply Integrable.of_bound ((ambientTorusTent_lipschitz q).continuous.comp hf).aestronglyMeasurable 1
  exact ae_of_all μ (fun x => by
    change ‖ambientTorusTent q (f x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (ambientTorusTent_range q (f x)).1]
    exact (ambientTorusTent_range q (f x)).2)

noncomputable def ambientTentMass {G J : Type*} [MeasurableSpace G] [Fintype J]
    (μ : Measure G) (f : G → J → UnitAddCircle) (q : ℕ) : ℝ := ∫ x, ambientTorusTent q (f x) ∂μ

theorem ambientTentMass_le_one {G J : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Fintype J]
    (μ : Measure G) [IsProbabilityMeasure μ] (f : G → J → UnitAddCircle) (hf : Continuous f) (q : ℕ) :
    ambientTentMass μ f q ≤ 1 := by
  have h := integral_mono (ambientTorusTent_integrable μ f hf q) (integrable_const (1 : ℝ))
    (fun x => (ambientTorusTent_range q (f x)).2)
  simpa only [ambientTentMass, integral_const, probReal_univ, one_smul] using h

theorem ambientTentMass_lower {G J : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] [Fintype J]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ (J → UnitAddCircle)) (hf : Continuous f) {q : ℕ} (hq : 0 < q) :
    1 / (2 * (q : ℝ) ^ Fintype.card J) ≤ ambientTentMass μ f q := by
  obtain ⟨a, ha⟩ := ambientTorus_image_cover f hq
  have hi (i : J → Fin q) : Integrable (fun x => ambientTorusTent q (f (x - a i))) μ :=
    ambientTorusTent_integrable μ _ (hf.comp (continuous_id.sub continuous_const)) q
  have htrans (i : J → Fin q) :
      (∫ x, ambientTorusTent q (f (x - a i)) ∂μ) = ambientTentMass μ f q := by
    simpa only [ambientTentMass, sub_eq_add_neg, add_comm] using
      integral_add_left_eq_self (μ := μ) (fun x => ambientTorusTent q (f x)) (-a i)
  have hpoint (x : G) : 1 / 2 ≤ ∑ i : J → Fin q, ambientTorusTent q (f (x - a i)) := by
    obtain ⟨i, hi⟩ := ha x
    have hsmall : ‖f (x - a i)‖ ≤ 2 / (q : ℝ) := by
      simpa only [map_sub, dist_eq_norm] using hi
    exact (ambientTorusTent_ge_half hq _ hsmall).trans
      (Finset.single_le_sum (fun j _ => (ambientTorusTent_range q (f (x - a j))).1) (Finset.mem_univ i))
  have hsum := integral_mono (integrable_const (1 / 2 : ℝ))
    (integrable_finsetSum _ (fun i _ => hi i)) hpoint
  rw [integral_finsetSum _ (fun i _ => hi i)] at hsum
  simp only [integral_const, probReal_univ, one_smul, htrans, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hsum
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ) ^ Fintype.card J)).mpr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.IntegralGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem integral_grid_allowance_le_exp (K d H l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((K * H ^ (d ^ 3) * l : ℕ) : ℝ) ≤ Real.exp ((p + (K + 5 : ℕ)) ^ (K + 5)) := by
  let C := K + 5
  let t : ℝ := p + C
  have ht : 5 ≤ t := by dsimp [t, C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hpt : p ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (Nat.cast_nonneg C)
  have hKt : (K : ℝ) ≤ t := by dsimp [t, C]; push_cast; linarith
  have htt : t ≤ t ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 1 ≤ 4)
  have hp4 : ((d ^ 3 : ℕ) : ℝ) * p ≤ t ^ 4 := by
    rw [Nat.cast_pow]
    calc
      _ ≤ p ^ 3 * p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d) hd 3) hp
      _ = p ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hp hpt 4
  have hlog : (K : ℝ) + (d ^ 3 : ℕ) * p + p ≤ t ^ C := by
    calc
      _ ≤ t ^ 4 + t ^ 4 + t ^ 4 := add_le_add (add_le_add (hKt.trans htt) hp4) (hpt.trans htt)
      _ = 3 * t ^ 4 := by ring
      _ ≤ t * t ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 5 := by ring
      _ ≤ t ^ C := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hK : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K : ℝ)]
  have hpow : ((H ^ (d ^ 3) : ℕ) : ℝ) ≤ Real.exp ((d ^ 3 : ℕ) * p) := by
    rw [Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg H) hH _
  calc
    _ ≤ Real.exp K * Real.exp ((d ^ 3 : ℕ) * p) * Real.exp p := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (mul_le_mul hK hpow (by positivity) (by positivity)) hl
        (by positivity) (by positivity)
    _ = Real.exp ((K : ℝ) + (d ^ 3 : ℕ) * p + p) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem exists_integral_grid_subgroup_exp (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
        0 < B ∧ l ∣ B ∧ (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        Λ ≤ Γ ∧ bchSubgroupCoordinates e Λ = scaledIntegerGrid B := by
  refine ⟨bchIntegralDenominatorBound s + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ l H p hl hc hinner hp hd hH hlp
  obtain ⟨B, Λ, hB, hdiv, hbound, hΛ, hcoords⟩ := exists_integral_grid_subgroup e hnil Γ l hl hc hinner
  exact ⟨B, Λ, hB, hdiv, (Nat.cast_le.mpr hbound).trans
    (integral_grid_allowance_le_exp _ _ _ _ hp hd hH hlp), hΛ, hcoords⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedAmbientTent
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem ambientTentMass_pos {G J : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] [Fintype J]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ (J → UnitAddCircle)) (hf : Continuous f) {q : ℕ} (hq : 0 < q) :
    0 < ambientTentMass μ f q :=
  lt_of_lt_of_le (by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity)
    (ambientTentMass_lower μ f hf hq)

theorem ambientTentMass_inv_le {G J : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] [Fintype J]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ (J → UnitAddCircle)) (hf : Continuous f) {q : ℕ} (hq : 0 < q) :
    1 / ambientTentMass μ f q ≤ 2 * (q : ℝ) ^ Fintype.card J := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ) ^ Fintype.card J)).mp
    (ambientTentMass_lower μ f hf hq)
  apply (div_le_iff₀ (ambientTentMass_pos μ f hf hq)).mpr
  nlinarith

noncomputable def normalizedAmbientTent {G J : Type*} [MeasurableSpace G] [Fintype J]
    (μ : Measure G) (f : G → J → UnitAddCircle) (q : ℕ) (x : J → UnitAddCircle) : ℝ :=
  ambientTorusTent q x / ambientTentMass μ f q

theorem normalizedAmbientTent_lipschitz {G J : Type*} [MeasurableSpace G] [Fintype J]
    (μ : Measure G) (f : G → J → UnitAddCircle) (q : ℕ)
    (hz : 0 < ambientTentMass μ f q)
    (hinv : 1 / ambientTentMass μ f q ≤ 2 * (q : ℝ) ^ Fintype.card J) :
    LipschitzWith ((q : ℝ≥0) ^ (Fintype.card J + 1)) (normalizedAmbientTent μ f q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  simp only [NNReal.coe_pow, NNReal.coe_natCast]
  change |ambientTorusTent q x / ambientTentMass μ f q -
    ambientTorusTent q y / ambientTentMass μ f q| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hz]
  have h := (ambientTorusTent_lipschitz (J := J) q).dist_le_mul x y
  rw [Real.dist_eq] at h
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  calc
    _ ≤ (((q : ℝ) / 4) * dist x y) / ambientTentMass μ f q := by
      apply div_le_div_of_nonneg_right _ hz.le
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] using h
    _ = ((q : ℝ) / 4 * (1 / ambientTentMass μ f q)) * dist x y := by ring
    _ ≤ ((q : ℝ) / 4 * (2 * (q : ℝ) ^ Fintype.card J)) * dist x y := by gcongr
    _ ≤ (q : ℝ) ^ (Fintype.card J + 1) * dist x y := by
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      nlinarith [pow_nonneg hq (Fintype.card J)]

theorem exists_normalized_ambient_tent {G J : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] [Fintype J]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ (J → UnitAddCircle)) (hf : Continuous f) {q : ℕ} (hq : 0 < q) :
    ∃ F : (J → UnitAddCircle) → ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 2 * (q : ℝ) ^ Fintype.card J) ∧
      LipschitzWith ((q : ℝ≥0) ^ (Fintype.card J + 1)) F ∧
      (∀ x, F x ≠ 0 → ‖x‖ < 4 / (q : ℝ)) ∧
      Integrable (fun x => F (f x)) μ ∧ (∫ x, F (f x) ∂μ) = 1 := by
  have hz := ambientTentMass_pos μ f hf hq
  have hi := ambientTentMass_inv_le μ f hf hq
  refine ⟨normalizedAmbientTent μ f q, ?_, normalizedAmbientTent_lipschitz μ f q hz hi, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (ambientTorusTent_range q x).1 hz.le, ?_⟩
    exact (div_le_div_of_nonneg_right (ambientTorusTent_range q x).2 hz.le).trans hi
  · intro x hx
    apply ambientTorusTent_support hq x
    intro he
    exact hx (by simp only [normalizedAmbientTent, he, zero_div])
  · exact (ambientTorusTent_integrable μ f hf q).div_const _
  · change (∫ x, ambientTorusTent q (f x) / ambientTentMass μ f q ∂μ) = 1
    rw [integral_div]
    exact div_self hz.ne'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CurrentLayerSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem bch_triple_sub_sum_mem_next_layer (k : ℕ) (a p d : L)
    (ha : a ∈ F.layer k) (hd : d ∈ F.layer k) :
    lieBCH s (lieBCH s a p) d - (a + p + d) ∈ F.layer (k + 1) := by
  have hp : p ∈ F.layer 1 := by simp only [F.one_eq_top, Submodule.mem_top]
  have hap : lieBCH s a p ∈ F.layer 1 := by
    simp only [F.one_eq_top, Submodule.mem_top]
  have h₁ := lieBCH_sub_add_mem F.lowerCentralSeries_eq_bot
    (F.layerIdeal (k + 1)) a p (F.lie_mem ha hp)
  have h₂ := lieBCH_sub_add_mem F.lowerCentralSeries_eq_bot
    (F.layerIdeal (k + 1)) (lieBCH s a p) d
    (by
      change ⁅lieBCH s a p, d⁆ ∈ F.layer (k + 1)
      simpa only [Nat.add_comm 1 k] using F.lie_mem hap hd)
  have h := (F.layer (k + 1)).add_mem h₂ h₁
  convert h using 1
  abel

theorem inv_mul_coord_mem_layer_of_quotient_eq (k : ℕ) (a b : F.Group)
    (h : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) a =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) b) :
    (a⁻¹ * b).coord ∈ F.layer k := by
  apply (lieQuotientMap_eq_zero (F.layerIdeal k) _).mp
  have hq : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) (a⁻¹ * b) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  exact congrArg NilpotentLieBCHGroup.coord hq

theorem mul_inv_coord_mem_layer_of_quotient_eq (k : ℕ) (a b : F.Group)
    (h : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) a =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) b) :
    (a * b⁻¹).coord ∈ F.layer k := by
  apply (lieQuotientMap_eq_zero (F.layerIdeal k) _).mp
  have hq : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) (a * b⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  exact congrArg NilpotentLieBCHGroup.coord hq

theorem normalized_splitting_sub_sum_mem_next_layer (k : ℕ)
    (E P R E₀ R₀ : F.Group)
    (hE : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) E₀ =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) E)
    (hR : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) R =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) R₀) :
    (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord -
      ((E₀⁻¹ * E).coord + P.coord + (R * R₀⁻¹).coord) ∈ F.layer (k + 1) := by
  have heq : E₀⁻¹ * (E * P * R) * R₀⁻¹ = (E₀⁻¹ * E) * P * (R * R₀⁻¹) := by
    simp only [mul_assoc]
  rw [heq]
  exact F.bch_triple_sub_sum_mem_next_layer k _ _ _
    (F.inv_mul_coord_mem_layer_of_quotient_eq k E₀ E hE)
    (F.mul_inv_coord_mem_layer_of_quotient_eq k R R₀ hR)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SigmaWeightDerivative
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {D : Type*} [Fintype D] [DecidableEq D] {I : D → Type*}
  [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]

omit [Fintype D] [∀ d, Fintype (I d)] in
theorem sigmaAxisCoordinates_single (d : D) (i : I d) :
    sigmaAxisCoordinates I (Pi.single ⟨d, i⟩ (1 : ℝ)) = Pi.single d (Pi.single i 1) := by
  ext e j
  by_cases he : e = d
  · subst e
    simp [sigmaAxisCoordinates, Pi.single_apply]
  · have hs : (⟨e, j⟩ : Σ d, I d) ≠ ⟨d, i⟩ := fun h => he (congrArg Sigma.fst h)
    simp [sigmaAxisCoordinates, Pi.single_eq_of_ne he, Pi.single_eq_of_ne hs]

theorem sigmaAxisWeight_coordinate_fderiv (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, ContDiff ℝ 1 (w d)) (x : (Σ d, I d) → ℝ) (d : D) (i : I d) :
    fderiv ℝ (sigmaAxisWeight w) x (Pi.single ⟨d, i⟩ 1) =
      fderiv ℝ (tensorCutoffWeight w) (sigmaAxisCoordinates I x) (Pi.single d (Pi.single i 1)) := by
  have hd := ((tensorCutoffWeight_contDiff w hw).differentiable one_ne_zero
    (sigmaAxisCoordinates I x)).hasFDerivAt.comp x (sigmaAxisCoordinates I).toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (tensorCutoffWeight w ∘ sigmaAxisCoordinates I) x (Pi.single ⟨d, i⟩ 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (tensorCutoffWeight w) (sigmaAxisCoordinates I x))
    (sigmaAxisCoordinates_single d i)

theorem sigmaAxisWeight_coordinate_integral (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, ContDiff ℝ 1 (w d)) (d : D) (i : I d) :
    (∫ x, |fderiv ℝ (sigmaAxisWeight w) x (Pi.single ⟨d, i⟩ 1)|) =
      (∫ y, |fderiv ℝ (w d) y (Pi.single i 1)|) * ∏ e ∈ Finset.univ.erase d, ∫ y, |w e y| := by
  simp_rw [sigmaAxisWeight_coordinate_fderiv w hw]
  rw [(sigmaAxisCoordinates_measurePreserving I).integral_comp
    (sigmaAxisCoordinates I).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => |fderiv ℝ (tensorCutoffWeight w) y (Pi.single d (Pi.single i 1))|)]
  exact tensorCutoffWeight_derivative_integral w hw d (Pi.single i 1)

theorem sigmaAxisWeight_coordinate_integral_le (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, ContDiff ℝ 1 (w d)) (hm : ∀ d, (∫ y, |w d y|) ≤ 1) (d : D) (i : I d) :
    (∫ x, |fderiv ℝ (sigmaAxisWeight w) x (Pi.single ⟨d, i⟩ 1)|) ≤
      ∫ y, |fderiv ℝ (w d) y (Pi.single i 1)| := by
  rw [sigmaAxisWeight_coordinate_integral w hw]
  exact mul_le_of_le_one_right (integral_nonneg (fun _ => abs_nonneg _))
    (Finset.prod_le_one₀ (fun e _ => integral_nonneg (fun _ => abs_nonneg _)) (fun e _ => hm e))

theorem sigmaAxisWeight_derivative_sum_le (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, ContDiff ℝ 1 (w d)) (hm : ∀ d, (∫ y, |w d y|) ≤ 1) :
    (∑ s : Σ d, I d, ∫ x, |fderiv ℝ (sigmaAxisWeight w) x (Pi.single s 1)|) ≤
      ∑ d, ∑ i : I d, ∫ y, |fderiv ℝ (w d) y (Pi.single i 1)| := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun i _ =>
    sigmaAxisWeight_coordinate_integral_le w hw hm d i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHSubmoduleRemainder
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem rightBracketList_mem_submodule (K W : Submodule ℚ L)
    (hbracket : ∀ x ∈ W, ∀ y ∈ K, ⁅x, y⁆ ∈ W)
    (f : X → L) (hf : ∀ x, f x ∈ K) (xs : List X) (a : L) (ha : a ∈ W) :
    rightBracketList f xs a ∈ W := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih ⁅a, f x⁆ (hbracket a ha (f x) (hf x))

theorem dynkinWord_mem_submodule_of_nonlinear (K W : Submodule ℚ L) (hWK : W ≤ K)
    (hbracket : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ W)
    (f : X → L) (hf : ∀ x, f x ∈ K) (w : FreeSemigroup X) (hw : w.tail ≠ []) :
    dynkinWord f w ∈ W := by
  unfold dynkinWord
  cases ht : w.tail with
  | nil => exact False.elim (hw ht)
  | cons x xs =>
    exact rightBracketList_mem_submodule K W
      (fun a ha b hb => hbracket a (hWK ha) b hb) f hf xs ⁅f w.head, f x⁆
        (hbracket _ (hf _) _ (hf _))

theorem lieBCH_sub_add_mem_submodule {s : ℕ} (hs : 1 ≤ s)
    (K W : Submodule ℚ L) (hWK : W ≤ K)
    (hbracket : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ W)
    (a b : L) (ha : a ∈ K) (hb : b ∈ K) :
    lieBCH s a b - (a + b) ∈ W := by
  classical
  rw [lieBCH_eq_add_nonlinear_sum hs, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro w hw
  apply W.smul_mem
  apply dynkinWord_mem_submodule_of_nonlinear K W hWK hbracket ![a, b]
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · exact (Finset.mem_filter.mp hw).2

theorem lieBCH_triple_sub_sum_mem_submodule {s : ℕ} (hs : 1 ≤ s)
    (K W : Submodule ℚ L) (hWK : W ≤ K)
    (hbracket : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ W)
    (a b c : L) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    lieBCH s (lieBCH s a b) c - (a + b + c) ∈ W := by
  have hab := lieBCH_sub_add_mem_submodule hs K W hWK hbracket a b ha hb
  have habK : lieBCH s a b ∈ K := by
    simpa only [sub_add_cancel] using K.add_mem (hWK hab) (K.add_mem ha hb)
  have habc := lieBCH_sub_add_mem_submodule hs K W hWK hbracket (lieBCH s a b) c habK hc
  convert W.add_mem habc hab using 1
  abel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CyclicIntervalSampling
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finiteCorrelation_image_of_injOn {A B : Type*} [DecidableEq B]
    (Q : Finset A) (φ : A → B) (hφ : Set.InjOn φ (Q : Set A)) (f u : B → ℂ) :
    finiteCorrelation (Q.image φ) f u =
      finiteCorrelation Q (fun x => f (φ x)) (fun x => u (φ x)) := by
  unfold finiteCorrelation
  exact Finset.expect_image hφ

theorem cyclicInterval_representative_correlation {N : ℕ} [NeZero N]
    (a len : ℕ) (hbound : a + len ≤ N) (hshort : 2 * ((len : ℤ) - 1) < N)
    (f : ZMod N → ℂ) (u : ℤ → ℂ) :
    finiteCorrelation (cyclicInterval (a : ZMod N) len) f (fun x => u (x.val : ℤ)) =
      finiteCorrelation (Finset.Ico (a : ℤ) (a + len)) (fun x => f (x : ZMod N)) u := by
  have he := integerInterval_reflectsPairSums N (a : ℤ) (a + len) (by omega)
  rw [← Int.cast_natCast a, ← integerInterval_image_cyclicInterval,
    finiteCorrelation_image_of_injOn _ _ he.injOn]
  unfold finiteCorrelation
  apply Finset.expect_congr rfl
  intro x hx
  have hx' := Finset.mem_Ico.mp hx
  have hrep : (((x : ZMod N).val : ℕ) : ℤ) = x := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  change f (x : ZMod N) * star (u (((x : ZMod N).val : ℕ) : ℤ)) = _
  rw [hrep]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnitIntervalBox
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def scalarUnitEquiv (A : Type*) : A ≃ (Unit → A) where
  toFun a _ := a
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := by
    funext u
    cases u
    rfl

theorem unitIntervalBox_eq_image (a : ℤ) (len : ℕ) :
    translatedIntegerBox (fun _ : Unit => a) (fun _ => len) =
      (Finset.Ico a (a + len)).image (scalarUnitEquiv ℤ) := by
  ext x
  rw [mem_translatedIntegerBox, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x (), Finset.mem_Ico.mpr (hx ()), (scalarUnitEquiv ℤ).apply_symm_apply x⟩
  · rintro ⟨n, hn, rfl⟩ u
    exact Finset.mem_Ico.mp hn

theorem unitIntervalBox_expect (a : ℤ) (len : ℕ) (f : (Unit → ℤ) → ℂ) :
    (𝔼 x ∈ translatedIntegerBox (fun _ : Unit => a) (fun _ => len), f x) =
      𝔼 n ∈ Finset.Ico a (a + len), f (fun _ => n) := by
  rw [unitIntervalBox_eq_image]
  exact Finset.expect_image (scalarUnitEquiv ℤ).injective.injOn

end Erdos3

end

end OAI
end

