import Conjectures.Erdos.ProgressionsPort.G0028
import Conjectures.Erdos.ProgressionsPort.G0029

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerRowShift {K I : Type*} {h : ℕ} {N : I → ℕ}
    (rows : Fin h → K → ℤ) (s : I → ℕ) (x : Fin h → ∀ j, Fin (N j)) : K × I → ℤ :=
  fun z => ∑ i, rows i z.1 * ((s z.2 : ℤ) * (x i z.2).val)

theorem integerRowShift_real {K I : Type*} {h : ℕ} {N : I → ℕ}
    (rows : Fin h → K → ℤ) (s : I → ℕ) (x : Fin h → ∀ j, Fin (N j))
    (b : K × I → ℤ) (k : K) (j : I) :
    (((b + integerRowShift rows s x) (k, j) : ℤ) : ℝ) =
      rowShiftedTuple (fun k j => (b (k, j) : ℝ)) rows
        (fun (y : ∀ j, Fin (N j)) j => (s j : ℝ) * ((y j).val : ℝ)) x k j := by
  simp [integerRowShift, rowShiftedTuple, Finset.sum_apply, zsmul_eq_mul]

theorem integerRowShift_bound {K I : Type*} {h : ℕ} {N : I → ℕ}
    (rows : Fin h → K → ℤ) (s : I → ℕ) (x : Fin h → ∀ j, Fin (N j))
    {C : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (z : K × I) :
    |(integerRowShift rows s x z : ℝ)| ≤ (h : ℝ) * C * ((s z.2 : ℝ) * (N z.2 : ℝ)) := by
  simp only [integerRowShift, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  calc
    |∑ i, (rows i z.1 : ℝ) * ((s z.2 : ℝ) * ((x i z.2).val : ℝ))| ≤
        ∑ i, |(rows i z.1 : ℝ) * ((s z.2 : ℝ) * ((x i z.2).val : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin h, C * ((s z.2 : ℝ) * (N z.2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (s z.2))
        (Nat.cast_nonneg (x i z.2).val) : (0 : ℝ) ≤ (s z.2 : ℝ) * ((x i z.2).val : ℝ))]
      have hx : ((x i z.2).val : ℝ) ≤ (N z.2 : ℝ) := by exact_mod_cast (x i z.2).isLt.le
      exact mul_le_mul (hrows i z.1)
        (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by positivity) hC
    _ = _ := by simp; ring

theorem integerRowShift_normalized_bound {K I : Type*} [Fintype K] [Fintype I]
    {h : ℕ} {N : I → ℕ} (rows : Fin h → K → ℤ) (s : I → ℕ)
    (x : Fin h → ∀ j, Fin (N j)) (S : K × I → ℝ) (hS : ∀ z, 0 < S z)
    {C ε : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hε : 0 ≤ ε)
    (hscale : ∀ z, (h : ℝ) * C * ((s z.2 : ℝ) * (N z.2 : ℝ)) ≤ ε * S z) :
    ‖rectangularLatticePoint 0 S (integerRowShift rows s x)‖ ≤ ε := by
  rw [rectangularLatticePoint_zero_origin]
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro z
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hS z)]
  apply (div_le_iff₀ (hS z)).mpr
  exact (integerRowShift_bound rows s x hC hrows z).trans (hscale z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def residueLatticeArray {K I : Type*} (residue : K × I → ℤ) (modulus : I → ℕ)
    (x : K × I → ℤ) : K × I → ℤ :=
  fun z => residue z + (modulus z.2 : ℤ) * x z

noncomputable def residueProfileCenter {K I : Type*}
    (residue : K × I → ℤ) (modulus : I → ℕ) : K × I → ℝ :=
  fun z => -(residue z : ℝ) / modulus z.2

noncomputable def residueProfileWidth {K I : Type*}
    (modulus : I → ℕ) (V : K × I → ℝ) : K × I → ℝ := fun z => V z / modulus z.2

theorem residueProfileWidth_pos {K I : Type*} (modulus : I → ℕ) (V : K × I → ℝ)
    (hmodulus : ∀ j, 0 < modulus j) (hV : ∀ z, 0 < V z) (z : K × I) :
    0 < residueProfileWidth modulus V z :=
  div_pos (hV z) (by exact_mod_cast hmodulus z.2)

theorem residueLatticeArray_rowShift {K I : Type*} {h : ℕ} {N : I → ℕ}
    (residue : K × I → ℤ) (modulus : I → ℕ) (rows : Fin h → K → ℤ)
    (u : Fin h → ∀ j, Fin (N j)) (x : K × I → ℤ) (k : K) (j : I) :
    ((residueLatticeArray residue modulus (x + integerRowShift rows (fun _ => 1) u) (k, j) : ℤ) : ℝ) =
      rowShiftedTuple (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ)) rows
        (fun (y : ∀ j, Fin (N j)) j => (modulus j : ℝ) * ((y j).val : ℝ)) u k j := by
  simp only [residueLatticeArray, integerRowShift, rowShiftedTuple, Pi.add_apply,
    Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Nat.cast_one, one_mul,
    Finset.sum_apply, zsmul_eq_mul]
  rw [mul_add, Finset.mul_sum, ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply, Pi.intCast_apply]
  ring

theorem residueRowShift_normalized_bound {K I : Type*} [Fintype K] [Fintype I]
    {h : ℕ} {N : I → ℕ} (rows : Fin h → K → ℤ) (modulus : I → ℕ)
    (hmodulus : ∀ j, 0 < modulus j) (u : Fin h → ∀ j, Fin (N j))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    {C r : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, (h : ℝ) * C * ((modulus z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z) :
    ‖rectangularLatticePoint 0 (residueProfileWidth modulus V)
      (integerRowShift rows (fun _ => 1) u)‖ ≤ r := by
  apply integerRowShift_normalized_bound rows (fun _ => 1) u _
    (residueProfileWidth_pos modulus V hmodulus hV) hC hrows hr
  intro z
  have hm : (0 : ℝ) < modulus z.2 := by exact_mod_cast hmodulus z.2
  simp only [Nat.cast_one, one_mul, residueProfileWidth]
  rw [← mul_div_assoc, le_div_iff₀ hm]
  calc
    (h : ℝ) * C * (N z.2 : ℝ) * (modulus z.2 : ℝ) =
      (h : ℝ) * C * ((modulus z.2 : ℝ) * (N z.2 : ℝ)) := by ring
    _ ≤ r * V z := hmove z

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residueProfile_point {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (x : K × I → ℤ) :
    rectangularLatticePoint (residueProfileCenter residue modulus) (residueProfileWidth modulus V) x =
      fun z => (residueLatticeArray residue modulus x z : ℝ) / V z := by
  funext z
  have hm : (0 : ℝ) < modulus z.2 := by exact_mod_cast hmodulus z.2
  simp only [rectangularLatticePoint, residueProfileCenter, residueProfileWidth,
    residueLatticeArray, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hm.ne', (hV z).ne']
  ring

noncomputable def residueSmoothIndexPMF {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) : PMF (K × I → ℤ) :=
  shiftedSmoothProductPMF (residueProfileCenter residue modulus) (residueProfileWidth modulus V)
    (residueProfileWidth_pos modulus V hmodulus hV) hZ

theorem residueSmoothIndexPMF_toReal {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (x : K × I → ℤ) :
    (residueSmoothIndexPMF residue modulus hmodulus V hV hZ x).toReal =
      smoothProductProfile (K × I) (fun z => (residueLatticeArray residue modulus x z : ℝ) / V z) /
        ∑' y, smoothProductProfile (K × I)
          (fun z => (residueLatticeArray residue modulus y z : ℝ) / V z) := by
  simp only [residueSmoothIndexPMF, shiftedSmoothProductPMF_toReal, shiftedSmoothProductMass,
    rectangularWeight, residueProfile_point residue modulus hmodulus V hV]

end Erdos3

end

section

namespace Erdos3

theorem residueLatticeArray_injective {K I : Type*}
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j) :
    Function.Injective (residueLatticeArray residue modulus) := by
  intro x y he
  funext z
  have hm : (modulus z.2 : ℤ) ≠ 0 := by exact_mod_cast (hmodulus z.2).ne'
  exact mul_left_cancel₀ hm (add_left_cancel (congrFun he z))

theorem residueLatticeArray_range {K I : Type*}
    (residue : K × I → ℤ) (modulus : I → ℕ) (y : K × I → ℤ) :
    y ∈ Set.range (residueLatticeArray residue modulus) ↔
      ∀ z, (modulus z.2 : ℤ) ∣ y z - residue z := by
  constructor
  · rintro ⟨x, rfl⟩ z
    exact ⟨x z, by simp only [residueLatticeArray, add_sub_cancel_left]⟩
  · intro h
    classical
    refine ⟨fun z => (h z).choose, ?_⟩
    funext z
    have hz := (h z).choose_spec
    change residue z + (modulus z.2 : ℤ) * (h z).choose = y z
    omega

noncomputable def residueSmoothPMF {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) : PMF (K × I → ℤ) :=
  (residueSmoothIndexPMF residue modulus hmodulus V hV hZ).map
    (residueLatticeArray residue modulus)

theorem residueSmoothPMF_at {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (x : K × I → ℤ) :
    (residueSmoothPMF residue modulus hmodulus V hV hZ
        (residueLatticeArray residue modulus x)).toReal =
      smoothProductProfile (K × I) (fun z => (residueLatticeArray residue modulus x z : ℝ) / V z) /
        ∑' y, smoothProductProfile (K × I)
          (fun z => (residueLatticeArray residue modulus y z : ℝ) / V z) := by
  rw [residueSmoothPMF, pmf_map_injective_at _ _ (residueLatticeArray_injective residue modulus hmodulus)]
  exact residueSmoothIndexPMF_toReal residue modulus hmodulus V hV hZ x

theorem residueSmoothPMF_zero_off {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (y : K × I → ℤ)
    (hy : ¬∀ z, (modulus z.2 : ℤ) ∣ y z - residue z) :
    residueSmoothPMF residue modulus hmodulus V hV hZ y = 0 := by
  exact pmf_map_zero_off_range _ _ y (by rwa [residueLatticeArray_range])

theorem residueSmoothPMF_expectation {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (φ : (K × I → ℤ) → ℂ) :
    (∑' y, ((residueSmoothPMF residue modulus hmodulus V hV hZ y).toReal : ℂ) * φ y) =
      ∑' x, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ x).toReal : ℂ) *
        φ (residueLatticeArray residue modulus x) :=
  pmf_map_injective_expectation _ _ (residueLatticeArray_injective residue modulus hmodulus) φ

end Erdos3

end

section

namespace Erdos3

noncomputable def residueSmoothScalarPMFs {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) : K × I → PMF ℤ :=
  fun z => shiftedSmoothCoefficientPMF
    (residueProfileCenter residue modulus z) (residueProfileWidth modulus V z)
    (residueProfileWidth_pos modulus V hmodulus hV z)
    (shiftedSmoothProductMass_coordinate_pos
      (residueProfileCenter residue modulus) (residueProfileWidth modulus V)
      (residueProfileWidth_pos modulus V hmodulus hV) hZ z)

theorem residueSmoothIndexPMF_eq_independent {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) :
    residueSmoothIndexPMF residue modulus hmodulus V hV hZ =
      independentProductPMF (residueSmoothScalarPMFs residue modulus hmodulus V hV hZ) :=
  shiftedSmoothProductPMF_eq_independent
    (residueProfileCenter residue modulus) (residueProfileWidth modulus V)
    (residueProfileWidth_pos modulus V hmodulus hV) hZ

theorem residueSmoothIndexPMF_selected_marginal {A K I : Type*}
    [Fintype A] [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (e : A ↪ K × I) :
    (residueSmoothIndexPMF residue modulus hmodulus V hV hZ).map
      (fun x a => x (e a)) =
      independentProductPMF
        (fun a => residueSmoothScalarPMFs residue modulus hmodulus V hV hZ (e a)) := by
  rw [residueSmoothIndexPMF_eq_independent]
  exact independentProductPMF_marginal _ e e.injective

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residue_smooth_row_shift_transfer {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] {h : ℕ}
    (N modulus : I → ℕ) (hN : ∀ j, 0 < N j) (hmodulus : ∀ j, 0 < modulus j)
    (rows : Fin h → K → ℤ) (residue : K × I → ℤ)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth modulus V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, 1 / residueProfileWidth modulus V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r B : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, (h : ℝ) * C * ((modulus z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (Φ : (K → I → ℝ) → ℂ) (hΦ : ∀ b, ‖Φ b‖ ≤ 1)
    (hlocal : ∀ b : K → I → ℝ,
      ‖𝔼 x : Fin h → ∀ j, Fin (N j),
        Φ (rowShiftedTuple b rows
          (fun (y : ∀ j, Fin (N j)) j => (modulus j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ B) :
    ‖∑' x, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ x).toReal : ℂ) *
      Φ (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + B := by
  let : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  apply shiftedSmoothProductPMF_shift_transfer (residueProfileCenter residue modulus)
    (residueProfileWidth modulus V) (residueProfileWidth_pos modulus V hmodulus hV)
    hZ hV1 hδ hδ1 hmesh hsmall (integerRowShift (N := N) rows (fun _ => 1))
    (fun x => residueRowShift_normalized_bound rows modulus hmodulus x V hV hC hrows hr hmove)
    (fun x => Φ (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ))) (fun _ => hΦ _)
  intro x
  simpa only [residueLatticeArray_rowShift] using
    hlocal (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem residue_smooth_row_shift_transfer_lipschitz_amplitude {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] {h : ℕ}
    (N modulus : I → ℕ) (hN : ∀ j, 0 < N j) (hmodulus : ∀ j, 0 < modulus j)
    (rows : Fin h → K → ℤ) (residue : K × I → ℤ)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth modulus V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, 1 / residueProfileWidth modulus V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r B : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, (h : ℝ) * C * ((modulus z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (Φ : (K → I → ℝ) → ℂ) (hΦ : ∀ b, ‖Φ b‖ ≤ 1)
    (hlocal : ∀ b : K → I → ℝ,
      ‖𝔼 x : Fin h → ∀ j, Fin (N j),
        Φ (rowShiftedTuple b rows
          (fun (y : ∀ j, Fin (N j)) j => (modulus j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ B)
    (F : (K × I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (hLip : LipschitzWith Lip F) :
    ‖∑' x, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ x).toReal : ℂ) *
      (F (fun z => (residueLatticeArray residue modulus x z : ℝ) / V z) *
        Φ (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ)))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + (Lip : ℝ) * r + B := by
  let : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  have ht := shiftedSmoothProductPMF_shift_transfer_lipschitz_amplitude
    (residueProfileCenter residue modulus)
    (residueProfileWidth modulus V) (residueProfileWidth_pos modulus V hmodulus hV)
    hZ hV1 hδ hδ1 hmesh hsmall (integerRowShift (N := N) rows (fun _ => 1))
    (fun x => residueRowShift_normalized_bound rows modulus hmodulus x V hV hC hrows hr hmove)
    (fun x => Φ (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ)))
    (fun _ => hΦ _) (fun x => by
      simpa only [residueLatticeArray_rowShift] using
        hlocal (fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ))) F hF hLip
  simpa only [residueSmoothIndexPMF, residueProfile_point residue modulus hmodulus V hV]
    using ht

end Erdos3

end

section

namespace Erdos3

noncomputable def residueSmoothWeight {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (V : K × I → ℝ) (y : K × I → ℤ) : ℝ := by
  classical
  exact if ∀ z, (modulus z.2 : ℤ) ∣ y z - residue z then
    smoothProductProfile (K × I) (fun z => (y z : ℝ) / V z) else 0

theorem residueSmoothWeight_at {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (V : K × I → ℝ) (x : K × I → ℤ) :
    residueSmoothWeight residue modulus V (residueLatticeArray residue modulus x) =
      smoothProductProfile (K × I) (fun z => (residueLatticeArray residue modulus x z : ℝ) / V z) := by
  have hc := (residueLatticeArray_range residue modulus _).mp ⟨x, rfl⟩
  simp [residueSmoothWeight, hc]

theorem residueSmoothWeight_mass {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) :
    shiftedSmoothProductMass (residueProfileCenter residue modulus) (residueProfileWidth modulus V) =
      ∑' y, residueSmoothWeight residue modulus V y := by
  have hs : Function.support (residueSmoothWeight residue modulus V) ⊆
      Set.range (residueLatticeArray residue modulus) := by
    intro y hy
    apply (residueLatticeArray_range residue modulus y).mpr
    by_contra hn
    exact hy (by simp only [residueSmoothWeight, hn, ite_false])
  have he := (residueLatticeArray_injective residue modulus hmodulus).tsum_eq hs
  simpa only [shiftedSmoothProductMass, rectangularWeight,
    residueProfile_point residue modulus hmodulus V hV, residueSmoothWeight_at] using he

theorem residueSmoothPMF_conditional_weight {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (y : K × I → ℤ) :
    (residueSmoothPMF residue modulus hmodulus V hV hZ y).toReal =
      residueSmoothWeight residue modulus V y / ∑' z, residueSmoothWeight residue modulus V z := by
  classical
  by_cases hc : ∀ z, (modulus z.2 : ℤ) ∣ y z - residue z
  · obtain ⟨x, rfl⟩ := (residueLatticeArray_range residue modulus y).mpr hc
    rw [residueSmoothWeight_at, ← residueSmoothWeight_mass residue modulus hmodulus V hV]
    have he := residueSmoothPMF_at residue modulus hmodulus V hV hZ x
    simpa only [shiftedSmoothProductMass, rectangularWeight,
      residueProfile_point residue modulus hmodulus V hV] using he
  · simp only [residueSmoothPMF_zero_off residue modulus hmodulus V hV hZ y hc,
      ENNReal.toReal_zero, residueSmoothWeight, hc, ite_false, zero_div]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rowShiftedTuple_add_base {h : ℕ} {K X V : Type*} [AddCommGroup V]
    (origin base : K → V) (rows : Fin h → K → ℤ) (shift : X → V)
    (x : Fin h → X) :
    rowShiftedTuple (origin + base) rows shift x =
      origin + rowShiftedTuple base rows shift x := by
  funext k
  simp only [rowShiftedTuple, Pi.add_apply, add_assoc]

theorem anchored_residue_smooth_row_shift_transfer {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] {h : ℕ}
    (origin : K → I → ℝ)
    (N modulus : I → ℕ) (hN : ∀ j, 0 < N j) (hmodulus : ∀ j, 0 < modulus j)
    (rows : Fin h → K → ℤ) (residue : K × I → ℤ)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth modulus V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, 1 / residueProfileWidth modulus V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r B : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, (h : ℝ) * C * ((modulus z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (Φ : (K → I → ℝ) → ℂ) (hΦ : ∀ b, ‖Φ b‖ ≤ 1)
    (hlocal : ∀ b : K → I → ℝ,
      ‖𝔼 x : Fin h → ∀ j, Fin (N j),
        Φ (rowShiftedTuple b rows
          (fun (y : ∀ j, Fin (N j)) j => (modulus j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ B) :
    ‖∑' x, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ x).toReal : ℂ) *
      Φ (origin + fun k j => (residueLatticeArray residue modulus x (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + B := by
  apply residue_smooth_row_shift_transfer N modulus hN hmodulus rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall hC hrows hr hmove (fun b => Φ (origin + b)) (fun b => hΦ _)
  intro base
  simpa only [rowShiftedTuple_add_base] using hlocal (origin + base)

end Erdos3

end

section

namespace Erdos3

abbrev ColumnResiduePattern (K I : Type*) (modulus : I → ℕ) :=
  ∀ z : K × I, ZMod (modulus z.2)

def columnResiduePattern {K I : Type*} (modulus : I → ℕ) (x : K × I → ℤ) :
    ColumnResiduePattern K I modulus := fun z => x z

noncomputable def columnResidueRepresentative {K I : Type*} (modulus : I → ℕ)
    (r : ColumnResiduePattern K I modulus) : K × I → ℤ :=
  fun z => (ZMod.intCast_surjective (r z)).choose

theorem columnResidueRepresentative_cast {K I : Type*} (modulus : I → ℕ)
    (r : ColumnResiduePattern K I modulus) (z : K × I) :
    (columnResidueRepresentative modulus r z : ZMod (modulus z.2)) = r z :=
  (ZMod.intCast_surjective (r z)).choose_spec

theorem columnResiduePattern_eq_iff {K I : Type*} (modulus : I → ℕ)
    (r : ColumnResiduePattern K I modulus) (x : K × I → ℤ) :
    columnResiduePattern modulus x = r ↔
      ∀ z, (modulus z.2 : ℤ) ∣ x z - columnResidueRepresentative modulus r z := by
  constructor
  · intro he z
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, columnResidueRepresentative_cast]
    exact sub_eq_zero.mpr (congrFun he z)
  · intro h
    funext z
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h z)
    rw [Int.cast_sub, columnResidueRepresentative_cast, sub_eq_zero] at hz
    exact hz

theorem residueSmoothWeight_eq_pattern {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (r : ColumnResiduePattern K I modulus)
    (V : K × I → ℝ) (x : K × I → ℤ) :
    residueSmoothWeight (columnResidueRepresentative modulus r) modulus V x =
      if columnResiduePattern modulus x = r then
        smoothProductProfile (K × I) (fun z => (x z : ℝ) / V z) else 0 := by
  classical
  simp only [residueSmoothWeight, ← columnResiduePattern_eq_iff]

end Erdos3

end

section

namespace Erdos3

theorem integerArrayFrame_add {K I : Type*} (anchor z : K × I → ℤ) :
    (fun k i => ((anchor + z) (k,i) : ℝ)) =
      (fun k i => (anchor (k,i) : ℝ)) + (fun k i => (z (k,i) : ℝ)) := by
  funext k i
  simp only [Pi.add_apply, Int.cast_add]

end Erdos3

end

section

namespace Erdos3

theorem residueSmoothWeight_congr {K X : Type*} [Fintype K] [Fintype X]
    (r s : K × X → ℤ) (modulus : X → ℕ) (V : K × X → ℝ)
    (hrs : ∀ z, (modulus z.2 : ℤ) ∣ s z - r z) :
    residueSmoothWeight r modulus V = residueSmoothWeight s modulus V := by
  funext y
  have he : (∀ z, (modulus z.2 : ℤ) ∣ y z - r z) ↔
      ∀ z, (modulus z.2 : ℤ) ∣ y z - s z := by
    constructor
    · intro h z
      have hid : y z - s z = (y z - r z) - (s z - r z) := by ring
      rw [hid]
      exact dvd_sub (h z) (hrs z)
    · intro h z
      have hid : y z - r z = (y z - s z) + (s z - r z) := by ring
      rw [hid]
      exact dvd_add (h z) (hrs z)
  simp only [residueSmoothWeight, he]

theorem residueSmoothMass_congr {K X : Type*} [Fintype K] [Fintype X]
    (r s : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hrs : ∀ z, (modulus z.2 : ℤ) ∣ s z - r z) :
    shiftedSmoothProductMass (residueProfileCenter r modulus) (residueProfileWidth modulus V) =
      shiftedSmoothProductMass (residueProfileCenter s modulus) (residueProfileWidth modulus V) := by
  rw [residueSmoothWeight_mass r modulus hmodulus V hV,
    residueSmoothWeight_mass s modulus hmodulus V hV, residueSmoothWeight_congr r s modulus V hrs]

theorem residueSmoothPMF_congr {K X : Type*} [Fintype K] [Fintype X]
    (r s : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hrs : ∀ z, (modulus z.2 : ℤ) ∣ s z - r z)
    (hr : 0 < shiftedSmoothProductMass (residueProfileCenter r modulus) (residueProfileWidth modulus V))
    (hs : 0 < shiftedSmoothProductMass (residueProfileCenter s modulus) (residueProfileWidth modulus V)) :
    residueSmoothPMF r modulus hmodulus V hV hr = residueSmoothPMF s modulus hmodulus V hV hs := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [residueSmoothPMF_conditional_weight, residueSmoothWeight_congr r s modulus V hrs]

noncomputable def boundedColumnResidueRepresentative {K X : Type*} (modulus : X → ℕ)
    (r : ColumnResiduePattern K X modulus) : K × X → ℤ :=
  fun z => columnResidueRepresentative modulus r z % (modulus z.2 : ℤ)

theorem boundedColumnResidueRepresentative_congr {K X : Type*} (modulus : X → ℕ)
    (r : ColumnResiduePattern K X modulus) (z : K × X) :
    (modulus z.2 : ℤ) ∣ boundedColumnResidueRepresentative modulus r z - columnResidueRepresentative modulus r z := by
  refine ⟨-(columnResidueRepresentative modulus r z / (modulus z.2 : ℤ)), ?_⟩
  have h := Int.emod_add_mul_ediv (columnResidueRepresentative modulus r z) (modulus z.2 : ℤ)
  unfold boundedColumnResidueRepresentative
  nlinarith

theorem boundedColumnResidueRepresentative_bounds {K X : Type*} (modulus : X → ℕ)
    (hmodulus : ∀ x, 0 < modulus x) (r : ColumnResiduePattern K X modulus) (z : K × X) :
    0 ≤ boundedColumnResidueRepresentative modulus r z ∧
      boundedColumnResidueRepresentative modulus r z < (modulus z.2 : ℤ) := by
  have hq : (0 : ℤ) < modulus z.2 := by exact_mod_cast hmodulus z.2
  exact ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩

theorem residueSmoothPMF_bounded {K X : Type*} [Fintype K] [Fintype X]
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x) (r : ColumnResiduePattern K X modulus)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hr : 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r) modulus) (residueProfileWidth modulus V)) :
    ∃ hb : 0 < shiftedSmoothProductMass
        (residueProfileCenter (boundedColumnResidueRepresentative modulus r) modulus) (residueProfileWidth modulus V),
      residueSmoothPMF (columnResidueRepresentative modulus r) modulus hmodulus V hV hr =
        residueSmoothPMF (boundedColumnResidueRepresentative modulus r) modulus hmodulus V hV hb := by
  have he := residueSmoothMass_congr _ _ modulus hmodulus V hV (boundedColumnResidueRepresentative_congr modulus r)
  refine ⟨he ▸ hr, residueSmoothPMF_congr _ _ modulus hmodulus V hV
    (boundedColumnResidueRepresentative_congr modulus r) hr _⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def selectedResidueSmoothWeight {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (x : K × I → ℤ) : ℝ :=
  if columnResiduePattern modulus x ∈ G then
    smoothProductProfile (K × I) (fun z => (x z : ℝ) / V z) else 0

theorem selectedResidueSmoothWeight_eq_sum {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (x : K × I → ℤ) :
    selectedResidueSmoothWeight modulus G V x =
      ∑ r : G, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
  symm
  calc
    _ = ∑ r ∈ G, residueSmoothWeight (columnResidueRepresentative modulus r) modulus V x :=
      Finset.sum_coe_sort G (fun r => residueSmoothWeight (columnResidueRepresentative modulus r) modulus V x)
    _ = _ := by
      simp only [residueSmoothWeight_eq_pattern, Finset.sum_ite_eq, selectedResidueSmoothWeight]

theorem residueSmoothWeight_zero_off {K I : Type*} [Fintype K] [Fintype I]
    (residue : K × I → ℤ) (modulus : I → ℕ) (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (x : K × I → ℤ) (hx : x ∉ rectangularWeightIndices 0 V 1) :
    residueSmoothWeight residue modulus V x = 0 := by
  have hz := rectangularWeight_zero_off_indices (smoothProductProfile (K × I)) 0 V hV
    (smoothProductProfile_zero_outside (K × I)) x hx
  simp only [rectangularWeight, rectangularLatticePoint_zero_origin] at hz
  simp only [residueSmoothWeight, hz, ite_self]

theorem selectedResidueSmoothWeight_nonneg {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (x : K × I → ℤ) : 0 ≤ selectedResidueSmoothWeight modulus G V x := by
  unfold selectedResidueSmoothWeight
  split
  · exact (smoothProductProfile_range (K × I) _).1
  · exact le_rfl

theorem selectedResidueSmoothWeight_zero_off {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (x : K × I → ℤ) (hx : x ∉ rectangularWeightIndices 0 V 1) :
    selectedResidueSmoothWeight modulus G V x = 0 := by
  rw [selectedResidueSmoothWeight_eq_sum]
  simp only [residueSmoothWeight_zero_off _ _ V hV x hx, Finset.sum_const_zero]

theorem selectedResidueSmoothWeight_mass {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) :
    (∑' x, selectedResidueSmoothWeight modulus G V x) =
      ∑ r : G, ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
  simp_rw [selectedResidueSmoothWeight_eq_sum]
  exact finite_supported_weight_sum_tsum _ (rectangularWeightIndices 0 V 1)
    (fun r => residueSmoothWeight_zero_off _ modulus V hV)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem selectedResidueSmoothWeight_summable {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) : Summable (selectedResidueSmoothWeight modulus G V) :=
  (hasSum_sum_of_ne_finset_zero (selectedResidueSmoothWeight_zero_off modulus G V hV)).summable

theorem selectedResidueSmoothWeight_mass_pos {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus)) (hG : G.Nonempty)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hc : ∀ r : G, 0 < ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x) :
    0 < ∑' x, selectedResidueSmoothWeight modulus G V x := by
  obtain ⟨r, hr⟩ := hG
  rw [selectedResidueSmoothWeight_mass modulus G V hV]
  exact (hc ⟨r, hr⟩).trans_le
    (Finset.single_le_sum (fun s _ => (hc s).le) (Finset.mem_univ (⟨r, hr⟩ : G)))

noncomputable def selectedResidueSmoothPMF {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) : PMF (K × I → ℤ) :=
  realWeightPMF (selectedResidueSmoothWeight modulus G V)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_summable modulus G V hV) hZ

theorem selectedResidueSmoothPMF_toReal {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (x : K × I → ℤ) :
    (selectedResidueSmoothPMF modulus G V hV hZ x).toReal =
      selectedResidueSmoothWeight modulus G V x / ∑' y, selectedResidueSmoothWeight modulus G V y :=
  realWeightPMF_apply _ _ _ _ x

theorem selectedResidueSmoothPMF_mixture {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (G : Finset (ColumnResiduePattern K I modulus)) (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (hc : ∀ r : G, 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus) (residueProfileWidth modulus V))
    (φ : (K × I → ℤ) → ℂ) :
    (∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * φ x) =
      ∑ r : G, (((∑' y, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V y) /
          (∑' y, selectedResidueSmoothWeight modulus G V y) : ℝ) : ℂ) *
        (∑' x, ((residueSmoothPMF (columnResidueRepresentative modulus r.val) modulus hmodulus V hV (hc r) x).toReal : ℂ) * φ x) := by
  have hcell (r : G) : 0 < ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
    rw [← residueSmoothWeight_mass _ modulus hmodulus V hV]
    exact hc r
  have ht := selectedResidueSmoothWeight_mass modulus G V hV
  have htotal : 0 < ∑ r : G, ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
    rwa [← ht]
  simp_rw [selectedResidueSmoothPMF_toReal, residueSmoothPMF_conditional_weight, ht,
    selectedResidueSmoothWeight_eq_sum]
  exact finite_supported_normalized_mixture _ (rectangularWeightIndices 0 V 1)
    (fun r => residueSmoothWeight_zero_off _ modulus V hV) hcell htotal φ

theorem selectedResidueSmoothPMF_bound_of_cells {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (G : Finset (ColumnResiduePattern K I modulus)) (hG : G.Nonempty)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hc : ∀ r : G, 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus) (residueProfileWidth modulus V))
    (φ : (K × I → ℤ) → ℂ) {ε : ℝ}
    (hφ : ∀ r : G,
      ‖∑' x, ((residueSmoothPMF (columnResidueRepresentative modulus r.val) modulus hmodulus V hV (hc r) x).toReal : ℂ) * φ x‖ ≤ ε) :
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x,
      ‖∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * φ x‖ ≤ ε := by
  have hcell (r : G) : 0 < ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
    rw [← residueSmoothWeight_mass _ modulus hmodulus V hV]
    exact hc r
  have hZ := selectedResidueSmoothWeight_mass_pos modulus G hG V hV hcell
  have ht := selectedResidueSmoothWeight_mass modulus G V hV
  have htotal : 0 < ∑ r : G, ∑' x, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V x := by
    rwa [← ht]
  refine ⟨hZ, ?_⟩
  simp_rw [selectedResidueSmoothPMF_toReal, ht, selectedResidueSmoothWeight_eq_sum]
  apply finite_supported_normalized_mixture_bound _ (rectangularWeightIndices 0 V 1)
    (fun r => residueSmoothWeight_zero_off _ modulus V hV) hcell htotal φ
  intro r
  simpa only [residueSmoothPMF_conditional_weight] using hφ r

end Erdos3

end

section

namespace Erdos3

theorem selectedResidueSmoothPMF_approximation {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (w f g : (K × I → ℤ) → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖w x‖ ≤ 1)
    (he : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖f x - g x‖ ≤ η) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * f x)) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * g x)‖ ≤ η := by
  simp_rw [selectedResidueSmoothPMF_toReal]
  exact normalized_finite_weight_approximation _ (rectangularWeightIndices 0 V 1)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_zero_off modulus G V hV) hZ w f g hη hw he

theorem selectedResidueSmoothPMF_projection_approximation {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (w f f₀ g₀ g : (K × I → ℤ) → ℂ) {η ε : ℝ} (hη : 0 ≤ η)
    (hw : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖w x‖ ≤ 1)
    (hf : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖f x - f₀ x‖ ≤ η)
    (hg : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖g₀ x - g x‖ ≤ η)
    (hproject : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * f₀ x)) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * g₀ x)‖ ≤ ε) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * f x)) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * g x)‖ ≤ 2 * η + ε := by
  have hfirst := selectedResidueSmoothPMF_approximation modulus G V hV hZ w f f₀ hη hw hf
  have hlast := selectedResidueSmoothPMF_approximation modulus G V hV hZ w g₀ g hη hw hg
  let E (a : (K × I → ℤ) → ℂ) :=
    ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * a x)
  have htri := norm_sub_le_norm_sub_add_norm_sub (E f) (E f₀) (E g)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (E f₀) (E g₀) (E g)
  change ‖E f - E f₀‖ ≤ η at hfirst
  change ‖E g₀ - E g‖ ≤ η at hlast
  change ‖E f₀ - E g₀‖ ≤ ε at hproject
  change ‖E f - E g‖ ≤ 2 * η + ε
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PairedDiagonalApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def polynomialTopSymbolMultilinear {I : Type*} [Fintype I]
    (n : ℕ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => I → ℝ) ℝ :=
  (MvPolynomial.aeval (fun _ : I => (0 : ℝ))).toLinearMap.compMultilinearMap
    (polynomialIterDifferenceMultilinear n P hP)

theorem polynomialTopSymbolMultilinear_apply {I : Type*} [Fintype I]
    (n : ℕ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) (u : Fin n → I → ℝ) :
    polynomialTopSymbolMultilinear n P hP u = polynomialTopSymbol n P u := by
  change MvPolynomial.eval (fun _ => 0) (polynomialIterDifference n P u) = _
  exact polynomialIterDifference_topSymbol n P hP u _

theorem polynomialTopSymbol_update_add {I : Type*} [Fintype I]
    (n : ℕ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n)
    (u : Fin n → I → ℝ) (j : Fin n) (a b : I → ℝ) :
    polynomialTopSymbol n P (Function.update u j (a + b)) =
      polynomialTopSymbol n P (Function.update u j a) +
        polynomialTopSymbol n P (Function.update u j b) := by
  simpa only [polynomialTopSymbolMultilinear_apply] using
    (polynomialTopSymbolMultilinear n P hP).map_update_add u j a b

theorem polynomialTopSymbol_update_smul {I : Type*} [Fintype I]
    (n : ℕ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n)
    (u : Fin n → I → ℝ) (j : Fin n) (c : ℝ) (a : I → ℝ) :
    polynomialTopSymbol n P (Function.update u j (c • a)) =
      c * polynomialTopSymbol n P (Function.update u j a) := by
  simpa only [polynomialTopSymbolMultilinear_apply, smul_eq_mul, RingHom.id_apply] using
    (polynomialTopSymbolMultilinear n P hP).map_update_smul u j c a

end Erdos3

end

section

namespace Erdos3

noncomputable def rowDirectionLinear {K I : Type*} (a : K → ℝ) :
    (I → ℝ) →ₗ[ℝ] ((K × I) → ℝ) :=
  LinearMap.pi (fun z => a z.1 • LinearMap.proj z.2)

theorem rowDirectionLinear_apply {K I : Type*} (a : K → ℝ) (u : I → ℝ) (z : K × I) :
    rowDirectionLinear a u z = a z.1 * u z.2 := rfl

noncomputable def rowTopSymbolMultilinear {K I : Type*} [Fintype K] [Fintype I]
    (n : ℕ) (P : MvPolynomial (K × I) ℝ) (hP : P.totalDegree ≤ n) (a : Fin n → K → ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => I → ℝ) ℝ :=
  (polynomialTopSymbolMultilinear n P hP).compLinearMap (fun i => rowDirectionLinear (a i))

theorem rowTopSymbolMultilinear_apply {K I : Type*} [Fintype K] [Fintype I]
    (n : ℕ) (P : MvPolynomial (K × I) ℝ) (hP : P.totalDegree ≤ n)
    (a : Fin n → K → ℝ) (u : Fin n → I → ℝ) :
    rowTopSymbolMultilinear n P hP a u =
      polynomialTopSymbol n P (fun i z => a i z.1 * u i z.2) := by
  change polynomialTopSymbolMultilinear n P hP (fun i => rowDirectionLinear (a i) (u i)) = _
  rw [polynomialTopSymbolMultilinear_apply]
  rfl

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem paired_multilinear_common_approximation {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => I → ℝ) ℝ)
    (N s : I → ℕ) (hs : ∀ k, 0 < s k) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((F (fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
          (s k : ℝ) * ((y i k).val : ℝ)) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ ∏ j : Fin (n + 1) → I, (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ)) ∧
      ∃ a : (Fin (n + 1) → I) → ℤ, ∀ j,
        |F (fun i => Pi.single (j i) (1 : ℝ)) - (a j : ℝ) / D| ≤
          multiaffineBiasBudget n ζ / ∏ i, ((s (j i) : ℝ) * (N (j i) : ℝ)) := by
  exact exists_common_rational_approximations_varying (I := Fin (n + 1) → I)
    (fun j : Fin (n + 1) → I => F (fun i => Pi.single (j i) (1 : ℝ)))
    (fun j : Fin (n + 1) → I => multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ))
    (fun j : Fin (n + 1) → I =>
      multiaffineBiasBudget n ζ / ∏ i, ((s (j i) : ℝ) * (N (j i) : ℝ)))
    (fun j : Fin (n + 1) → I =>
      paired_multilinear_box_coordinate_approximation F N s hs hζ hN hbias j)

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem row_top_common_approximation {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    {n : ℕ} (P : MvPolynomial (K × I) ℝ) (hP : P.totalDegree ≤ n + 1)
    (a : Fin (n + 1) → K → ℝ) (N s : I → ℕ) (hs : ∀ k, 0 < s k)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((polynomialTopSymbol (n + 1) P (fun i z => a i z.1 *
          ((s z.2 : ℝ) * ((x i z.2).val : ℝ) - (s z.2 : ℝ) * ((y i z.2).val : ℝ))) : ℝ) :
            CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ ∏ j : Fin (n + 1) → I, (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ)) ∧
      ∃ m : (Fin (n + 1) → I) → ℤ, ∀ j,
        |polynomialTopSymbol (n + 1) P
          (fun i z => a i z.1 * (Pi.single (j i) (1 : ℝ) : I → ℝ) z.2) - (m j : ℝ) / D| ≤
          multiaffineBiasBudget n ζ / ∏ i, ((s (j i) : ℝ) * (N (j i) : ℝ)) := by
  let F := rowTopSymbolMultilinear (n + 1) P hP a
  have hb : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((F (fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
          (s k : ℝ) * ((y i k).val : ℝ)) : ℝ) : CircleFourier.Circle)‖ := by
    simpa only [F, rowTopSymbolMultilinear_apply] using hbias
  have h := paired_multilinear_common_approximation F N s hs hζ hN hb
  simpa only [F, rowTopSymbolMultilinear_apply] using h

theorem tensorDenominatorBound_le {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I]
    {B S : ℝ} (hB : 0 ≤ B) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hS : ∀ i, s i ≤ S) :
    (∏ j : H → I, (B * ∏ i, s (j i))) ≤ (B * S ^ Fintype.card H) ^ (Fintype.card I ^ Fintype.card H) := by
  have hj (j : H → I) : (∏ i, s (j i)) ≤ S ^ Fintype.card H := by
    calc
      (∏ i, s (j i)) ≤ ∏ _i : H, S := Finset.prod_le_prod₀ (fun i _ => hs (j i)) (fun i _ => hS (j i))
      _ = S ^ Fintype.card H := by simp
  calc
    (∏ j : H → I, (B * ∏ i, s (j i))) ≤ ∏ _j : H → I, (B * S ^ Fintype.card H) :=
      Finset.prod_le_prod₀ (fun j _ => mul_nonneg hB (Finset.prod_nonneg (fun i _ => hs (j i))))
        (fun j _ => mul_le_mul_of_nonneg_left (hj j) hB)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem tensorDiagonalPolynomial_coeff_bound {I : Type*} [Fintype I] {h : ℕ}
    (θ : (Fin h → I) → ℝ) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ j, |θ j| ≤ B / ∏ i, T (j i))
    (α : I →₀ ℕ) :
    |(tensorDiagonalPolynomial θ).coeff α| ≤
      (Fintype.card I : ℝ) ^ h * B / monomialScale T α := by
  rw [tensorDiagonalPolynomial_eq_sum_monomial]
  simp only [MvPolynomial.coeff_sum]
  have hj (j : Fin h → I) :
      |(MvPolynomial.monomial (productBlockExponent j) (θ j)).coeff α| ≤
        B / monomialScale T α := by
    by_cases he : productBlockExponent j = α
    · simpa [he, ← monomialScale_productBlockExponent j T] using hθ j
    · simp only [MvPolynomial.coeff_monomial, he, ite_false, abs_zero]
      exact div_nonneg hB (monomialScale_pos T hT α).le
  calc
    |∑ j : Fin h → I, (MvPolynomial.monomial (productBlockExponent j) (θ j)).coeff α| ≤
        ∑ j : Fin h → I, |(MvPolynomial.monomial (productBlockExponent j) (θ j)).coeff α| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin h → I, B / monomialScale T α := Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by simp [mul_div_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem tensorDiagonalPolynomial_rational_split {I : Type*} [Fintype I] {h : ℕ}
    (θ : (Fin h → I) → ℝ) (m : (Fin h → I) → ℤ) (D : ℕ) :
    tensorDiagonalPolynomial θ = tensorDiagonalPolynomial (fun j => θ j - (m j : ℝ) / D) +
      MvPolynomial.C (1 / (D : ℝ)) *
        MvPolynomial.map (Int.castRingHom ℝ) (tensorDiagonalPolynomial m) := by
  rw [tensorDiagonalPolynomial_map, ← tensorDiagonalPolynomial_mul, ← tensorDiagonalPolynomial_add]
  congr 1
  funext j
  simp only [Int.coe_castRingHom, div_eq_mul_inv]
  ring

theorem tensorDiagonalPolynomial_approximation {I : Type*} [Fintype I] {h : ℕ}
    (θ : (Fin h → I) → ℝ) (m : (Fin h → I) → ℤ) (D : ℕ)
    (T : I → ℝ) (hT : ∀ i, 0 < T i) {B : ℝ} (hB : 0 ≤ B)
    (hθ : ∀ j, |θ j - (m j : ℝ) / D| ≤ B / ∏ i, T (j i)) :
    ∃ E : MvPolynomial I ℝ, ∃ Q : MvPolynomial I ℤ,
      tensorDiagonalPolynomial θ = E + MvPolynomial.C (1 / (D : ℝ)) *
        MvPolynomial.map (Int.castRingHom ℝ) Q ∧
      ∀ α, |E.coeff α| ≤ (Fintype.card I : ℝ) ^ h * B / monomialScale T α := by
  exact ⟨tensorDiagonalPolynomial (fun j => θ j - (m j : ℝ) / D),
    tensorDiagonalPolynomial m, tensorDiagonalPolynomial_rational_split θ m D,
    tensorDiagonalPolynomial_coeff_bound _ T hT hB hθ⟩

theorem integerPolynomialQuotient_coeff {I : Type*} (D : ℕ) (Q : MvPolynomial I ℤ)
    (α : I →₀ ℕ) :
    (MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q).coeff α =
      ((Q.coeff α : ℤ) : ℝ) / D := by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [Int.coe_castRingHom, div_eq_mul_inv]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem tensor_product_scale_le {I : Type*} {h : ℕ} (T H : I → ℝ)
    (hH : ∀ i, 0 ≤ H i) {A : ℝ} (hscale : ∀ i, H i ≤ A * T i)
    (j : Fin h → I) :
    (∏ i, H (j i)) ≤ A ^ h * ∏ i, T (j i) := by
  calc
    (∏ i, H (j i)) ≤ ∏ i, (A * T (j i)) :=
      Finset.prod_le_prod₀ (fun i _ => hH (j i)) (fun i _ => hscale (j i))
    _ = _ := by simp [Finset.prod_mul_distrib]

theorem tensor_entry_bound_rescale {I : Type*} {h : ℕ}
    (f : (Fin h → I) → ℝ) (T H : I → ℝ)
    (hT : ∀ i, 0 < T i) (hH : ∀ i, 0 < H i) {A B : ℝ}
    (hscale : ∀ i, H i ≤ A * T i) (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B / ∏ i, T (j i)) :
    ∀ j, |f j| ≤ (A ^ h * B) / ∏ i, H (j i) := by
  intro j
  apply (hf j).trans
  apply (div_le_div_iff₀ (Finset.prod_pos (fun i _ => hT (j i)))
    (Finset.prod_pos (fun i _ => hH (j i)))).mpr
  calc
    B * ∏ i, H (j i) ≤ B * (A ^ h * ∏ i, T (j i)) :=
      mul_le_mul_of_nonneg_left (tensor_product_scale_le T H (fun i => (hH i).le) hscale j) hB
    _ = (A ^ h * B) * ∏ i, T (j i) := by ring

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem paired_multilinear_polynomial_approximation {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => I → ℝ) ℝ)
    (P : MvPolynomial I ℝ) (hP : ∀ w, MvPolynomial.eval w P = F (fun _ => w))
    (N s : I → ℕ) (hs : ∀ k, 0 < s k) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((s k : ℝ) * (N k : ℝ)))
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((F (fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
          (s k : ℝ) * ((y i k).val : ℝ)) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ ∏ j : Fin (n + 1) → I, (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ)) ∧
      ∃ E : MvPolynomial I ℝ, ∃ Q : MvPolynomial I ℤ,
        P = E + MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q ∧
        ∀ α, |E.coeff α| ≤ (Fintype.card I : ℝ) ^ (n + 1) *
          (A ^ (n + 1) * multiaffineBiasBudget n ζ) / monomialScale H α := by
  obtain ⟨D, hD, hDb, m, hm⟩ := paired_multilinear_common_approximation F N s hs hζ hN hbias
  have hT (k : I) : 0 < (s k : ℝ) * (N k : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr (hs k)) ((multiaffineBiasBudget_pos n hζ).trans_le (hN k))
  have hmH := tensor_entry_bound_rescale
    (fun j : Fin (n + 1) → I => F (fun i => Pi.single (j i) (1 : ℝ)) - (m j : ℝ) / D)
    (fun k => (s k : ℝ) * (N k : ℝ)) H hT hH hscale (multiaffineBiasBudget_pos n hζ).le hm
  obtain ⟨E, Q, hE, hcoeff⟩ := tensorDiagonalPolynomial_approximation
    (fun j : Fin (n + 1) → I => F (fun i => Pi.single (j i) (1 : ℝ))) m D
    H hH (mul_nonneg (pow_nonneg hA _) (multiaffineBiasBudget_pos n hζ).le) hmH
  have he : P = tensorDiagonalPolynomial
      (fun j : Fin (n + 1) → I => F (fun i => Pi.single (j i) (1 : ℝ))) := by
    apply MvPolynomial.funext
    intro w
    rw [hP, tensorDiagonalPolynomial_multilinear_eval]
  exact ⟨D, hD, hDb, E, Q, he.trans hE, hcoeff⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SmoothResidueWindowMass
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def selectedResidueDensityMass {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (D : (K × I → ℤ) → ℝ) : ℝ :=
  finiteDensityMass (selectedResidueSmoothWeight modulus G V) D

theorem selectedResidueDensityMass_complex {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (D : (K × I → ℤ) → ℝ) :
    (selectedResidueDensityMass modulus G V D : ℂ) =
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (D x : ℂ) := by
  simp only [selectedResidueDensityMass, finiteDensityMass_complex, selectedResidueSmoothPMF_toReal]

noncomputable def selectedResidueDensityPMF {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) : PMF (K × I → ℤ) :=
  finiteDensityTiltPMF _ (rectangularWeightIndices 0 V 1)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_zero_off modulus G V hV) hZ D hD0 hD

theorem selectedResidueDensityPMF_toReal {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (x : K × I → ℤ) :
    (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal =
      (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * D x /
        selectedResidueDensityMass modulus G V D := by
  unfold selectedResidueDensityMass at hD ⊢
  simp only [selectedResidueDensityPMF, finiteDensityTiltPMF_toReal, selectedResidueSmoothPMF_toReal]

theorem selectedResidueDensityPMF_complexMean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (f : (K × I → ℤ) → ℂ) :
    (∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * f x) =
      (∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * ((D x : ℂ) * f x)) /
        (selectedResidueDensityMass modulus G V D : ℂ) := by
  unfold selectedResidueDensityMass at hD ⊢
  simp only [selectedResidueDensityPMF, finiteDensityTiltPMF_complexMean,
    selectedResidueSmoothPMF_toReal]

theorem selectedResidueDensityPMF_error {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (f : (K × I → ℤ) → ℂ)
    {a : ℂ} {E ε B : ℝ} (hlower : 1 / 2 ≤ selectedResidueDensityMass modulus G V D)
    (herror : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
      ((D x : ℂ) * f x)) - a‖ ≤ E)
    (hmass : |selectedResidueDensityMass modulus G V D - 1| ≤ ε) (hcap : ‖a‖ ≤ B) :
    ‖(∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * f x) - a‖ ≤
      2 * E + 2 * B * ε := by
  rw [selectedResidueDensityPMF_complexMean]
  exact complex_normalization_error hlower herror hmass hcap

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

set_option maxHeartbeats 500000 in
theorem selectedResidueDensityMass_integral {K I : Type*} [Fintype K] [Fintype I]
    (stride : I → ℕ) (cells : Finset (ColumnResiduePattern K I stride))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight stride cells V x)
    (f : (K × I → ℤ) → ℝ)
    (hf : Integrable f (selectedResidueSmoothPMF stride cells V hV hZ).toMeasure) :
    selectedResidueDensityMass stride cells V f =
      ∫ x, f x ∂(selectedResidueSmoothPMF stride cells V hV hZ).toMeasure := by
  apply Complex.ofReal_injective
  rw [selectedResidueDensityMass_complex stride cells V hV hZ,
    ← integral_complex_ofReal, PMF.integral_eq_tsum (selectedResidueSmoothPMF stride cells V hV hZ)
      (fun x => (f x : ℂ)) hf.ofReal]
  simp only [Complex.real_smul]

end Erdos3

end

section

namespace Erdos3

theorem selectedResidueDensityPMF_zero_off {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (x : K × I → ℤ) (hx : x ∉ rectangularWeightIndices 0 V 1) :
    (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal = 0 := by
  rw [selectedResidueDensityPMF_toReal, selectedResidueSmoothPMF_toReal,
    selectedResidueSmoothWeight_zero_off modulus G V hV x hx]
  simp

theorem selectedResidueDensityPMF_zero_of_density_zero {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (x : K × I → ℤ) (hx : D x = 0) :
    (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal = 0 := by
  rw [selectedResidueDensityPMF_toReal, hx, mul_zero, zero_div]

theorem selectedResidueDensityPMF_domination {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (hlower : 1 / 2 ≤ selectedResidueDensityMass modulus G V D)
    {B : ℝ} (hbound : ∀ x, D x ≤ B) (x : K × I → ℤ) :
    (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal ≤
      2 * B * (selectedResidueSmoothPMF modulus G V hV hZ x).toReal := by
  rw [selectedResidueDensityPMF_toReal, mul_div_assoc]
  have hb := (normalized_weight_range D (fun y => ⟨hD0 y, hbound y⟩) hlower x).2
  have h := mul_le_mul_of_nonneg_left hb
    (ENNReal.toReal_nonneg : 0 ≤ (selectedResidueSmoothPMF modulus G V hV hZ x).toReal)
  simpa only [mul_comm] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def selectedResidueFiniteLaw {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) :
    FiniteProbabilityWeights (rectangularWeightIndices 0 V 1) :=
  finiteSupportProbability (selectedResidueSmoothWeight modulus G V) (rectangularWeightIndices 0 V 1)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_zero_off modulus G V hV) hZ

theorem selectedResidueFiniteLaw_complexMean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (f : (K × I → ℤ) → ℂ) :
    (selectedResidueFiniteLaw modulus G V hV hZ).complexMean (fun x => f x.val) =
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * f x := by
  simp only [selectedResidueFiniteLaw, finiteSupportProbability_complexMean, selectedResidueSmoothPMF_toReal]

theorem selectedResidueFiniteLaw_mean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (f : (K × I → ℤ) → ℝ) :
    (selectedResidueFiniteLaw modulus G V hV hZ).mean (fun x => f x.val) =
      ∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * f x := by
  apply Complex.ofReal_injective
  have h := selectedResidueFiniteLaw_complexMean modulus G V hV hZ (fun x => (f x : ℂ))
  rw [FiniteProbabilityWeights.complexMean_ofReal] at h
  simpa only [Complex.ofReal_tsum, Complex.ofReal_mul] using h

theorem selectedResidueFiniteLaw_densityMass {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (D : (K × I → ℤ) → ℝ) :
    (selectedResidueFiniteLaw modulus G V hV hZ).mean (fun x => D x.val) =
      selectedResidueDensityMass modulus G V D := by
  rw [selectedResidueFiniteLaw_mean]
  simp only [selectedResidueSmoothPMF_toReal, selectedResidueDensityMass, finiteDensityMass]

theorem selectedResidueDensityPMF_mean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (f : (K × I → ℤ) → ℝ) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal * f x) =
      (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * (D x * f x)) /
        selectedResidueDensityMass modulus G V D := by
  simp only [selectedResidueDensityPMF_toReal, div_mul_eq_mul_div, mul_assoc, tsum_div_const]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

def columnResidueReduction {K I : Type*} (modulus refined : I → ℕ)
    (hdiv : ∀ i, modulus i ∣ refined i)
    (r : ColumnResiduePattern K I refined) : ColumnResiduePattern K I modulus :=
  fun z => ZMod.castHom (hdiv z.2) (ZMod (modulus z.2)) (r z)

@[simp] theorem columnResidueReduction_pattern {K I : Type*} (modulus refined : I → ℕ)
    (hdiv : ∀ i, modulus i ∣ refined i) (x : K × I → ℤ) :
    columnResidueReduction modulus refined hdiv (columnResiduePattern refined x) =
      columnResiduePattern modulus x := by
  funext z
  exact map_intCast (ZMod.castHom (hdiv z.2) (ZMod (modulus z.2))) (x z)

noncomputable def selectedResidueRefinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus)) :
    Finset (ColumnResiduePattern K I refined) :=
  Finset.univ.filter (fun r => columnResidueReduction modulus refined hdiv r ∈ G)

@[simp] theorem mem_selectedResidueRefinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (r : ColumnResiduePattern K I refined) :
    r ∈ selectedResidueRefinement modulus refined hdiv G ↔
      columnResidueReduction modulus refined hdiv r ∈ G := by
  simp only [selectedResidueRefinement, Finset.mem_filter, Finset.mem_univ, true_and]

theorem selectedResidueSmoothWeight_refinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (x : K × I → ℤ) :
    selectedResidueSmoothWeight refined (selectedResidueRefinement modulus refined hdiv G) V x =
      selectedResidueSmoothWeight modulus G V x := by
  simp only [selectedResidueSmoothWeight, mem_selectedResidueRefinement,
    columnResidueReduction_pattern]

theorem selectedResidueSmoothMass_refinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) :
    (∑' x, selectedResidueSmoothWeight refined (selectedResidueRefinement modulus refined hdiv G) V x) =
      ∑' x, selectedResidueSmoothWeight modulus G V x := by
  simp only [selectedResidueSmoothWeight_refinement]

theorem selectedResidueSmoothPMF_refinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (hZ' : 0 < ∑' x, selectedResidueSmoothWeight refined
      (selectedResidueRefinement modulus refined hdiv G) V x) :
    selectedResidueSmoothPMF refined (selectedResidueRefinement modulus refined hdiv G) V hV hZ' =
      selectedResidueSmoothPMF modulus G V hV hZ := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight_refinement]

theorem selectedResidueRefinement_nonempty {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (hG : G.Nonempty) : (selectedResidueRefinement modulus refined hdiv G).Nonempty := by
  obtain ⟨r, hr⟩ := hG
  refine ⟨columnResiduePattern refined (columnResidueRepresentative modulus r), ?_⟩
  rw [mem_selectedResidueRefinement, columnResidueReduction_pattern]
  have hrep : columnResiduePattern modulus (columnResidueRepresentative modulus r) = r := by
    funext z
    exact columnResidueRepresentative_cast modulus r z
  rwa [hrep]

noncomputable def selectedResidueExtraRefinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) [∀ i, NeZero (modulus i)] (q : ℕ) [NeZero q]
    (G : Finset (ColumnResiduePattern K I modulus)) :
    Finset (ColumnResiduePattern K I (fun i => modulus i * q)) :=
  selectedResidueRefinement modulus (fun i => modulus i * q) (fun i => dvd_mul_right (modulus i) q) G

def refinedColumnExtraResidue {K I : Type*} (modulus : I → ℕ) (q : ℕ)
    (r : ColumnResiduePattern K I (fun i => modulus i * q)) : K × I → ZMod q :=
  columnResidueReduction (fun _ => q) (fun i => modulus i * q)
    (fun i => dvd_mul_left q (modulus i)) r

theorem refinedColumnExtraResidue_of_pattern {K I : Type*} (modulus : I → ℕ) (q : ℕ)
    (r : ColumnResiduePattern K I (fun i => modulus i * q)) (x : K × I → ℤ)
    (hx : columnResiduePattern (fun i => modulus i * q) x = r) :
    (fun z => (x z : ZMod q)) = refinedColumnExtraResidue modulus q r := by
  rw [← hx, refinedColumnExtraResidue, columnResidueReduction_pattern]
  rfl

theorem refinedResidueLatticeArray_extraResidue {K I : Type*} (modulus : I → ℕ) (q : ℕ)
    (r : ColumnResiduePattern K I (fun i => modulus i * q)) (x : K × I → ℤ) :
    (fun z => (residueLatticeArray (columnResidueRepresentative (fun i => modulus i * q) r)
      (fun i => modulus i * q) x z : ZMod q)) = refinedColumnExtraResidue modulus q r := by
  apply refinedColumnExtraResidue_of_pattern
  funext z
  simp only [columnResiduePattern, residueLatticeArray, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    columnResidueRepresentative_cast]

theorem selectedResidueDensityMass_refinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (D : (K × I → ℤ) → ℝ) :
    selectedResidueDensityMass refined (selectedResidueRefinement modulus refined hdiv G) V D =
      selectedResidueDensityMass modulus G V D := by
  simp only [selectedResidueDensityMass, finiteDensityMass, selectedResidueSmoothWeight_refinement]

theorem selectedResidueDensityPMF_refinement {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (hZ' : 0 < ∑' x, selectedResidueSmoothWeight refined
      (selectedResidueRefinement modulus refined hdiv G) V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (hD' : 0 < selectedResidueDensityMass refined
      (selectedResidueRefinement modulus refined hdiv G) V D) :
    selectedResidueDensityPMF refined (selectedResidueRefinement modulus refined hdiv G) V hV hZ'
        D hD0 hD' = selectedResidueDensityPMF modulus G V hV hZ D hD0 hD := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [selectedResidueDensityPMF_toReal, selectedResidueDensityMass_refinement,
    selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight_refinement]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem selectedResidueDensityPMF_raw_error {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (f : (K × I → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {a : ℂ} {η γ : ℝ}
    (htest : ‖(∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * f x) - a‖ ≤ η)
    (hmass : |selectedResidueDensityMass modulus G V D - 1| ≤ γ) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * ((D x : ℂ) * f x)) - a‖ ≤ η + γ := by
  let p := selectedResidueDensityPMF modulus G V hV hZ D hD0 hD
  let b : ℂ := ∑' x, ((p x).toReal : ℂ) * f x
  have hb : ‖b‖ ≤ 1 := by
    have hh := pmf_complex_average_error p f (fun _ => 0) hf
      (fun _ => by simp : ∀ x, ‖(0 : ℂ)‖ ≤ (0 : ℝ)) (by simpa using hf)
    simpa only [mul_zero, tsum_zero, sub_zero, b] using hh
  have heq := selectedResidueDensityPMF_complexMean modulus G V hV hZ D hD0 hD f
  have hmassc : (selectedResidueDensityMass modulus G V D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hraw : (∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * ((D x : ℂ) * f x)) =
      (selectedResidueDensityMass modulus G V D : ℂ) * b := by
    dsimp only [b, p]
    rw [heq, mul_div_cancel₀ _ hmassc]
  rw [hraw]
  have hstep : ‖(selectedResidueDensityMass modulus G V D : ℂ) * b - b‖ ≤ γ := by
    rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by simpa using hmass)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((selectedResidueDensityMass modulus G V D : ℂ) * b) b a
  exact ht.trans (by linarith)

theorem selectedResidueDensityPMF_singleton_complexMean_congr {K I : Type*}
    [Fintype K] [Fintype I] (modulus : I → ℕ) (r : ColumnResiduePattern K I modulus)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus {r} V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus {r} V D)
    (f g : (K × I → ℤ) → ℂ)
    (heq : ∀ x, columnResiduePattern modulus x = r → f x = g x) :
    (∑' x, ((selectedResidueDensityPMF modulus {r} V hV hZ D hD0 hD x).toReal : ℂ) * f x) =
      ∑' x, ((selectedResidueDensityPMF modulus {r} V hV hZ D hD0 hD x).toReal : ℂ) * g x := by
  apply tsum_congr
  intro x
  by_cases hx : columnResiduePattern modulus x = r
  · rw [heq x hx]
  · have hz : (selectedResidueDensityPMF modulus {r} V hV hZ D hD0 hD x).toReal = 0 := by
      rw [selectedResidueDensityPMF_toReal, selectedResidueSmoothPMF_toReal]
      simp [selectedResidueSmoothWeight, hx]
    simp [hz]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothProbabilityProfile_plateau (x : ℝ) (hx : |x| ≤ 1 / 2) :
    smoothProbabilityProfile x = smoothProbabilityProfile 0 := by
  have hx' : probabilityProfileBump x = 1 := probabilityProfileBump.one_of_mem_closedBall
    (by simpa [probabilityProfileBump, Real.dist_eq] using hx)
  have h0 : probabilityProfileBump 0 = 1 := probabilityProfileBump.one_of_mem_closedBall
    (by simp [probabilityProfileBump])
  simp only [smoothProbabilityProfile, ContDiffBump.normed_def, hx', h0]

theorem selectedResidueSmoothWeight_plateau {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (cells : Finset (ColumnResiduePattern K X q)) (V : K × X → ℝ)
    (z : K × X → ℤ) (hz : columnResiduePattern q z ∈ cells)
    (hsmall : ∀ i, |(z i : ℝ) / V i| ≤ 1 / 2) :
    selectedResidueSmoothWeight q cells V z =
      (smoothProbabilityProfile 0) ^ Fintype.card (K × X) := by
  classical
  simp only [selectedResidueSmoothWeight, hz, ite_true]
  unfold smoothProductProfile
  calc
    _ = ∏ _i : K × X, smoothProbabilityProfile 0 :=
      Finset.prod_congr rfl (fun i _ => smoothProbabilityProfile_plateau _ (hsmall i))
    _ = _ := by simp

theorem selectedResidueDensityMass_window_bound {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (cells : Finset (ColumnResiduePattern K X q))
    (V : K × X → ℝ) (hV : ∀ i, 0 < V i)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells V z)
    (D : (K × X → ℤ) → ℝ) (hD : ∀ z, 0 ≤ D z)
    (window : Finset (K × X → ℤ))
    (hresidue : ∀ z ∈ window, columnResiduePattern q z ∈ cells)
    (hsmall : ∀ z ∈ window, ∀ i, |(z i : ℝ) / V i| ≤ 1 / 2) :
    (∑ z ∈ window, D z) ≤
      ((∑' z, selectedResidueSmoothWeight q cells V z) /
        (smoothProbabilityProfile 0) ^ Fintype.card (K × X)) *
          selectedResidueDensityMass q cells V D := by
  apply finiteDensityMass_sum_le_of_weight_lower (selectedResidueSmoothWeight q cells V) D
    (rectangularWeightIndices 0 V 1) window (selectedResidueSmoothWeight_nonneg q cells V)
    (selectedResidueSmoothWeight_zero_off q cells V hV) hD hZ
    (pow_pos smoothProbabilityProfile_pos_zero _)
  intro z hz
  exact (selectedResidueSmoothWeight_plateau q cells V z (hresidue z hz) (hsmall z hz)).ge

theorem selectedResidueSmoothWeight_singleton_mass_upper {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ i, 0 < V i)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V i) :
    (∑' z, selectedResidueSmoothWeight q {r} V z) ≤
      (3 / 2 : ℝ) ^ Fintype.card (K × X) * ∏ i, residueProfileWidth q V i := by
  classical
  have he : selectedResidueSmoothWeight q {r} V =
      residueSmoothWeight (columnResidueRepresentative q r) q V := by
    funext z
    simp only [selectedResidueSmoothWeight, residueSmoothWeight_eq_pattern, Finset.mem_singleton]
  rw [he, ← residueSmoothWeight_mass _ q hq V hV,
    shiftedSmoothProductMass_eq_prod _ _ (residueProfileWidth_pos q V hq hV)]
  calc
    _ ≤ ∏ i : K × X, 3 * residueProfileWidth q V i / 2 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact tsum_nonneg (fun _ => (smoothProbabilityProfile_range _).1)
      · intro i _
        exact (shiftedSmoothSampleSum_bounds _ (hscale i)).2
    _ = _ := by
      simp_rw [show ∀ i : K × X, 3 * residueProfileWidth q V i / 2 =
        (3 / 2 : ℝ) * residueProfileWidth q V i by intro i; ring]
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ]

theorem selectedResidueDensityMass_singleton_window_bound {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ i, 0 < V i)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V i)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q {r} V z)
    (D : (K × X → ℤ) → ℝ) (hD : ∀ z, 0 ≤ D z)
    (window : Finset (K × X → ℤ))
    (hresidue : ∀ z ∈ window, columnResiduePattern q z = r)
    (hsmall : ∀ z ∈ window, ∀ i, |(z i : ℝ) / V i| ≤ 1 / 2) :
    (∑ z ∈ window, D z) ≤
      ((3 / 2 : ℝ) ^ Fintype.card (K × X) * (∏ i, residueProfileWidth q V i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (K × X)) *
          selectedResidueDensityMass q {r} V D := by
  classical
  have hm : 0 ≤ selectedResidueDensityMass q {r} V D := by
    apply tsum_nonneg
    intro z
    exact mul_nonneg (div_nonneg (selectedResidueSmoothWeight_nonneg q {r} V z) hZ.le) (hD z)
  apply (selectedResidueDensityMass_window_bound q {r} V hV hZ D hD window
    (fun z hz => Finset.mem_singleton.mpr (hresidue z hz)) hsmall).trans
  apply mul_le_mul_of_nonneg_right _ hm
  exact div_le_div_of_nonneg_right (selectedResidueSmoothWeight_singleton_mass_upper q hq r V hV hscale)
    (pow_pos smoothProbabilityProfile_pos_zero _).le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialRationalApproximationMono
noncomputable section
namespace OAI

section

namespace Erdos3

def PolynomialRationalApproximation {I : Type*} (T : I → ℝ) (R : ℝ)
    (P : MvPolynomial I ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ R ∧ ∃ Q : MvPolynomial I ℤ,
    ∀ α, |P.coeff α - ((Q.coeff α : ℤ) : ℝ) / D| ≤ R / monomialScale T α

theorem polynomialRationalApproximation_of_decomposition {I : Type*}
    (T : I → ℝ) (R : ℝ) (P E : MvPolynomial I ℝ) (Q : MvPolynomial I ℤ)
    (D : ℕ) (hD : 0 < D) (hDR : (D : ℝ) ≤ R)
    (hP : P = E + MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q)
    (hE : ∀ α, |E.coeff α| ≤ R / monomialScale T α) :
    PolynomialRationalApproximation T R P := by
  refine ⟨D, hD, hDR, Q, ?_⟩
  intro α
  rw [hP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    integerPolynomialQuotient_coeff, add_sub_cancel_right]
  exact hE α

theorem polynomialRationalApproximation_decomposition {I : Type*}
    (T : I → ℝ) (R : ℝ) (P : MvPolynomial I ℝ)
    (h : PolynomialRationalApproximation T R P) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ R ∧
      ∃ E : MvPolynomial I ℝ, ∃ Q : MvPolynomial I ℤ,
        P = E + MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q ∧
        ∀ α, |E.coeff α| ≤ R / monomialScale T α := by
  obtain ⟨D, hD, hDR, Q, hQ⟩ := h
  refine ⟨D, hD, hDR,
    P - MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q, Q, ?_, ?_⟩
  · exact (sub_add_cancel P _).symm
  · intro α
    simpa only [MvPolynomial.coeff_sub, integerPolynomialQuotient_coeff] using hQ α

end Erdos3

end

section

namespace Erdos3

theorem PolynomialRationalApproximation.mono {I : Type*}
    {T : I → ℝ} {R S : ℝ} {P : MvPolynomial I ℝ}
    (h : PolynomialRationalApproximation T R P) (hRS : R ≤ S)
    (hT : ∀ i, 0 < T i) : PolynomialRationalApproximation T S P := by
  obtain ⟨D, hD, hDR, Q, hQ⟩ := h
  exact ⟨D, hD, hDR.trans hRS, Q, fun α =>
    (hQ α).trans (div_le_div_of_nonneg_right hRS (monomialScale_pos T hT α).le)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveNormalizationError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem complex_remove_normalization {N : ℂ} {Z : ℝ} (hZ : 0 < Z) (hN : ‖N‖ ≤ Z) :
    ‖N/(Z : ℂ)-N‖ ≤ |Z-1| := by
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hunit : ‖N/(Z : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
    exact (div_le_one hZ).mpr hN
  have he : N/(Z : ℂ)-N = (N/(Z : ℂ))*(1-(Z : ℂ)) := by field_simp
  rw [he, norm_mul]
  calc
    _ ≤ 1 * ‖1-(Z : ℂ)‖ := mul_le_mul_of_nonneg_right hunit (norm_nonneg _)
    _ = |Z-1| := by
      rw [one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]

theorem FiniteProbabilityWeights.norm_density_weighted_complexMean_le
    {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.complexMean (fun x => (D x : ℂ)*f x)‖ ≤ p.mean D := by
  apply (p.norm_complexMean_le_mean_norm _).trans
  apply p.mean_mono
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD x)]
  exact (mul_le_mul_of_nonneg_left (hf x) (hD x)).trans_eq (mul_one _)

theorem selectedResidueDensityPMF_remove_normalization {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D)
    (f : (K × I → ℤ) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal : ℂ)*f z) -
      (∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*((D z : ℂ)*f z))‖ ≤
        |selectedResidueDensityMass modulus T W D-1| := by
  rw [selectedResidueDensityPMF_complexMean]
  apply complex_remove_normalization hD
  rw [← selectedResidueFiniteLaw_complexMean modulus T W hW hZ (fun z => (D z : ℂ)*f z),
    ← selectedResidueFiniteLaw_densityMass modulus T W hW hZ D]
  exact FiniteProbabilityWeights.norm_density_weighted_complexMean_le
    (selectedResidueFiniteLaw modulus T W hW hZ)
    (fun z => D z.val) (fun z => hD0 z.val) (fun z => f z.val) (fun z => hf z.val)

theorem selectedResidueDensityPMF_error_of_bounded_test {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D)
    (f : (K × I → ℤ) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    {a : ℂ} {ε η : ℝ}
    (herror : ‖(∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*
      (f z*(D z : ℂ)))-a‖ ≤ ε)
    (hmass : |selectedResidueDensityMass modulus T W D-1| ≤ η) :
    ‖(∑' z, ((selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal : ℂ)*f z)-a‖ ≤ η+ε := by
  have hcomm : (∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*
      ((D z : ℂ)*f z)) =
      ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*(f z*(D z : ℂ)) := by
    apply tsum_congr
    intro z
    rw [mul_comm (D z : ℂ) (f z)]
  have herror' : ‖(∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*
      ((D z : ℂ)*f z))-a‖ ≤ ε := by
    rw [hcomm]
    exact herror
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((selectedResidueDensityPMF_remove_normalization modulus T W hW hZ D hD0 hD f hf).trans hmass)
    herror')

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorTranslationPolynomialSymbolDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem sumExponent_injective (β : τ →₀ ℕ) :
    Function.Injective (fun α : σ →₀ ℕ => α.sumElim β) := by
  intro α γ h
  ext i
  exact congrArg (fun a : σ ⊕ τ →₀ ℕ => a (Sum.inl i)) h

noncomputable def polynomialSlotCoefficient (β : τ →₀ ℕ) :
    MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial σ R :=
  (MvPolynomial.basisMonomials σ R).repr.symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (fun α : σ →₀ ℕ => α.sumElim β) (sumExponent_injective β)).comp
      (MvPolynomial.basisMonomials (σ ⊕ τ) R).repr.toLinearMap)

theorem polynomialSlotCoefficient_coeff (β : τ →₀ ℕ) (α : σ →₀ ℕ)
    (P : MvPolynomial (σ ⊕ τ) R) :
    (polynomialSlotCoefficient β P).coeff α = P.coeff (α.sumElim β) := by
  change ((MvPolynomial.basisMonomials σ R).repr
    ((MvPolynomial.basisMonomials σ R).repr.symm _)) α = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem sumExponent_weight (v : σ → ℕ) (w : τ → ℕ) (α : σ →₀ ℕ) (β : τ →₀ ℕ) :
    Finsupp.weight (Sum.elim v w) (α.sumElim β) =
      Finsupp.weight v α + Finsupp.weight w β := by
  simp only [Finsupp.weight_apply, Finsupp.sum_sumElim, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]

theorem polynomialSlotCoefficient_degree (v : σ → ℕ) (w : τ → ℕ)
    {n : ℕ} {P : MvPolynomial (σ ⊕ τ) R}
    (hP : P ∈ weightedSupportLE (Sum.elim v w) n) (β : τ →₀ ℕ) :
    polynomialSlotCoefficient β P ∈ weightedSupportLE v (n - Finsupp.weight w β) := by
  intro α hα
  change α ∈ (polynomialSlotCoefficient β P).support at hα
  have hne : (polynomialSlotCoefficient β P).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rw [polynomialSlotCoefficient_coeff] at hne
  have h : Finsupp.weight (Sum.elim v w) (α.sumElim β) ≤ n :=
    hP (MvPolynomial.mem_support_iff.mpr hne)
  rw [sumExponent_weight] at h
  change Finsupp.weight v α ≤ n - Finsupp.weight w β
  omega

theorem polynomialSlotCoefficient_monomial [DecidableEq τ] (α : σ →₀ ℕ) (β γ : τ →₀ ℕ) (c : R) :
    polynomialSlotCoefficient β (monomial (α.sumElim γ) c) =
      if γ = β then monomial α c else 0 := by
  classical
  ext δ
  rw [polynomialSlotCoefficient_coeff]
  by_cases hγ : γ = β
  · subst γ
    simp only [ite_true, coeff_monomial]
    simp only [(sumExponent_injective β).eq_iff]
  · have hne : α.sumElim γ ≠ δ.sumElim β := by
      intro h
      apply hγ
      ext i
      exact congrArg (fun a : σ ⊕ τ →₀ ℕ => a (Sum.inr i)) h
    simp only [hγ, ite_false, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      coeff_monomial, hne]

theorem polynomialParameterEval_monomial (t : σ → R)
    (α : σ →₀ ℕ) (β : τ →₀ ℕ) (c : R) :
    aeval (Sum.elim (fun i => C (t i)) X) (monomial (α.sumElim β) c) =
      monomial β (aeval t (monomial α c)) := by
  classical
  simp only [aeval_monomial, Finsupp.prod_sumElim, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, MvPolynomial.algebraMap_eq]
  simp only [← map_pow, ← map_finsuppProd, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← mul_assoc, ← map_mul]
  rw [← monomial_eq]

theorem polynomialSlotCoefficient_eval (t : σ → R) (β : τ →₀ ℕ)
    (P : MvPolynomial (σ ⊕ τ) R) :
    aeval t (polynomialSlotCoefficient β P) =
      (aeval (Sum.elim (fun i => C (t i)) X) P).coeff β := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    let e : (σ ⊕ τ →₀ ℕ) ≃ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp
    obtain ⟨⟨α, γ⟩, hm⟩ := e.symm.surjective m
    change α.sumElim γ = m at hm
    rw [← hm, polynomialSlotCoefficient_monomial, polynomialParameterEval_monomial]
    by_cases h : γ = β <;> simp [h, coeff_monomial]
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem polynomialSlotCoefficient_weightedHomogeneousComponent
    {U B R : Type*} [CommRing R] (v : U → ℕ) (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial (U ⊕ B) R}
    (hP : P ∈ weightedSupportLE (Sum.elim v w) d) (α : B →₀ ℕ) :
    weightedHomogeneousComponent v (d - Finsupp.weight w α) (polynomialSlotCoefficient α P) =
      polynomialSlotCoefficient α (weightedHomogeneousComponent (Sum.elim v w) d P) := by
  classical
  ext β
  rw [coeff_weightedHomogeneousComponent, polynomialSlotCoefficient_coeff,
    polynomialSlotCoefficient_coeff, coeff_weightedHomogeneousComponent, sumExponent_weight]
  by_cases hc : P.coeff (β.sumElim α) = 0
  · simp only [hc, ite_self]
  · have hdegree : Finsupp.weight (Sum.elim v w) (β.sumElim α) ≤ d :=
      hP (mem_support_iff.mpr hc)
    rw [sumExponent_weight] at hdegree
    have heq : Finsupp.weight v β = d - Finsupp.weight w α ↔
        Finsupp.weight v β + Finsupp.weight w α = d := by omega
    simp only [heq]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem polynomialSlotCoefficient_eq_zero_of_weight_ge (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLT (Sum.elim (fun _ : U => 0) w) d)
    (α : B →₀ ℕ) (hd : d ≤ Finsupp.weight w α) :
    polynomialSlotCoefficient α P = 0 := by
  ext β
  rw [polynomialSlotCoefficient_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hlt : Finsupp.weight (Sum.elim (fun _ : U => 0) w) (β.sumElim α) < d :=
    hP (mem_support_iff.mpr hne)
  rw [sumExponent_weight] at hlt
  have hz : Finsupp.weight (fun _ : U => (0 : ℕ)) β = 0 := by
    simp [Finsupp.weight_apply]
  rw [hz, zero_add] at hlt
  exact (not_lt_of_ge hd) hlt

theorem specializeMajorParameters_mem_weightedSupportLT (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLT (Sum.elim (fun _ : U => 0) w) d)
    (u : U → ℝ) :
    specializeMajorParameters (RingHom.id ℝ) P u ∈ weightedSupportLT w d := by
  change aeval (Sum.elim (fun i => C (u i)) X) P ∈ weightedSupportLT w d
  apply weightedSupportLT_aeval _ _ _ _ hP
  intro i
  cases i with
  | inl j => exact weightedSupportLE_C w 0 (u j)
  | inr j => exact weightedSupportLE_X w j

theorem polynomialSlotCoefficient_totalDegree_le (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (α : B →₀ ℕ) :
    (polynomialSlotCoefficient α P).totalDegree ≤ d - Finsupp.weight w α := by
  exact (mem_weightedSupportLE_one_iff _ _).mp
    (polynomialSlotCoefficient_degree (fun _ : U => 1) w hP α)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

noncomputable def majorTranslationJointPolynomial
    (D : MvPolynomial (U ⊕ B) ℝ) (x : B → MvPolynomial U ℝ) :
    MvPolynomial (U ⊕ B) ℝ :=
  D - eval₂Hom C (fun j => X (Sum.inr j) - rename Sum.inl (x j))
    (specializeMajorParameters (RingHom.id ℝ) D 0)

theorem majorTranslationJointPolynomial_eq_sub_aeval
    (D : MvPolynomial (U ⊕ B) ℝ) (x : B → MvPolynomial U ℝ) :
    majorTranslationJointPolynomial D x =
      D - aeval (Sum.elim (fun _ : U => 0)
        (fun j => X (Sum.inr j) - rename Sum.inl (x j))) D := by
  have hfreeze : specializeMajorParameters (RingHom.id ℝ) D 0 =
      aeval (R := ℝ) (Sum.elim (fun _ : U => 0) (X : B → MvPolynomial B ℝ)) D := by
    simp only [specializeMajorParameters, RingHom.comp_id, Pi.zero_apply, map_zero]
    rfl
  rw [majorTranslationJointPolynomial, hfreeze]
  congr 1
  change aeval (R := ℝ) (fun j => X (Sum.inr j) - rename Sum.inl (x j))
      (aeval (Sum.elim (fun _ : U => 0) X) D) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f => aeval f D)
  funext i
  cases i <;> simp

theorem majorTranslationJointPolynomial_specialize
    (D : MvPolynomial (U ⊕ B) ℝ) (x : B → MvPolynomial U ℝ) (u : U → ℝ) :
    specializeMajorParameters (RingHom.id ℝ) (majorTranslationJointPolynomial D x) u =
      (algebraicMajorSymbol D (specializeMajorParameters (RingHom.id ℝ) D 0) x u).polynomial := by
  have hsub : specializeMajorParameters (RingHom.id ℝ) (majorTranslationJointPolynomial D x) u =
      specializeMajorParameters (RingHom.id ℝ) D u -
      specializeMajorParameters (RingHom.id ℝ)
        (eval₂Hom C (fun j => X (Sum.inr j) - rename Sum.inl (x j))
          (specializeMajorParameters (RingHom.id ℝ) D 0)) u := by
    simp only [majorTranslationJointPolynomial, specializeMajorParameters, map_sub]
  rw [hsub, specializeMajorParameters_translatedSlice]
  rfl

theorem majorParameterRename_degree (v : U → ℕ) (w : B → ℕ)
    {P : MvPolynomial U ℝ} {d : ℕ} (hP : P ∈ weightedSupportLE v d) :
    rename (Sum.inl : U → U ⊕ B) P ∈ weightedSupportLE (Sum.elim v w) d := by
  apply polynomialHom_preserves_weightedDegree v (Sum.elim v w) (rename Sum.inl) _ hP
  intro i
  simpa only [rename_X, Sum.elim_inl] using
    weightedSupportLE_X (R := ℝ) (Sum.elim v w) (Sum.inl i)

theorem majorParameterRename_slot_degree_zero (w : B → ℕ) (P : MvPolynomial U ℝ) :
    rename (Sum.inl : U → U ⊕ B) P ∈
      weightedSupportLE (Sum.elim (fun _ : U => 0) w) 0 := by
  apply majorParameterRename_degree
  intro α _
  simp [Finsupp.weight_apply]

theorem majorTranslationJointPolynomial_degree (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) (hx : ∀ j, (x j).totalDegree ≤ w j) :
    majorTranslationJointPolynomial D x ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) d := by
  rw [majorTranslationJointPolynomial_eq_sub_aeval]
  apply (weightedSupportLE _ _).sub_mem hD
  apply weightedSupportLE_aeval _ _ _ _ hD
  intro i
  cases i with
  | inl i => exact Submodule.zero_mem _
  | inr j =>
      exact (weightedSupportLE _ _).sub_mem
        (weightedSupportLE_X (Sum.elim (fun _ : U => 1) w) (Sum.inr j))
        (majorParameterRename_degree (fun _ => 1) w
          ((mem_weightedSupportLE_one_iff (x j) (w j)).mpr (hx j)))

theorem majorTranslationJointPolynomial_slot_lower (w : B → ℕ) (hw : ∀ j, 0 < w j)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) :
    majorTranslationJointPolynomial D x ∈
      weightedSupportLT (Sum.elim (fun _ : U => 0) w) d := by
  rw [majorTranslationJointPolynomial_eq_sub_aeval]
  apply weightedComparison_difference (Sum.elim (fun _ : U => 1) w)
    (Sum.elim (fun _ : U => 0) w) (AlgHom.id ℝ _)
    (aeval (Sum.elim (fun _ : U => 0)
      (fun j => X (Sum.inr j) - rename Sum.inl (x j)))) _ _ _ hD
  · intro i
    cases i with
    | inl i =>
        exact weightedSupportLE_mono (by decide : 0 ≤ 1)
          (weightedSupportLE_X (Sum.elim (fun _ : U => 0) w) (Sum.inl i))
    | inr j => exact weightedSupportLE_X (Sum.elim (fun _ : U => 0) w) (Sum.inr j)
  · intro i
    simp only [aeval_X]
    cases i with
    | inl i => exact Submodule.zero_mem _
    | inr j =>
        exact (weightedSupportLE _ _).sub_mem
          (weightedSupportLE_X (Sum.elim (fun _ : U => 0) w) (Sum.inr j))
          (weightedSupportLE_mono (Nat.zero_le _) (majorParameterRename_slot_degree_zero w (x j)))
  · intro i
    simp only [AlgHom.id_apply, aeval_X]
    cases i with
    | inl i =>
        simp only [Sum.elim_inl, sub_zero]
        exact weightedSupportLE_lt_succ
          (weightedSupportLE_X (Sum.elim (fun _ : U => 0) w) (Sum.inl i))
    | inr j =>
        simp only [Sum.elim_inr, sub_sub_cancel]
        intro α hα
        exact (majorParameterRename_slot_degree_zero w (x j) hα).trans_lt (hw j)

theorem majorTranslationJointPolynomial_coefficient_eq_zero (w : B → ℕ)
    (hw : ∀ j, 0 < w j) {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) (α : B →₀ ℕ) (hα : d ≤ Finsupp.weight w α) :
    polynomialSlotCoefficient α (majorTranslationJointPolynomial D x) = 0 :=
  polynomialSlotCoefficient_eq_zero_of_weight_ge w
    (majorTranslationJointPolynomial_slot_lower w hw hD x) α hα

theorem majorTranslationJointPolynomial_specialize_lower (w : B → ℕ)
    (hw : ∀ j, 0 < w j) {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) (u : U → ℝ) :
    specializeMajorParameters (RingHom.id ℝ) (majorTranslationJointPolynomial D x) u ∈
      weightedSupportLT w d :=
  specializeMajorParameters_mem_weightedSupportLT w
    (majorTranslationJointPolynomial_slot_lower w hw hD x) u

theorem majorTranslationJointPolynomial_coefficient_totalDegree (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) (hx : ∀ j, (x j).totalDegree ≤ w j) (α : B →₀ ℕ) :
    (polynomialSlotCoefficient α (majorTranslationJointPolynomial D x)).totalDegree ≤
      d - Finsupp.weight w α :=
  polynomialSlotCoefficient_totalDegree_le w (majorTranslationJointPolynomial_degree w hD x hx) α

theorem majorTranslationJointPolynomial_bounds (w : B → ℕ) (hw : ∀ j, 0 < w j)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (x : B → MvPolynomial U ℝ) (hx : ∀ j, (x j).totalDegree ≤ w j) :
    majorTranslationJointPolynomial D x ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
    (∀ α, d ≤ Finsupp.weight w α →
      polynomialSlotCoefficient α (majorTranslationJointPolynomial D x) = 0) ∧
    (∀ u, specializeMajorParameters (RingHom.id ℝ) (majorTranslationJointPolynomial D x) u ∈
      weightedSupportLT w d) ∧
    (∀ α, (polynomialSlotCoefficient α (majorTranslationJointPolynomial D x)).totalDegree ≤
      d - Finsupp.weight w α) := by
  have hle : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
    fun _ hα => (hD (mem_support_iff.mp hα)).le
  exact ⟨majorTranslationJointPolynomial_degree w hle x hx,
    majorTranslationJointPolynomial_coefficient_eq_zero w hw hle x,
    majorTranslationJointPolynomial_specialize_lower w hw hle x,
    majorTranslationJointPolynomial_coefficient_totalDegree w hle x hx⟩

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

noncomputable def majorTranslationTopCoordinates (w : B → ℕ)
    (A : B → MvPolynomial U ℝ) (j : B) : MvPolynomial U ℝ :=
  weightedHomogeneousComponent (fun _ : U => 1) (w j) (A j)

theorem majorTranslationTopCoordinates_homogeneous (w : B → ℕ)
    (A : B → MvPolynomial U ℝ) (j : B) :
    (majorTranslationTopCoordinates w A j).IsWeightedHomogeneous (fun _ : U => 1) (w j) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem majorTranslationTopCoordinates_degree (w : B → ℕ)
    (A : B → MvPolynomial U ℝ) (j : B) :
    (majorTranslationTopCoordinates w A j).totalDegree ≤ w j := by
  apply (mem_weightedSupportLE_one_iff _ _).mp
  intro α hα
  exact (majorTranslationTopCoordinates_homogeneous w A j (mem_support_iff.mp hα)).le

theorem majorTranslationTopCoordinates_remainder (w : B → ℕ)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) (j : B) :
    A j - majorTranslationTopCoordinates w A j ∈ weightedSupportLT (fun _ : U => 1) (w j) :=
  weightedTopPart_remainder_lt (fun _ : U => 1)
    ((mem_weightedSupportLE_one_iff _ _).mpr (hA j))

theorem majorParameterRename_lower (v : U → ℕ) (w : B → ℕ)
    {P : MvPolynomial U ℝ} {d : ℕ} (hP : P ∈ weightedSupportLT v d) :
    rename (Sum.inl : U → U ⊕ B) P ∈ weightedSupportLT (Sum.elim v w) d := by
  apply weightedSupportLT_map v (Sum.elim v w) (rename Sum.inl) _ hP
  intro i
  simpa only [rename_X, Sum.elim_inl] using
    weightedSupportLE_X (R := ℝ) (Sum.elim v w) (Sum.inl i)

theorem majorParameterRename_homogeneous (v : U → ℕ) (w : B → ℕ)
    {P : MvPolynomial U ℝ} {d : ℕ} (hP : P.IsWeightedHomogeneous v d) :
    (rename (Sum.inl : U → U ⊕ B) P).IsWeightedHomogeneous (Sum.elim v w) d := by
  rw [rename_eq_aeval]
  exact aeval_isWeightedHomogeneous v (Sum.elim v w) (X ∘ Sum.inl)
    (fun i => isWeightedHomogeneous_X (R := ℝ) (Sum.elim v w) (Sum.inl i)) hP

theorem majorTranslationJointPolynomial_top_homogeneous (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) :
    (majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A)).IsWeightedHomogeneous
      (Sum.elim (fun _ : U => 1) w) d := by
  rw [majorTranslationJointPolynomial_eq_sub_aeval]
  apply hD.sub
  apply aeval_isWeightedHomogeneous _ _ _ _ hD
  intro i
  cases i with
  | inl i => exact isWeightedHomogeneous_zero ℝ _ _
  | inr j =>
      exact (isWeightedHomogeneous_X (R := ℝ) (Sum.elim (fun _ : U => 1) w) (Sum.inr j)).sub
        (majorParameterRename_homogeneous (fun _ => 1) w
          (majorTranslationTopCoordinates_homogeneous w A j))

theorem majorTranslationJointPolynomial_sub_top_lower (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) :
    majorTranslationJointPolynomial D A -
      majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A) ∈
      weightedSupportLT (Sum.elim (fun _ : U => 1) w) d := by
  let v := Sum.elim (fun _ : U => 1) w
  let F := aeval (R := ℝ) (Sum.elim (fun _ : U => 0)
    (fun j => X (Sum.inr j) - rename Sum.inl (A j)))
  let G := aeval (R := ℝ) (Sum.elim (fun _ : U => 0)
    (fun j => X (Sum.inr j) - rename Sum.inl (majorTranslationTopCoordinates w A j)))
  have hF : ∀ i, F (X i) ∈ weightedSupportLE v (v i) := by
    intro i
    simp only [F, aeval_X]
    cases i with
    | inl i => exact Submodule.zero_mem _
    | inr j =>
        exact (weightedSupportLE _ _).sub_mem (weightedSupportLE_X v (Sum.inr j))
          (majorParameterRename_degree (fun _ => 1) w
            ((mem_weightedSupportLE_one_iff _ _).mpr (hA j)))
  have hG : ∀ i, G (X i) ∈ weightedSupportLE v (v i) := by
    intro i
    simp only [G, aeval_X]
    cases i with
    | inl i => exact Submodule.zero_mem _
    | inr j =>
        exact (weightedSupportLE _ _).sub_mem (weightedSupportLE_X v (Sum.inr j))
          (majorParameterRename_degree (fun _ => 1) w
            ((mem_weightedSupportLE_one_iff _ _).mpr (majorTranslationTopCoordinates_degree w A j)))
  have hdiff : ∀ i, F (X i) - G (X i) ∈ weightedSupportLT v (v i) := by
    intro i
    simp only [F, G, aeval_X]
    cases i with
    | inl i => simp only [Sum.elim_inl, sub_self]; exact Submodule.zero_mem _
    | inr j =>
        have h := (weightedSupportLT v (w j)).neg_mem
          (majorParameterRename_lower (fun _ => 1) w (majorTranslationTopCoordinates_remainder w A hA j))
        change (X (Sum.inr j) - rename Sum.inl (A j)) -
          (X (Sum.inr j) - rename Sum.inl (majorTranslationTopCoordinates w A j)) ∈
            weightedSupportLT v (w j)
        have he : (X (Sum.inr j) - rename Sum.inl (A j)) -
            (X (Sum.inr j) - rename Sum.inl (majorTranslationTopCoordinates w A j)) =
            -rename (Sum.inl : U → U ⊕ B) (A j - majorTranslationTopCoordinates w A j) := by
          rw [map_sub]
          abel
        rw [he]
        exact h
  have h := (weightedSupportLT v d).neg_mem (weightedComparison_difference v v F G hF hG hdiff hD)
  rw [majorTranslationJointPolynomial_eq_sub_aeval, majorTranslationJointPolynomial_eq_sub_aeval]
  change (D - F D) - (D - G D) ∈ weightedSupportLT v d
  convert h using 1
  abel

theorem majorTranslationJointPolynomial_weightedHomogeneousComponent (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) :
    weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (majorTranslationJointPolynomial D A) =
      majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A) := by
  have hle : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
    fun _ hα => (hD (mem_support_iff.mp hα)).le
  have hlower := majorTranslationJointPolynomial_sub_top_lower w hle A hA
  have hzero : weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
      (majorTranslationJointPolynomial D A -
        majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A)) = 0 :=
    weightedHomogeneousComponent_eq_zero' d _ (fun α hα => (hlower hα).ne)
  rw [map_sub, (majorTranslationJointPolynomial_top_homogeneous w hD A).weightedHomogeneousComponent_same,
    sub_eq_zero] at hzero
  exact hzero

theorem majorTranslationJointPolynomial_slot_top (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) (α : B →₀ ℕ) :
    weightedHomogeneousComponent (fun _ : U => 1) (d - Finsupp.weight w α)
        (polynomialSlotCoefficient α (majorTranslationJointPolynomial D A)) =
      polynomialSlotCoefficient α
        (majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A)) := by
  have hle : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
    fun _ hβ => (hD (mem_support_iff.mp hβ)).le
  rw [polynomialSlotCoefficient_weightedHomogeneousComponent (fun _ : U => 1) w
    (majorTranslationJointPolynomial_degree w hle A hA),
    majorTranslationJointPolynomial_weightedHomogeneousComponent w hD A hA]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.LayerRemovalBudgets
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteLayerBiasBudget (m : ℕ) (ζ : ℝ) : ℝ :=
  1 + ∑ i : Fin m, multiaffineBiasBudget i.val ζ

theorem finiteLayerBiasBudget_one_le (m : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    1 ≤ finiteLayerBiasBudget m ζ := by
  unfold finiteLayerBiasBudget
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (multiaffineBiasBudget_pos i.val hζ).le))

theorem multiaffineBiasBudget_le_finite {m : ℕ} (i : Fin m) {ζ : ℝ} (hζ : 0 < ζ) :
    multiaffineBiasBudget i.val ζ ≤ finiteLayerBiasBudget m ζ := by
  apply le_trans (Finset.single_le_sum (fun j _ => (multiaffineBiasBudget_pos j.val hζ).le)
    (Finset.mem_univ i))
  exact le_add_of_nonneg_left zero_le_one

noncomputable def layerRemovalRankBudget (m d : ℕ) (C D B A S : ℝ) : ℝ :=
  1 + ∑ i : Fin m,
    (((i.val + 1).factorial : ℝ) * (C * D ^ (i.val + 1)) +
      (B * S ^ (i.val + 1)) ^ (d ^ (i.val + 1)) +
      (d : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * B))

theorem layerRemovalRankBudget_bounds {m : ℕ} (i : Fin m) (d : ℕ)
    {C D B A S : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A) (hS : 0 ≤ S) :
    ((i.val + 1).factorial : ℝ) * (C * D ^ (i.val + 1)) ≤ layerRemovalRankBudget m d C D B A S ∧
    (B * S ^ (i.val + 1)) ^ (d ^ (i.val + 1)) ≤ layerRemovalRankBudget m d C D B A S ∧
    (d : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * B) ≤ layerRemovalRankBudget m d C D B A S := by
  let cost (j : Fin m) :=
    ((j.val + 1).factorial : ℝ) * (C * D ^ (j.val + 1)) +
      (B * S ^ (j.val + 1)) ^ (d ^ (j.val + 1)) +
      (d : ℝ) ^ (j.val + 1) * (A ^ (j.val + 1) * B)
  have hcost j : 0 ≤ cost j := by dsimp [cost]; positivity
  have hs : cost i ≤ ∑ j : Fin m, cost j :=
    Finset.single_le_sum (fun j _ => hcost j) (Finset.mem_univ i)
  have ht : cost i ≤ layerRemovalRankBudget m d C D B A S := by
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  have hrow : 0 ≤ ((i.val + 1).factorial : ℝ) * (C * D ^ (i.val + 1)) := by positivity
  have hden : 0 ≤ (B * S ^ (i.val + 1)) ^ (d ^ (i.val + 1)) := by positivity
  have hcoeff : 0 ≤ (d : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * B) := by positivity
  dsimp [cost] at ht
  constructor
  · linarith
  constructor <;> linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalApproximationScaling
noncomputable section
namespace OAI

section

namespace Erdos3

theorem PolynomialRationalApproximation.nat_smul {I : Type*} {T : I → ℝ} {R : ℝ}
    {P : MvPolynomial I ℝ} (h : PolynomialRationalApproximation T R P)
    (q : ℕ) (hq : 0 < q) :
    PolynomialRationalApproximation T ((q : ℝ) * R) ((q : ℝ) • P) := by
  obtain ⟨D, hD, hDR, Q, hQ⟩ := h
  have hR : 0 ≤ R := (Nat.cast_nonneg D).trans hDR
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨D, hD, hDR.trans (by nlinarith), (q : ℤ) • Q, ?_⟩
  intro α
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  calc
    |(q : ℝ) * P.coeff α - ((q : ℝ) * ((Q.coeff α : ℤ) : ℝ)) / D| =
        (q : ℝ) * |P.coeff α - ((Q.coeff α : ℤ) : ℝ) / D| := by
      rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    _ ≤ (q : ℝ) * (R / monomialScale T α) :=
      mul_le_mul_of_nonneg_left (hQ α) (Nat.cast_nonneg q)
    _ = ((q : ℝ) * R) / monomialScale T α := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.IntervalDivisorProbability
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

noncomputable def reweightPositive {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) : FiniteProbabilityWeights X :=
  ofPositiveWeights (fun x => p.weight x * w x) (fun x => mul_nonneg (p.nonneg x) (hw x)) hm

theorem reweightPositive_weight {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (x : X) :
    (p.reweightPositive w hw hm).weight x = p.weight x * w x / p.mean w := rfl

theorem reweightPositive_mean {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (f : X → ℝ) :
    (p.reweightPositive w hw hm).mean f = p.mean (fun x => w x * f x) / p.mean w := by
  simp only [mean, reweightPositive_weight, div_mul_eq_mul_div, mul_assoc, Finset.sum_div]

theorem reweightPositive_complexMean {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (f : X → ℂ) :
    (p.reweightPositive w hw hm).complexMean f =
      p.complexMean (fun x => (w x : ℂ) * f x) / (p.mean w : ℂ) := by
  simp only [complexMean, reweightPositive_weight, Complex.ofReal_div, Complex.ofReal_mul,
    div_mul_eq_mul_div, mul_assoc, Finset.sum_div]

theorem reweightPositive_fiberLaw_weight {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (r : R) :
    ((p.reweightPositive w hw hm).fiberLaw F).weight r = p.fiberMean F r w / p.mean w := by
  rw [fiberLaw_weight, fiberMean, reweightPositive_mean]
  simp only [mul_ite, mul_one, mul_zero, fiberMean]

theorem uniform_reweightPositive_eq {X : Type*} [Fintype X] [Nonempty X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < (uniform X).mean w) (hsum : 0 < ∑ x, w x) :
    (uniform X).reweightPositive w hw hm = ofPositiveWeights w hw hsum := by
  apply eq_of_weight_eq
  intro x
  change ((Fintype.card X : ℝ)⁻¹ * w x) /
    (∑ y, (Fintype.card X : ℝ)⁻¹ * w y) = w x / ∑ y, w y
  rw [← Finset.mul_sum]
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hc, hsum.ne']

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

theorem mean_mul_le_of_capped_comparison {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (D g φ : X → ℝ) {C ε : ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hg : ∀ x, g x ≤ C)
    (he : |p.mean (fun x => D x * φ x) - p.mean (fun x => g x * φ x)| ≤ ε) :
    p.mean (fun x => D x * φ x) ≤ C * p.mean φ + ε := by
  have hb : p.mean (fun x => g x * φ x) ≤ C * p.mean φ := by
    rw [← p.mean_const_mul]
    exact p.mean_mono (fun x => mul_le_mul_of_nonneg_right (hg x) (hφ x))
  have ht := (abs_le.mp he).2
  linarith

theorem reweightPositive_test_le {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < p.mean D) (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    {C ε a : ℝ} (ha : 0 < a) (hlower : a ≤ p.mean D)
    (he : p.mean (fun x => D x * φ x) ≤ C * p.mean φ + ε) :
    (p.reweightPositive D hD0 hD).mean φ ≤ (C * p.mean φ + ε) / a := by
  rw [p.reweightPositive_mean]
  have hnum : 0 ≤ C * p.mean φ + ε :=
    (p.mean_nonneg (fun x => mul_nonneg (hD0 x) (hφ x))).trans he
  exact (div_le_div_of_nonneg_right he hD.le).trans
    (div_le_div_of_nonneg_left hnum ha hlower)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem reweightPositive_lowWeightFibers_mass {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) {η : ℝ} (hη : 0 ≤ η) :
    (p.reweightPositive w hw hm).mass
      (Finset.univ.filter (fun x => F x ∈ p.lowWeightFibers F w η)) ≤ η / p.mean w := by
  rw [← fiberLaw_mass_preimage]
  unfold mass
  simp only [reweightPositive_fiberLaw_weight]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (p.lowWeightFibers_weighted_mass F w hη) hm.le

theorem reweightPositive_remove_lowWeightFibers_error {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) {η : ℝ} (hη : 0 ≤ η)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(p.reweightPositive w hw hm).complexMean f -
      (p.reweightPositive w hw hm).complexMean
        (fun x => if x ∈ Finset.univ.filter (fun y => F y ∈ p.lowWeightFibers F w η) then 0 else f x)‖ ≤
      η / p.mean w :=
  ((p.reweightPositive w hw hm).norm_complexMean_remove_set_le_mass _ f hf).trans
    (p.reweightPositive_lowWeightFibers_mass F w hw hm hη)

theorem reweightPositive_lowWeightFibers_mass_le {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) {μ η : ℝ} (hμ : 0 < μ)
    (hm : μ ≤ p.mean w) (hη : 0 ≤ η) :
    (p.reweightPositive w hw (hμ.trans_le hm)).mass
      (Finset.univ.filter (fun x => F x ∈ p.lowWeightFibers F w η)) ≤ η / μ :=
  (p.reweightPositive_lowWeightFibers_mass F w hw (hμ.trans_le hm) hη).trans
    (div_le_div_of_nonneg_left hη hμ hm)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory

variable {X C : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

noncomputable def normalizedDensityTest (D : X → ℝ) (f : X → ℂ) : ℂ :=
  p.complexMean (fun x => (D x : ℂ)*f x)/(p.mean D : ℂ)

theorem normalizedDensityTest_norm_le_one (D : X → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hmass : 0 < p.mean D) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.normalizedDensityTest D f‖ ≤ 1 := by
  rw [normalizedDensityTest, norm_div, Complex.norm_real, Real.norm_of_nonneg hmass.le]
  exact (div_le_one hmass).mpr (p.norm_density_weighted_complexMean_le D hD f hf)

variable [MeasurableSpace C]

theorem normalizedDensityTest_measurable (D : C → X → ℝ)
    (hD : ∀ x, Measurable (fun c => D c x)) (f : X → ℂ) :
    Measurable (fun c => p.normalizedDensityTest (D c) f) :=
  (p.complexMean_measurable (fun c x => (D c x : ℂ)*f x)
    (fun x => (Complex.continuous_ofReal.measurable.comp (hD x)).mul_const (f x))).div
    (Complex.continuous_ofReal.measurable.comp (p.mean_measurable D hD))

theorem normalizedDensityTest_integrable (μ : Measure C) [IsFiniteMeasure μ]
    (D : C → X → ℝ) (hD : ∀ x, Measurable (fun c => D c x))
    (hD0 : ∀ c x, 0 ≤ D c x) (hmass : ∀ c, 0 < p.mean (D c))
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun c => p.normalizedDensityTest (D c) f) μ :=
  Integrable.of_bound (p.normalizedDensityTest_measurable D hD f).aestronglyMeasurable 1
    (ae_of_all μ (fun c => p.normalizedDensityTest_norm_le_one (D c) (hD0 c) (hmass c) f hf))

theorem integral_normalizedDensityTest_compare (μ : Measure C) [IsProbabilityMeasure μ]
    (D : C → X → ℝ) (hD : ∀ x, Measurable (fun c => D c x))
    (hD0 : ∀ c x, 0 ≤ D c x) (hmass : ∀ c, 0 < p.mean (D c))
    (F : C → X → ℝ) (hF : ∀ x, Integrable (fun c => F c x) μ)
    (hFmass : ∀ x, (∫ c, F c x ∂μ) = 1)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ}
    (herror : ∀ c, ‖p.normalizedDensityTest (D c) f -
      p.complexMean (fun x => f x*(F c x : ℂ))‖ ≤ ε) :
    ‖(∫ c, p.normalizedDensityTest (D c) f ∂μ)-p.complexMean f‖ ≤ ε := by
  have hi := p.normalizedDensityTest_integrable μ D hD hD0 hmass f hf
  have hterm (x : X) : Integrable (fun c => f x*(F c x : ℂ)) μ := (hF x).ofReal.const_mul (f x)
  have href := p.complexMean_integrable μ (fun c x => f x*(F c x : ℂ)) hterm
  have hmean : (∫ c, p.complexMean (fun x => f x*(F c x : ℂ)) ∂μ) = p.complexMean f := by
    rw [p.integral_complexMean μ _ hterm]
    congr 1
    funext x
    rw [integral_const_mul, integral_complex_ofReal, hFmass x, Complex.ofReal_one, mul_one]
  rw [← hmean, ← integral_sub hi href]
  have h := norm_integral_le_of_norm_le (integrable_const ε (μ := μ)) (ae_of_all μ herror)
  simpa only [integral_const, probReal_univ, one_smul] using h

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem mean_prod (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (f : X × Y → ℝ) :
    (p.prod q).mean f = p.mean (fun x => q.mean (fun y => f (x,y))) := by
  simp only [mean, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem mean_mem_Icc (p : FiniteProbabilityWeights X) (f : X → ℝ) {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : p.mean f ∈ Set.Icc a b := by
  constructor
  · exact (p.mean_const a).symm.trans_le (p.mean_mono (fun x => (hf x).1))
  · exact (p.mean_mono (fun x => (hf x).2)).trans_eq (p.mean_const b)

theorem abs_mean_sub_const_le (p : FiniteProbabilityWeights X) (f : X → ℝ) (c ε : ℝ)
    (hf : ∀ x, |f x-c| ≤ ε) : |p.mean f-c| ≤ ε := by
  have h := p.mean_mem_Icc f (a := c-ε) (b := c+ε) (fun x => by
    have hx := abs_le.mp (hf x)
    constructor <;> linarith)
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem reweightPositive_complexMean_eq_normalizedDensityTest
    (p : FiniteProbabilityWeights X) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hmass : 0 < p.mean D) (f : X → ℂ) :
    (p.reweightPositive D hD hmass).complexMean f = p.normalizedDensityTest D f :=
  p.reweightPositive_complexMean D hD hmass f

theorem normalizedDensityTest_remove_normalization (p : FiniteProbabilityWeights X)
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x) (hmass : 0 < p.mean D)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.normalizedDensityTest D f - p.complexMean (fun x => (D x : ℂ)*f x)‖ ≤ |p.mean D-1| :=
  complex_remove_normalization hmass (p.norm_density_weighted_complexMean_le D hD f hf)

theorem joint_normalization_compare (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (D : X × Y → ℝ) (hD : ∀ z, 0 ≤ D z)
    (hlocal : ∀ x, 0 < q.mean (fun y => D (x,y))) (hglobal : 0 < (p.prod q).mean D)
    (f : X × Y → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) {ε : ℝ}
    (hclose : ∀ x, |q.mean (fun y => D (x,y))-1| ≤ ε) :
    ‖(p.prod q).normalizedDensityTest D f -
      p.complexMean (fun x => q.normalizedDensityTest (fun y => D (x,y)) (fun y => f (x,y)))‖ ≤ 2*ε := by
  have hmass : |(p.prod q).mean D-1| ≤ ε := by
    rw [mean_prod]
    exact p.abs_mean_sub_const_le _ 1 ε hclose
  have hj := ((p.prod q).normalizedDensityTest_remove_normalization D hD hglobal f hf).trans hmass
  have hl := p.norm_complexMean_sub_le
    (fun x => q.normalizedDensityTest (fun y => D (x,y)) (fun y => f (x,y)))
    (fun x => q.complexMean (fun y => (D (x,y) : ℂ)*f (x,y))) (fun _ => ε)
    (fun x _ => (q.normalizedDensityTest_remove_normalization _ (fun y => hD (x,y))
      (hlocal x) _ (fun y => hf (x,y))).trans (hclose x))
  rw [p.mean_const, ← complexMean_prod p q (fun z => (D z : ℂ)*f z)] at hl
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((p.prod q).normalizedDensityTest D f)
    ((p.prod q).complexMean (fun z => (D z : ℂ)*f z))
    (p.complexMean (fun x => q.normalizedDensityTest (fun y => D (x,y)) (fun y => f (x,y))))
  rw [norm_sub_rev ((p.prod q).complexMean _)] at ht
  linarith

noncomputable def uniformFinset {A : Type*} (S : Finset A) (hS : S.Nonempty) :
    FiniteProbabilityWeights S := by
  letI : Nonempty S := hS.to_subtype
  exact uniform S

theorem uniformFinset_mean {A : Type*} (S : Finset A) (hS : S.Nonempty) (f : A → ℝ) :
    (uniformFinset S hS).mean (fun x => f x.val) = 𝔼 x ∈ S, f x := by
  let : Nonempty S := hS.to_subtype
  rw [uniformFinset, uniform_mean]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_coe_sort, Fintype.card_coe]

theorem uniformFinset_complexMean {A : Type*} (S : Finset A) (hS : S.Nonempty) (f : A → ℂ) :
    (uniformFinset S hS).complexMean (fun x => f x.val) = 𝔼 x ∈ S, f x := by
  let : Nonempty S := hS.to_subtype
  rw [uniformFinset, uniform_complexMean]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_coe_sort, Fintype.card_coe]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem fiberLaw_complexMean {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → X) (f : X → ℂ) :
    (p.fiberLaw F).complexMean f = p.complexMean (fun x => f (F x)) := by
  have h := p.complexMean_fiber_factor F (fun _ => 1) f
  simpa only [Complex.ofReal_one, one_mul, complexMean, fiberLaw_weight] using h.symm

theorem fiberLaw_mean {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → X) (f : X → ℝ) :
    (p.fiberLaw F).mean f = p.mean (fun x => f (F x)) := by
  have h := congrArg Complex.re (p.fiberLaw_complexMean F (fun x => (f x : ℂ)))
  simpa only [complexMean_re, Complex.ofReal_re] using h

noncomputable def siteLaw {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X) : FiniteProbabilityWeights X :=
  (p.prod (uniform T)).fiberLaw (fun z => F z.1 z.2)

theorem siteLaw_mean {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X) (f : X → ℝ) :
    (p.siteLaw F).mean f = p.mean (fun z => 𝔼 t, f (F z t)) := by
  rw [siteLaw, fiberLaw_mean, mean_prod]
  simp_rw [uniform_mean]

theorem siteLaw_complexMean {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X) (f : X → ℂ) :
    (p.siteLaw F).complexMean f = p.complexMean (fun z => 𝔼 t, f (F z t)) := by
  rw [siteLaw, fiberLaw_complexMean, complexMean_prod]
  simp_rw [uniform_complexMean]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def intervalUniformWeights (a b : ℤ) (hab : a < b) :
    FiniteProbabilityWeights (Finset.Ico a b) := by
  let : Nonempty (Finset.Ico a b) := ⟨⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩⟩
  exact FiniteProbabilityWeights.uniform _

theorem intervalUniformWeights_mean (a b : ℤ) (hab : a < b) (f : Finset.Ico a b → ℝ) :
    (intervalUniformWeights a b hab).mean f = 𝔼 x, f x := by
  let : Nonempty (Finset.Ico a b) := ⟨⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩⟩
  unfold intervalUniformWeights
  exact FiniteProbabilityWeights.uniform_mean f

theorem interval_mod_probability (a b m v : ℤ) (hab : a < b) (hm : 0 < m) :
    (intervalUniformWeights a b hab).eventProbability (fun x => (x : ℤ) ≡ v [ZMOD m]) ≤
      1 / (m : ℝ) + 1 / ((b - a : ℤ) : ℝ) := by
  have hL : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
  unfold FiniteProbabilityWeights.eventProbability
  rw [intervalUniformWeights_mean,
    @integerInterval_indicator_expect a b hab.le (fun x : ℤ => x ≡ v [ZMOD m])
      (fun _ => Classical.propDecidable _)]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have heq : (((b - a : ℤ) : ℝ) / (m : ℝ) + 1) / ((b - a : ℤ) : ℝ) =
      1 / (m : ℝ) + 1 / ((b - a : ℤ) : ℝ) := by
    field_simp
  have hdiv := div_le_div_of_nonneg_right
    (scalarResidue_card_real_le a b m v hab.le hm) hL.le
  convert hdiv.trans_eq heq using 1
  congr 2
  apply congrArg Finset.card
  ext x
  simp

theorem interval_divisor_probability (a b m v : ℤ) (hab : a < b) (hm : 0 < m) :
    (intervalUniformWeights a b hab).eventProbability (fun x => m ∣ (x : ℤ) - v) ≤
      1 / (m : ℝ) + 1 / ((b - a : ℤ) : ℝ) := by
  have heq : (fun x : Finset.Ico a b => m ∣ (x : ℤ) - v) =
      (fun x : Finset.Ico a b => (x : ℤ) ≡ v [ZMOD m]) := by
    funext x
    exact propext (by rw [Int.modEq_iff_dvd, dvd_sub_comm])
  rw [heq]
  exact interval_mod_probability a b m v hab hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModeRemovalThresholds
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def modeRemovalTranslationConstant (d : ℕ) : ℝ :=
  4 * (3 : ℝ) ^ d * ((d : ℝ) * probabilityProfileLipschitz)

noncomputable def modeRemovalMeshConstant (d : ℕ) : ℝ :=
  (4 : ℝ) ^ d * ((d : ℝ) * probabilityProfileLipschitz)

theorem modeRemovalTranslationConstant_nonneg (d : ℕ) : 0 ≤ modeRemovalTranslationConstant d := by
  unfold modeRemovalTranslationConstant
  positivity

theorem modeRemovalMeshConstant_nonneg (d : ℕ) : 0 ≤ modeRemovalMeshConstant d := by
  unfold modeRemovalMeshConstant
  positivity

noncomputable def modeRemovalBeta (ε : ℝ) : ℝ := min (1 / 2) (ε / 2)

theorem modeRemovalBeta_pos {ε : ℝ} (hε : 0 < ε) : 0 < modeRemovalBeta ε := by
  exact lt_min (by norm_num) (by positivity)

theorem modeRemovalBeta_le_one (ε : ℝ) : modeRemovalBeta ε ≤ 1 :=
  (min_le_left _ _).trans (by norm_num)

noncomputable def modeRemovalRadius (d : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (modeRemovalTranslationConstant d + 1))

theorem modeRemovalRadius_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < modeRemovalRadius d ε := by
  have hc := modeRemovalTranslationConstant_nonneg d
  unfold modeRemovalRadius
  positivity

theorem modeRemovalError_bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    modeRemovalTranslationConstant d * modeRemovalRadius d ε + modeRemovalBeta ε ≤ ε := by
  have hc := modeRemovalTranslationConstant_nonneg d
  have hr := (modeRemovalRadius_pos d hε).le
  have hd : modeRemovalTranslationConstant d + 1 ≠ 0 := by positivity
  have he : (modeRemovalTranslationConstant d + 1) * modeRemovalRadius d ε = ε / 2 := by
    unfold modeRemovalRadius
    field_simp
  have hb : modeRemovalBeta ε ≤ ε / 2 := min_le_right _ _
  nlinarith

noncomputable def modeRemovalBias (m : ℕ) (ε : ℝ) : ℝ := modeRemovalBeta ε ^ (2 ^ m)

theorem modeRemovalBias_pos (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < modeRemovalBias m ε :=
  pow_pos (modeRemovalBeta_pos hε) _

theorem modeRemovalBias_le {m : ℕ} (i : Fin m) {ε : ℝ} (hε : 0 < ε) :
    modeRemovalBias m ε ≤ modeRemovalBeta ε ^ (2 ^ (i.val + 1)) := by
  apply pow_le_pow_of_le_one (modeRemovalBeta_pos hε).le (modeRemovalBeta_le_one ε)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.succ_le_of_lt i.isLt)

noncomputable def modeRemovalMesh (d : ℕ) : ℝ := 1 / (2 * (modeRemovalMeshConstant d + 1))

theorem modeRemovalMesh_pos (d : ℕ) : 0 < modeRemovalMesh d := by
  have hc := modeRemovalMeshConstant_nonneg d
  unfold modeRemovalMesh
  positivity

theorem modeRemovalMesh_le_one (d : ℕ) : modeRemovalMesh d ≤ 1 := by
  have hc := modeRemovalMeshConstant_nonneg d
  apply (div_le_iff₀ (by positivity : 0 < 2 * (modeRemovalMeshConstant d + 1))).mpr
  linarith

theorem modeRemovalMesh_small (d : ℕ) :
    modeRemovalMeshConstant d * modeRemovalMesh d ≤ 1 / 2 := by
  have hc := modeRemovalMeshConstant_nonneg d
  have hd : modeRemovalMeshConstant d + 1 ≠ 0 := by positivity
  have he : (modeRemovalMeshConstant d + 1) * modeRemovalMesh d = 1 / 2 := by
    unfold modeRemovalMesh
    field_simp
  nlinarith [modeRemovalMesh_pos d]

theorem modeRemovalMesh_of_width (d : ℕ) {V : ℝ} (hV : 0 < V)
    (hwidth : 1 / modeRemovalMesh d ≤ V) : 1 ≤ V ∧ 1 / V ≤ modeRemovalMesh d := by
  have hm := (div_le_iff₀ (modeRemovalMesh_pos d)).mp hwidth
  have hmul := mul_le_mul_of_nonneg_left (modeRemovalMesh_le_one d) hV.le
  constructor
  · nlinarith
  · apply (div_le_iff₀ hV).mpr
    nlinarith

end Erdos3

end

section

namespace Erdos3

noncomputable def modeRemovalShrink (m d : ℕ) (D ρ ε : ℝ) : ℝ :=
  1 + (m : ℝ) * D / (modeRemovalRadius d ε * ρ)

theorem modeRemovalShrink_one_le (m d : ℕ) {D ρ ε : ℝ}
    (hD : 0 ≤ D) (hρ : 0 < ρ) (hε : 0 < ε) : 1 ≤ modeRemovalShrink m d D ρ ε := by
  have hr := modeRemovalRadius_pos d hε
  unfold modeRemovalShrink
  exact le_add_of_nonneg_right (by positivity)

theorem modeRemovalShrink_move (m d : ℕ) {D ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    (m : ℝ) * D ≤ modeRemovalRadius d ε * ρ * modeRemovalShrink m d D ρ ε := by
  have hr := modeRemovalRadius_pos d hε
  have hd : modeRemovalRadius d ε * ρ ≠ 0 := ne_of_gt (mul_pos hr hρ)
  unfold modeRemovalShrink
  rw [mul_add, mul_one, mul_div_cancel₀ _ hd]
  linarith [mul_pos hr hρ]

noncomputable def modeRemovalSideThreshold (m d : ℕ) (D S ρ ε : ℝ) : ℝ :=
  S * modeRemovalShrink m d D ρ ε * (finiteLayerBiasBudget m (modeRemovalBias m ε) + 1) +
    1 / (ρ * modeRemovalMesh d) + 1

noncomputable def modeRemovalRankThreshold (m n d : ℕ) (C D S ρ ε : ℝ) : ℝ :=
  layerRemovalRankBudget m n C D (finiteLayerBiasBudget m (modeRemovalBias m ε))
    (2 * modeRemovalShrink m d D ρ ε) S

theorem modeRemovalSideThreshold_bounds (m d : ℕ) {D S ρ ε : ℝ}
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε) :
    0 < modeRemovalSideThreshold m d D S ρ ε ∧
    S * modeRemovalShrink m d D ρ ε * (finiteLayerBiasBudget m (modeRemovalBias m ε) + 1) ≤
      modeRemovalSideThreshold m d D S ρ ε ∧
    1 / modeRemovalMesh d ≤ ρ * modeRemovalSideThreshold m d D S ρ ε := by
  have hT := modeRemovalShrink_one_le m d hD hρ hε
  have hB := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hδ := modeRemovalMesh_pos d
  have ha : 0 ≤ S * modeRemovalShrink m d D ρ ε *
      (finiteLayerBiasBudget m (modeRemovalBias m ε) + 1) := by positivity
  have hb : 0 < 1 / (ρ * modeRemovalMesh d) := by positivity
  have he : ρ * (1 / (ρ * modeRemovalMesh d)) = 1 / modeRemovalMesh d := by
    field_simp
  unfold modeRemovalSideThreshold
  refine ⟨by positivity, by linarith, ?_⟩
  nlinarith [mul_nonneg hρ.le ha]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarDominatedSlack
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace FiniteProbabilityWeights

theorem mean_comm {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (F : X → Y → ℝ) :
    p.mean (fun x => q.mean (F x)) = q.mean (fun y => p.mean (fun x => F x y)) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mean_sum {X J : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (s : Finset J) (F : J → X → ℝ) :
    p.mean (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, p.mean (F j) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_sub {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X) (f g : X → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (f : X → ℝ) (c : ℝ) : p.mean (fun x => f x * c) = p.mean f * c := by
  simp only [mean, ← mul_assoc, Finset.sum_mul]

end FiniteProbabilityWeights

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)]

theorem productMean_coordinateSwap (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : Finset I) (F : (∀ i, X i) → (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => (FiniteProbabilityWeights.pi μ).mean
      (fun y => F (productCoordinateMix S x y) (productCoordinateMix S y x))) =
    (FiniteProbabilityWeights.pi μ).mean (fun x => (FiniteProbabilityWeights.pi μ).mean (F x)) := by
  let p := FiniteProbabilityWeights.pi μ
  have h : (∑ z : (∀ i, X i) × (∀ i, X i), p.weight z.1 * p.weight z.2 *
        F (productCoordinateMix S z.1 z.2) (productCoordinateMix S z.2 z.1)) =
      ∑ z : (∀ i, X i) × (∀ i, X i), p.weight z.1 * p.weight z.2 * F z.1 z.2 := by
    apply Fintype.sum_equiv (productCoordinateSwap (X := X) S)
    intro z
    change _ = p.weight (productCoordinateMix S z.1 z.2) *
      p.weight (productCoordinateMix S z.2 z.1) * _
    rw [productCoordinateMix_weight]
    rfl
  simpa only [FiniteProbabilityWeights.mean, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc] using h

theorem productMean_coordinateMix (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : Finset I) (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => (FiniteProbabilityWeights.pi μ).mean
      (fun y => f (productCoordinateMix S x y))) = (FiniteProbabilityWeights.pi μ).mean f := by
  have h := productMean_coordinateSwap μ S (fun x _ => f x)
  simpa only [FiniteProbabilityWeights.mean_const] using h

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem exists_code_fiber_mass {Ω I : Type*} [Fintype Ω] [Fintype I] [Nonempty I]
    (p : FiniteProbabilityWeights Ω) (Q : Finset Ω) (code : Ω → I) :
    ∃ i, p.mass Q / Fintype.card I ≤ p.mass (Q.filter (fun x => code x = i)) := by
  have hsum : (∑ i, p.mass (Q.filter (fun x => code x = i))) = p.mass Q := by
    simp only [mass, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hmean : (𝔼 i, p.mass (Q.filter (fun x => code x = i))) = p.mass Q / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card, hsum]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean.ge
  exact ⟨i, hi⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem retain_simultaneous_mean_error {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : FiniteProbabilityWeights Ω) (productive : Finset Ω) (err : J → Ω → ℝ)
    (herr : ∀ j a, 0 ≤ err j a) {tau : ℝ} (htau : 0 < tau) :
    ∃ retained : Finset Ω, retained ⊆ productive ∧
      p.mass productive - (∑ j, p.mean (err j)) / tau ≤ p.mass retained ∧
      ∀ a ∈ retained, ∀ j, err j a ≤ tau := by
  let retained := productive.filter (fun a => ∀ j, err j a ≤ tau)
  have hpoint (a : Ω) :
      tau * ((if a ∈ productive then (1 : ℝ) else 0) -
        (if a ∈ retained then 1 else 0)) ≤ ∑ j, err j a := by
    by_cases ha : a ∈ productive
    · by_cases hg : ∀ j, err j a ≤ tau
      · have hret : a ∈ retained := Finset.mem_filter.mpr ⟨ha, hg⟩
        simp only [ha, hret, ite_true, sub_self, mul_zero]
        exact Finset.sum_nonneg (fun j _ => herr j a)
      · have hret : a ∉ retained := by simpa only [retained, Finset.mem_filter, ha, true_and] using hg
        simp only [ha, hret, ite_true, ite_false, sub_zero, mul_one]
        push Not at hg
        obtain ⟨j, hj⟩ := hg
        exact hj.le.trans (Finset.single_le_sum (fun i _ => herr i a) (Finset.mem_univ j))
    · have hret : a ∉ retained := fun h => ha (Finset.mem_filter.mp h).1
      simp only [ha, hret, ite_false, sub_self, mul_zero]
      exact Finset.sum_nonneg (fun j _ => herr j a)
  have h := p.mean_mono hpoint
  rw [p.mean_const_mul, p.mean_sub, p.mean_indicator, p.mean_indicator, p.mean_sum] at h
  have hdiv : p.mass productive - p.mass retained ≤ (∑ j, p.mean (err j)) / tau :=
    (le_div_iff₀ htau).mpr (by simpa only [mul_comm] using h)
  refine ⟨retained, Finset.filter_subset _ _, by linarith, ?_⟩
  intro a ha
  exact (Finset.mem_filter.mp ha).2

theorem retain_simultaneous_small_mean_error {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : FiniteProbabilityWeights Ω) (productive : Finset Ω) (err : J → Ω → ℝ)
    (herr : ∀ j a, 0 ≤ err j a) {tau kappa : ℝ} (htau : 0 < tau)
    (hproductive : kappa ≤ p.mass productive)
    (hmean : (∑ j, p.mean (err j)) ≤ kappa * tau / 4) :
    ∃ retained : Finset Ω, retained ⊆ productive ∧
      3 * kappa / 4 ≤ p.mass retained ∧ ∀ a ∈ retained, ∀ j, err j a ≤ tau := by
  obtain ⟨retained, hsub, hmass, hgood⟩ := p.retain_simultaneous_mean_error productive err herr htau
  have hdiv : (∑ j, p.mean (err j)) / tau ≤ kappa / 4 :=
    (div_le_iff₀ htau).mpr (by nlinarith)
  exact ⟨retained, hsub, by linarith, hgood⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

theorem exists_weighted_exponential_constant_fiber {Ω β : Type*} [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (S : Finset Ω) (hS : 0 < outer.mass S)
    (f : Ω → β) (A : Set β) (hA : A.Finite) (hf : ∀ x ∈ S, f x ∈ A)
    {C : ℝ} (hcount : (A.ncard : ℝ) ≤ Real.exp C) :
    ∃ y ∈ A, ∃ T : Finset Ω, T ⊆ S ∧ T.Nonempty ∧ (∀ x ∈ T, f x = y) ∧
      Real.exp (-C) * outer.mass S ≤ outer.mass T := by
  classical
  have hSne : S.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hS
  obtain ⟨x₀, hx₀⟩ := hSne
  let : Fintype A := hA.fintype
  let default : A := ⟨f x₀, hf x₀ hx₀⟩
  let : Nonempty A := ⟨default⟩
  let code : Ω → A := fun x => if hx : x ∈ S then ⟨f x, hf x hx⟩ else default
  obtain ⟨y, hy⟩ := outer.exists_code_fiber_mass S code
  let T := S.filter (fun x => code x = y)
  have hcard : (Fintype.card A : ℝ) ≤ Real.exp C := by
    simpa only [Set.fintypeCard_eq_ncard] using hcount
  have hcardpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hmass : Real.exp (-C) * outer.mass S ≤ outer.mass T := by
    calc
      _ = outer.mass S / Real.exp C := by
        rw [Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ ≤ outer.mass S / Fintype.card A :=
        div_le_div_of_nonneg_left hS.le hcardpos hcard
      _ ≤ outer.mass T := by
        convert hy using 1
        apply congrArg outer.mass
        ext x
        simp only [T, Finset.mem_filter]
  have hTpos : 0 < outer.mass T := (mul_pos (Real.exp_pos _) hS).trans_le hmass
  have hTne : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hTpos
  refine ⟨y.val, y.property, T, Finset.filter_subset _ _, hTne, ?_, hmass⟩
  intro x hx
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have he := congrArg Subtype.val (Finset.mem_filter.mp hx).2
  simpa only [code, dite_eq_left hxS] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_linear_model_partner {V I : Type*}
    [AddCommGroup V] [Module ℂ V] [Fintype I]
    (test : V →ₗ[ℂ] ℂ) (v e : V) (Q : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • Q i) + e) {delta M : ℝ}
    (hdelta : 0 < delta) (hM : 0 < M) (hc : (∑ i, ‖c i‖) ≤ M)
    (herr : ‖test e‖ ≤ delta / 2) (hscore : delta ≤ ‖test v‖) :
    ∃ i, delta / (2 * M) ≤ ‖test (Q i)‖ := by
  have hid : test v = (∑ i, c i * test (Q i)) + test e := by
    rw [hmodel, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hsum : delta / 2 ≤ ‖∑ i, c i * test (Q i)‖ := by
    have ht := norm_add_le (∑ i, c i * test (Q i)) (test e)
    rw [← hid] at ht
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term c (fun i => test (Q i))
    (by positivity : 0 < delta / 2) hM hc hsum
  refine ⟨i, ?_⟩
  convert hi using 1; ring

theorem exists_fixed_linear_model_partners {Ω K V : Type*} {I : K → Type*}
    [Fintype Ω] [Fintype K] [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    [AddCommGroup V] [Module ℂ V]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (v e : K → V) (Q : ∀ k, I k → V) (c : ∀ k, I k → ℂ)
    (test : Ω → K → V →ₗ[ℂ] ℂ) (err : K → Ω → ℝ)
    (hmodel : ∀ k, v k = (∑ i, c k i • Q k i) + e k)
    {delta M kappa : ℝ} (hdelta : 0 < delta) (hM : 0 < M)
    (hc : ∀ k, (∑ i, ‖c k i‖) ≤ M)
    (herr : ∀ k a, 0 ≤ err k a)
    (htest : ∀ a ∈ productive, ∀ k, ‖test a k (e k)‖ ≤ err k a)
    (hproductive : kappa ≤ outer.mass productive)
    (hmean : (∑ k, outer.mean (err k)) ≤ kappa * (delta / 2) / 4)
    (hscore : ∀ a ∈ productive, ∀ k, delta ≤ ‖test a k (v k)‖) :
    ∃ (partner : ∀ k, I k) (retained : Finset Ω),
      retained ⊆ productive ∧
      (3 * kappa / 4) / (∏ k, (Fintype.card (I k) : ℝ)) ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * M) ≤ ‖test a k (Q k (partner k))‖ := by
  obtain ⟨good, hgood, hmass, herrors⟩ := outer.retain_simultaneous_small_mean_error
    productive err herr (by positivity : 0 < delta / 2) hproductive hmean
  have hex (a : Ω) (ha : a ∈ good) (k : K) :
      ∃ i, delta / (2 * M) ≤ ‖test a k (Q k i)‖ :=
    exists_linear_model_partner (test a k) (v k) (e k) (Q k) (c k) (hmodel k)
      hdelta hM (hc k) ((htest a (hgood ha) k).trans (herrors a ha k)) (hscore a (hgood ha) k)
  let choice : Ω → ∀ k, I k := fun a k =>
    if ha : a ∈ good then Classical.choose (hex a ha k) else Classical.choice inferInstance
  have hchoice (a : Ω) (ha : a ∈ good) (k : K) :
      delta / (2 * M) ≤ ‖test a k (Q k (choice a k))‖ := by
    dsimp only [choice]
    rw [dite_eq_left ha]
    exact Classical.choose_spec (hex a ha k)
  obtain ⟨partner, hpartner⟩ := outer.exists_code_fiber_mass good choice
  let retained := good.filter (fun a => choice a = partner)
  have hretained : retained ⊆ good := Finset.filter_subset _ _
  refine ⟨partner, retained, fun a ha => hgood (hretained ha), ?_, ?_⟩
  · have hcard : (Fintype.card (∀ k, I k) : ℝ) = ∏ k, (Fintype.card (I k) : ℝ) := by simp
    rw [hcard] at hpartner
    have h := (div_le_div_of_nonneg_right hmass (by positivity : 0 ≤ ∏ k, (Fintype.card (I k) : ℝ))).trans hpartner
    convert h using 1; try rfl
    congr 1
    ext a
    simp only [retained, Finset.mem_filter]
  · intro a ha k
    have he := (Finset.mem_filter.mp ha).2
    rw [← he]
    exact hchoice a (hretained ha) k

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem fixedParameter_observed_tail_of_tests
    {X T A : Type*} [Fintype X] [Fintype T]
    (source : FiniteProbabilityWeights X) (parameter : FiniteProbabilityWeights T)
    (observe : X → A) (value : T → A → ℝ) {gap bound : ℝ} (hgap : 0 < gap)
    (htest : ∀ w : A → ℝ, (∀ x, 0 ≤ w (observe x) ∧ w (observe x) ≤ 1) →
      (parameter.prod source).mean (fun tx => w (observe tx.2) * value tx.1 (observe tx.2)) ≤ gap * bound) :
    source.eventProbability (fun x => gap < parameter.mean (fun t => value t (observe x))) ≤ bound := by
  let w : A → ℝ := fun z => if gap < parameter.mean (fun t => value t z) then 1 else 0
  have hw (x) : 0 ≤ w (observe x) ∧ w (observe x) ≤ 1 := by
    dsimp only [w]
    split_ifs <;> norm_num
  have hup := htest w hw
  rw [FiniteProbabilityWeights.mean_prod, FiniteProbabilityWeights.mean_comm] at hup
  simp only [FiniteProbabilityWeights.mean_const_mul] at hup
  have hlow : gap * source.eventProbability
      (fun x => gap < parameter.mean (fun t => value t (observe x))) ≤
      source.mean (fun x => w (observe x) * parameter.mean (fun t => value t (observe x))) := by
    rw [FiniteProbabilityWeights.eventProbability, ← source.mean_const_mul]
    apply source.mean_mono
    intro x
    dsimp only [w]
    split_ifs with hx
    · simpa only [mul_one, one_mul] using hx.le
    · simp only [mul_zero, zero_mul, le_refl]
  exact (mul_le_mul_iff_right₀ hgap).mp (hlow.trans hup)

theorem fixedParameter_observed_tail_exp
    {X T A : Type*} [Fintype X] [Fintype T]
    (source : FiniteProbabilityWeights X) (parameter : FiniteProbabilityWeights T)
    (observe : X → A) (value : T → A → ℝ) (p dominationLog : ℝ)
    (htest : ∀ w : A → ℝ, (∀ x, 0 ≤ w (observe x) ∧ w (observe x) ≤ 1) →
      (parameter.prod source).mean (fun tx => w (observe tx.2) * value tx.1 (observe tx.2)) ≤
        Real.exp (-(2 * p + dominationLog)) / 2) :
    source.eventProbability (fun x => Real.exp (-p) < parameter.mean (fun t => value t (observe x))) ≤
      Real.exp (-(p + dominationLog)) := by
  apply fixedParameter_observed_tail_of_tests source parameter observe value (Real.exp_pos (-p))
  intro w hw
  apply (htest w hw).trans
  rw [← Real.exp_add]
  have he : -p + -(p + dominationLog) = -(2 * p + dominationLog) := by ring
  rw [he]
  linarith [Real.exp_pos (-(2 * p + dominationLog))]

theorem fixedParameter_observed_tail_dominated
    {X T A : Type*} [Fintype X] [Fintype T]
    (source outer : FiniteProbabilityWeights X) (parameter : FiniteProbabilityWeights T)
    (observe : X → A) (value : T → A → ℝ) (p dominationLog : ℝ)
    (hdom : ∀ x, outer.weight x ≤ Real.exp dominationLog * source.weight x)
    (htest : ∀ w : A → ℝ, (∀ x, 0 ≤ w (observe x) ∧ w (observe x) ≤ 1) →
      (parameter.prod source).mean (fun tx => w (observe tx.2) * value tx.1 (observe tx.2)) ≤
        Real.exp (-(2 * p + dominationLog)) / 2) :
    outer.eventProbability (fun x => Real.exp (-p) < parameter.mean (fun t => value t (observe x))) ≤
      Real.exp (-p) := by
  have ht := fixedParameter_observed_tail_exp source parameter observe value p dominationLog htest
  calc
    _ ≤ Real.exp dominationLog * source.eventProbability
        (fun x => Real.exp (-p) < parameter.mean (fun t => value t (observe x))) :=
      outer.eventProbability_le_of_weight_le source _ hdom _
    _ ≤ Real.exp dominationLog * Real.exp (-(p + dominationLog)) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem uniform_injective_mean_le {B X : Type*}
    [Fintype B] [Nonempty B] [Fintype X] [Nonempty X]
    (F : B → X) (hF : Function.Injective F) (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    (uniform B).mean (fun b => φ (F b)) ≤
      ((Fintype.card X : ℝ) / Fintype.card B) * (uniform X).mean φ := by
  have hsum : (∑ b, φ (F b)) ≤ ∑ x, φ x :=
    Finset.sum_le_sum_of_injOn F hF.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun x _ _ => hφ x)
  rw [uniform_mean, uniform_mean, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (∑ x, φ x) / Fintype.card B := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem uniform_base_reweight_test_le {B Ω X : Type*}
    [Fintype B] [Nonempty B] [Fintype Ω] [Fintype X] [Nonempty X]
    (q : FiniteProbabilityWeights Ω) (D : B × Ω → ℝ) (hD : ∀ z, 0 ≤ D z)
    (hZ : 0 < ((uniform B).prod q).mean D)
    (F : B × Ω → X) (hF : ∀ z, Function.Injective (fun b => F (b, z)))
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    {M ε a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hlower : a ≤ ((uniform B).prod q).mean D)
    (hlocal : ∀ b, q.mean (fun z => D (b, z) * φ (F (b, z))) ≤
      M * q.mean (fun z => φ (F (b, z))) + ε) :
    (((uniform B).prod q).reweightPositive D hD hZ).mean (fun z => φ (F z)) ≤
      ((M * ((Fintype.card X : ℝ) / Fintype.card B)) * (uniform X).mean φ + ε) / a := by
  have href : ((uniform B).prod q).mean (fun z => φ (F z)) ≤
      ((Fintype.card X : ℝ) / Fintype.card B) * (uniform X).mean φ := by
    rw [mean_prod, mean_comm]
    exact (q.mean_mono (fun z => uniform_injective_mean_le _ (hF z) φ hφ)).trans_eq
      (q.mean_const _)
  have hraw : ((uniform B).prod q).mean (fun z => D z * φ (F z)) ≤
      M * ((uniform B).prod q).mean (fun z => φ (F z)) + ε := by
    rw [mean_prod, mean_prod]
    exact ((uniform B).mean_mono hlocal).trans_eq (by rw [mean_add, mean_const_mul, mean_const])
  have hnorm := ((uniform B).prod q).reweightPositive_test_le D hD hZ
    (fun z => φ (F z)) (fun z => hφ (F z)) ha hlower hraw
  apply hnorm.trans
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ M * (((Fintype.card X : ℝ) / Fintype.card B) * (uniform X).mean φ) + ε := by
      gcongr
    _ = _ := by ring

theorem siteLaw_excessMass_le_of_test_bound {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (r : FiniteProbabilityWeights X) (F : Ω → T → X)
    {C ε : ℝ}
    (htest : ∀ (φ : X → ℝ), (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ t, p.mean (fun z => φ (F z t)) ≤ C * r.mean φ + ε) :
    r.excessMass (p.siteLaw F) C ≤ ε := by
  apply excessMass_le_of_mass_le
  intro A
  let φ : X → ℝ := fun x => if x ∈ A then 1 else 0
  have hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := by intro x; dsimp only [φ]; split_ifs <;> norm_num
  have hmean : (p.siteLaw F).mean φ ≤ C * r.mean φ + ε := by
    rw [siteLaw_mean]
    simp_rw [← uniform_mean]
    rw [mean_comm]
    exact ((uniform T).mean_mono (htest φ hφ)).trans_eq ((uniform T).mean_const _)
  have hfilter : Finset.univ.filter (fun x => x ∈ A) = A := by ext x; simp
  simpa only [mean, φ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter,
    mass] using hmean

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

theorem fixedParameter_scalar_tail_mono_slack {X T : Type*} [Fintype X] [Fintype T]
    (outer : FiniteProbabilityWeights X) (parameter : FiniteProbabilityWeights T)
    (h g : X → T → ℝ) {level small large gap bound : ℝ}
    (hg : ∀ x t, 0 ≤ g x t) (hlevel : 0 ≤ level) (hslack : small ≤ large)
    (hbound : outer.eventProbability (fun x => gap < parameter.mean
      (fun t => h x t - (1 + small) * level * g x t)) ≤ bound) :
    outer.eventProbability (fun x => gap < parameter.mean
      (fun t => h x t - (1 + large) * level * g x t)) ≤ bound := by
  apply (outer.eventProbability_mono _ _ ?_).trans hbound
  intro x hx
  apply hx.trans_le
  apply parameter.mean_mono
  intro t
  have hs := mul_le_mul_of_nonneg_right hslack (mul_nonneg hlevel (hg x t))
  nlinarith

end Erdos3

end

section

namespace Erdos3

theorem fixedParameter_scalar_tail_dominated_slack {X T : Type*} [Fintype X] [Fintype T]
    (reference outer : FiniteProbabilityWeights X) (parameter : FiniteProbabilityWeights T)
    (h g : X → T → ℝ) {p level small large : ℝ} (hp : 0 ≤ p)
    (hdom : ∀ x, outer.weight x ≤ Real.exp p * reference.weight x)
    (hg : ∀ x t, 0 ≤ g x t) (hlevel : 0 ≤ level) (hslack : small ≤ large)
    (hbound : reference.eventProbability (fun x => Real.exp (-(2 * p)) < parameter.mean
      (fun t => h x t - (1 + small) * level * g x t)) ≤ Real.exp (-(2 * p))) :
    outer.eventProbability (fun x => Real.exp (-p) < parameter.mean
      (fun t => h x t - (1 + large) * level * g x t)) ≤ Real.exp (-p) := by
  have hlarge := fixedParameter_scalar_tail_mono_slack reference parameter h g hg hlevel hslack hbound
  have hgap : Real.exp (-(2 * p)) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
  have hreference : reference.eventProbability (fun x => Real.exp (-p) < parameter.mean
      (fun t => h x t - (1 + large) * level * g x t)) ≤ Real.exp (-(2 * p)) :=
    (reference.eventProbability_mono _ _ (fun _ hx => hgap.trans_lt hx)).trans hlarge
  calc
    _ ≤ Real.exp p * reference.eventProbability (fun x => Real.exp (-p) < parameter.mean
        (fun t => h x t - (1 + large) * level * g x t)) :=
      outer.eventProbability_le_of_weight_le reference (Real.exp p) hdom _
    _ ≤ Real.exp p * Real.exp (-(2 * p)) :=
      mul_le_mul_of_nonneg_left hreference (Real.exp_pos p).le
    _ = Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AlgebraicMajorWeightedAffineTopPullback
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial

variable {U B : Type*}

noncomputable def majorSlowDilationPullback (q : ℕ) (H T : U → ℝ)
    (S : MvPolynomial (U ⊕ B) ℝ) : MvPolynomial (U ⊕ B) ℝ :=
  scaleMvPolynomialAxes
    (Sum.elim (fun i => H i / ((q : ℝ) * T i)) (fun _ : B => 1)) S

 theorem majorSlowDilationPullback_eval (q : ℕ) (hq : 0 < q) (H T : U → ℝ)
    (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (S : MvPolynomial (U ⊕ B) ℝ) (u : U → ℝ) (z : B → ℝ) :
    eval (Sum.elim (fun i => u i / H i) z) (majorSlowDilationPullback q H T S) =
      eval (Sum.elim (fun i => (u i / (q : ℝ)) / T i) z) S := by
  rw [majorSlowDilationPullback, scaleMvPolynomialAxes_eval]
  apply congrArg (fun x : U ⊕ B → ℝ => eval x S)
  funext j
  cases j with
  | inl i =>
    dsimp only [Sum.elim_inl]
    field_simp [(hH i).ne', (hT i).ne', (Nat.cast_pos.mpr hq : (0 : ℝ) < q).ne']
  | inr j => simp only [Sum.elim_inr, one_mul]

 theorem majorSlowDilationPullback_totalDegree_le (q : ℕ) (H T : U → ℝ)
    (S : MvPolynomial (U ⊕ B) ℝ) :
    (majorSlowDilationPullback q H T S).totalDegree ≤ S.totalDegree :=
  scaleMvPolynomialAxes_totalDegree_le _ _

theorem algebraic_major_dilation_pullback_identity
    (K : Submodule ℝ (B → ℝ)) (D : MvPolynomial (U ⊕ B) ℝ)
    (A : B → MvPolynomial U ℝ) (S : MvPolynomial (U ⊕ B) ℝ)
    (R : MvPolynomial (U ⊕ B) ℚ) (q : ℕ) (hq : 0 < q)
    (H T : U → ℝ) (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim (fun i => (q : ℝ) * v i) b) D =
        eval (Sum.elim (fun i => v i / T i)
          (fun j => b j - eval (fun i => (q : ℝ) * v i) (A j))) S +
        eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (u : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
    eval (Sum.elim u b) D =
      eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j)))
        (majorSlowDilationPullback q H T S) +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) (jointRationalPolynomialDilation q R) := by
  rw [majorSlowDilationPullback_eval q hq H T hH hT,
    jointRationalPolynomialDilation_eval₂]
  have hcancel : (fun i => (q : ℝ) * (u i / (q : ℝ))) = u := by
    funext i
    exact mul_div_cancel₀ (u i) (Nat.cast_ne_zero.mpr hq.ne')
  simpa only [hcancel] using hsource (fun i => u i / (q : ℝ)) b hb

 theorem majorSlowDilationPullback_mass_le (q : ℕ) (hq : 0 < q) (H T : U → ℝ)
    (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (S : MvPolynomial (U ⊕ B) ℝ) {c : ℝ} (hc : 1 ≤ c)
    (hHT : ∀ i, H i ≤ c * (q : ℝ) * T i) {d : ℕ} (hS : S.totalDegree ≤ d) :
    realPolynomialMass (majorSlowDilationPullback q H T S) ≤ c^d * realPolynomialMass S := by
  apply jointPolynomialDilation_mass_le _ S hc _ hS
  intro i
  have hqT : 0 < (q : ℝ) * T i := mul_pos (Nat.cast_pos.mpr hq) (hT i)
  rw [abs_of_nonneg (div_nonneg (hH i).le hqT.le)]
  apply (div_le_iff₀ hqT).mpr
  simpa only [mul_assoc] using hHT i

theorem algebraic_major_dilation_pullback_decomposition
    (K : Submodule ℝ (B → ℝ)) (D : MvPolynomial (U ⊕ B) ℝ)
    (A : B → MvPolynomial U ℝ) (S : MvPolynomial (U ⊕ B) ℝ)
    (R : MvPolynomial (U ⊕ B) ℚ) (q : ℕ) (hq : 0 < q)
    (H T : U → ℝ) (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim (fun i => (q : ℝ) * v i) b) D =
        eval (Sum.elim (fun i => v i / T i)
          (fun j => b j - eval (fun i => (q : ℝ) * v i) (A j))) S +
        eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (c C : ℝ) (hc : 1 ≤ c) (hHT : ∀ i, H i ≤ c * (q : ℝ) * T i)
    (d l : ℕ) (hS : S.totalDegree ≤ d) (hR : R.totalDegree ≤ d)
    (hSmass : realPolynomialMass S ≤ C)
    (hRgrid : (fun α => R.coeff α) ∈ denominatorGrid l) :
    ∃ (S' : MvPolynomial (U ⊕ B) ℝ) (R' : MvPolynomial (U ⊕ B) ℚ),
      (∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b) D =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S' +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R') ∧
      realPolynomialMass S' ≤ c^d * C ∧ S'.totalDegree ≤ d ∧ R'.totalDegree ≤ d ∧
      (fun α => R'.coeff α) ∈ denominatorGrid (q^d*l) := by
  refine ⟨majorSlowDilationPullback q H T S, jointRationalPolynomialDilation q R,
    algebraic_major_dilation_pullback_identity K D A S R q hq H T hH hT hsource, ?_,
    (majorSlowDilationPullback_totalDegree_le q H T S).trans hS,
    (jointRationalPolynomialDilation_totalDegree_le q R).trans hR, ?_⟩
  · exact (majorSlowDilationPullback_mass_le q hq H T hH hT S hc hHT hS).trans
      (mul_le_mul_of_nonneg_left hSmass (pow_nonneg (le_trans zero_le_one hc) d))
  · exact jointRationalPolynomialDilation_denominatorGrid R q l d hq hR hRgrid

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem majorSlowDilationPullback_mem_weightedSupportLE
    (q : ℕ) (H T : U → ℝ) (S : MvPolynomial (U ⊕ B) ℝ)
    (w : U ⊕ B → ℕ) (d : ℕ) (hS : S ∈ weightedSupportLE w d) :
    majorSlowDilationPullback q H T S ∈ weightedSupportLE w d :=
  scaleMvPolynomialAxes_mem_weightedSupportLE _ w d hS

theorem algebraic_major_weighted_dilation_pullback_decomposition
    (w : B → ℕ) (hw : ∀ i, 0 < w i)
    (K : Submodule ℝ (B → ℝ)) (D : MvPolynomial (U ⊕ B) ℝ)
    (A : B → MvPolynomial U ℝ) (S : MvPolynomial (U ⊕ B) ℝ)
    (R : MvPolynomial (U ⊕ B) ℚ) (q : ℕ) (hq : 0 < q)
    (H T : U → ℝ) (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim (fun i => (q : ℝ) * v i) b) D =
        eval (Sum.elim (fun i => v i / T i)
          (fun j => b j - eval (fun i => (q : ℝ) * v i) (A j))) S +
        eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (c C : ℝ) (hc : 1 ≤ c) (hHT : ∀ i, H i ≤ c * (q : ℝ) * T i)
    (d l : ℕ)
    (hS : S ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hR : R ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hSmass : realPolynomialMass S ≤ C)
    (hRgrid : (fun α => R.coeff α) ∈ denominatorGrid l) :
    ∃ (S' : MvPolynomial (U ⊕ B) ℝ) (R' : MvPolynomial (U ⊕ B) ℚ),
      S' = majorSlowDilationPullback q H T S ∧
      R' = jointRationalPolynomialDilation q R ∧
      (∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b) D =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S' +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R') ∧
      realPolynomialMass S' ≤ c^d * C ∧
      S' ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      R' ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      S'.totalDegree ≤ d ∧ R'.totalDegree ≤ d ∧
      (fun α => R'.coeff α) ∈ denominatorGrid (q^d*l) := by
  have hpos : ∀ i : U ⊕ B, 0 < Sum.elim (fun _ : U => 1) w i :=
    Sum.rec (fun _ => Nat.zero_lt_one) hw
  have hSdeg := weightedSupportLE_totalDegree_le_of_pos hpos hS
  have hRdeg := weightedSupportLE_totalDegree_le_of_pos hpos hR
  have hS' := majorSlowDilationPullback_mem_weightedSupportLE q H T S _ d hS
  have hR' := jointRationalPolynomialDilation_mem_weightedSupportLE q R _ d hR
  refine ⟨majorSlowDilationPullback q H T S, jointRationalPolynomialDilation q R,
    rfl, rfl,
    algebraic_major_dilation_pullback_identity K D A S R q hq H T hH hT hsource,
    ?_, hS', hR', weightedSupportLE_totalDegree_le_of_pos hpos hS',
    weightedSupportLE_totalDegree_le_of_pos hpos hR', ?_⟩
  · exact (majorSlowDilationPullback_mass_le q hq H T hH hT S hc hHT hSdeg).trans
      (mul_le_mul_of_nonneg_left hSmass (pow_nonneg (le_trans zero_le_one hc) d))
  · exact jointRationalPolynomialDilation_denominatorGrid R q l d hq hRdeg hRgrid

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators TensorProduct

variable {U R : Type*} [CommRing R]

theorem homogeneousComponent_polynomialTranslate (h : ℕ) (r : U → R)
    (P : MvPolynomial U R) (hP : P.totalDegree ≤ h) :
    homogeneousComponent h (polynomialTranslate r P) = homogeneousComponent h P := by
  have hp : VectorPolynomial.DegreeLE (1 : U → ℕ) h (P ⊗ₜ[R] (1 : R)) := by
    intro α hα
    have hz : P.coeff α = 0 := coeff_eq_zero_of_totalDegree_lt (hP.trans_lt (by
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply,
        smul_eq_mul, mul_one] using hα))
    simp only [VectorPolynomial.coefficients_tmul, hz, zero_smul]
  have ht := VectorPolynomial.homogeneousPart_translate r (P ⊗ₜ[R] (1 : R)) hp
  ext α
  have hc := congrArg (fun p => VectorPolynomial.coefficients p α) ht
  simpa only [VectorPolynomial.translate_tmul, VectorPolynomial.homogeneousPart_tmul,
    VectorPolynomial.coefficients_tmul, smul_eq_mul, mul_one] using hc

theorem polynomial_dilation_monomial (a c : R) (α : U →₀ ℕ) :
    aeval (fun i => C a * X i) (monomial α c) = monomial α (a ^ α.degree * c) := by
  classical
  rw [aeval_monomial]
  simp only [algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, prod_X_pow_eq_monomial]
  rw [monomial_eq, monomial_eq]
  simp only [map_one, one_mul, map_mul]
  have hd : (∑ i ∈ α.support, α i) = α.degree := rfl
  rw [hd]
  ring

theorem coeff_polynomial_dilation (a : R) (P : MvPolynomial U R) (α : U →₀ ℕ) :
    (aeval (fun i => C a * X i) P).coeff α = a ^ α.degree * P.coeff α := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, polynomial_dilation_monomial, coeff_sum, coeff_monomial]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β hβ hβα
      simp [hβα]
    · exact fun h => (h hα).elim
  · rw [Finset.sum_eq_zero]
    · have hz : P.coeff α = 0 := not_ne_iff.mp (fun h => hα (mem_support_iff.mpr h))
      simp only [hz, mul_zero]
    · intro β hβ
      have hβα : β ≠ α := by rintro rfl; exact hα hβ
      simp [hβα]

theorem homogeneousComponent_polynomial_dilation (h : ℕ) (a : R)
    (P : MvPolynomial U R) :
    homogeneousComponent h (aeval (fun i => C a * X i) P) =
      C (a ^ h) * homogeneousComponent h P := by
  classical
  ext α
  rw [coeff_homogeneousComponent, coeff_polynomial_dilation, coeff_C_mul,
    coeff_homogeneousComponent]
  by_cases hα : α.degree = h
  · simp only [hα, ite_true]
  · simp only [hα, ite_false, mul_zero]

theorem residueAffinePolynomial_eq_dilation_translate (q : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) :
    residueAffinePolynomial q r P =
      aeval (fun i => C (q : ℝ) * X i) (polynomialTranslate (fun i => (r i : ℝ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [residueAffinePolynomial]
  | add P Q hP hQ =>
    simpa only [residueAffinePolynomial, map_add] using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [residueAffinePolynomial, map_mul, eval₂Hom_X', polynomialTranslate_X,
      map_add, aeval_X, aeval_C, algebraMap_eq] at *
    rw [hP, add_comm (C (r i : ℝ))]

theorem residueAffinePolynomial_homogeneousComponent (q h : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ h) :
    homogeneousComponent h (residueAffinePolynomial q r P) =
      C ((q : ℝ) ^ h) * homogeneousComponent h P := by
  rw [residueAffinePolynomial_eq_dilation_translate,
    homogeneousComponent_polynomial_dilation, homogeneousComponent_polynomialTranslate h _ P hP]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U : Type*}

theorem residueAffinePolynomial_homogeneousComponent_eval
    (q h : ℕ) (r : U → ℤ) (P : MvPolynomial U ℝ)
    (hP : P.totalDegree ≤ h) (v : U → ℝ) :
    eval v (homogeneousComponent h (residueAffinePolynomial q r P)) =
      eval (fun i => (q : ℝ) * v i) (homogeneousComponent h P) := by
  have hdil : C ((q : ℝ) ^ h) * homogeneousComponent h P =
      aeval (fun i => C (q : ℝ) * X i) (homogeneousComponent h P) := by
    classical
    ext α
    rw [coeff_C_mul, coeff_polynomial_dilation, coeff_homogeneousComponent]
    by_cases hα : α.degree = h
    · simp only [hα, ite_true]
    · simp only [hα, ite_false, mul_zero]
  rw [residueAffinePolynomial_homogeneousComponent q h r P hP, hdil]
  change (aeval v) (aeval (fun i => C (q : ℝ) * X i)
    (homogeneousComponent h P)) = _
  rw [comp_aeval_apply]
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_eq_eval]

theorem residueAffinePolynomial_weightedHomogeneousComponent_eval
    (q h : ℕ) (r : U → ℤ) (P : MvPolynomial U ℝ)
    (hP : P.totalDegree ≤ h) (v : U → ℝ) :
    eval v (weightedHomogeneousComponent (fun _ : U => 1) h
      (residueAffinePolynomial q r P)) =
      eval (fun i => (q : ℝ) * v i)
        (weightedHomogeneousComponent (fun _ : U => 1) h P) :=
  residueAffinePolynomial_homogeneousComponent_eval q h r P hP v

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

noncomputable def jointResidueAffinePolynomial (q : ℕ) (r : U → ℤ)
    (D : MvPolynomial (U ⊕ B) ℝ) : MvPolynomial (U ⊕ B) ℝ :=
  aeval (Sum.elim (fun i => C (r i : ℝ) + C (q : ℝ) * X (Sum.inl i))
    (fun j => X (Sum.inr j))) D

theorem jointResidueAffinePolynomial_eval (q : ℕ) (r : U → ℤ)
    (D : MvPolynomial (U ⊕ B) ℝ) (u : U → ℝ) (b : B → ℝ) :
    eval (Sum.elim u b) (jointResidueAffinePolynomial q r D) =
      eval (Sum.elim (fun i => (r i : ℝ) + (q : ℝ) * u i) b) D := by
  induction D using MvPolynomial.induction_on with
  | C c => simp [jointResidueAffinePolynomial]
  | add D E hD hE => simpa only [jointResidueAffinePolynomial, map_add] using congrArg₂ (· + ·) hD hE
  | mul_X D i hD =>
    cases i <;> simp [jointResidueAffinePolynomial, map_mul] at hD ⊢ <;> rw [hD] <;> simp

private theorem jointResidueAffine_variables_degree (w : B → ℕ) (q : ℕ) (r : U → ℤ)
    (i : U ⊕ B) :
    Sum.elim (fun j => C (r j : ℝ) + C (q : ℝ) * X (Sum.inl j))
      (fun j => X (Sum.inr j)) i ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) (Sum.elim (fun _ : U => 1) w i) := by
  cases i with
  | inl i =>
    apply (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (Sum.elim (fun _ : U => 1) w) 0 (q : ℝ))
      (weightedSupportLE_X (Sum.elim (fun _ : U => 1) w) (Sum.inl i))
  | inr j => exact weightedSupportLE_X (Sum.elim (fun _ : U => 1) w) (Sum.inr j)

theorem jointResidueAffinePolynomial_degree (w : B → ℕ) (q : ℕ) (r : U → ℤ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    jointResidueAffinePolynomial q r D ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
  weightedSupportLE_aeval _ _ _ (jointResidueAffine_variables_degree w q r) hD

theorem jointResidueAffinePolynomial_sub_axes_lower (w : B → ℕ) (q : ℕ) (r : U → ℤ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    jointResidueAffinePolynomial q r D -
      scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)) (fun _ : B => 1)) D ∈
      weightedSupportLT (Sum.elim (fun _ : U => 1) w) d := by
  let v := Sum.elim (fun _ : U => 1) w
  let F : MvPolynomial (U ⊕ B) ℝ →ₐ[ℝ] MvPolynomial (U ⊕ B) ℝ := aeval (R := ℝ) (Sum.elim
    (fun i => C (r i : ℝ) + C (q : ℝ) * X (Sum.inl i)) (fun j => X (Sum.inr j)))
  let T := Sum.elim (fun _ : U => (q : ℝ)) (fun _ : B => 1)
  let G := aeval (R := ℝ) (fun i : U ⊕ B => C (T i) * X i)
  have hF : ∀ i, F (X i) ∈ weightedSupportLE v (v i) := by
    intro i
    simpa only [F, aeval_X] using jointResidueAffine_variables_degree w q r i
  have hG : ∀ i, G (X i) ∈ weightedSupportLE v (v i) := by
    intro i
    simpa only [G, aeval_X, zero_add] using
      weightedSupportLE_mul (weightedSupportLE_C v 0 (T i)) (weightedSupportLE_X v i)
  have hdiff : ∀ i, F (X i) - G (X i) ∈ weightedSupportLT v (v i) := by
    intro i
    cases i with
    | inl i =>
      simp only [F, G, T, aeval_X, Sum.elim_inl, add_sub_cancel_right]
      exact weightedSupportLE_lt_succ (weightedSupportLE_C v 0 (r i : ℝ))
    | inr j =>
      simp only [F, G, T, aeval_X, Sum.elim_inr, map_one, one_mul, sub_self]
      exact Submodule.zero_mem _
  rw [scaleMvPolynomialAxes_eq_aeval]
  exact weightedComparison_difference v v F G hF hG hdiff hD

theorem jointResidueAffinePolynomial_weightedHomogeneousComponent (w : B → ℕ)
    (q d : ℕ) (r : U → ℤ) (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (jointResidueAffinePolynomial q r D) =
      scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)) (fun _ : B => 1))
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D) := by
  have hlower := jointResidueAffinePolynomial_sub_axes_lower w q r hD
  have hzero : weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
      (jointResidueAffinePolynomial q r D -
        scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)) (fun _ : B => 1)) D) = 0 :=
    weightedHomogeneousComponent_eq_zero' d _ (fun α hα => (hlower hα).ne)
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, scaleMvPolynomialAxes_weightedHomogeneousComponent]

end Erdos3

end

section

namespace Erdos3
open MvPolynomial

variable {U B : Type*}

 theorem jointResidueAffinePolynomial_weightedHomogeneousComponent_eval
    (w : B → ℕ) (q d : ℕ) (r : U → ℤ) (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (v : U → ℝ) (b : B → ℝ) :
    eval (Sum.elim v b)
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (jointResidueAffinePolynomial q r D)) =
    eval (Sum.elim (fun i => (q : ℝ) * v i) b)
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D) := by
  rw [jointResidueAffinePolynomial_weightedHomogeneousComponent w q d r D hD,
    scaleMvPolynomialAxes_eval]
  apply congrArg (fun x : U ⊕ B → ℝ => eval x _)
  funext i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, one_mul]

theorem algebraic_major_affine_top_dilation_identity
    (K : Submodule ℝ (B → ℝ)) (w : B → ℕ) (n : ℕ)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) n)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j)
    (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ)
    (q : ℕ) (r : U → ℤ) (T : U → ℝ)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim v b)
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n
          (jointResidueAffinePolynomial q r D)) =
      eval (Sum.elim (fun i => v i / T i)
        (fun j => b j - eval v
          (majorTranslationTopCoordinates w (fun j => residueAffinePolynomial q r (A j)) j))) S +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (v : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
    eval (Sum.elim (fun i => (q : ℝ) * v i) b)
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n D) =
    eval (Sum.elim (fun i => v i / T i)
      (fun j => b j - eval (fun i => (q : ℝ) * v i) (majorTranslationTopCoordinates w A j))) S +
    eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R := by
  have h := hsource v b hb
  rw [jointResidueAffinePolynomial_weightedHomogeneousComponent_eval w q n r D hD] at h
  simp only [majorTranslationTopCoordinates,
    residueAffinePolynomial_weightedHomogeneousComponent_eval q _ r _ (hA _)] at h
  exact h

theorem algebraic_major_affine_top_pullback_decomposition
    (K : Submodule ℝ (B → ℝ)) (w : B → ℕ) (n : ℕ)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) n)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j)
    (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ)
    (q : ℕ) (hq : 0 < q) (r : U → ℤ)
    (H T : U → ℝ) (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim v b)
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n
          (jointResidueAffinePolynomial q r D)) =
      eval (Sum.elim (fun i => v i / T i)
        (fun j => b j - eval v
          (majorTranslationTopCoordinates w (fun j => residueAffinePolynomial q r (A j)) j))) S +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (c C : ℝ) (hc : 1 ≤ c) (hHT : ∀ i, H i ≤ c * (q : ℝ) * T i)
    (d l : ℕ) (hS : S.totalDegree ≤ d) (hR : R.totalDegree ≤ d)
    (hSmass : realPolynomialMass S ≤ C)
    (hRgrid : (fun α => R.coeff α) ∈ denominatorGrid l) :
    ∃ (S' : MvPolynomial (U ⊕ B) ℝ) (R' : MvPolynomial (U ⊕ B) ℚ),
      (∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b)
          (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n D) =
          eval (Sum.elim (fun i => u i / H i)
            (fun j => b j - eval u (majorTranslationTopCoordinates w A j))) S' +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R') ∧
      realPolynomialMass S' ≤ c^d * C ∧ S'.totalDegree ≤ d ∧ R'.totalDegree ≤ d ∧
      (fun α => R'.coeff α) ∈ denominatorGrid (q^d*l) :=
  algebraic_major_dilation_pullback_decomposition K _ _ S R q hq H T hH hT
    (algebraic_major_affine_top_dilation_identity K w n D hD A hA S R q r T hsource)
    c C hc hHT d l hS hR hSmass hRgrid

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem algebraic_major_weighted_affine_top_pullback_decomposition
    (K : Submodule ℝ (B → ℝ)) (w : B → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) n)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j)
    (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ)
    (q : ℕ) (hq : 0 < q) (r : U → ℤ)
    (H T : U → ℝ) (hH : ∀ i, 0 < H i) (hT : ∀ i, 0 < T i)
    (hsource : ∀ (v : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim v b)
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n
          (jointResidueAffinePolynomial q r D)) =
      eval (Sum.elim (fun i => v i / T i)
        (fun j => b j - eval v
          (majorTranslationTopCoordinates w (fun j => residueAffinePolynomial q r (A j)) j))) S +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim v b) R)
    (c C : ℝ) (hc : 1 ≤ c) (hHT : ∀ i, H i ≤ c * (q : ℝ) * T i)
    (d l : ℕ)
    (hS : S ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hR : R ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hSmass : realPolynomialMass S ≤ C)
    (hRgrid : (fun α => R.coeff α) ∈ denominatorGrid l) :
    ∃ (S' : MvPolynomial (U ⊕ B) ℝ) (R' : MvPolynomial (U ⊕ B) ℚ),
      S' = majorSlowDilationPullback q H T S ∧
      R' = jointRationalPolynomialDilation q R ∧
      (∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b)
          (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) n D) =
          eval (Sum.elim (fun i => u i / H i)
            (fun j => b j - eval u (majorTranslationTopCoordinates w A j))) S' +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R') ∧
      realPolynomialMass S' ≤ c^d * C ∧
      S' ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      R' ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      S'.totalDegree ≤ d ∧ R'.totalDegree ≤ d ∧
      (fun α => R'.coeff α) ∈ denominatorGrid (q^d*l) :=
  algebraic_major_weighted_dilation_pullback_decomposition w hw K _ _ S R q hq H T hH hT
    (algebraic_major_affine_top_dilation_identity K w n D hD A hA S R q r T hsource)
    c C hc hHT d l hS hR hSmass hRgrid

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ModeThresholdLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem add_le_exp_add_one {x y P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : x ≤ Real.exp P) (hy : y ≤ Real.exp Q) : x+y ≤ Real.exp (P+Q+1) := by
  have hx' := hx.trans (Real.exp_le_exp.mpr (show P ≤ P+Q by linarith))
  have hy' := hy.trans (Real.exp_le_exp.mpr (show Q ≤ P+Q by linarith))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 2*Real.exp (P+Q) := by linarith
    _ ≤ Real.exp 1*Real.exp (P+Q) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem sum_le_exp_card_add_sum {I : Type*} [Fintype I]
    (x P : I → ℝ) (hP : ∀ i, 0 ≤ P i) (hx : ∀ i, x i ≤ Real.exp (P i)) :
    (∑ i, x i) ≤ Real.exp ((Fintype.card I : ℝ)+∑ i, P i) := by
  have hi (i) : P i ≤ ∑ j, P j := Finset.single_le_sum (fun j _ => hP j) (Finset.mem_univ i)
  have hcard : (Fintype.card I : ℝ) ≤ Real.exp (Fintype.card I) := by
    linarith [Real.add_one_le_exp (Fintype.card I : ℝ)]
  calc
    _ ≤ ∑ _i : I, Real.exp (∑ j, P j) :=
      Finset.sum_le_sum (fun i _ => (hx i).trans (Real.exp_le_exp.mpr (hi i)))
    _ = (Fintype.card I : ℝ)*Real.exp (∑ j, P j) := by simp
    _ ≤ Real.exp (Fintype.card I)*Real.exp (∑ j, P j) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

theorem coe_toNNReal_le_exp {x P : ℝ} (hx : x ≤ Real.exp P) :
    (Real.toNNReal x : ℝ) ≤ Real.exp P := by
  rw [Real.coe_toNNReal']
  exact max_le hx (Real.exp_nonneg _)

end Erdos3

end

section

namespace Erdos3

noncomputable def physicalIdealErrorShare (E cost : ℝ) : ℝ :=
  Real.exp (-(E + cost + 3))

theorem physicalIdealErrorShare_pos (E cost : ℝ) : 0 < physicalIdealErrorShare E cost :=
  Real.exp_pos _

theorem physicalIdealErrorShare_le_one {E cost : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ cost) :
    physicalIdealErrorShare E cost ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith

theorem physicalIdealErrorShare_inv (E cost : ℝ) :
    (physicalIdealErrorShare E cost)⁻¹ = Real.exp (E + cost + 3) := by
  simp only [physicalIdealErrorShare, Real.exp_neg, inv_inv]

theorem exp_mul_physicalIdealErrorShare (E cost : ℝ) :
    Real.exp cost * physicalIdealErrorShare E cost = Real.exp (-E - 3) := by
  rw [physicalIdealErrorShare, ← Real.exp_add]
  congr 1
  ring

theorem physicalIdealErrorShare_half_inverse_le (E cost : ℝ) :
    (physicalIdealErrorShare E cost / 2)⁻¹ ≤ Real.exp (E + cost + 4) := by
  rw [inv_div, div_eq_mul_inv, physicalIdealErrorShare_inv]
  calc
    _ ≤ Real.exp 1 * Real.exp (E + cost + 3) :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem physicalIdealErrorShare_scale_mesh (n : ℕ) {S E cost : ℝ}
    (hE : 0 ≤ E) (hc : 0 ≤ cost) (hS : Real.exp (E + cost + 3) ≤ S) :
    1 / S ^ (n + 1) ≤ physicalIdealErrorShare E cost := by
  have hS1 : 1 ≤ S :=
    (Real.one_le_exp_iff.mpr (show 0 ≤ E + cost + 3 by positivity)).trans hS
  have hpow : S ≤ S ^ (n + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hS1 (show 1 ≤ n + 1 by omega)
  calc
    _ ≤ 1 / Real.exp (E + cost + 3) :=
      one_div_le_one_div_of_le (Real.exp_pos _) (hS.trans hpow)
    _ = _ := by rw [physicalIdealErrorShare, Real.exp_neg, one_div]

theorem physicalIdeal_three_errors_le {V W K E a b c η ε mesh : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haV : a ≤ Real.exp V) (hbW : b ≤ Real.exp W) (hcK : c ≤ Real.exp K)
    (hη : η ≤ physicalIdealErrorShare E V)
    (hε : ε ≤ physicalIdealErrorShare E W)
    (hmesh : mesh ≤ physicalIdealErrorShare E (W + K)) :
    a * η + b * (ε + c * mesh) ≤ Real.exp (-E) := by
  have hfirst : a * η ≤ Real.exp (-E - 3) := by
    calc
      _ ≤ a * physicalIdealErrorShare E V := mul_le_mul_of_nonneg_left hη ha
      _ ≤ Real.exp V * physicalIdealErrorShare E V :=
        mul_le_mul_of_nonneg_right haV (physicalIdealErrorShare_pos E V).le
      _ = _ := exp_mul_physicalIdealErrorShare E V
  have hsecond : b * ε ≤ Real.exp (-E - 3) := by
    calc
      _ ≤ b * physicalIdealErrorShare E W := mul_le_mul_of_nonneg_left hε hb
      _ ≤ Real.exp W * physicalIdealErrorShare E W :=
        mul_le_mul_of_nonneg_right hbW (physicalIdealErrorShare_pos E W).le
      _ = _ := exp_mul_physicalIdealErrorShare E W
  have hprod : b * c ≤ Real.exp (W + K) := by
    rw [Real.exp_add]
    exact mul_le_mul hbW hcK hc (Real.exp_pos _).le
  have hthird : b * (c * mesh) ≤ Real.exp (-E - 3) := by
    rw [← mul_assoc]
    calc
      _ ≤ (b * c) * physicalIdealErrorShare E (W + K) :=
        mul_le_mul_of_nonneg_left hmesh (mul_nonneg hb hc)
      _ ≤ Real.exp (W + K) * physicalIdealErrorShare E (W + K) :=
        mul_le_mul_of_nonneg_right hprod (physicalIdealErrorShare_pos E (W + K)).le
      _ = _ := exp_mul_physicalIdealErrorShare E (W + K)
  have hthree : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 3 * Real.exp (-E - 3) := by rw [mul_add]; linarith
    _ ≤ Real.exp 3 * Real.exp (-E - 3) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

theorem algebraicMajor_mass_le_exp (d : ℕ) {p massF₀ massE massV Cbase : ℝ}
    (hp : 0 ≤ p) (_hF₀ : 0 ≤ massF₀) (_hE : 0 ≤ massE)
    (_hV : 0 ≤ massV) (hC : 0 ≤ Cbase)
    (hF₀p : massF₀ ≤ Real.exp p) (hEp : massE ≤ Real.exp p)
    (hVp : massV ≤ Real.exp p) (hCp : Cbase ≤ Real.exp p) :
    massF₀ + (massE + massV) * (1 + Cbase)^d ≤
      Real.exp (((d : ℝ) + 3) * (p + 2)) := by
  have hsum : massE + massV ≤ Real.exp (2*p + 1) := by
    simpa only [two_mul] using add_le_exp_add_one hp hp hEp hVp
  have hbase := one_add_le_exp_succ hp hCp
  have hterm : (massE + massV) * (1 + Cbase)^d ≤
      Real.exp (2*p + 1 + (d : ℝ)*(p + 1)) := by
    calc
      _ ≤ Real.exp (2*p + 1) * (Real.exp (p + 1))^d := by
        exact mul_le_mul hsum
          (pow_le_pow_left₀ (by positivity) hbase d) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  have htotal := add_le_exp_add_one hp
    (by positivity : 0 ≤ 2*p + 1 + (d : ℝ)*(p + 1)) hF₀p hterm
  apply htotal.trans (Real.exp_le_exp.mpr ?_)
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem algebraicMajor_denominator_le_exp (d qV qNat : ℕ) {p : ℝ}
    (hqV : (qV : ℝ) ≤ Real.exp p) (hqNat : (qNat : ℝ) ≤ Real.exp p) :
    (((qV*qNat)^(d+1) : ℕ) : ℝ) ≤
      Real.exp (2*((d : ℝ)+1)*p) := by
  have hprod : ((qV*qNat : ℕ) : ℝ) ≤ Real.exp (2*p) := by
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul hqV hqNat (Nat.cast_nonneg _) (Real.exp_nonneg _)
  calc
    _ = (((qV*qNat : ℕ) : ℝ))^(d+1) := by rw [Nat.cast_pow]
    _ ≤ (Real.exp (2*p))^(d+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exists_algebraicMajor_output_budget (d a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
    ∀ massF₀ massE massV Cbase : ℝ,
    0 ≤ massF₀ → 0 ≤ massE → 0 ≤ massV → 0 ≤ Cbase →
    massF₀ ≤ Real.exp ((p+a)^a) → massE ≤ Real.exp ((p+a)^a) →
    massV ≤ Real.exp ((p+a)^a) → Cbase ≤ Real.exp ((p+a)^a) →
    ∀ qV qNat : ℕ, (qV : ℝ) ≤ Real.exp ((p+a)^a) →
    (qNat : ℝ) ≤ Real.exp ((p+a)^a) →
    massF₀ + (massE + massV) * (1 + Cbase)^((d+1)^2) ≤
      Real.exp ((p+C)^C) ∧
    (((qV*qNat)^((d+1)^2+1) : ℕ) : ℝ) ≤ Real.exp ((p+C)^C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_algebraicMajor_uniform_exponent d a
  refine ⟨C, hC, ?_⟩
  intro p hp massF₀ massE massV Cbase hF₀ hE hV hbase hF₀p hEp hVp hbasep qV qNat hqV hqNat
  obtain ⟨hmass, hden⟩ := hbudget p hp
  constructor
  · apply (algebraicMajor_mass_le_exp ((d+1)^2) (by positivity) hF₀ hE hV hbase
      hF₀p hEp hVp hbasep).trans
    apply Real.exp_le_exp.mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hmass
  · apply (algebraicMajor_denominator_le_exp ((d+1)^2) qV qNat hqV hqNat).trans
    apply Real.exp_le_exp.mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hden

end Erdos3

end

section

namespace Erdos3

noncomputable def modeProfileBound : ℕ := ⌈(probabilityProfileLipschitz : ℝ)⌉₊

noncomputable def modeProfileLog (P : ℝ) : ℝ := 5 * P + (modeProfileBound : ℝ) + 4

theorem modeProfileLog_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ modeProfileLog P := by
  unfold modeProfileLog
  positivity

theorem modeRemovalConstants_le_exp (d : ℕ) {P : ℝ} (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) :
    modeRemovalTranslationConstant d ≤ Real.exp (modeProfileLog P) ∧
      modeRemovalMeshConstant d ≤ Real.exp (modeProfileLog P) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hn : (d : ℝ) ≤ Real.exp P := hd.trans (by linarith [Real.add_one_le_exp P])
  have hL : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (modeProfileBound : ℝ) := by
    have hc : (probabilityProfileLipschitz : ℝ) ≤ modeProfileBound := Nat.le_ceil _
    exact hc.trans (by linarith [Real.add_one_le_exp (modeProfileBound : ℝ)])
  constructor
  · unfold modeRemovalTranslationConstant
    calc
      _ ≤ Real.exp 4 * (Real.exp 3) ^ d * (Real.exp P * Real.exp (modeProfileBound : ℝ)) := by gcongr
      _ = Real.exp (4 + 3 * (d : ℝ) + P + (modeProfileBound : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold modeProfileLog; nlinarith)
  · unfold modeRemovalMeshConstant
    calc
      _ ≤ (Real.exp 4) ^ d * (Real.exp P * Real.exp (modeProfileBound : ℝ)) := by gcongr
      _ = Real.exp (4 * (d : ℝ) + P + (modeProfileBound : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold modeProfileLog; linarith)

theorem modeRemovalMesh_inv_le_exp (d : ℕ) {P : ℝ} (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) :
    1 / modeRemovalMesh d ≤ Real.exp (modeProfileLog P + 3) := by
  have hc0 := modeRemovalMeshConstant_nonneg d
  have hc : modeRemovalMeshConstant d + 1 ≤ Real.exp (modeProfileLog P + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ (modeProfileLog_nonneg hP)
      (modeRemovalConstants_le_exp d hP hd).2
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  simp only [modeRemovalMesh, one_div, inv_inv]
  calc
    _ ≤ Real.exp 2 * Real.exp (modeProfileLog P + 1) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem modeRemovalRadius_inv_le_exp (d : ℕ) {P ε : ℝ}
    (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) (hε : 0 < ε) (hεInv : 1 / ε ≤ Real.exp P) :
    1 / modeRemovalRadius d ε ≤ Real.exp (modeProfileLog P + P + 3) := by
  have hc0 := modeRemovalTranslationConstant_nonneg d
  have hc : modeRemovalTranslationConstant d + 1 ≤ Real.exp (modeProfileLog P + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ (modeProfileLog_nonneg hP)
      (modeRemovalConstants_le_exp d hP hd).1
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have he : 1 / modeRemovalRadius d ε = 2 * (modeRemovalTranslationConstant d + 1) * (1 / ε) := by
    rw [modeRemovalRadius, one_div, inv_div]
    simp only [div_eq_mul_inv, one_mul]
  rw [he]
  calc
    _ ≤ (Real.exp 2 * Real.exp (modeProfileLog P + 1)) * Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def multiaffineInverseConstant (n : ℕ) : ℕ :=
  denseProductDensityConstant n * (2 * 3 ^ n) ^ denseProductExponent n

def multiaffineInverseExponent (n : ℕ) : ℕ := 2 ^ n * (denseProductExponent n + 1)

def finiteLayerInverseConstant (m : ℕ) : ℕ := m + 1 + ∑ i : Fin m, multiaffineInverseConstant i.val

def finiteLayerInverseExponent (m : ℕ) : ℕ := ∑ i : Fin m, multiaffineInverseExponent i.val

def finiteLayerInverseLog (m : ℕ) (Z : ℝ) : ℝ :=
  (finiteLayerInverseConstant m : ℝ) + (finiteLayerInverseExponent m : ℝ) * Z

theorem multiaffineBiasBudget_eq_inverse_power (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    multiaffineBiasBudget n ζ =
      (multiaffineInverseConstant n : ℝ) * (1 / ζ) ^ multiaffineInverseExponent n := by
  rw [multiaffineBiasBudget_eq_power n hζ]
  simp only [multiaffineInverseConstant, multiaffineInverseExponent,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul, inv_pow]

theorem multiaffineBiasBudget_le_exp (n : ℕ) {ζ Z : ℝ} (hζ : 0 < ζ)
    (hZ : 1 / ζ ≤ Real.exp Z) :
    multiaffineBiasBudget n ζ ≤ Real.exp
      ((multiaffineInverseConstant n : ℝ) + (multiaffineInverseExponent n : ℝ) * Z) := by
  have hc : (multiaffineInverseConstant n : ℝ) ≤ Real.exp (multiaffineInverseConstant n : ℝ) := by
    linarith [Real.add_one_le_exp (multiaffineInverseConstant n : ℝ)]
  rw [multiaffineBiasBudget_eq_inverse_power n hζ]
  calc
    _ ≤ Real.exp (multiaffineInverseConstant n : ℝ) *
        (Real.exp Z) ^ multiaffineInverseExponent n := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem finiteLayerInverseLog_nonneg (m : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ finiteLayerInverseLog m Z := by unfold finiteLayerInverseLog; positivity

theorem finiteLayerBiasBudget_le_exp (m : ℕ) {ζ Z : ℝ} (hζ : 0 < ζ) (hZ : 0 ≤ Z)
    (hInv : 1 / ζ ≤ Real.exp Z) : finiteLayerBiasBudget m ζ ≤ Real.exp (finiteLayerInverseLog m Z) := by
  have hsum := sum_le_exp_card_add_sum
    (fun i : Fin m => multiaffineBiasBudget i.val ζ)
    (fun i : Fin m => (multiaffineInverseConstant i.val : ℝ) + (multiaffineInverseExponent i.val : ℝ) * Z)
    (fun _ => by positivity) (fun i => multiaffineBiasBudget_le_exp i.val hζ hInv)
  have hs0 : 0 ≤ (Fintype.card (Fin m) : ℝ) +
      ∑ i : Fin m, ((multiaffineInverseConstant i.val : ℝ) + (multiaffineInverseExponent i.val : ℝ) * Z) := by
    positivity
  have h := one_add_le_exp_succ hs0 hsum
  change 1 + ∑ i : Fin m, multiaffineBiasBudget i.val ζ ≤ _
  convert h using 1
  congr 1
  simp only [finiteLayerInverseLog, finiteLayerInverseConstant, finiteLayerInverseExponent,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum, Fintype.card_fin, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem modeRemovalBeta_inv_le_exp {ε P : ℝ} (hP : 0 ≤ P) (hεInv : 1 / ε ≤ Real.exp P) :
    1 / modeRemovalBeta ε ≤ Real.exp (P + 2) := by
  have hEP : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hmin : (modeRemovalBeta ε)⁻¹ ≤ 2 * Real.exp P := by
    apply inv_min_le_of_inv_le
    · norm_num
      linarith
    · rw [inv_div]
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hεInv (by norm_num : (0 : ℝ) ≤ 2)
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 2 * Real.exp P := by simpa only [one_div] using hmin
    _ ≤ Real.exp 2 * Real.exp P := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem modeRemovalBias_inv_le_exp (m : ℕ) {ε P : ℝ}
    (hε : 0 < ε) (hP : 0 ≤ P) (hεInv : 1 / ε ≤ Real.exp P) :
    1 / modeRemovalBias m ε ≤ Real.exp (((2 ^ m : ℕ) : ℝ) * (P + 2)) := by
  have h := pow_le_pow_left₀ (div_nonneg zero_le_one (modeRemovalBeta_pos hε).le)
    (modeRemovalBeta_inv_le_exp hP hεInv) (2 ^ m)
  simpa only [modeRemovalBias, div_pow, one_pow, ← Real.exp_nat_mul] using h

end Erdos3

end

section

namespace Erdos3

noncomputable def modeBiasLog (m : ℕ) (P : ℝ) : ℝ :=
  finiteLayerInverseLog m (((2 ^ m : ℕ) : ℝ) * (P + 2))

noncomputable def modeShrinkLog (m : ℕ) (P : ℝ) : ℝ :=
  (m : ℝ) + modeProfileLog P + 3 * P + 4

noncomputable def modeSideLog (m : ℕ) (P : ℝ) : ℝ :=
  (P + modeShrinkLog m P + modeBiasLog m P + 1) + (P + modeProfileLog P + 3) + 2

theorem modeBiasLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ modeBiasLog m P :=
  finiteLayerInverseLog_nonneg m (by positivity)

theorem modeShrinkLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ modeShrinkLog m P := by
  have he := modeProfileLog_nonneg hP
  unfold modeShrinkLog
  positivity

theorem modeSideLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ modeSideLog m P := by
  have hb := modeBiasLog_nonneg m hP
  have ht := modeShrinkLog_nonneg m hP
  have he := modeProfileLog_nonneg hP
  unfold modeSideLog
  positivity

theorem chosenBiasBudget_le_exp (m : ℕ) {P ε : ℝ}
    (hP : 0 ≤ P) (hε : 0 < ε) (hεInv : 1 / ε ≤ Real.exp P) :
    finiteLayerBiasBudget m (modeRemovalBias m ε) ≤ Real.exp (modeBiasLog m P) :=
  finiteLayerBiasBudget_le_exp m (modeRemovalBias_pos m hε) (by positivity)
    (modeRemovalBias_inv_le_exp m hε hP hεInv)

theorem modeRemovalShrink_le_exp (m d : ℕ) {P D ρ ε : ℝ}
    (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) (hD : 0 ≤ D) (hDP : D ≤ Real.exp P)
    (hρ : 0 < ρ) (hρInv : 1 / ρ ≤ Real.exp P) (hε : 0 < ε) (hεInv : 1 / ε ≤ Real.exp P) :
    modeRemovalShrink m d D ρ ε ≤ Real.exp (modeShrinkLog m P) := by
  have hm : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have hr := modeRemovalRadius_pos d hε
  have hrInv := modeRemovalRadius_inv_le_exp d hP hd hε hεInv
  have hE := modeProfileLog_nonneg hP
  have hprod : (m : ℝ) * D / (modeRemovalRadius d ε * ρ) ≤
      Real.exp ((m : ℝ) + modeProfileLog P + 3 * P + 3) := by
    calc
      _ = (m : ℝ) * D * (1 / modeRemovalRadius d ε) * (1 / ρ) := by
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        ring
      _ ≤ Real.exp (m : ℝ) * Real.exp P * Real.exp (modeProfileLog P + P + 3) * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h := one_add_le_exp_succ (by positivity) hprod
  have he : ((m : ℝ) + modeProfileLog P + 3 * P + 3) + 1 = modeShrinkLog m P := by
    unfold modeShrinkLog
    ring
  simpa only [modeRemovalShrink, he] using h

theorem modeRemovalSideThreshold_le_exp (m d : ℕ) {P D S ρ ε : ℝ}
    (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) (hD : 0 ≤ D) (hDP : D ≤ Real.exp P)
    (_hS : 0 ≤ S) (hSP : S ≤ Real.exp P) (hρ : 0 < ρ) (hρInv : 1 / ρ ≤ Real.exp P)
    (hε : 0 < ε) (hεInv : 1 / ε ≤ Real.exp P) :
    modeRemovalSideThreshold m d D S ρ ε ≤ Real.exp (modeSideLog m P) := by
  have ht := modeRemovalShrink_le_exp m d hP hd hD hDP hρ hρInv hε hεInv
  have hT := modeRemovalShrink_one_le m d hD hρ hε
  have hb := chosenBiasBudget_le_exp m hP hε hεInv
  have hB := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hBlog := modeBiasLog_nonneg m hP
  have hTlog := modeShrinkLog_nonneg m hP
  have hE := modeProfileLog_nonneg hP
  have hb1 : finiteLayerBiasBudget m (modeRemovalBias m ε) + 1 ≤ Real.exp (modeBiasLog m P + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ hBlog hb
  have ha : S * modeRemovalShrink m d D ρ ε * (finiteLayerBiasBudget m (modeRemovalBias m ε) + 1) ≤
      Real.exp (P + modeShrinkLog m P + modeBiasLog m P + 1) := by
    calc
      _ ≤ Real.exp P * Real.exp (modeShrinkLog m P) * Real.exp (modeBiasLog m P + 1) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hδ := modeRemovalMesh_pos d
  have hδInv := modeRemovalMesh_inv_le_exp d hP hd
  have hc : 1 / (ρ * modeRemovalMesh d) ≤ Real.exp (P + modeProfileLog P + 3) := by
    calc
      _ = (1 / ρ) * (1 / modeRemovalMesh d) := by ring
      _ ≤ Real.exp P * Real.exp (modeProfileLog P + 3) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsum := add_le_exp_add_one (by positivity) (by positivity) ha hc
  have hout := one_add_le_exp_succ (by positivity) hsum
  convert hout using 1
  · unfold modeRemovalSideThreshold
    ring
  · congr 1
    unfold modeSideLog
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ObservedProductDensity
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)

theorem mean_mono_on_support {f g : Ω → ℝ}
    (h : ∀ x, p.weight x ≠ 0 → f x ≤ g x) : p.mean f ≤ p.mean g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p.weight x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)

theorem abs_mean_le_mean_abs (f : Ω → ℝ) : |p.mean f| ≤ p.mean (fun x => |f x|) := by
  unfold mean
  calc
    _ ≤ ∑ x, |p.weight x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (p.nonneg x)]

theorem abs_mean_le_on_support (f : Ω → ℝ) {C : ℝ}
    (hf : ∀ x, p.weight x ≠ 0 → |f x| ≤ C) : |p.mean f| ≤ C := by
  exact (p.abs_mean_le_mean_abs f).trans
    ((p.mean_mono_on_support hf).trans_eq (p.mean_const C))

theorem density_cauchy_schwarz (r f g : Ω → ℝ) (hr : ∀ x, 0 ≤ r x) :
    (p.mean (fun x => r x * f x * g x)) ^ 2 ≤
      p.mean (fun x => r x * f x ^ 2) * p.mean (fun x => r x * g x ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (p.nonneg x) (mul_nonneg (hr x) (sq_nonneg (f x))))
    (fun x _ => mul_nonneg (p.nonneg x) (mul_nonneg (hr x) (sq_nonneg (g x))))
  intro x _
  exact le_of_eq (by ring)

theorem density_square_le (r f : Ω → ℝ) (hr : ∀ x, 0 ≤ r x) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    p.mean (fun x => r x * f x ^ 2) ≤ M * p.mean (fun x => r x * f x) := by
  rw [← p.mean_const_mul]
  apply p.mean_mono
  intro x
  have h := mul_le_mul_of_nonneg_left (hf x).2 (mul_nonneg (hr x) (hf x).1)
  nlinarith

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

def ProductDependsOn {I : Type*} {X : I → Type*} (S : Finset I)
    (f : (∀ i, X i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem ProductDependsOn.mono {I : Type*} {X : I → Type*} {S T : Finset I}
    {f : (∀ i, X i) → ℝ} (hf : ProductDependsOn S f) (hST : S ⊆ T) :
    ProductDependsOn T f := fun x y h => hf x y (fun i hi => h i (hST hi))

theorem ProductDependsOn.mul {I : Type*} [DecidableEq I] {X : I → Type*}
    {S T : Finset I} {f g : (∀ i, X i) → ℝ}
    (hf : ProductDependsOn S f) (hg : ProductDependsOn T g) :
    ProductDependsOn (S ∪ T) (fun x => f x * g x) := by
  intro x y h
  change f x * g x = f y * g y
  rw [hf x y (fun i hi => h i (Finset.mem_union_left T hi)),
    hg x y (fun i hi => h i (Finset.mem_union_right S hi))]

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

noncomputable def productConditionalMean (S : Finset I)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (FiniteProbabilityWeights.pi μ).mean (fun y => f (productCoordinateMix S x y))

theorem productConditionalMean_univ (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ Finset.univ f x = f x := by
  simp only [productConditionalMean, productCoordinateMix_univ,
    FiniteProbabilityWeights.mean_const]

theorem productConditionalMean_empty (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ ∅ f x = (FiniteProbabilityWeights.pi μ).mean f := by
  simp only [productConditionalMean, productCoordinateMix_empty]

theorem productConditionalMean_const (S : Finset I) (c : ℝ) (x : ∀ i, X i) :
    productConditionalMean μ S (fun _ => c) x = c :=
  (FiniteProbabilityWeights.pi μ).mean_const c

theorem productConditionalMean_add (S : Finset I) (f g : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productConditionalMean μ S (fun y => f y + g y) x =
      productConditionalMean μ S f x + productConditionalMean μ S g x :=
  (FiniteProbabilityWeights.pi μ).mean_add _ _

theorem productConditionalMean_sub (S : Finset I) (f g : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productConditionalMean μ S (fun y => f y - g y) x =
      productConditionalMean μ S f x - productConditionalMean μ S g x :=
  (FiniteProbabilityWeights.pi μ).mean_sub _ _

theorem productConditionalMean_smul (S : Finset I) (c : ℝ) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productConditionalMean μ S (fun y => c * f y) x = c * productConditionalMean μ S f x :=
  (FiniteProbabilityWeights.pi μ).mean_const_mul _ _

theorem productConditionalMean_sum {J : Type*} (s : Finset J) (S : Finset I)
    (f : J → (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ S (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, productConditionalMean μ S (f j) x :=
  (FiniteProbabilityWeights.pi μ).mean_sum _ _

theorem productConditionalMean_depends (S : Finset I) (f : (∀ i, X i) → ℝ) :
    ProductDependsOn S (productConditionalMean μ S f) := by
  intro x y hxy
  unfold productConditionalMean
  congr 1
  funext z
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [productCoordinateMix, hi, hxy i hi]
  · simp [productCoordinateMix, hi]

theorem productConditionalMean_of_depends (S : Finset I) {f : (∀ i, X i) → ℝ}
    (hf : ProductDependsOn S f) (x : ∀ i, X i) : productConditionalMean μ S f x = f x := by
  have hpoint (y : ∀ i, X i) : f (productCoordinateMix S x y) = f x := by
    apply hf
    intro i hi
    simp [productCoordinateMix, hi]
  simp only [productConditionalMean, hpoint, FiniteProbabilityWeights.mean_const]

theorem productConditionalMean_comp (S T : Finset I) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productConditionalMean μ S (productConditionalMean μ T f) x =
      productConditionalMean μ (S ∩ T) f x := by
  simp only [productConditionalMean, productCoordinateMix_comp]
  exact productMean_coordinateMix μ T (fun y => f (productCoordinateMix (S ∩ T) x y))

theorem productConditionalMean_selfadjoint (S : Finset I) (f g : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => f x * productConditionalMean μ S g x) =
      (FiniteProbabilityWeights.pi μ).mean (fun x => productConditionalMean μ S f x * g x) := by
  have h := productMean_coordinateSwap μ S
    (fun x y => f x * g (productCoordinateMix S x y))
  simp only [productCoordinateMix_swap] at h
  unfold productConditionalMean
  simp_rw [← FiniteProbabilityWeights.mean_const_mul, ← FiniteProbabilityWeights.mean_mul_const]
  exact h.symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def finiteWeightDensity (p : FiniteProbabilityWeights Ω) (w : Ω → ℝ)
    (x : Ω) : ℝ := w x / p.weight x

theorem finiteWeightDensity_nonneg (p : FiniteProbabilityWeights Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (x : Ω) : 0 ≤ finiteWeightDensity p w x :=
  div_nonneg (hw x) (p.nonneg x)

theorem finiteWeightDensity_mul (p : FiniteProbabilityWeights Ω) (w : Ω → ℝ)
    (hsupport : ∀ x, p.weight x = 0 → w x = 0) (x : Ω) :
    p.weight x * finiteWeightDensity p w x = w x := by
  by_cases hx : p.weight x = 0
  · rw [hx, zero_mul, hsupport x hx]
  · unfold finiteWeightDensity
    field_simp

theorem mean_finiteWeightDensity (p : FiniteProbabilityWeights Ω) (w f : Ω → ℝ)
    (hsupport : ∀ x, p.weight x = 0 → w x = 0) :
    p.mean (fun x => finiteWeightDensity p w x * f x) = ∑ x, w x * f x := by
  unfold FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, finiteWeightDensity_mul p w hsupport]

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem weighted_proxy_abs_mass_le {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (weight : T → ℝ) (g : Ω → T → ℝ)
    (proxy error : T → ℝ) {C : ℝ}
    (hw : ∀ t, 0 ≤ weight t) (hg : ∀ w t, 0 ≤ g w t)
    (hcompare : ∀ t, |p.mean (fun w => g w t) - proxy t| ≤ error t)
    (hmass : ∀ w, p.weight w ≠ 0 → ∑ t, weight t * g w t ≤ C) :
    (∑ t, weight t * |proxy t|) ≤ C + ∑ t, weight t * error t := by
  have hpoint (t : T) : |proxy t| ≤ p.mean (fun w => g w t) + error t := by
    have hnonneg := p.mean_nonneg (fun w => hg w t)
    have h := abs_le.mp (hcompare t)
    apply abs_le.mpr
    constructor <;> linarith
  have hswap : (∑ t, weight t * p.mean (fun w => g w t)) =
      p.mean (fun w => ∑ t, weight t * g w t) := by
    unfold mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro t _
    ring
  calc
    _ ≤ ∑ t, weight t * (p.mean (fun w => g w t) + error t) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hpoint t) (hw t))
    _ = p.mean (fun w => ∑ t, weight t * g w t) + ∑ t, weight t * error t := by
      simp only [mul_add, Finset.sum_add_distrib, hswap]
    _ ≤ C + ∑ t, weight t * error t :=
      add_le_add ((p.mean_mono_on_support hmass).trans_eq (p.mean_const C)) le_rfl

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

theorem density_sum_spatial_error {V : Type*} (s : Finset V)
    (c : V → ℝ) (a b φ : V → ℂ) {δ : ℝ}
    (hc : ∀ v ∈ s, 0 ≤ c v) (hφ : ∀ v ∈ s, ‖φ v‖ ≤ 1)
    (he : ∀ v ∈ s, ‖a v - b v‖ ≤ δ) :
    ‖(∑ v ∈ s, (c v : ℂ) * a v * φ v) -
      ∑ v ∈ s, (c v : ℂ) * b v * φ v‖ ≤ δ * ∑ v ∈ s, c v := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  have hid : (c v : ℂ) * a v * φ v - (c v : ℂ) * b v * φ v =
      (c v : ℂ) * (a v - b v) * φ v := by ring
  rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc v hv)]
  calc
    _ ≤ c v * ‖a v - b v‖ * 1 :=
      mul_le_mul_of_nonneg_left (hφ v hv) (mul_nonneg (hc v hv) (norm_nonneg _))
    _ ≤ δ * c v := by
      rw [mul_one, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (he v hv) (hc v hv)

theorem finiteMean_spatial_error_of_mass {X V : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (s : Finset V)
    (c : X → V → ℝ) (a b : X → V → ℂ) (φ : V → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ x, p.weight x ≠ 0 → ∀ v ∈ s, 0 ≤ c x v)
    (hmass : ∀ x, p.weight x ≠ 0 → (∑ v ∈ s, c x v) ≤ 1)
    (hφ : ∀ v ∈ s, ‖φ v‖ ≤ 1)
    (he : ∀ x, p.weight x ≠ 0 → ∀ v ∈ s, ‖a x v - b x v‖ ≤ δ) :
    ‖p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * a x v * φ v) -
      p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * b x v * φ v)‖ ≤ δ := by
  apply (p.norm_complexMean_sub_le _ _ (fun _ => δ) ?_).trans_eq (p.mean_const δ)
  intro x hx
  exact (density_sum_spatial_error s (c x) (a x) (b x) φ (hc x hx) hφ (he x hx)).trans
    ((mul_le_mul_of_nonneg_left (hmass x hx) hδ).trans_eq (mul_one δ))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def productFiberIndicator {I : Type*} {X : I → Type*}
    (S : Finset I) (x y : ∀ i, X i) : ℝ :=
  if ∀ i ∈ S, y i = x i then 1 else 0

theorem productFiberIndicator_depends {I : Type*} {X : I → Type*}
    (S : Finset I) (x : ∀ i, X i) : ProductDependsOn S (productFiberIndicator S x) := by
  intro y z hyz
  have he : (∀ i ∈ S, y i = x i) ↔ (∀ i ∈ S, z i = x i) :=
    ⟨fun h i hi => (hyz i hi).symm.trans (h i hi),
      fun h i hi => (hyz i hi).trans (h i hi)⟩
  simp only [productFiberIndicator, he]

theorem productFiberIndicator_self {I : Type*} {X : I → Type*}
    (S : Finset I) (x : ∀ i, X i) : productFiberIndicator S x x = 1 := by
  simp [productFiberIndicator]

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

noncomputable def productFiberMass (w : (∀ i, X i) → ℝ) (S : Finset I)
    (x : ∀ i, X i) : ℝ := ∑ y, w y * productFiberIndicator S x y

theorem productFiberMass_nonneg (w : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Finset I) (x : ∀ i, X i) : 0 ≤ productFiberMass w S x := by
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (hw y)
  unfold productFiberIndicator
  split_ifs <;> norm_num

theorem weight_le_productFiberMass (w : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Finset I) (x : ∀ i, X i) : w x ≤ productFiberMass w S x := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => w y * productFiberIndicator S x y)
    (fun y _ => mul_nonneg (hw y) (by unfold productFiberIndicator; split_ifs <;> norm_num))
    (Finset.mem_univ x)
  simpa only [productFiberMass, productFiberIndicator_self, mul_one] using h

theorem productFiberMass_empty (w : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productFiberMass w ∅ x = ∑ y, w y := by
  simp [productFiberMass, productFiberIndicator]

theorem productFiberMass_pos (p : FiniteProbabilityWeights (∀ i, X i))
    (S : Finset I) (x : ∀ i, X i) (hx : 0 < p.weight x) : 0 < productFiberMass p.weight S x :=
  hx.trans_le (weight_le_productFiberMass p.weight p.nonneg S x)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem partition_weighted_mass_le {R T : Type*} [Fintype R] [Fintype T]
    (weight : R → ℝ) (g : R → T → ℝ) {A C : ℝ}
    (hw : ∀ r, 0 ≤ weight r) (hsum : ∑ r, weight r = 1) (hA : 0 < A)
    (hmass : ∀ r, ∑ t, g r t ≤ C * A) :
    (∑ z : R × T, (weight z.1 / A) * g z.1 z.2) ≤ C := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ r, (weight r / A) * (C * A) :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hmass r) (div_nonneg (hw r) hA.le))
    _ = (∑ r, weight r) * C := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = C * (weight r / A * A) := by ring
        _ = C * weight r := by rw [div_mul_cancel₀ _ hA.ne']
        _ = _ := mul_comm _ _
    _ = C := by rw [hsum, one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productConditionalMean_fiber_identity (S : Finset I) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productFiberMass (FiniteProbabilityWeights.pi μ).weight S x * productConditionalMean μ S f x =
      productFiberMass (fun y => (FiniteProbabilityWeights.pi μ).weight y * f y) S x := by
  let p := FiniteProbabilityWeights.pi μ
  have he := productConditionalMean_selfadjoint μ S f (productFiberIndicator S x)
  simp_rw [productConditionalMean_of_depends μ S (productFiberIndicator_depends S x)] at he
  calc
    _ = p.mean (fun y => productConditionalMean μ S f y * productFiberIndicator S x y) := by
      unfold productFiberMass FiniteProbabilityWeights.mean
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only
      by_cases hxy : ∀ i ∈ S, y i = x i
      · have hv := productConditionalMean_depends μ S f y x hxy
        rw [hv]
        dsimp [p]
        ring
      · simp only [productFiberIndicator, hxy, ite_false, mul_zero, zero_mul]
    _ = p.mean (fun y => f y * productFiberIndicator S x y) := he.symm
    _ = _ := by
      unfold productFiberMass FiniteProbabilityWeights.mean
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem productConditionalMean_eq_marginal_density (S : Finset I)
    (r w : (∀ i, X i) → ℝ)
    (hr : ∀ y, (FiniteProbabilityWeights.pi μ).weight y * r y = w y)
    (x : ∀ i, X i) (hx : 0 < (FiniteProbabilityWeights.pi μ).weight x) :
    productConditionalMean μ S r x =
      productFiberMass w S x / productFiberMass (FiniteProbabilityWeights.pi μ).weight S x := by
  have hid := productConditionalMean_fiber_identity μ S r x
  simp_rw [hr] at hid
  apply (eq_div_iff (ne_of_gt (productFiberMass_pos (FiniteProbabilityWeights.pi μ) S x hx))).mpr
  simpa only [mul_comm] using hid

theorem productConditionalMean_close_of_marginal (S : Finset I)
    (r w : (∀ i, X i) → ℝ)
    (hr : ∀ y, (FiniteProbabilityWeights.pi μ).weight y * r y = w y)
    {η : ℝ}
    (he : ∀ x, |productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x| ≤
      η * productFiberMass (FiniteProbabilityWeights.pi μ).weight S x)
    (x : ∀ i, X i) (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    |productConditionalMean μ S r x - 1| ≤ η := by
  have hp : 0 < (FiniteProbabilityWeights.pi μ).weight x :=
    lt_of_le_of_ne ((FiniteProbabilityWeights.pi μ).nonneg x) (Ne.symm hx)
  have hm := productFiberMass_pos (FiniteProbabilityWeights.pi μ) S x hp
  have hid := productConditionalMean_fiber_identity μ S r x
  simp_rw [hr] at hid
  have h := he x
  have heq : productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x =
      productFiberMass (FiniteProbabilityWeights.pi μ).weight S x *
        (productConditionalMean μ S r x - 1) := by rw [← hid]; ring
  rw [heq, abs_mul, abs_of_pos hm, mul_comm η] at h
  exact (mul_le_mul_iff_right₀ hm).mp (by simpa only [mul_comm] using h)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def observedProductDensity {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (f : Ω → ℝ) : (∀ i, X i) → ℝ :=
  finiteWeightDensity (FiniteProbabilityWeights.pi μ) (fun y => p.fiberMean F y f)

theorem productFiberMass_fiberMean {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (f : Ω → ℝ)
    (S : Finset ι) (x : ∀ i, X i) :
    productFiberMass (fun y => p.fiberMean F y f) S x =
      p.mean (fun z => f z * productFiberIndicator S x (F z)) := by
  classical
  simp only [productFiberMass, FiniteProbabilityWeights.fiberMean, FiniteProbabilityWeights.mean,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [mul_ite, ite_mul, eq_comm, mul_assoc]

theorem observedProductDensity_fiber_identity {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (hμ : ∀ i x, 0 < (μ i).weight x) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (f : Ω → ℝ) (S : Finset ι) (x : ∀ i, X i) :
    productFiberMass (FiniteProbabilityWeights.pi μ).weight S x *
        productConditionalMean μ S (observedProductDensity μ p F f) x =
      p.mean (fun z => f z * productFiberIndicator S x (F z)) := by
  have hpos : ∀ y, 0 < (FiniteProbabilityWeights.pi μ).weight y :=
    fun y => Finset.prod_pos (fun i _ => hμ i (y i))
  rw [productConditionalMean_fiber_identity]
  have heq : (fun y => (FiniteProbabilityWeights.pi μ).weight y * observedProductDensity μ p F f y) =
      (fun y => p.fiberMean F y f) := by
    funext y
    exact finiteWeightDensity_mul _ _ (fun z hz => False.elim ((hpos z).ne' hz)) y
  rw [heq]
  exact productFiberMass_fiberMean p F f S x

theorem observedProductDensity_conditional {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (hμ : ∀ i x, 0 < (μ i).weight x) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (f : Ω → ℝ) (S : Finset ι) (x : ∀ i, X i) :
    productConditionalMean μ S (observedProductDensity μ p F f) x =
      p.mean (fun z => f z * productFiberIndicator S x (F z)) /
        productFiberMass (FiniteProbabilityWeights.pi μ).weight S x := by
  have hp : 0 < (FiniteProbabilityWeights.pi μ).weight x :=
    Finset.prod_pos (fun i _ => hμ i (x i))
  apply (eq_div_iff (productFiberMass_pos _ S x hp).ne').mpr
  simpa only [mul_comm] using observedProductDensity_fiber_identity μ hμ p F f S x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothWindowChange
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem exists_bounded_change_of_measure {Ω : Type*} [Fintype Ω]
    (p q : FiniteProbabilityWeights Ω) {C : ℝ} (hC : 0 < C)
    (hdom : ∀ x, q.weight x ≤ C * p.weight x) :
    ∃ w : Ω → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ f : Ω → ℝ, q.mean f = C * p.mean (fun x => w x * f x) := by
  let w : Ω → ℝ := fun x => q.weight x / (C * p.weight x)
  have hw (x : Ω) : 0 ≤ w x ∧ w x ≤ 1 := by
    refine ⟨div_nonneg (q.nonneg x) (mul_nonneg hC.le (p.nonneg x)), ?_⟩
    by_cases hp : p.weight x = 0
    · simp [w, hp]
    · exact (div_le_one (mul_pos hC (lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)))).mpr
        (hdom x)
  refine ⟨w, hw, fun f => ?_⟩
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p.weight x = 0
  · have hq : q.weight x = 0 := le_antisymm (by simpa [hp] using hdom x) (q.nonneg x)
    simp [hp, hq]
  · dsimp only [w]
    field_simp

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_window_change_of_measure {X : Type*} [DecidableEq X]
    (S W : Finset X) (hWS : W ⊆ S) (p : FiniteProbabilityWeights S)
    {D : ℝ} (hD : 0 < D)
    (hlower : ∀ z : S, z.val ∈ W → 1 ≤ D * p.weight z) :
    ∃ w : S → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
      ∀ f : X → ℝ, (𝔼 z ∈ W, f z) =
        (D / W.card) * p.mean (fun z => w z * f z.val) := by
  let w : S → ℝ := fun z => if z.val ∈ W then 1 / (D * p.weight z) else 0
  have hw (z : S) : 0 ≤ w z ∧ w z ≤ 1 := by
    dsimp only [w]
    split_ifs with hz
    · have hpos : 0 < D * p.weight z := lt_of_lt_of_le zero_lt_one (hlower z hz)
      exact ⟨div_nonneg zero_le_one hpos.le, (div_le_one hpos).mpr (hlower z hz)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨w, hw, fun f => ?_⟩
  have hpoint (z : S) : D * (p.weight z * (w z * f z.val)) =
      if z.val ∈ W then f z.val else 0 := by
    by_cases hz : z.val ∈ W
    · have hp : p.weight z ≠ 0 := by
        intro h
        have hh := hlower z hz
        norm_num [h] at hh
      simp only [w, hz, ite_true]
      field_simp
    · simp [w, hz]
  have hsum : D * p.mean (fun z => w z * f z.val) = ∑ z ∈ W, f z := by
    unfold FiniteProbabilityWeights.mean
    rw [Finset.mul_sum]
    simp_rw [hpoint]
    rw [Finset.sum_coe_sort S (fun z => if z ∈ W then f z else 0)]
    calc
      _ = ∑ z ∈ W, if z ∈ W then f z else 0 :=
        (Finset.sum_subset hWS (fun z _ hz => by simp [hz])).symm
      _ = _ := Finset.sum_congr rfl (fun z hz => by simp [hz])
  rw [Finset.expect_eq_sum_div_card, ← hsum]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def smoothSourceFiniteWeights {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S) :
    FiniteProbabilityWeights (rectangularWeightIndices a S 1) where
  weight z := (shiftedSmoothProductPMF a S hS hZ z.val).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finset.sum_coe_sort (rectangularWeightIndices a S 1)
      (fun z => (shiftedSmoothProductPMF a S hS hZ z).toReal)]
    have h : (∑' z, (shiftedSmoothProductPMF a S hS hZ z).toReal) =
        ∑ z ∈ rectangularWeightIndices a S 1, (shiftedSmoothProductPMF a S hS hZ z).toReal :=
      (hasSum_sum_of_ne_finset_zero (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)).tsum_eq
    rw [← h]
    exact shiftedSmoothProductPMF_toReal_sum a S hS hZ

theorem smoothSourceFiniteWeights_mean {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    (f : (J → ℤ) → ℝ) :
    (smoothSourceFiniteWeights a S hS hZ).mean (fun z => f z.val) =
      ∑' z, (shiftedSmoothProductPMF a S hS hZ z).toReal * f z := by
  unfold FiniteProbabilityWeights.mean
  change (∑ z : rectangularWeightIndices a S 1,
    (shiftedSmoothProductPMF a S hS hZ z.val).toReal * f z.val) = _
  rw [Finset.sum_coe_sort (rectangularWeightIndices a S 1)
    (fun z => (shiftedSmoothProductPMF a S hS hZ z).toReal * f z)]
  exact (hasSum_sum_of_ne_finset_zero (fun z hz => by
    rw [shiftedSmoothProductPMF_toReal_zero_off a S hS hZ z hz, zero_mul])).tsum_eq.symm

theorem smoothSourceFiniteWeights_energy {K I : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hbase : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S (none, i))
    (t : K → ℤ) (T : Finset (I → ℤ)) (e : (I → ℤ) → ℝ) (he : ∀ y ∉ T, e y = 0)
    {E : ℝ} (henergy : (∑ y ∈ T, e y ^ 2) ≤ E * T.card) :
    (smoothSourceFiniteWeights a S hS hZ).mean (fun z => e (smoothAffineSample t z.val) ^ 2) ≤
      (∏ i, 2 / S (none, i)) * (E * T.card) := by
  rw [smoothSourceFiniteWeights_mean a S hS hZ (fun z => e (smoothAffineSample t z) ^ 2)]
  exact smoothAffineSample_energy_of_sum_bound a S hS hZ hbase t T e he henergy

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smooth_inner_mem_indices {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (z : I → ℤ) (hz : ∀ i, |(z i : ℝ) - a i| ≤ S i / 2) :
    z ∈ rectangularWeightIndices a S 1 := by
  classical
  by_contra hn
  have h := shiftedSmoothProductPMF_inner_mass a S hS hZ hscale z hz
  rw [shiftedSmoothProductPMF_toReal_zero_off a S hS hZ z hn, mul_zero] at h
  norm_num at h

theorem smooth_window_change_of_measure {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (W : Finset (I → ℤ)) (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - a i| ≤ S i / 2) :
    ∃ w : rectangularWeightIndices a S 1 → ℝ,
      (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
      ∀ f : (I → ℤ) → ℝ, (𝔼 z ∈ W, f z) =
        ((3 : ℝ) ^ Fintype.card I * (∏ i, S i) / W.card) *
          (smoothSourceFiniteWeights a S hS hZ).mean (fun z => w z * f z.val) := by
  classical
  have hsub : W ⊆ rectangularWeightIndices a S 1 :=
    fun z hz => smooth_inner_mem_indices a S hS hZ hscale z (hW z hz)
  have hD : 0 < ∏ i, 3 * S i :=
    Finset.prod_pos (fun i _ => mul_pos (by norm_num) (hS i))
  have h := finite_window_change_of_measure (rectangularWeightIndices a S 1) W hsub
    (smoothSourceFiniteWeights a S hS hZ) hD
    (fun z hz => shiftedSmoothProductPMF_inner_mass a S hS hZ hscale z.val (hW z.val hz))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h

theorem shiftedSmoothProductMass_pos_of_large_scales {I : Type*} [Fintype I]
    (a S : I → ℝ) (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i) :
    0 < shiftedSmoothProductMass a S := by
  rw [shiftedSmoothProductMass_eq_prod a S (fun i => smoothSamplingScale_pos (hscale i))]
  exact Finset.prod_pos (fun i _ => shiftedSmoothSampleSum_pos (a i) (hscale i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxPairDivisibility
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def integerBoxUniformWeights {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) :
    FiniteProbabilityWeights (∀ j, Finset.Ico (lo j) (hi j)) :=
  FiniteProbabilityWeights.pi (fun j => intervalUniformWeights (lo j) (hi j) (hlen j))

theorem integer_box_divisor_probability {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) (m : ℤ) (hm : 0 < m) (v : J → ℤ) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
        (fun y => ∀ j, m ∣ (y j : ℤ) - v j) ≤
      ∏ j, (1 / (m : ℝ) + 1 / ((hi j - lo j : ℤ) : ℝ)) := by
  rw [integerBoxUniformWeights, FiniteProbabilityWeights.eventProbability_pi
    (fun j => intervalUniformWeights (lo j) (hi j) (hlen j))
    (fun j (y : Finset.Ico (lo j) (hi j)) => m ∣ (y : ℤ) - v j)]
  apply Finset.prod_le_prod₀
  · intro j _
    exact FiniteProbabilityWeights.eventProbability_nonneg _ _
  · intro j _
    exact interval_divisor_probability (lo j) (hi j) m (v j) (hlen j) hm

theorem integer_box_pair_divisor_probability {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) (m : ℤ) (hm : 0 < m) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => ∀ j, m ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≤
      ∏ j, (1 / (m : ℝ) + 1 / ((hi j - lo j : ℤ) : ℝ)) := by
  unfold FiniteProbabilityWeights.eventProbability
  rw [FiniteProbabilityWeights.mean_prod]
  apply (FiniteProbabilityWeights.mean_mono _ ?_).trans_eq (FiniteProbabilityWeights.mean_const _ _)
  intro x
  exact integer_box_divisor_probability lo hi hlen m hm (fun j => (x j : ℤ))

theorem integer_box_pair_divisor_probability_of_lengths {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (m : ℤ) (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => ∀ j, m ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≤
      (1 / (m : ℝ) + 1 / L) ^ Fintype.card J := by
  apply (integer_box_pair_divisor_probability lo hi hlen m hm).trans
  calc
    _ ≤ ∏ _j : J, (1 / (m : ℝ) + 1 / L) := by
      apply Finset.prod_le_prod₀
      · intro j _
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hj : (0 : ℝ) < ((hi j - lo j : ℤ) : ℝ) := hL.trans_le (hside j)
        positivity
      · intro j _
        exact add_le_add le_rfl (one_div_le_one_div_of_le hL (hside j))
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateFiberPatch
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerIntervalCenter {I : Type*} (lo hi : I → ℤ) : I → ℝ :=
  fun i => ((lo i : ℝ) + hi i) / 2

noncomputable def integerIntervalWidth {I : Type*} (lo hi : I → ℤ) : I → ℝ :=
  fun i => ((hi i - lo i : ℤ) : ℝ)

theorem integerIntervalWidth_pos {I : Type*} (lo hi : I → ℤ)
    (hlen : ∀ i, lo i < hi i) (i : I) : 0 < integerIntervalWidth lo hi i := by
  unfold integerIntervalWidth
  exact_mod_cast sub_pos.mpr (hlen i)

theorem integer_interval_box_inner {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (z : I → ℤ)
    (hz : z ∈ Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i))) (i : I) :
    |(z i : ℝ) - integerIntervalCenter lo hi i| ≤ integerIntervalWidth lo hi i / 2 := by
  have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
  have hlo : (lo i : ℝ) ≤ z i := by exact_mod_cast h.1
  have hhi : (z i : ℝ) < hi i := by exact_mod_cast h.2
  simp only [integerIntervalCenter, integerIntervalWidth, Int.cast_sub]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem integer_interval_box_card {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) :
    ((Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i))).card : ℝ) =
      ∏ i, integerIntervalWidth lo hi i := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Ico]
  simp only [integerIntervalWidth]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hlen i).le)

theorem smooth_interval_box_change {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ integerIntervalWidth lo hi i)
    (hZ : 0 < shiftedSmoothProductMass (integerIntervalCenter lo hi) (integerIntervalWidth lo hi)) :
    ∃ w : rectangularWeightIndices (integerIntervalCenter lo hi) (integerIntervalWidth lo hi) 1 → ℝ,
      (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
      ∀ f : (I → ℤ) → ℝ,
        (𝔼 z ∈ Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)), f z) =
          (3 : ℝ) ^ Fintype.card I *
            (smoothSourceFiniteWeights (integerIntervalCenter lo hi) (integerIntervalWidth lo hi)
              (integerIntervalWidth_pos lo hi hlen) hZ).mean (fun z => w z * f z.val) := by
  have hp : (∏ i, integerIntervalWidth lo hi i) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => integerIntervalWidth_pos lo hi hlen i))
  obtain ⟨w, hw, he⟩ := smooth_window_change_of_measure (integerIntervalCenter lo hi)
    (integerIntervalWidth lo hi) (integerIntervalWidth_pos lo hi hlen) hZ hscale
    (Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)))
    (fun z hz i => integer_interval_box_inner lo hi z hz i)
  refine ⟨w, hw, fun f => ?_⟩
  have h := he f
  rw [integer_interval_box_card lo hi hlen, mul_div_cancel_right₀ _ hp] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteBoxPointsEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → Finset ℤ) : (∀ i, S i) ≃ Fintype.piFinset S where
  toFun x := ⟨fun i => (x i).val, Fintype.mem_piFinset.mpr (fun i => (x i).property)⟩
  invFun x i := ⟨x.val i, Fintype.mem_piFinset.mp x.property i⟩
  left_inv x := by funext i; rfl
  right_inv x := by apply Subtype.ext; rfl

theorem finiteBoxPoints_expect {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → Finset ℤ) (f : (I → ℤ) → ℝ) :
    (𝔼 x : Fintype.piFinset S, f x.val) = 𝔼 x : (∀ i, S i), f (fun i => (x i).val) :=
  (Fintype.expect_equiv (finiteBoxPointsEquiv S)
    (fun x => f (fun i => (x i).val)) (fun x => f x.val) (fun _ => rfl)).symm

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def coordinateFiberParameters (keep : I → Prop) (fixed : {i // ¬keep i} → ℤ)
    (i : I) : MvPolynomial {i // keep i} ℝ :=
  if hi : keep i then X ⟨i, hi⟩ else C (fixed ⟨i, hi⟩ : ℝ)

omit [Fintype I] [DecidableEq I] in
theorem coordinateFiberParameters_degree (keep : I → Prop) (fixed : {i // ¬keep i} → ℤ)
    (i : I) : coordinateFiberParameters keep fixed i ∈ weightedSupportLE (fun _ => 1) 1 := by
  by_cases hi : keep i
  · simp only [coordinateFiberParameters, dite_eq_left hi]
    exact weightedSupportLE_X _ _
  · simp only [coordinateFiberParameters, dite_eq_right hi]
    exact weightedSupportLE_C _ _ _

noncomputable def PolynomialPatch.coordinateFiber {s d : ℕ} (A : PolynomialPatch I s d)
    (keep : I → Prop) (fixed : {i // ¬keep i} → ℤ) : PolynomialPatch {i // keep i} s d :=
  A.reparam (coordinateFiberParameters keep fixed) (coordinateFiberParameters_degree keep fixed)

theorem PolynomialPatch.coordinateFiber_value {s d : ℕ} (A : PolynomialPatch I s d)
    (keep : I → Prop) (fixed : {i // ¬keep i} → ℤ) (x : {i // keep i} → ℤ) :
    (A.coordinateFiber keep fixed).value (fun i => (x i : ℝ)) =
      A.value (fun i => ((finiteSplitPoint keep x fixed i : ℤ) : ℝ)) := by
  let _ : Fintype I := inferInstance
  let _ : DecidableEq I := inferInstance
  rw [coordinateFiber, reparam_value]
  congr 1
  funext i
  by_cases hi : keep i <;> simp [coordinateFiberParameters, finiteSplitPoint, hi]

theorem finiteBoxPoints_expect_finset (S : I → Finset ℤ) (f : (I → ℤ) → ℝ) :
    (𝔼 x ∈ Fintype.piFinset S, f x) = 𝔼 x : (∀ i, S i), f (fun i => (x i).val) := by
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_coe_sort,
    Fintype.card_coe] using finiteBoxPoints_expect S f

theorem exists_integerBox_coordinate_fiber (N : I → ℕ) (hN : ∀ i, 0 < N i)
    (keep : I → Prop) (f : (I → ℤ) → ℝ) {a : ℝ}
    (hmean : a ≤ 𝔼 x ∈ integerBox N, f x) :
    ∃ fixed : {i // ¬keep i} → ℤ,
      (∀ i, 0 ≤ fixed i ∧ fixed i < N i) ∧
      a ≤ 𝔼 x ∈ integerBox (fun i : {i // keep i} => N i), f (finiteSplitPoint keep x fixed) := by
  let X := fun i => Finset.Ico (0 : ℤ) (N i)
  let e := Equiv.piEquivPiSubtypeProd keep (fun i => X i)
  have hn (i : I) : Nonempty (X i) :=
    ⟨⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hN i⟩⟩⟩
  let : ∀ i, Nonempty (X i) := hn
  have hsplit : (𝔼 x : (∀ i, X i), f (fun i => (x i).val)) =
      𝔼 v : (∀ i : {i // ¬keep i}, X i),
        𝔼 u : (∀ i : {i // keep i}, X i),
          f (finiteSplitPoint keep (fun i => (u i).val) (fun i => (v i).val)) := by
    calc
      _ = 𝔼 uv : (∀ i : {i // keep i}, X i) × (∀ i : {i // ¬keep i}, X i),
          f (finiteSplitPoint keep (fun i => (uv.1 i).val) (fun i => (uv.2 i).val)) := by
        apply Fintype.expect_equiv e
        intro x
        change f (fun i => (x i).val) =
          f (finiteSplitPoint keep (fun i => (x i.val).val) (fun i => (x i.val).val))
        exact congrArg f (finiteSplitPoint_restrict keep (fun i => (x i).val)).symm
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  have hfull : a ≤ 𝔼 x : (∀ i, X i), f (fun i => (x i).val) := by
    rw [← finiteBoxPoints_expect_finset X f]
    exact hmean
  rw [hsplit] at hfull
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hfull
  refine ⟨fun i => (v i).val, fun i => Finset.mem_Ico.mp (v i).property, ?_⟩
  rw [← finiteBoxPoints_expect_finset (fun i : {i // keep i} => X i)
    (fun x => f (finiteSplitPoint keep x (fun i => (v i).val)))] at hv
  exact hv

theorem PolynomialPatch.exists_coordinate_fiber_score {s d : ℕ} (A : PolynomialPatch I s d)
    (N : I → ℕ) (hN : ∀ i, 0 < N i) (keep : I → Prop)
    (score : (I → ℤ) → ℝ) {a : ℝ}
    (hmean : a ≤ 𝔼 x ∈ integerBox N, score x * A.value (fun i => (x i : ℝ))) :
    ∃ fixed : {i // ¬keep i} → ℤ,
      (∀ i, 0 ≤ fixed i ∧ fixed i < N i) ∧
      a ≤ 𝔼 x ∈ integerBox (fun i : {i // keep i} => N i),
        score (finiteSplitPoint keep x fixed) *
          (A.coordinateFiber keep fixed).value (fun i => (x i : ℝ)) := by
  obtain ⟨fixed, hfixed, hscore⟩ := exists_integerBox_coordinate_fiber N hN keep
    (fun x => score x * A.value (fun i => (x i : ℝ))) hmean
  exact ⟨fixed, hfixed, by simpa only [coordinateFiber_value] using hscore⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LargeDivisorPairProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem integer_box_pair_large_divisor_probability {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (B R : ℕ) (hB : 0 < B) (hdim : 2 ≤ Fintype.card J)
    {L : ℝ} (hL : 0 < L) (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => ∃ m ∈ Finset.Ioc B R, ∀ j, (m : ℤ) ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≤
      2 ^ (Fintype.card J - 1) *
        (1 / (B : ℝ) ^ (Fintype.card J - 1) + (R : ℝ) / L ^ Fintype.card J) := by
  let p := (integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)
  have hunion := p.eventProbability_union_bound
    (fun xy => ∃ m ∈ Finset.Ioc B R, ∀ j, (m : ℤ) ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ))
    (fun (m : Finset.Ioc B R) xy => ∀ j, (m.val : ℤ) ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ))
    (by intro xy h; obtain ⟨m, hm, hd⟩ := h; exact ⟨⟨m, hm⟩, hd⟩)
  have hsum : p.eventProbability
      (fun xy => ∃ m ∈ Finset.Ioc B R, ∀ j, (m : ℤ) ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≤
      ∑ m ∈ Finset.Ioc B R, (1 / (m : ℝ) + 1 / L) ^ Fintype.card J := by
    apply hunion.trans
    calc
      _ ≤ ∑ m : Finset.Ioc B R, (1 / (m.val : ℝ) + 1 / L) ^ Fintype.card J := by
        apply Finset.sum_le_sum
        intro m _
        have hm : 0 < m.val := hB.trans (Finset.mem_Ioc.mp m.property).1
        simpa only [p, Int.cast_natCast] using integer_box_pair_divisor_probability_of_lengths lo hi hlen
          (m.val : ℤ) (by exact_mod_cast hm) hL hside
      _ = _ := Finset.sum_coe_sort (Finset.Ioc B R)
        (fun m : ℕ => (1 / (m : ℝ) + 1 / L) ^ Fintype.card J)
  have htail := finite_divisor_error_tail (Finset.Ioc B R) hB hdim
    (fun m hm => (Finset.mem_Ioc.mp hm).1) hL
  have hcard : ((Finset.Ioc B R).card : ℝ) ≤ R := by
    exact_mod_cast (show (Finset.Ioc B R).card ≤ R by simp)
  apply hsum.trans (htail.trans _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcard (by positivity))

theorem nonzero_common_divisor_bounded {J : Type*} (z : J → ℤ) (hz : z ≠ 0)
    {R m : ℕ} (hR : ∀ j, (z j).natAbs ≤ R) (hdiv : ∀ j, (m : ℤ) ∣ z j) : m ≤ R := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have h := (Int.natAbs_le_of_dvd_ne_zero (hdiv j) hj).trans (hR j)
  simpa using h

theorem integer_box_pair_nonzero_large_divisor_probability {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (B R : ℕ) (hB : 0 < B) (hdim : 2 ≤ Fintype.card J)
    {L : ℝ} (hL : 0 < L) (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ))
    (hwidth : ∀ j, hi j - lo j ≤ (R : ℤ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => xy.1 ≠ xy.2 ∧
          ∃ m : ℕ, B < m ∧ ∀ j, (m : ℤ) ∣ (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≤
      2 ^ (Fintype.card J - 1) *
        (1 / (B : ℝ) ^ (Fintype.card J - 1) + (R : ℝ) / L ^ Fintype.card J) := by
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans
    (integer_box_pair_large_divisor_probability lo hi hlen B R hB hdim hL hside)
  intro xy hxy
  obtain ⟨hne, m, hm, hd⟩ := hxy
  have hz : (fun j => (xy.2 j : ℤ) - (xy.1 j : ℤ)) ≠ 0 := by
    intro he
    apply hne
    funext j
    apply Subtype.ext
    have hj := congrFun he j
    change (xy.2 j : ℤ) - (xy.1 j : ℤ) = 0 at hj
    omega
  have hR : ∀ j, ((xy.2 j : ℤ) - (xy.1 j : ℤ)).natAbs ≤ R := by
    intro j
    have hx := Finset.mem_Ico.mp (xy.1 j).property
    have hy := Finset.mem_Ico.mp (xy.2 j).property
    have hw := hwidth j
    have habs : |(xy.2 j : ℤ) - (xy.1 j : ℤ)| ≤ (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hc : (((xy.2 j : ℤ) - (xy.1 j : ℤ)).natAbs : ℤ) ≤ R := by
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast hc
  exact ⟨m, Finset.mem_Ioc.mpr ⟨hm, nonzero_common_divisor_bounded _ hz hR hd⟩, hd⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedSmoothSampledError
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem finite_mean_square_as_pair {T : Type*} [Fintype T]
    (q : FiniteProbabilityWeights T) (f : T → ℝ) :
    (q.mean f) ^ 2 = (q.prod q).mean (fun t => f t.1 * f t.2) := by
  rw [FiniteProbabilityWeights.mean_prod]
  simp only [q.mean_const_mul, q.mean_mul_const, pow_two]

theorem sampled_second_moment_identity {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights T) (e : Ω → T → ℝ) :
    p.mean (fun x => (q.mean (e x)) ^ 2) =
      (q.prod q).mean (fun t => p.mean (fun x => e x t.1 * e x t.2)) := by
  simp_rw [finite_mean_square_as_pair q]
  exact p.mean_comm (q.prod q) (fun x t => e x t.1 * e x t.2)

theorem finite_mean_bad_event_bound {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (Bad : X → Prop) (f : X → ℝ) {C epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hbad : ∀ x, Bad x → f x ≤ C)
    (hgood : ∀ x, ¬ Bad x → f x ≤ epsilon) :
    p.mean f ≤ C * p.eventProbability Bad + epsilon := by
  have hpoint (x : X) : f x ≤ C * (if Bad x then (1 : ℝ) else 0) + epsilon := by
    by_cases hx : Bad x
    · simp only [hx, ite_true, mul_one]
      linarith [hbad x hx]
    · simpa only [hx, ite_false, mul_zero, zero_add] using hgood x hx
  apply (p.mean_mono hpoint).trans_eq
  rw [p.mean_add, p.mean_const_mul, p.mean_const]
  rfl

theorem sampled_second_moment_bad_pairs {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights T) (e : Ω → T → ℝ)
    (Bad : T × T → Prop) {C epsilon beta : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (hmass : (q.prod q).eventProbability Bad ≤ beta)
    (hbad : ∀ t, Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ C)
    (hgood : ∀ t, ¬ Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ epsilon) :
    p.mean (fun x => (q.mean (e x)) ^ 2) ≤ C * beta + epsilon := by
  rw [sampled_second_moment_identity]
  have h := finite_mean_bad_event_bound (q.prod q) Bad
    (fun t => p.mean (fun x => e x t.1 * e x t.2)) hepsilon
    (fun t ht => (le_abs_self _).trans (hbad t ht))
    (fun t ht => (le_abs_self _).trans (hgood t ht))
  have hm := mul_le_mul_of_nonneg_left hmass hC
  linarith

theorem sampled_weighted_error_of_bad_pairs {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights T) (e : Ω → T → ℝ)
    (Bad : T × T → Prop) {C epsilon beta : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (hmass : (q.prod q).eventProbability Bad ≤ beta)
    (hbad : ∀ t, Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ C)
    (hgood : ∀ t, ¬ Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ epsilon)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    |p.mean (fun x => w x * q.mean (e x))| ≤ Real.sqrt (C * beta + epsilon) := by
  have he := sampled_second_moment_bad_pairs p q e Bad hC hepsilon hmass hbad hgood
  have hw2 : p.mean (fun x => w x ^ 2) ≤ 1 := by
    apply (p.mean_mono (g := fun _ => 1) ?_).trans_eq (p.mean_const 1)
    intro x
    have h := hw x
    nlinarith
  have he0 := p.mean_nonneg (fun x => sq_nonneg (q.mean (e x)))
  have hc := p.mean_mul_sq_le w (fun x => q.mean (e x))
  have hm := mul_le_mul_of_nonneg_right hw2 he0
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [hc, hm, he]

theorem sampled_pair_correlation_cap {Ω T : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (e : Ω → T → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ t, p.mean (fun x => e x t ^ 2) ≤ C) (t u : T) :
    |p.mean (fun x => e x t * e x u)| ≤ C := by
  apply abs_le_of_sq_le_sq _ hC
  calc
    _ ≤ p.mean (fun x => e x t ^ 2) * p.mean (fun x => e x u ^ 2) :=
      p.mean_mul_sq_le (fun x => e x t) (fun x => e x u)
    _ ≤ C * C := mul_le_mul (henergy t) (henergy u) (p.mean_nonneg (fun x => sq_nonneg _)) hC
    _ = C ^ 2 := by ring

theorem sampled_weighted_error_of_energy {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights T) (e : Ω → T → ℝ)
    (Bad : T × T → Prop) {C epsilon beta : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (henergy : ∀ t, p.mean (fun x => e x t ^ 2) ≤ C)
    (hmass : (q.prod q).eventProbability Bad ≤ beta)
    (hgood : ∀ t, ¬ Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ epsilon)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    |p.mean (fun x => w x * q.mean (e x))| ≤ Real.sqrt (C * beta + epsilon) :=
  sampled_weighted_error_of_bad_pairs p q e Bad hC hepsilon hmass
    (fun t _ => sampled_pair_correlation_cap p e hC henergy t.1 t.2) hgood w hw

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sampled_error_of_dominated_source {Ω P : Type*} [Fintype Ω] [Fintype P]
    (p q : FiniteProbabilityWeights Ω) (r : FiniteProbabilityWeights P)
    (e : Ω → P → ℝ) (Bad : P × P → Prop) {D C epsilon beta : ℝ}
    (hD : 0 < D) (hdom : ∀ x, q.weight x ≤ D * p.weight x)
    (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (henergy : ∀ t, p.mean (fun x => e x t ^ 2) ≤ C)
    (hmass : (r.prod r).eventProbability Bad ≤ beta)
    (hgood : ∀ t, ¬ Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ epsilon) :
    |q.mean (fun x => r.mean (e x))| ≤ D * Real.sqrt (C * beta + epsilon) := by
  obtain ⟨w, hw, he⟩ := p.exists_bounded_change_of_measure q hD hdom
  rw [he (fun x => r.mean (e x)), abs_mul, abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left
    (sampled_weighted_error_of_energy p r e Bad hC hepsilon henergy hmass hgood w hw) hD.le

theorem smooth_window_sampled_error {K I P : Type*}
    [Fintype K] [Fintype I] [Fintype P]
    (a S : Option K × I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (W : Finset (Option K × I → ℤ))
    (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - a i| ≤ S i / 2)
    (q : FiniteProbabilityWeights P) (t : P → K → ℤ)
    (T : Finset (I → ℤ)) (e : (I → ℤ) → ℝ) (he : ∀ y ∉ T, e y = 0)
    {E epsilon beta : ℝ} (hE : 0 ≤ E) (hepsilon : 0 ≤ epsilon)
    (henergy : (∑ y ∈ T, e y ^ 2) ≤ E * T.card)
    (Bad : P × P → Prop) (hmass : (q.prod q).eventProbability Bad ≤ beta)
    (hgood : ∀ u, ¬ Bad u →
      |(smoothSourceFiniteWeights a S hS hZ).mean (fun z =>
        e (smoothAffineSample (t u.1) z.val) * e (smoothAffineSample (t u.2) z.val))| ≤ epsilon) :
    |𝔼 z ∈ W, q.mean (fun u => e (smoothAffineSample (t u) z))| ≤
      ((3 : ℝ) ^ Fintype.card (Option K × I) * (∏ i, S i) / W.card) *
        Real.sqrt (((∏ i, 2 / S (none, i)) * (E * T.card)) * beta + epsilon) := by
  obtain ⟨w, hw, hchange⟩ := smooth_window_change_of_measure a S hS hZ hscale W hW
  have hC : 0 ≤ (∏ i, 2 / S (none, i)) * (E * T.card) := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => div_nonneg (by norm_num) (hS (none, i)).le)
    · exact mul_nonneg hE (Nat.cast_nonneg _)
  have hsample := sampled_weighted_error_of_energy (smoothSourceFiniteWeights a S hS hZ) q
    (fun z u => e (smoothAffineSample (t u) z.val)) Bad hC hepsilon
    (fun u => smoothSourceFiniteWeights_energy a S hS hZ (fun i => hscale (none, i))
      (t u) T e he henergy) hmass hgood w hw
  have hfactor : 0 ≤ (3 : ℝ) ^ Fintype.card (Option K × I) * (∏ i, S i) / W.card := by
    exact div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => (hS i).le)))
      (Nat.cast_nonneg _)
  rw [hchange (fun z => q.mean (fun u => e (smoothAffineSample (t u) z))), abs_mul,
    abs_of_nonneg hfactor]
  exact mul_le_mul_of_nonneg_left hsample hfactor

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sampled_weighted_error_of_dominated_source {Ω P : Type*} [Fintype Ω] [Fintype P]
    (p q : FiniteProbabilityWeights Ω) (r : FiniteProbabilityWeights P)
    (e : Ω → P → ℝ) (Bad : P × P → Prop) {D C epsilon beta : ℝ}
    (hD : 0 < D) (hdom : ∀ x, q.weight x ≤ D * p.weight x)
    (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (henergy : ∀ t, p.mean (fun x => e x t ^ 2) ≤ C)
    (hmass : (r.prod r).eventProbability Bad ≤ beta)
    (hgood : ∀ t, ¬ Bad t → |p.mean (fun x => e x t.1 * e x t.2)| ≤ epsilon)
    (v : Ω → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    |q.mean (fun x => v x * r.mean (e x))| ≤ D * Real.sqrt (C * beta + epsilon) := by
  obtain ⟨w, hw, he⟩ := p.exists_bounded_change_of_measure q hD hdom
  have hprod (x : Ω) : 0 ≤ w x * v x ∧ w x * v x ≤ 1 :=
    ⟨mul_nonneg (hw x).1 (hv x).1, (mul_le_mul (hw x).2 (hv x).2 (hv x).1 zero_le_one).trans_eq (one_mul 1)⟩
  have h := sampled_weighted_error_of_energy p r e Bad hC hepsilon henergy hmass hgood
    (fun x => w x * v x) hprod
  rw [he (fun x => v x * r.mean (e x)), abs_mul, abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h) hD.le

theorem smooth_window_weighted_sampled_error {K I P : Type*}
    [Fintype K] [Fintype I] [Fintype P]
    (a S : Option K × I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (W : Finset (Option K × I → ℤ))
    (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - a i| ≤ S i / 2)
    (q : FiniteProbabilityWeights P) (t : P → K → ℤ)
    (T : Finset (I → ℤ)) (e : (I → ℤ) → ℝ) (he : ∀ y ∉ T, e y = 0)
    {E epsilon beta : ℝ} (hE : 0 ≤ E) (hepsilon : 0 ≤ epsilon)
    (henergy : (∑ y ∈ T, e y ^ 2) ≤ E * T.card)
    (Bad : P × P → Prop) (hmass : (q.prod q).eventProbability Bad ≤ beta)
    (hgood : ∀ u, ¬ Bad u → |(smoothSourceFiniteWeights a S hS hZ).mean
      (fun z => e (smoothAffineSample (t u.1) z.val) * e (smoothAffineSample (t u.2) z.val))| ≤ epsilon)
    (v : (Option K × I → ℤ) → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    |𝔼 z ∈ W, v z * q.mean (fun u => e (smoothAffineSample (t u) z))| ≤
      ((3 : ℝ) ^ Fintype.card (Option K × I) * (∏ i, S i) / W.card) *
        Real.sqrt (((∏ i, 2 / S (none, i)) * (E * T.card)) * beta + epsilon) := by
  obtain ⟨w, hw, hchange⟩ := smooth_window_change_of_measure a S hS hZ hscale W hW
  have hC : 0 ≤ (∏ i, 2 / S (none, i)) * (E * T.card) := by
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => div_nonneg (by norm_num) (hS (none, i)).le))
      (mul_nonneg hE (Nat.cast_nonneg _))
  have hprod (z : rectangularWeightIndices a S 1) : 0 ≤ w z * v z.val ∧ w z * v z.val ≤ 1 :=
    ⟨mul_nonneg (hw z).1 (hv z.val).1,
      (mul_le_mul (hw z).2 (hv z.val).2 (hv z.val).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hsample := sampled_weighted_error_of_energy (smoothSourceFiniteWeights a S hS hZ) q
    (fun z u => e (smoothAffineSample (t u) z.val)) Bad hC hepsilon
    (fun u => smoothSourceFiniteWeights_energy a S hS hZ (fun i => hscale (none, i)) (t u) T e he henergy)
    hmass hgood (fun z => w z * v z.val) hprod
  have hfactor : 0 ≤ (3 : ℝ) ^ Fintype.card (Option K × I) * (∏ i, S i) / W.card := by
    exact div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => (hS i).le))) (Nat.cast_nonneg _)
  rw [hchange (fun z => v z * q.mean (fun u => e (smoothAffineSample (t u) z))), abs_mul, abs_of_nonneg hfactor]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hsample) hfactor

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalForecastGridTail
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def rationalOutputDensity {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    (b : J → ZMod N) : ℝ :=
  Fintype.card (J → ZMod N) * finiteImageMass p (fun x j => (Y x j : ZMod N)) b

theorem rationalOutputDensity_nonneg {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    (b : J → ZMod N) : 0 ≤ rationalOutputDensity p Y N b := by
  unfold rationalOutputDensity finiteImageMass
  exact mul_nonneg (Nat.cast_nonneg _) (p.mean_nonneg (fun _ => by split_ifs <;> norm_num))

theorem rationalOutputDensity_test {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    (test : (J → ZMod N) → ℂ) :
    (𝔼 b, (rationalOutputDensity p Y N b : ℂ) * test b) =
      p.complexMean (fun x => test (fun j => (Y x j : ZMod N))) := by
  let F := fun x j => (Y x j : ZMod N)
  have hmass (b) : finiteImageMass p F b = (p.fiberLaw F).weight b := by
    unfold finiteImageMass FiniteProbabilityWeights.fiberLaw FiniteProbabilityWeights.fiberMean
    congr 1
    funext x
    split_ifs <;> rfl
  have hcard : (Fintype.card (J → ZMod N) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [rationalOutputDensity, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hcard]
  change (∑ b, (finiteImageMass p F b : ℂ) * test b) = _
  simp_rw [hmass]
  exact p.fiberLaw_complexMean F test

theorem rationalOutputDensity_divisor_test {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ)
    {q N : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    (test : (J → ZMod q) → ℂ) :
    (𝔼 b : J → ZMod N, (rationalOutputDensity p Y N b : ℂ) *
      test (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      p.complexMean (fun x => test (fun j => (Y x j : ZMod q))) := by
  simpa only [map_intCast] using rationalOutputDensity_test p Y N
    (fun b => test (fun j => ZMod.castHom hq (ZMod q) (b j)))

theorem rationalOutputDensity_fourier {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    (b : J → ZMod N) :
    (rationalOutputDensity p Y N b : ℂ) =
      ∑ χ : AddChar (J → ZMod N) ℂ,
        finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ * star (χ b) := by
  simpa only [rationalOutputDensity, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (finiteImageFourier_inversion p (fun x j => (Y x j : ZMod N)) b).symm

noncomputable def rationalInactiveForecast {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (z : Z) (b : J → ZMod N) : ℝ :=
  gridVolume * inactive.fiberMean gridPoint z (fun i => rationalOutputDensity (active i) (Y i) N b)

theorem rationalInactiveForecast_nonneg {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : 0 ≤ gridVolume) (z : Z) (b : J → ZMod N) :
    0 ≤ rationalInactiveForecast inactive active gridPoint Y N gridVolume z b :=
  mul_nonneg hV (inactive.fiberMean_nonneg gridPoint z _
    (fun i => rationalOutputDensity_nonneg (active i) (Y i) N b))

theorem rationalInactiveForecast_divisor_test {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype Z] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ)
    {q N : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑ z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
        test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => (active i).complexMean
        (fun a => test (gridPoint i) (fun j => (Y i a j : ZMod q)))) := by
  simp only [rationalInactiveForecast, mul_div_cancel_left₀ _ hV]
  rw [← Finset.expect_sum_comm]
  have hswap (b : J → ZMod N) :
      (∑ z, (inactive.fiberMean gridPoint z (fun i => rationalOutputDensity (active i) (Y i) N b) : ℂ) *
        test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => (rationalOutputDensity (active i) (Y i) N b : ℂ) *
        test (gridPoint i) (fun j => ZMod.castHom hq (ZMod q) (b j))) :=
    (inactive.complexMean_fiber_factor gridPoint _ _).symm
  simp_rw [hswap]
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  apply Finset.sum_congr rfl
  intro i _
  rw [rationalOutputDensity_divisor_test (active i) (Y i) hq]
  rfl

theorem rationalOutputDensity_complexMean_one {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N] :
    (𝔼 b : J → ZMod N, (rationalOutputDensity p Y N b : ℂ)) = 1 := by
  simpa only [mul_one, FiniteProbabilityWeights.complexMean_const] using
    rationalOutputDensity_test p Y N (fun _ => 1)

theorem rationalInactiveForecast_complexMass_one {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype Z] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) :
    (∑ z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
        gridVolume : ℝ) : ℂ)) = 1 := by
  simpa only [mul_one, FiniteProbabilityWeights.complexMean_const] using
    rationalInactiveForecast_divisor_test inactive active gridPoint Y (dvd_refl N) hV (fun _ _ => 1)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem rationalOutputDensity_le_modulus_pow
    {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (law : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    (b : J → ZMod N) :
    rationalOutputDensity law Y N b ≤ (N : ℝ) ^ Fintype.card J := by
  have hmass : finiteImageMass law (fun x j => (Y x j : ZMod N)) b ≤ 1 := by
    unfold finiteImageMass
    calc
      _ ≤ law.mean (fun _ => 1) := law.mean_mono (fun _ => by split_ifs <;> norm_num)
      _ = 1 := law.mean_const 1
  unfold rationalOutputDensity
  calc
    _ ≤ (Fintype.card (J → ZMod N) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
    _ = _ := by simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, mul_one]

theorem rationalInactiveForecast_le_grid_mass_modulus_pow
    {I A Z J : Type*} [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {volume : ℝ} (hV : 0 ≤ volume) (z : Z) (b : J → ZMod N) :
    rationalInactiveForecast inactive active gridPoint Y N volume z b ≤
      volume * inactive.fiberMean gridPoint z (fun _ => 1) *
        (N : ℝ) ^ Fintype.card J := by
  unfold rationalInactiveForecast FiniteProbabilityWeights.fiberMean
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV
  unfold FiniteProbabilityWeights.mean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : gridPoint i = z
  · simp only [hi, ite_true, mul_one]
    exact mul_le_mul_of_nonneg_left
      (rationalOutputDensity_le_modulus_pow (active i) (Y i) N b) (inactive.nonneg i)
  · simp only [hi, ite_false, mul_zero, zero_mul, le_refl]

theorem rationalInactiveForecast_le_exp_of_grid_modulus
    {I A Z J : Type*} [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {volume Pgrid Pmod : ℝ} (hV : 0 ≤ volume)
    (hgrid : ∀ z, volume * inactive.fiberMean gridPoint z (fun _ => 1) ≤ Real.exp Pgrid)
    (hN : (N : ℝ) ≤ Real.exp Pmod) (z : Z) (b : J → ZMod N) :
    rationalInactiveForecast inactive active gridPoint Y N volume z b ≤
      Real.exp (Pgrid + (Fintype.card J : ℝ) * Pmod) := by
  calc
    _ ≤ volume * inactive.fiberMean gridPoint z (fun _ => 1) *
        (N : ℝ) ^ Fintype.card J :=
      rationalInactiveForecast_le_grid_mass_modulus_pow inactive active gridPoint Y N hV z b
    _ ≤ Real.exp Pgrid * (Real.exp Pmod) ^ Fintype.card J :=
      mul_le_mul (hgrid z) (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _)
        (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]

def integerResidueTuple (N : ℕ) : (J → ℤ) →+ (J → ZMod N) where
  toFun x j := (x j : ZMod N)
  map_zero' := by ext j; simp
  map_add' := by intro x y; ext j; simp

omit [Fintype J] [DecidableEq J] in
theorem integerResidueTuple_surjective (N : ℕ) :
    Function.Surjective (integerResidueTuple (J := J) N) := by
  intro y
  choose x hx using fun j => ZMod.intCast_surjective (y j)
  exact ⟨x, funext hx⟩

theorem rationalOutputDensity_order_bounds
    (p : FiniteProbabilityWeights Ω) (Y : Ω → J → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card J + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (J → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (T : ℕ) (hT : 0 < T) :
    let S := Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T)
    (∀ b, rationalOutputDensity p Y N b ≤ 1 + C) ∧
    S.card ≤ T ^ (Fintype.card J + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖) ≤
      (T : ℝ) ^ (Fintype.card J + 1) ∧
    ∀ b, ‖(rationalOutputDensity p Y N b : ℂ) -
      ∑ χ ∈ S, finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ * star (χ b)‖
        ≤ C / T := by
  have hd := finiteCharacter_integer_decay_of_rpow (I := J) hC hP _ hdecay
  let π := integerResidueTuple (J := J) N
  have hπ : Function.Surjective π := integerResidueTuple_surjective N
  refine ⟨fun b => finiteImage_density_bound_of_order_decay π hπ p _ hC hd b,
    finiteCharacter_boundedOrder_card_le π hπ T,
    finiteImage_boundedOrder_coefficient_mass π hπ p _ T, ?_⟩
  intro b
  simpa only [rationalOutputDensity, Complex.ofReal_mul, Complex.ofReal_natCast] using
    finiteImage_density_order_truncation π hπ p _ hC hd T hT b

theorem rationalInactiveForecast_cap {I A Z : Type*} [Fintype I] [Fintype A]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume C P : ℝ} (hV : 0 ≤ gridVolume) (hC : 0 ≤ C)
    (hP : ((Fintype.card J + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (J → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (z : Z) (b : J → ZMod N) :
    rationalInactiveForecast inactive active gridPoint Y N gridVolume z b ≤
      gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (1 + C) := by
  have hcap (i) := (rationalOutputDensity_order_bounds (active i) (Y i) N hC hP
    (hdecay i) 1 zero_lt_one).1 b
  unfold rationalInactiveForecast FiniteProbabilityWeights.fiberMean
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV
  unfold FiniteProbabilityWeights.mean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : gridPoint i = z
  · simp only [hi, ite_true, mul_one]
    exact mul_le_mul_of_nonneg_left (hcap i) (inactive.nonneg i)
  · simp only [hi, ite_false, mul_zero, zero_mul, le_refl]

theorem rationalInactiveForecast_order_truncation {I A Z : Type*} [Fintype I] [Fintype A]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume C P : ℝ} (hV : 0 ≤ gridVolume) (hC : 0 ≤ C)
    (hP : ((Fintype.card J + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (J → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (T : ℕ) (hT : 0 < T) (z : Z) (b : J → ZMod N) :
    let S := Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T)
    ‖(rationalInactiveForecast inactive active gridPoint Y N gridVolume z b : ℂ) -
      (gridVolume : ℂ) * inactive.complexMean (fun i => if gridPoint i = z then
        ∑ χ ∈ S, finiteImageCharacteristic (active i)
          (fun x j => (Y i x j : ZMod N)) χ * star (χ b) else 0)‖ ≤
      gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (C / T) := by
  let S := Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T)
  let trunc (i : I) : ℂ := ∑ χ ∈ S, finiteImageCharacteristic (active i)
    (fun x j => (Y i x j : ZMod N)) χ * star (χ b)
  have heq : (rationalInactiveForecast inactive active gridPoint Y N gridVolume z b : ℂ) =
      (gridVolume : ℂ) * inactive.complexMean (fun i => if gridPoint i = z then
        (rationalOutputDensity (active i) (Y i) N b : ℂ) else 0) := by
    unfold rationalInactiveForecast FiniteProbabilityWeights.fiberMean
    rw [Complex.ofReal_mul, ← inactive.complexMean_ofReal]
    congr 2
    funext i
    split_ifs <;> rfl
  change ‖_ - (gridVolume : ℂ) * inactive.complexMean
    (fun i => if gridPoint i = z then trunc i else 0)‖ ≤ _
  rw [heq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hV, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV
  calc
    _ ≤ inactive.mean (fun i => if gridPoint i = z then C / T else 0) := by
      apply inactive.norm_complexMean_sub_le
      intro i _
      by_cases hi : gridPoint i = z
      · simp only [hi, ite_true]
        exact (rationalOutputDensity_order_bounds (active i) (Y i) N hC hP
          (hdecay i) T hT).2.2.2 b
      · simp only [hi, ite_false, sub_self, norm_zero, le_refl]
    _ = _ := by
      unfold FiniteProbabilityWeights.fiberMean FiniteProbabilityWeights.mean
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : gridPoint i = z <;> simp [hi]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {Ω Aux J V : Type*} [Fintype Ω] [Fintype Aux] [Fintype J] [Fintype V]
variable (p : FiniteProbabilityWeights Ω) (Y : Ω → (Aux ⊕ J) → ℤ)
variable {N : ℕ} [NeZero N] (qW : ℕ) (hW : qW ∣ N)
variable (aux : Aux → ZMod N)
variable (g : ((V → ℝ) × (J → ℝ)) → ℝ)
variable (φ : (J → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
variable (hg : Continuous g) (hφ : ∀ b, Continuous (φ b))
variable (R : ℝ) (hsupport : ∀ x, R < ‖x‖ → g x = 0)

local notation "Domain" => (V → ℝ) × (J → ℝ)
local notation "rout" => rationalOutputDensity p Y N

include hg hφ hsupport

theorem rationalOutput_gridTest_integrable (b : J → ZMod qW) :
    Integrable (fun x : Domain => (g x : ℂ) * φ b x)
      ((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  apply ((Complex.continuous_ofReal.comp hg).mul (hφ b)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Domain) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hn
  apply hx
  change (g x : ℂ) * φ b x = 0
  rw [hsupport x hn, Complex.ofReal_zero, zero_mul]

include hW in
theorem rationalOutput_partial_grid_integrable
    (center T : J → ℝ) (hT : ∀ j, 0 < T j) :
    Integrable (fun c : V → ℝ =>
      (∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        (rout (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ)) := by
  let fN := fun (b : J → ZMod N) (x : Domain) =>
    (g x : ℂ) * (rout (Sum.elim aux b) : ℂ) * φ (zmodPiReduction hW b) x
  have hfN (b : J → ZMod N) : Continuous (fN b) :=
    ((Complex.continuous_ofReal.comp hg).mul continuous_const).mul (hφ _)
  have hsN (b : J → ZMod N) (x : Domain) (hx : R < ‖x‖) : fN b x = 0 := by
    simp only [fN, hsupport x hx, Complex.ofReal_zero, zero_mul]
  have hred (k : J → ℤ) :
      zmodPiReduction hW (fun j => (k j : ZMod N)) =
        (fun j => (k j : ZMod qW)) := by
    funext j
    exact map_intCast (ZMod.castHom hW (ZMod qW)) (k j)
  simpa only [fN, hred] using translatedPartialPeriodicIntegerGrid_integrable
    N fN hfN center T hT R hsN

theorem rationalOutput_partial_reference_integrable :
    Integrable (fun c : V → ℝ => 𝔼 b : J → ZMod N,
      (rout (Sum.elim aux b) : ℂ) *
        ∫ x, (g (c, x) : ℂ) * φ (zmodPiReduction hW b) (c, x)) := by
  simp only [Finset.expect_eq_sum_div_card]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro b _
  exact (rationalOutput_gridTest_integrable qW g φ hg hφ R hsupport
    (zmodPiReduction hW b)).integral_prod_left.const_mul _

theorem rationalOutput_partial_reference_integral :
    (∫ c : V → ℝ, 𝔼 b : J → ZMod N,
      (rout (Sum.elim aux b) : ℂ) *
        ∫ x, (g (c, x) : ℂ) * φ (zmodPiReduction hW b) (c, x)) =
      𝔼 b : J → ZMod N, (rout (Sum.elim aux b) : ℂ) *
        ∫ x : Domain, (g x : ℂ) * φ (zmodPiReduction hW b) x
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  have hi (b : J → ZMod N) := rationalOutput_gridTest_integrable qW g φ hg hφ R hsupport
    (zmodPiReduction hW b)
  simp only [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _
    (fun b _ => (hi b).integral_prod_left.const_mul (rout (Sum.elim aux b) : ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, ← integral_prod _ (hi b)]

theorem rationalOutput_partial_grid_sub_reference_integral
    (center T : J → ℝ) (hT : ∀ j, 0 < T j) :
    (∫ c : V → ℝ,
      ((∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        (rout (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      𝔼 b : J → ZMod N, (rout (Sum.elim aux b) : ℂ) *
        ∫ x, (g (c, x) : ℂ) * φ (zmodPiReduction hW b) (c, x))) =
      (∫ c : V → ℝ,
        (∑' k : J → ℤ,
          (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
          (rout (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
          φ (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
          ((∏ j, T j : ℝ) : ℂ)) -
      𝔼 b : J → ZMod N, (rout (Sum.elim aux b) : ℂ) *
        ∫ x : Domain, (g x : ℂ) * φ (zmodPiReduction hW b) x
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  rw [integral_sub
    (rationalOutput_partial_grid_integrable p Y qW hW aux g φ hg hφ R hsupport center T hT)
    (rationalOutput_partial_reference_integrable p Y qW hW aux g φ hg hφ R hsupport),
    rationalOutput_partial_reference_integral p Y qW hW aux g φ hg hφ R hsupport]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem rationalInactiveForecast_order_truncation_separated
    {I A J Z : Type*} [Fintype I] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq Z]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume C P : ℝ} (hV : 0 ≤ gridVolume) (hC : 0 ≤ C)
    (hP : ((Fintype.card J + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (J → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (T : ℕ) (hT : 0 < T) (z : Z) (b : J → ZMod N) :
    let S := Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T)
    ‖(rationalInactiveForecast inactive active gridPoint Y N gridVolume z b : ℂ) -
      ∑ χ : S, (gridVolume : ℂ) * inactive.complexMean (fun i =>
        finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ.val *
          (if gridPoint i = z then (1 : ℂ) else 0)) * star (χ.val b)‖ ≤
      gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (C / T) := by
  intro S
  have h := rationalInactiveForecast_order_truncation inactive active gridPoint Y N hV hC hP
    hdecay T hT z b
  dsimp only at h
  have hi (i : I) :
      (if gridPoint i = z then
        ∑ χ ∈ S, finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ *
          star (χ b) else 0) =
      ∑ χ : S, (finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ.val *
        (if gridPoint i = z then (1 : ℂ) else 0)) * star (χ.val b) := by
    by_cases hz : gridPoint i = z
    · simp only [hz, ite_true, mul_one]
      exact Finset.sum_subtype S (fun _ => Iff.rfl) _
    · simp only [hz, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
  have hsep : (gridVolume : ℂ) * inactive.complexMean (fun i => if gridPoint i = z then
      ∑ χ ∈ S, finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ *
        star (χ b) else 0) =
      ∑ χ : S, (gridVolume : ℂ) * inactive.complexMean (fun i =>
        finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ.val *
          (if gridPoint i = z then (1 : ℂ) else 0)) * star (χ.val b) := by
    simp_rw [hi]
    unfold FiniteProbabilityWeights.complexMean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hsep]
  convert h using 1
  congr 4
  funext i
  split_ifs <;> rfl

theorem rationalInactiveForecast_retained_approximation
    {I A J Z : Type*} [Fintype I] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq Z]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume C P err : ℝ} (hV : 0 ≤ gridVolume) (hC : 0 ≤ C)
    (hP : ((Fintype.card J + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (J → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (T : ℕ) (hT : 0 < T) (z : Z) (b : J → ZMod N) (model : ℂ)
    (hret :
      ‖(∑ χ : Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T),
        (gridVolume : ℂ) * inactive.complexMean (fun i =>
          finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ.val *
          (if gridPoint i = z then (1 : ℂ) else 0)) * star (χ.val b)) - model‖ ≤ err) :
      ‖(rationalInactiveForecast inactive active gridPoint Y N gridVolume z b : ℂ) - model‖ ≤
        gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (C / T) + err := by
  have htail := rationalInactiveForecast_order_truncation_separated inactive active gridPoint Y N
    hV hC hP hdecay T hT z b
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htail hret)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem compactGrid_summable {J : Type*} [Fintype J]
    (g : (J → ℝ) → ℝ) (center scale : J → ℝ) (hscale : ∀ j, 0 < scale j)
    (R : ℝ) (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    Summable (fun k : J → ℤ => g (fun j => ((k j : ℝ) - center j) / scale j)) := by
  have h := rectangularWeight_summable g center scale hscale hsupport
  unfold rectangularWeight rectangularLatticePoint at h
  simpa only [Pi.zero_apply, sub_zero] using h

theorem compactGrid_weighted_summable {J : Type*} [Fintype J]
    (g : (J → ℝ) → ℝ) (center scale : J → ℝ) (hscale : ∀ j, 0 < scale j)
    (R : ℝ) (hsupport : ∀ x, R < ‖x‖ → g x = 0) (mask : (J → ℤ) → ℂ) :
    Summable (fun k : J → ℤ => (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) * mask k) := by
  apply (hasSum_sum_of_ne_finset_zero (s := rectangularWeightIndices center scale R) ?_).summable
  intro k hk
  have h := rectangularWeight_zero_off_indices g center scale hscale hsupport k hk
  unfold rectangularWeight rectangularLatticePoint at h
  rw [h, Complex.ofReal_zero, zero_mul]

variable {Ω O : Type*} [Fintype Ω] [Fintype O] [DecidableEq O]

noncomputable def rationalOutputOrderTail
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    (T : ℕ) (b : O → ZMod N) : ℂ :=
  (rationalOutputDensity p Y N b : ℂ) -
    ∑ χ ∈ Finset.univ.filter (fun χ : AddChar (O → ZMod N) ℂ => orderOf χ ≤ T),
      finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ * star (χ b)

theorem rationalOutputOrderTail_norm_le
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T) (b : O → ZMod N) :
    ‖rationalOutputOrderTail p Y N T b‖ ≤ C / T :=
  (rationalOutputDensity_order_bounds p Y N hC hP hdecay T hT).2.2.2 b

theorem rationalOutputOrderTail_weighted_norm_le
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (b : O → ZMod N) (w : ℝ) (hw : 0 ≤ w) (φ : ℂ) (hφ : ‖φ‖ ≤ 1) :
    ‖(w : ℂ) * rationalOutputOrderTail p Y N T b * φ‖ ≤ (C / T) * w := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  calc
    _ ≤ w * ‖rationalOutputOrderTail p Y N T b‖ * 1 :=
      mul_le_mul_of_nonneg_left hφ (mul_nonneg hw (norm_nonneg _))
    _ ≤ w * (C / T) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left
        (rationalOutputOrderTail_norm_le p Y N hC hP hdecay T hT b) hw
    _ = _ := mul_comm _ _

theorem rationalOutputOrderTail_weighted_tsum_le {K : Type*}
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hws : Summable w)
    (b : K → O → ZMod N) (φ : K → ℂ) (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    ‖∑' k, (w k : ℂ) * rationalOutputOrderTail p Y N T (b k) * φ k‖ ≤
      (C / T) * ∑' k, w k := by
  exact tsum_of_norm_bounded (hws.hasSum.mul_left (C / T)) (fun k =>
    rationalOutputOrderTail_weighted_norm_le p Y N hC hP hdecay T hT
      (b k) (w k) (hw k) (φ k) (hφ k))

theorem rationalOutputOrderTail_grid_le {J : Type*} [Fintype J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (g : (J → ℝ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (center scale : J → ℝ) (hscale : ∀ j, 0 < scale j) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (b : (J → ℤ) → O → ZMod N) (φ : (J → ℤ) → ℂ)
    (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    ‖∑' k : J → ℤ, (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      rationalOutputOrderTail p Y N T (b k) * φ k‖ / (∏ j, scale j) ≤
      (C / T) * ((∑' k : J → ℤ, g (fun j => ((k j : ℝ) - center j) / scale j)) /
        (∏ j, scale j)) := by
  have hs := compactGrid_summable g center scale hscale R hsupport
  have h := rationalOutputOrderTail_weighted_tsum_le p Y N hC hP hdecay T hT
    (fun k : J → ℤ => g (fun j => ((k j : ℝ) - center j) / scale j)) (fun k => hg _) hs b φ hφ
  have hd : 0 < ∏ j, scale j := Finset.prod_pos (fun j _ => hscale j)
  exact (div_le_div_of_nonneg_right h hd.le).trans_eq (by ring)

theorem rationalOutputOrderTail_integral_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (hgi : Integrable g μ)
    (b : X → O → ZMod N) (φ : X → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x, (g x : ℂ) * rationalOutputOrderTail p Y N T (b x) * φ x ∂μ‖ ≤
      (C / T) * ∫ x, g x ∂μ := by
  calc
    _ ≤ ∫ x, (C / T) * g x ∂μ :=
      norm_integral_le_of_norm_le (hgi.const_mul (C / T))
        (Filter.Eventually.of_forall (fun x =>
          rationalOutputOrderTail_weighted_norm_le p Y N hC hP hdecay T hT
            (b x) (g x) (hg x) (φ x) (hφ x)))
    _ = _ := integral_const_mul _ _

theorem rationalOutputOrderTail_normalized_grid_le {J : Type*} [Fintype J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (g : (J → ℝ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (center scale : J → ℝ) (hscale : ∀ j, 0 < scale j) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (b : (J → ℤ) → O → ZMod N) (φ : (J → ℤ) → ℂ)
    (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    ‖(∑' k : J → ℤ, (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      rationalOutputOrderTail p Y N T (b k) * φ k) / ((∏ j, scale j : ℝ) : ℂ)‖ ≤
      (C / T) * ((∑' k : J → ℤ, g (fun j => ((k j : ℝ) - center j) / scale j)) /
        (∏ j, scale j)) := by
  have hd : 0 < ∏ j, scale j := Finset.prod_pos (fun j _ => hscale j)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
  exact rationalOutputOrderTail_grid_le p Y N hC hP hdecay T hT
    g hg center scale hscale R hsupport b φ hφ

theorem rationalOutputOrderTail_mean_integral_le
    {X K : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
    (μ : Measure X)
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    {C P : ℝ} (hC : 0 ≤ C) (hP : ((Fintype.card O + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar (O → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P)) (T : ℕ) (hT : 0 < T)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (hgi : Integrable g μ)
    (b : K → O → ZMod N) (φ : K → X → ℂ) (hφ : ∀ k x, ‖φ k x‖ ≤ 1) :
    ‖𝔼 k : K, rationalOutputOrderTail p Y N T (b k) *
      ∫ x, (g x : ℂ) * φ k x ∂μ‖ ≤ (C / T) * ∫ x, g x ∂μ := by
  have hnorm (k : K) : ‖∫ x, (g x : ℂ) * φ k x ∂μ‖ ≤ ∫ x, g x ∂μ := by
    apply norm_integral_le_of_norm_le hgi
    filter_upwards [] with x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg x)]
    exact (mul_le_mul_of_nonneg_left (hφ k x) (hg x)).trans_eq (mul_one _)
  have hpoint (k : K) :
      ‖rationalOutputOrderTail p Y N T (b k) * ∫ x, (g x : ℂ) * φ k x ∂μ‖ ≤
        (C / T) * ∫ x, g x ∂μ := by
    rw [norm_mul]
    exact mul_le_mul (rationalOutputOrderTail_norm_le p Y N hC hP hdecay T hT (b k))
      (hnorm k) (norm_nonneg _) (div_nonneg hC (Nat.cast_nonneg _))
  let law := FiniteProbabilityWeights.uniform K
  have h := (law.norm_complexMean_le_mean_norm _).trans (law.mean_mono hpoint)
  simpa only [law, FiniteProbabilityWeights.uniform_complexMean,
    FiniteProbabilityWeights.mean_const] using h

theorem rationalOutputOrderTail_grid_difference {J : Type*} [Fintype J]
    (p : FiniteProbabilityWeights Ω) (Y : Ω → O → ℤ) (N : ℕ) [NeZero N]
    (T : ℕ) (g : (J → ℝ) → ℝ) (center scale : J → ℝ)
    (hscale : ∀ j, 0 < scale j) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (b : (J → ℤ) → O → ZMod N) (φ : (J → ℤ) → ℂ) :
    let S := Finset.univ.filter (fun χ : AddChar (O → ZMod N) ℂ => orderOf χ ≤ T)
    (∑' k : J → ℤ, (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      rationalOutputOrderTail p Y N T (b k) * φ k) / ((∏ j, scale j : ℝ) : ℂ) =
    (∑' k : J → ℤ, (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      (rationalOutputDensity p Y N (b k) : ℂ) * φ k) / ((∏ j, scale j : ℝ) : ℂ) -
    (∑' k : J → ℤ, (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      (∑ χ ∈ S, finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ *
        star (χ (b k))) * φ k) / ((∏ j, scale j : ℝ) : ℂ) := by
  intro S
  let full := fun k : J → ℤ => (rationalOutputDensity p Y N (b k) : ℂ)
  let trunc := fun k : J → ℤ => ∑ χ ∈ S,
    finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ * star (χ (b k))
  have hfull : Summable (fun k : J → ℤ =>
      (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) * full k * φ k) := by
    simpa only [mul_assoc] using compactGrid_weighted_summable
      g center scale hscale R hsupport (fun k => full k * φ k)
  have htrunc : Summable (fun k : J → ℤ =>
      (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) * trunc k * φ k) := by
    simpa only [mul_assoc] using compactGrid_weighted_summable
      g center scale hscale R hsupport (fun k => trunc k * φ k)
  rw [← sub_div, ← hfull.tsum_sub htrunc]
  congr 1
  apply tsum_congr
  intro k
  change _ * (full k - trunc k) * φ k = _
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InactiveShortLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

theorem profileWidthFactor_le {I : Type*} [Fintype I] (w : I → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, δ ≤ w i) :
    profileWidthFactor w ≤ δ⁻¹ ^ Fintype.card I := by
  calc
    _ ≤ ∏ _i : I, δ⁻¹ := Finset.prod_le_prod₀
      (fun i _ => inv_nonneg.mpr (hδ.le.trans (hw i))) (fun i _ => inv_anti₀ hδ (hw i))
    _ = _ := by simp

theorem normalizedCoefficientCoordinates_lipschitz {I : Type*} [Fintype I]
    (c w : I → ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (hw : ∀ i, (δ : ℝ) ≤ w i) :
    LipschitzWith δ⁻¹ (fun x : I → ℝ => fun i => (x i - c i) / w i) := by
  have hδr : (0 : ℝ) < δ := hδ
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(x i-c i)/w i - (y i-c i)/w i‖ ≤ _
  rw [Real.norm_eq_abs, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (hδr.trans_le (hw i))]
  calc
    _ ≤ ‖x-y‖ / w i := div_le_div_of_nonneg_right
      (norm_le_pi_norm (x-y) i) (hδr.le.trans (hw i))
    _ ≤ ‖x-y‖ / (δ : ℝ) := div_le_div_of_nonneg_left (norm_nonneg _) hδr (hw i)
    _ = _ := by simp only [NNReal.coe_inv, dist_eq_norm, div_eq_mul_inv]; ring

noncomputable def affineProductProfileLip (I : Type*) [Fintype I] (δ : ℝ≥0) : ℝ≥0 :=
  Fintype.card I * probabilityProfileLipschitz * δ⁻¹ ^ (Fintype.card I + 1)

theorem affineProductProfile_lipschitz {I : Type*} [Fintype I]
    (c w : I → ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (hw : ∀ i, (δ : ℝ) ≤ w i) :
    LipschitzWith (affineProductProfileLip I δ) (affineProductProfile c w) := by
  have hδr : (0 : ℝ) < δ := hδ
  have hwp := profileWidthFactor_pos w (fun i => hδr.trans_le (hw i))
  have hl := (smoothProductProfile_lipschitz I).comp
    (normalizedCoefficientCoordinates_lipschitz c w hδ hw)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := hl.dist_le_mul x y
  rw [Real.dist_eq] at hb ⊢
  rw [affineProductProfile_eq, affineProductProfile_eq, ← mul_sub, abs_mul, abs_of_pos hwp]
  calc
    _ ≤ profileWidthFactor w *
        (((Fintype.card I * probabilityProfileLipschitz * δ⁻¹ : ℝ≥0) : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left hb hwp.le
    _ ≤ (δ : ℝ)⁻¹ ^ Fintype.card I *
        (((Fintype.card I * probabilityProfileLipschitz * δ⁻¹ : ℝ≥0) : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_right (profileWidthFactor_le w hδr hw) (by positivity)
    _ = _ := by
      simp only [affineProductProfileLip, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_inv, pow_succ]
      ring

theorem affineProductProfile_cap {I : Type*} [Fintype I]
    (c w : I → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, δ ≤ w i) :
    ∀ x, ‖affineProductProfile c w x‖ ≤ δ⁻¹ ^ Fintype.card I :=
  fun x => (affineProductProfile_norm_le c w (fun i => hδ.trans_le (hw i)) x).trans
    (profileWidthFactor_le w hδ hw)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem pow_le_exp_mul_of_le_exp {x Q P : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp Q)
    (hQ : 0 ≤ Q) (n : ℕ) (hn : (n : ℝ) ≤ P) : x^n ≤ Real.exp (P*Q) := by
  calc
    _ ≤ (Real.exp Q)^n := pow_le_pow_left₀ hx0 hx _
    _ = Real.exp ((n : ℝ)*Q) := (Real.exp_nat_mul Q n).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hQ)

theorem mixedInterpolation_constants_exp_bounds {I : Type*} [Fintype I] (n : ℕ)
    {δ B L : ℝ≥0} {P W Q : ℝ} (hP : 0 ≤ P) (hW : 0 ≤ W) (hQ : 0 ≤ Q)
    (hI : (Fintype.card I : ℝ) ≤ P) (hn : (n : ℝ) ≤ P)
    (hδ : ((δ⁻¹ : ℝ≥0) : ℝ) ≤ Real.exp W)
    (hB : (B : ℝ) ≤ Real.exp Q) (hL : (L : ℝ) ≤ Real.exp Q)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    ((δ⁻¹^Fintype.card I * B^n : ℝ≥0) : ℝ) ≤ Real.exp (P*(W+Q)) ∧
      ((δ⁻¹^Fintype.card I * (n*L*B^n) + B^n*affineProductProfileLip I δ : ℝ≥0) : ℝ) ≤
        Real.exp ((2*P+1)*(W+Q)+3*P+1) := by
  have hδ0 : 0 ≤ ((δ⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hd := pow_le_exp_mul_of_le_exp hδ0 hδ hW (Fintype.card I) hI
  have hb := pow_le_exp_mul_of_le_exp B.coe_nonneg hB hQ n hn
  have hd1 := pow_le_exp_mul_of_le_exp hδ0 hδ hW (Fintype.card I + 1)
    (by push_cast; linarith : ((Fintype.card I + 1 : ℕ) : ℝ) ≤ P+1)
  have hIE : (Fintype.card I : ℝ) ≤ Real.exp P := hI.trans (by linarith [Real.add_one_le_exp P])
  have hnE : (n : ℝ) ≤ Real.exp P := hn.trans (by linarith [Real.add_one_le_exp P])
  constructor
  · simp only [NNReal.coe_mul, NNReal.coe_pow]
    calc
      _ ≤ Real.exp (P*W) * Real.exp (P*Q) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      affineProductProfileLip]
    have hfirst : (((δ⁻¹ : ℝ≥0) : ℝ)^Fintype.card I) * ((n : ℝ)*L*(B : ℝ)^n) ≤
        Real.exp (P*W+P+Q+P*Q) := by
      calc
        _ ≤ Real.exp (P*W) * (Real.exp P * Real.exp Q * Real.exp (P*Q)) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsecond : (B : ℝ)^n * ((Fintype.card I : ℝ)*probabilityProfileLipschitz*
        ((δ⁻¹ : ℝ≥0) : ℝ)^(Fintype.card I+1)) ≤ Real.exp (P*Q+2*P+(P+1)*W) := by
      calc
        _ ≤ Real.exp (P*Q) * (Real.exp P * Real.exp P * Real.exp ((P+1)*W)) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum := add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond
    exact hsum.trans_eq (congrArg Real.exp (by ring))

end Erdos3

end

section

namespace Erdos3

noncomputable def coefficientReplacementErrorLog {A : Type*} [Semiring A] (D L : A) : A :=
  3 * (D + 1) * (L + 3)

theorem coefficientReplacementError_small {D L target supportLog amplitude ε : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (htarget : 0 ≤ target)
    (hSupport : supportLog ≤ L) (ha0 : 0 ≤ amplitude) (ha : amplitude ≤ Real.exp L)
    (output axes : ℕ) (ho : (output : ℝ) ≤ D) (hn : (axes : ℝ) ≤ D)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ Real.exp (-(target + coefficientReplacementErrorLog D L))) :
    (2 * Real.exp supportLog + 1) ^ output *
      (axes * ε * (1 + amplitude + ε) ^ axes) ≤ Real.exp (-target) := by
  let Q := coefficientReplacementErrorLog D L
  have hQ : 0 ≤ Q := by dsimp [Q, coefficientReplacementErrorLog]; positivity
  have he1 : ε ≤ 1 := hε.trans (Real.exp_le_one_iff.mpr (by change -(target + Q) ≤ 0; linarith))
  have heL : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hbase : 2 * Real.exp supportLog + 1 ≤ Real.exp (L + 3) := by
    calc
      _ ≤ 3 * Real.exp L := by linarith [Real.exp_le_exp.mpr hSupport]
      _ ≤ Real.exp L * Real.exp 3 := by nlinarith [Real.exp_pos L]
      _ = _ := (Real.exp_add _ _).symm
  have hbase' : 1 + amplitude + ε ≤ Real.exp (L + 3) := by
    calc
      _ ≤ 3 * Real.exp L := by linarith only [ha, he1, heL]
      _ ≤ Real.exp L * Real.exp 3 := by nlinarith [Real.exp_pos L]
      _ = _ := (Real.exp_add _ _).symm
  have ho' := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 2 * Real.exp supportLog + 1)
    hbase (by positivity : 0 ≤ L + 3) output ho
  have hn' := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 1 + amplitude + ε)
    hbase' (by positivity : 0 ≤ L + 3) axes hn
  have haxes : (axes : ℝ) ≤ Real.exp D := hn.trans (by linarith [Real.add_one_le_exp D])
  have hcost : D * (L + 3) + D + D * (L + 3) ≤ Q := by
    dsimp [Q, coefficientReplacementErrorLog]
    nlinarith [mul_nonneg hD hL]
  have hcoeff : (2 * Real.exp supportLog + 1) ^ output * axes * (1 + amplitude + ε) ^ axes ≤ Real.exp Q := by
    calc
      _ ≤ Real.exp (D * (L + 3)) * Real.exp D * Real.exp (D * (L + 3)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hcost
  calc
    _ = ((2 * Real.exp supportLog + 1) ^ output * axes * (1 + amplitude + ε) ^ axes) * ε := by ring
    _ ≤ Real.exp Q * Real.exp (-(target + Q)) :=
      (mul_le_mul_of_nonneg_right hcoeff hε0).trans (mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def inactiveNaturalShortScale (c h q : ℕ) : ℕ := 4 * (2 * ((c + 1) * q)) ^ h

def inactiveShortScaleLog {A : Type*} [Semiring A] (D v : A) : A :=
  4 + D * (1 + D + v)

def inactiveShortCapLog {A : Type*} [Semiring A] (D v : A) : A :=
  D * inactiveShortScaleLog D v

def inactiveShortLipschitzLog {A : Type*} [Semiring A] (D v : A) : A :=
  2 * D + 1 + (D + 2) * inactiveShortScaleLog D v

theorem inactiveShortLogs_nonneg {D v : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v) :
    0 ≤ inactiveShortScaleLog D v ∧ 0 ≤ inactiveShortCapLog D v ∧
      0 ≤ inactiveShortLipschitzLog D v := by
  unfold inactiveShortCapLog inactiveShortLipschitzLog inactiveShortScaleLog
  exact ⟨by positivity, by positivity, by positivity⟩

theorem inactiveNaturalShortScale_exp_bound (c h q : ℕ) {D v : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hc : (c : ℝ) ≤ D) (hh : (h : ℝ) ≤ D)
    (hq : (q : ℝ) ≤ Real.exp v) :
    (inactiveNaturalShortScale c h q : ℝ) ≤ Real.exp (inactiveShortScaleLog D v) := by
  have hc1 : (c : ℝ) + 1 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hprod := (mul_le_mul hc1 hq (Nat.cast_nonneg q) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hbase := (mul_le_mul htwo hprod (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hpow := pow_le_exp_mul_of_le_exp (by positivity) hbase
    (by positivity : 0 ≤ 1 + (D + v)) h hh
  have hbound := (mul_le_mul hfour hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  calc
    _ = 4 * (2 * (((c : ℝ) + 1) * q)) ^ h := by simp [inactiveNaturalShortScale]
    _ ≤ _ := hbound
    _ = _ := by unfold inactiveShortScaleLog; congr 1; ring

theorem inactiveNaturalShortResources_exp_bounds (c h q r : ℕ) {D v : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hc : (c : ℝ) ≤ D) (hh : (h : ℝ) ≤ D)
    (hr : (r : ℝ) ≤ D) (hq : (q : ℝ) ≤ Real.exp v) :
    let N := inactiveNaturalShortScale c h q
    (N : ℝ) ^ r ≤ Real.exp (inactiveShortCapLog D v) ∧
      (((r * (2 * (N : ℝ≥0) ^ 2) * (N : ℝ≥0) ^ r) * (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤
        Real.exp (inactiveShortLipschitzLog D v) := by
  let N := inactiveNaturalShortScale c h q
  have hN : (N : ℝ) ≤ Real.exp (inactiveShortScaleLog D v) :=
    inactiveNaturalShortScale_exp_bound c h q hD hv hc hh hq
  have hNlog := (inactiveShortLogs_nonneg hD hv).1
  have hNr := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg N) hN hNlog r hr
  have hN2 := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg N) hN hNlog 2 le_rfl
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htwoc : (2 : ℝ) ^ c ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) c hc
  have hrexp : (r : ℝ) ≤ Real.exp D := hr.trans (by linarith [Real.add_one_le_exp D])
  have hsecond := (mul_le_mul htwo hN2 (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hprod := mul_le_mul
    (mul_le_mul (mul_le_mul hrexp hsecond (by positivity) (Real.exp_pos _).le) hNr
      (by positivity) (by positivity)) htwoc (by positivity) (by positivity)
  simp only [← Real.exp_add] at hprod
  refine ⟨hNr, ?_⟩
  have hfinal : (r : ℝ) * (2 * (N : ℝ) ^ 2) * (N : ℝ) ^ r * 2 ^ c ≤
      Real.exp (inactiveShortLipschitzLog D v) :=
    hprod.trans_eq (by unfold inactiveShortLipschitzLog; congr 1; ring)
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_pow] using hfinal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ModeRankLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def modeRankLog (m : ℕ) (P : ℝ) : ℝ :=
  (m : ℝ) + 1 + ∑ i : Fin m,
    ((((i.val + 1).factorial : ℝ) + P + (i.val + 1 : ℕ) * P) +
      P ^ (i.val + 1) * (modeBiasLog m P + (i.val + 1 : ℕ) * P) +
      ((i.val + 1 : ℕ) * P + (i.val + 1 : ℕ) * (modeShrinkLog m P + 2) + modeBiasLog m P) + 2)

theorem modeRankLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ modeRankLog m P := by
  have hb := modeBiasLog_nonneg m hP
  have ht := modeShrinkLog_nonneg m hP
  unfold modeRankLog
  positivity

theorem modeRemovalRankThreshold_le_exp (m n d : ℕ) {P C D S ρ ε : ℝ}
    (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hd : (d : ℝ) ≤ P)
    (hC : 0 ≤ C) (hCP : C ≤ Real.exp P) (hD : 0 ≤ D) (hDP : D ≤ Real.exp P)
    (hS : 0 ≤ S) (hSP : S ≤ Real.exp P) (hρ : 0 < ρ) (hρInv : 1 / ρ ≤ Real.exp P)
    (hε : 0 < ε) (hεInv : 1 / ε ≤ Real.exp P) :
    modeRemovalRankThreshold m n d C D S ρ ε ≤ Real.exp (modeRankLog m P) := by
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε)
  let A := 2 * modeRemovalShrink m d D ρ ε
  have hB : B ≤ Real.exp (modeBiasLog m P) := chosenBiasBudget_le_exp m hP hε hεInv
  have hB0 : 0 ≤ B := zero_le_one.trans (finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε))
  have hT0 := modeRemovalShrink_one_le m d hD hρ hε
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hT := modeRemovalShrink_le_exp m d hP hd hD hDP hρ hρInv hε hεInv
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hA : A ≤ Real.exp (modeShrinkLog m P + 2) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (modeShrinkLog m P) := by dsimp [A]; gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hnp : (n : ℝ) ≤ Real.exp P := hn.trans (by linarith [Real.add_one_le_exp P])
  have hBL := modeBiasLog_nonneg m hP
  have hTL := modeShrinkLog_nonneg m hP
  let cost (i : Fin m) := ((i.val + 1).factorial : ℝ) * (C * D ^ (i.val + 1)) +
    (B * S ^ (i.val + 1)) ^ (n ^ (i.val + 1)) +
    (n : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * B)
  let bound (i : Fin m) :=
    ((((i.val + 1).factorial : ℝ) + P + (i.val + 1 : ℕ) * P) +
      P ^ (i.val + 1) * (modeBiasLog m P + (i.val + 1 : ℕ) * P) +
      ((i.val + 1 : ℕ) * P + (i.val + 1 : ℕ) * (modeShrinkLog m P + 2) + modeBiasLog m P) + 2)
  have hbound i : 0 ≤ bound i := by dsimp [bound]; positivity
  have hcost (i : Fin m) : cost i ≤ Real.exp (bound i) := by
    have hf : ((i.val + 1).factorial : ℝ) ≤ Real.exp ((i.val + 1).factorial : ℝ) := by
      linarith [Real.add_one_le_exp ((i.val + 1).factorial : ℝ)]
    have hrow : ((i.val + 1).factorial : ℝ) * (C * D ^ (i.val + 1)) ≤
        Real.exp (((i.val + 1).factorial : ℝ) + P + (i.val + 1 : ℕ) * P) := by
      calc
        _ ≤ Real.exp ((i.val + 1).factorial : ℝ) * (Real.exp P * (Real.exp P) ^ (i.val + 1)) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hden : (B * S ^ (i.val + 1)) ^ (n ^ (i.val + 1)) ≤
        Real.exp (P ^ (i.val + 1) * (modeBiasLog m P + (i.val + 1 : ℕ) * P)) := by
      calc
        _ ≤ (Real.exp (modeBiasLog m P) * (Real.exp P) ^ (i.val + 1)) ^ (n ^ (i.val + 1)) := by gcongr
        _ = Real.exp ((n : ℝ) ^ (i.val + 1) * (modeBiasLog m P + (i.val + 1 : ℕ) * P)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, Nat.cast_pow]
        _ ≤ _ := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (by positivity))
    have hcoeff : (n : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * B) ≤
        Real.exp ((i.val + 1 : ℕ) * P + (i.val + 1 : ℕ) * (modeShrinkLog m P + 2) + modeBiasLog m P) := by
      calc
        _ ≤ (Real.exp P) ^ (i.val + 1) * ((Real.exp (modeShrinkLog m P + 2)) ^ (i.val + 1) *
          Real.exp (modeBiasLog m P)) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum := add_le_exp_add_one (by positivity) (by positivity) hrow hden
    have hsum' := add_le_exp_add_one (by positivity) (by positivity) hsum hcoeff
    convert hsum' using 1
    congr 1
    dsimp [bound]
    ring
  have hsum := sum_le_exp_card_add_sum cost bound hbound hcost
  have hout := one_add_le_exp_succ (by positivity) hsum
  change 1 + ∑ i : Fin m, cost i ≤ _
  convert hout using 1
  congr 1
  simp only [modeRankLog, Fintype.card_fin]
  dsimp [bound]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ModeLogPolynomials
noncomputable section
namespace OAI

section

namespace Erdos3

open Polynomial
open scoped BigOperators

noncomputable def modeProfileLogPolynomial : Polynomial ℕ := 5 * X + C modeProfileBound + 4

noncomputable def modeBiasLogPolynomial (m : ℕ) : Polynomial ℕ :=
  C (finiteLayerInverseConstant m) + C (finiteLayerInverseExponent m) * (C (2 ^ m) * (X + 2))

noncomputable def modeShrinkLogPolynomial (m : ℕ) : Polynomial ℕ :=
  C m + modeProfileLogPolynomial + 3 * X + 4

noncomputable def modeSideLogPolynomial (m : ℕ) : Polynomial ℕ :=
  (X + modeShrinkLogPolynomial m + modeBiasLogPolynomial m + 1) + (X + modeProfileLogPolynomial + 3) + 2

noncomputable def modeRankLogPolynomial (m : ℕ) : Polynomial ℕ :=
  C m + 1 + ∑ i : Fin m,
    ((C (i.val + 1).factorial + X + C (i.val + 1) * X) +
      X ^ (i.val + 1) * (modeBiasLogPolynomial m + C (i.val + 1) * X) +
      (C (i.val + 1) * X + C (i.val + 1) * (modeShrinkLogPolynomial m + 2) + modeBiasLogPolynomial m) + 2)

theorem modeProfileLogPolynomial_eval (P : ℝ) :
    modeProfileLogPolynomial.eval₂ (Nat.castRingHom ℝ) P = modeProfileLog P := by
  simp [modeProfileLogPolynomial, modeProfileLog]

theorem modeBiasLogPolynomial_eval (m : ℕ) (P : ℝ) :
    (modeBiasLogPolynomial m).eval₂ (Nat.castRingHom ℝ) P = modeBiasLog m P := by
  simp [modeBiasLogPolynomial, modeBiasLog, finiteLayerInverseLog, Polynomial.eval₂_pow]

theorem modeShrinkLogPolynomial_eval (m : ℕ) (P : ℝ) :
    (modeShrinkLogPolynomial m).eval₂ (Nat.castRingHom ℝ) P = modeShrinkLog m P := by
  simp [modeShrinkLogPolynomial, modeShrinkLog, modeProfileLogPolynomial_eval]

theorem modeSideLogPolynomial_eval (m : ℕ) (P : ℝ) :
    (modeSideLogPolynomial m).eval₂ (Nat.castRingHom ℝ) P = modeSideLog m P := by
  simp [modeSideLogPolynomial, modeSideLog, modeProfileLogPolynomial_eval,
    modeBiasLogPolynomial_eval, modeShrinkLogPolynomial_eval]

theorem modeRankLogPolynomial_eval (m : ℕ) (P : ℝ) :
    (modeRankLogPolynomial m).eval₂ (Nat.castRingHom ℝ) P = modeRankLog m P := by
  simp [modeRankLogPolynomial, modeRankLog, Polynomial.eval₂_finsetSum,
    modeBiasLogPolynomial_eval, modeShrinkLogPolynomial_eval]

theorem exists_mode_threshold_exp_budget (m : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (n d : ℕ) (P F D S ρ ε : ℝ),
      0 ≤ P → (n : ℝ) ≤ P → (d : ℝ) ≤ P →
      0 ≤ F → F ≤ Real.exp P → 0 ≤ D → D ≤ Real.exp P →
      0 ≤ S → S ≤ Real.exp P → 0 < ρ → 1 / ρ ≤ Real.exp P →
      0 < ε → 1 / ε ≤ Real.exp P →
      modeRemovalSideThreshold m d D S ρ ε ≤ Real.exp ((P + K) ^ K) ∧
      modeRemovalRankThreshold m n d F D S ρ ε ≤ Real.exp ((P + K) ^ K) := by
  obtain ⟨K, hK, hpoly⟩ := exists_natPolynomial_eval_budget (modeSideLogPolynomial m + modeRankLogPolynomial m)
  refine ⟨K, hK, ?_⟩
  intro n d P F D S ρ ε hP hn hd hF hFP hD hDP hS hSP hρ hρP hε hεP
  have hp : modeSideLog m P + modeRankLog m P ≤ (P + K) ^ K := by
    simpa only [Polynomial.eval₂_add, modeSideLogPolynomial_eval, modeRankLogPolynomial_eval] using hpoly P hP
  have hs := modeSideLog_nonneg m hP
  have hr := modeRankLog_nonneg m hP
  constructor
  · exact (modeRemovalSideThreshold_le_exp m d hP hd hD hDP hS hSP hρ hρP hε hεP).trans
      (Real.exp_le_exp.mpr (by linarith))
  · exact (modeRemovalRankThreshold_le_exp m n d hP hn hd hF hFP hD hDP hS hSP hρ hρP hε hεP).trans
      (Real.exp_le_exp.mpr (by linarith))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductDependsOnMix
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I : Type*} [DecidableEq I] {X : I → Type*}

theorem ProductDependsOn.mix {S T : Finset I} {f : (∀ i, X i) → ℝ}
    (hf : ProductDependsOn (S ∪ T) f) (z : ∀ i, X i) :
    ProductDependsOn T (fun x => f (productCoordinateMix S z x)) := by
  intro x y hxy
  apply hf
  intro i hi
  by_cases hs : i ∈ S
  · simp only [productCoordinateMix, hs, ite_true]
  · have ht : i ∈ T := (Finset.mem_union.mp hi).resolve_left hs
    simp only [productCoordinateMix, hs, ite_false, hxy i ht]

end Erdos3

end

end OAI
end

