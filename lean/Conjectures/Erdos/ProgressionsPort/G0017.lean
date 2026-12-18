import Conjectures.Erdos.ProgressionsPort.G0012
import Conjectures.Erdos.ProgressionsPort.G0013
import Conjectures.Erdos.ProgressionsPort.G0014

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.RelativeFiberSlicePatch
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

noncomputable def finiteProductIntegral (w : I → X → ℝ) (f : (I → X) → ℝ) : ℝ :=
  ∑ v, (∏ i, w i (v i)) * f v

theorem finiteProductIntegral_nonneg (w : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (f : (I → X) → ℝ) (hf : ∀ v, 0 ≤ f v) : 0 ≤ finiteProductIntegral w f :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (Finset.prod_nonneg (fun i _ => hw i (v i))) (hf v))

theorem finiteTuple_sum_snoc {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : (Fin (n + 1) → X) → A) :
    (∑ v, f v) = ∑ v : Fin n → X, ∑ a : X, f (Fin.snoc v a) := by
  calc
    (∑ v, f v) = ∑ p : X × (Fin n → X), f (Fin.snoc p.2 p.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => X))
        (fun p => f (Fin.snoc p.2 p.1)) f (fun p => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem finiteProductIntegral_zero (w : Fin 0 → X → ℝ) (f : (Fin 0 → X) → ℝ) :
    finiteProductIntegral w f = f (fun i => Fin.elim0 i) := by
  classical
  simp only [finiteProductIntegral, Fin.prod_univ_zero, one_mul]
  rw [Fintype.sum_unique]
  congr 1

theorem finiteProductIntegral_snoc (n : ℕ) (w : Fin (n + 1) → X → ℝ)
    (f : (Fin (n + 1) → X) → ℝ) :
    finiteProductIntegral w f = finiteProductIntegral (fun i : Fin n => w i.castSucc)
      (fun v => ∑ a, w (Fin.last n) a * f (Fin.snoc v a)) := by
  unfold finiteProductIntegral
  rw [finiteTuple_sum_snoc]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end Erdos3

end

section

namespace Erdos3

variable {I X : Type*}

def finiteSplitPoint (p : I → Prop) [DecidablePred p]
    (u : {i // p i} → X) (v : {i // ¬p i} → X) : I → X :=
  fun i => if h : p i then u ⟨i, h⟩ else v ⟨i, h⟩

theorem finiteSplitPoint_fixed (p : I → Prop) [DecidablePred p]
    (u : {i // p i} → X) (v : {i // ¬p i} → X) (i : {i // p i}) :
    finiteSplitPoint p u v i = u i := by
  simp only [finiteSplitPoint, dite_eq_left i.property]

theorem finiteSplitPoint_free (p : I → Prop) [DecidablePred p]
    (u : {i // p i} → X) (v : {i // ¬p i} → X) (i : {i // ¬p i}) :
    finiteSplitPoint p u v i = v i := by
  simp only [finiteSplitPoint, dite_eq_right i.property]

theorem finiteSplitPoint_restrict (p : I → Prop) [DecidablePred p] (x : I → X) :
    finiteSplitPoint p (fun i => x i) (fun i => x i) = x := by
  funext i
  by_cases hi : p i <;> simp only [finiteSplitPoint, hi, dite_true, dite_false]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteProductIntegral_mono {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (w : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x) (f g : (I → X) → ℝ)
    (hfg : ∀ v, f v ≤ g v) : finiteProductIntegral w f ≤ finiteProductIntegral w g :=
  Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hfg v)
    (Finset.prod_nonneg (fun i _ => hw i (v i))))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J X : Type*}

def finiteProductCoordinateEquiv (e : I ≃ J) : (I → X) ≃ (J → X) where
  toFun v j := v (e.symm j)
  invFun v i := v (e i)
  left_inv v := by funext i; simp
  right_inv v := by funext j; simp

theorem finiteProductIntegral_reindex [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
    (e : I ≃ J) (w : J → X → ℝ) (f : (J → X) → ℝ) :
    finiteProductIntegral (fun i => w (e i)) (fun v => f (fun j => v (e.symm j))) =
      finiteProductIntegral w f := by
  unfold finiteProductIntegral
  apply Fintype.sum_equiv (finiteProductCoordinateEquiv e)
  intro v
  have hprod : (∏ i, w (e i) (v i)) = ∏ j, w j (v (e.symm j)) := by
    apply Fintype.prod_equiv e
    intro i
    simp only [Equiv.symm_apply_apply]
  simpa only [finiteProductCoordinateEquiv, Equiv.coe_fn_mk] using
    congrArg (fun t => t * f (fun j => v (e.symm j))) hprod

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem finiteProductIntegral_split (p : I → Prop) [DecidablePred p]
    (w : I → X → ℝ) (f : (I → X) → ℝ) :
    finiteProductIntegral w f =
      finiteProductIntegral (fun i : {i // p i} => w i) (fun u =>
        finiteProductIntegral (fun i : {i // ¬p i} => w i) (fun v => f (finiteSplitPoint p u v))) := by
  classical
  calc
    finiteProductIntegral w f =
        ∑ uv : ({i // p i} → X) × ({i // ¬p i} → X),
          (∏ i : {i // p i}, w i (uv.1 i)) *
            (∏ i : {i // ¬p i}, w i (uv.2 i)) * f (finiteSplitPoint p uv.1 uv.2) := by
      apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => X))
      intro x
      change (∏ i, w i (x i)) * f x =
        (∏ i : {i // p i}, w i (x i)) * (∏ i : {i // ¬p i}, w i (x i)) *
          f (finiteSplitPoint p (fun i => x i) (fun i => x i))
      rw [finiteSplitPoint_restrict, Fintype.prod_subtype_mul_prod_subtype p (fun i => w i (x i))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [finiteProductIntegral, Finset.mul_sum, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

theorem finiteProductIntegral_pullback_equiv (e : J ≃ I) (w : I → X → ℝ)
    (g : (J → X) → ℝ) :
    finiteProductIntegral w (fun x => g (fun j => x (e j))) =
      finiteProductIntegral (fun j => w (e j)) g := by
  unfold finiteProductIntegral
  apply Fintype.sum_equiv (finiteProductCoordinateEquiv e).symm
  intro x
  change (∏ i, w i (x i)) * g (fun j => x (e j)) =
    (∏ j, w (e j) (x (e j))) * g (fun j => x (e j))
  rw [e.prod_comp (fun i => w i (x i))]

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open MvPolynomial

variable {X : Type*} {keep : X → Prop} {N : {x // keep x} → ℕ} {q s d : ℕ}

noncomputable def fiberInverseParameters (S : ResidueBoxSlice N q) (k : {x // keep x}) :
    MvPolynomial X ℝ :=
  (q : ℝ)⁻¹ • (MvPolynomial.X k.val - C (S.start k : ℝ))

theorem fiberInverseParameters_degree (S : ResidueBoxSlice N q) (k : {x // keep x}) :
    S.fiberInverseParameters k ∈ weightedSupportLE (fun _ : X => 1) 1 :=
  (weightedSupportLE _ _).smul_mem _
    ((weightedSupportLE _ _).sub_mem (weightedSupportLE_X _ _) (weightedSupportLE_C _ _ _))

noncomputable def fiberReinsertPatch (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) : PolynomialPatch X s d :=
  Q.reparam S.fiberInverseParameters S.fiberInverseParameters_degree

@[simp] theorem fiberReinsertPatch_kernel (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) : (S.fiberReinsertPatch Q).kernel = Q.kernel := rfl

@[simp] theorem fiberReinsertPatch_weight (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) : (S.fiberReinsertPatch Q).weight = Q.weight := rfl

@[simp] theorem fiberReinsertPatch_lip (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) : (S.fiberReinsertPatch Q).kernel.lip = Q.kernel.lip := rfl

theorem fiberReinsertPatch_value (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) (x : X → ℝ) :
    (S.fiberReinsertPatch Q).value x =
      Q.value (fun k => (x k.val - (S.start k : ℝ)) / (q : ℝ)) := by
  rw [fiberReinsertPatch, PolynomialPatch.reparam_value]
  congr 1
  funext k
  simp only [fiberInverseParameters, map_smul, map_sub, aeval_X, aeval_C,
    smul_eq_mul, div_eq_mul_inv, mul_comm, Algebra.algebraMap_self, RingHom.id_apply]

def fiberIntegerPoint [DecidablePred keep] (S : ResidueBoxSlice N q)
    (fixed : {x // ¬keep x} → ℤ) (u : ∀ k, Fin (S.length k)) : X → ℤ :=
  finiteSplitPoint keep (fun k => ((S.point u k).val : ℤ)) fixed

theorem fiberReinsertPatch_point_value [DecidablePred keep] (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch {x // keep x} s d) (hq : 0 < q)
    (fixed : {x // ¬keep x} → ℤ) (u : ∀ k, Fin (S.length k)) :
    (S.fiberReinsertPatch Q).value
      (fun k => ((finiteSplitPoint keep (fun i => ((S.point u i).val : ℤ)) fixed k : ℤ) : ℝ)) =
        Q.value (fun k => ((u k).val : ℝ)) := by
  rw [fiberReinsertPatch_value]
  congr 1
  funext k
  rw [finiteSplitPoint_fixed]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [point, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

@[simp] theorem fiberReinsertPatch_integerPoint_value [DecidablePred keep]
    (S : ResidueBoxSlice N q) (Q : PolynomialPatch {x // keep x} s d) (hq : 0 < q)
    (fixed : {x // ¬keep x} → ℤ) (u : ∀ k, Fin (S.length k)) :
    (S.fiberReinsertPatch Q).value (fun k => (S.fiberIntegerPoint fixed u k : ℝ)) =
      Q.value (fun k => ((u k).val : ℝ)) :=
  S.fiberReinsertPatch_point_value Q hq fixed u

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ComparableResidueProgressionPartition
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProgressionPartition

noncomputable def residues (N q : ℕ) (hq : 0 < q) :
    FiniteProgressionPartition N := by
  let len : Fin q → ℕ := fun r => truncatedProgressionLength N r.val q N
  let f : (Σ r : Fin q, Fin (len r)) → Fin N := fun x =>
    ⟨x.1.val + q * x.2.val, ((lt_truncatedProgressionLength_iff hq).mp x.2.isLt).2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨r, j⟩ ⟨s, k⟩ heq
      have he : r.val + q * j.val = s.val + q * k.val := congrArg Fin.val heq
      have hrs : r = s := by
        apply Fin.ext
        have hm := congrArg (fun n => n % q) he
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
          Nat.mod_eq_of_lt s.isLt] using hm
      cases hrs
      have hjk : j = k := Fin.ext (mul_left_cancel₀ hq.ne' (Nat.add_left_cancel he))
      cases hjk
      rfl
    · intro n
      let r : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
      have hj : n.val / q < len r := by
        apply (lt_truncatedProgressionLength_iff hq).mpr
        exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) n.isLt,
          by simpa only [r, Nat.mod_add_div] using n.isLt⟩
      exact ⟨⟨r, ⟨n.val / q, hj⟩⟩, Fin.ext (Nat.mod_add_div _ _)⟩
  exact {
    Label := Fin q
    labelFintype := inferInstance
    start := fun r => r.val
    step := fun _ => q
    length := len
    step_pos := fun _ => hq
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => rfl }

@[simp] theorem residues_start (N q : ℕ) (hq : 0 < q)
    (r : (residues N q hq).Label) : (residues N q hq).start r = r.val := rfl

@[simp] theorem residues_step (N q : ℕ) (hq : 0 < q)
    (r : (residues N q hq).Label) : (residues N q hq).step r = q := rfl

theorem residues_length_lower {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (r : (residues N q hq).Label) :
    H ≤ (residues N q hq).length r := by
  have hHN : H ≤ N := le_trans (Nat.le_mul_of_pos_left H hq) hfit
  have hpoint : r.val + q * (H - 1) < N := by
    have heq : q * (H - 1) + q = q * H := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hlt := Nat.add_lt_add_right r.isLt (q * (H - 1))
    omega
  have hj : H - 1 < (residues N q hq).length r :=
    (lt_truncatedProgressionLength_iff hq).mpr ⟨by omega, hpoint⟩
  omega

noncomputable def comparableResidueProgressions (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) : FiniteProgressionPartition N :=
  (residues N q hq).bind (fun r =>
    mergedIntervals ((residues N q hq).length r) H hH
      (residues_length_lower hq hH hfit r))

@[simp] theorem comparableResidueProgressions_step (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (i : (comparableResidueProgressions N q H hq hH hfit).Label) :
    (comparableResidueProgressions N q H hq hH hfit).step i = q := by
  rcases i with ⟨r, j⟩
  simp [comparableResidueProgressions]

theorem comparableResidueProgressions_length_bounds (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (i : (comparableResidueProgressions N q H hq hH hfit).Label) :
    H ≤ (comparableResidueProgressions N q H hq hH hfit).length i ∧
      (comparableResidueProgressions N q H hq hH hfit).length i < 2 * H :=
  mergedIntervals_length_bounds _ H hH (residues_length_lower hq hH hfit i.1) i.2

theorem exists_comparable_residue_partition (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) :
    ∃ P : FiniteProgressionPartition N,
      (∀ i, P.step i = q) ∧ (∀ i, H ≤ P.length i ∧ P.length i < 2 * H) :=
  ⟨comparableResidueProgressions N q H hq hH hfit,
    comparableResidueProgressions_step N q H hq hH hfit,
    comparableResidueProgressions_length_bounds N q H hq hH hfit⟩

end Erdos3.FiniteProgressionPartition

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistParameterPartition
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def exponentialProgressionScale (N q : ℕ) (p : ℝ) : ℕ :=
  ⌊(N : ℝ) / (8 * q * Real.exp (2 * p))⌋₊

theorem exponentialProgressionScale_bounds (N q : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hqexp : (q : ℝ) ≤ Real.exp p)
    (hN : Real.exp (3 * p + 16) ≤ (N : ℝ)) :
    0 < exponentialProgressionScale N q p ∧
      q * exponentialProgressionScale N q p ≤ N ∧
      (N : ℝ) * Real.exp (-(3 * p + 16)) ≤ exponentialProgressionScale N q p ∧
      2 * (q : ℝ) * exponentialProgressionScale N q p / N ≤
        Real.exp (-(2 * p)) / 4 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < Real.exp (2 * p) := Real.exp_pos _
  have he1 : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by positivity)
  have hden : 0 < 8 * (q : ℝ) * Real.exp (2 * p) := by positivity
  have hexp16 : (16 : ℝ) ≤ Real.exp 16 := by
    have := Real.add_one_le_exp (16 : ℝ)
    linarith
  have hlarge : 16 * (q : ℝ) * Real.exp (2 * p) ≤ Real.exp (3 * p + 16) := by
    calc
      16 * (q : ℝ) * Real.exp (2 * p) ≤
          Real.exp 16 * Real.exp p * Real.exp (2 * p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hexp16 hqexp (by positivity) (Real.exp_nonneg _)) he.le
      _ = Real.exp (3 * p + 16) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hnr : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  let x : ℝ := N / (8 * q * Real.exp (2 * p))
  have hx2 : 2 ≤ x := (le_div_iff₀ hden).mpr (by nlinarith [hlarge.trans hN])
  have hfloor : (exponentialProgressionScale N q p : ℝ) ≤ x :=
    Nat.floor_le (le_trans (by norm_num) hx2)
  have hhalf : x / 2 ≤ (exponentialProgressionScale N q p : ℝ) := by
    have := Nat.lt_floor_add_one x
    change x < (exponentialProgressionScale N q p : ℝ) + 1 at this
    linarith
  have hH : 0 < exponentialProgressionScale N q p := by
    have : (0 : ℝ) < exponentialProgressionScale N q p := by linarith
    exact_mod_cast this
  have hupper : (exponentialProgressionScale N q p : ℝ) *
      (8 * q * Real.exp (2 * p)) ≤ N := (le_div_iff₀ hden).mp hfloor
  have hfit : q * exponentialProgressionScale N q p ≤ N := by
    have : (q : ℝ) * exponentialProgressionScale N q p ≤ N := by
      have hnonneg : (0 : ℝ) ≤ exponentialProgressionScale N q p := by positivity
      nlinarith
    exact_mod_cast this
  refine ⟨hH, hfit, ?_, ?_⟩
  · calc
      (N : ℝ) * Real.exp (-(3 * p + 16)) = N / Real.exp (3 * p + 16) := by
        rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ N / (16 * q * Real.exp (2 * p)) :=
        div_le_div_of_nonneg_left hnr.le (by positivity) hlarge
      _ = x / 2 := by dsimp [x]; ring
      _ ≤ _ := hhalf
  · apply (div_le_iff₀ hnr).mpr
    rw [Real.exp_neg]
    have heq : (Real.exp (2 * p))⁻¹ / 4 * (N : ℝ) = N / (4 * Real.exp (2 * p)) := by ring
    rw [heq]
    apply (le_div_iff₀ (by positivity : 0 < 4 * Real.exp (2 * p))).mpr
    nlinarith

end Erdos3

end

section

namespace Erdos3.FiniteProgressionPartition

theorem normalized_point_sub_point_le {N q H : ℕ}
    (P : FiniteProgressionPartition N) (k : P.Label)
    (hstep : P.step k = q) (hlen : P.length k < 2 * H) (hN : 0 < N)
    (j l : Fin (P.length k)) :
    |((P.point k j).val : ℝ) / N - ((P.point k l).val : ℝ) / N| ≤
      2 * q * H / N := by
  have hj : (j.val : ℝ) ≤ 2 * H := by exact_mod_cast (by omega : j.val ≤ 2 * H)
  have hl : (l.val : ℝ) ≤ 2 * H := by exact_mod_cast (by omega : l.val ≤ 2 * H)
  have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hl0 : 0 ≤ (l.val : ℝ) := Nat.cast_nonneg _
  have hdiff : |(j.val : ℝ) - l.val| ≤ 2 * H :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hfactor : 0 ≤ (q : ℝ) / N := by positivity
  calc
    _ = (q : ℝ) / N * |(j.val : ℝ) - l.val| := by
      rw [P.point_val, P.point_val, hstep]
      push_cast
      rw [← sub_div, show ((P.start k : ℝ) + q * j.val) -
        (P.start k + q * l.val) = q * ((j.val : ℝ) - l.val) by ring]
      simp only [abs_div, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q),
        abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      ring
    _ ≤ (q : ℝ) / N * (2 * H) := mul_le_mul_of_nonneg_left hdiff hfactor
    _ = 2 * q * H / N := by ring

theorem normalized_point_sub_point_le_of_bound {N q H : ℕ} {ε : ℝ}
    (P : FiniteProgressionPartition N) (k : P.Label)
    (hstep : P.step k = q) (hlen : P.length k < 2 * H) (hN : 0 < N)
    (hbound : (2 : ℝ) * q * H / N ≤ ε) (j l : Fin (P.length k)) :
    |((P.point k j).val : ℝ) / N - ((P.point k l).val : ℝ) / N| ≤ ε :=
  (normalized_point_sub_point_le P k hstep hlen hN j l).trans hbound

theorem normalized_point_sub_start_le {N q H : ℕ}
    (P : FiniteProgressionPartition N) (k : P.Label)
    (hstep : P.step k = q) (hlen : P.length k < 2 * H) (hN : 0 < N)
    (j : Fin (P.length k)) :
    |((P.point k j).val : ℝ) / N - (P.start k : ℝ) / N| ≤ 2 * q * H / N := by
  let z : Fin (P.length k) := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hz : (P.point k z).val = P.start k := by simp [z]
  simpa only [hz] using normalized_point_sub_point_le P k hstep hlen hN j z

theorem normalized_point_sub_start_le_of_bound {N q H : ℕ} {ε : ℝ}
    (P : FiniteProgressionPartition N) (k : P.Label)
    (hstep : P.step k = q) (hlen : P.length k < 2 * H) (hN : 0 < N)
    (hbound : (2 : ℝ) * q * H / N ≤ ε) (j : Fin (P.length k)) :
    |((P.point k j).val : ℝ) / N - (P.start k : ℝ) / N| ≤ ε :=
  (normalized_point_sub_start_le P k hstep hlen hN j).trans hbound

end Erdos3.FiniteProgressionPartition

end

section

namespace Erdos3

open scoped BigOperators

namespace FiniteProgressionPartition

theorem label_card_mul_le_of_length_lower {N : ℕ} (P : FiniteProgressionPartition N)
    {H : ℝ} (hlength : ∀ a, H ≤ (P.length a : ℝ)) :
    (Fintype.card P.Label : ℝ) * H ≤ N := by
  have hsum : (∑ a, P.length a) = N := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.equiv
  calc
    _ = ∑ _a : P.Label, H := by simp
    _ ≤ ∑ a : P.Label, (P.length a : ℝ) := Finset.sum_le_sum (fun a _ => hlength a)
    _ = N := by exact_mod_cast hsum

theorem label_card_le_exp_of_length_lower {N : ℕ} (P : FiniteProgressionPartition N)
    (hN : 0 < N) {A : ℝ} (hlength : ∀ a, (N : ℝ) * Real.exp (-A) ≤ P.length a) :
    (Fintype.card P.Label : ℝ) ≤ Real.exp A := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply (mul_le_mul_iff_left₀ (mul_pos hNr (Real.exp_pos (-A)))).mp
  calc
    _ ≤ (N : ℝ) := P.label_card_mul_le_of_length_lower hlength
    _ = (N : ℝ) * (Real.exp A * Real.exp (-A)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp A * ((N : ℝ) * Real.exp (-A)) := by ring

end FiniteProgressionPartition

theorem exists_normalizedTwist_parameter_partition {I : Type*} [Fintype I]
    [DecidableEq I] (N : I → ℕ) (q : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hqexp : (q : ℝ) ≤ Real.exp p)
    (hN : ∀ i, Real.exp (3 * p + 16) ≤ (N i : ℝ)) :
    ∃ P : ∀ i, FiniteProgressionPartition (N i),
      (∀ i a, (P i).step a = q) ∧
      (∀ i a, 0 < (P i).length a) ∧
      (∀ i a, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ (P i).length a) ∧
      (∀ i a (j : Fin ((P i).length a)),
        |((P i).point a j).val / (N i : ℝ) - (P i).start a / (N i : ℝ)| ≤
          Real.exp (-(2 * p)) / 4) ∧
      (∀ i a (j k : Fin ((P i).length a)),
        |((P i).point a j).val / (N i : ℝ) - ((P i).point a k).val / (N i : ℝ)| ≤
          Real.exp (-(2 * p)) / 4) ∧
      (∀ i, (Fintype.card (P i).Label : ℝ) ≤ Real.exp (3 * p + 16)) ∧
      (Fintype.card (∀ i, (P i).Label) : ℝ) ≤
        Real.exp ((Fintype.card I : ℝ) * (3 * p + 16)) := by
  classical
  let H := fun i => exponentialProgressionScale (N i) q p
  have hscale (i : I) := exponentialProgressionScale_bounds (N i) q p hp hq hqexp (hN i)
  let P : ∀ i, FiniteProgressionPartition (N i) := fun i =>
    FiniteProgressionPartition.comparableResidueProgressions (N i) q (H i) hq
      (hscale i).1 (hscale i).2.1
  have hstep (i : I) (a : (P i).Label) : (P i).step a = q :=
    FiniteProgressionPartition.comparableResidueProgressions_step _ _ _ _ _ _ _
  have hlength (i : I) (a : (P i).Label) :
      H i ≤ (P i).length a ∧ (P i).length a < 2 * H i :=
    FiniteProgressionPartition.comparableResidueProgressions_length_bounds _ _ _ _ _ _ _
  have hNpos (i : I) : 0 < N i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hN i)
  have hlower (i : I) (a : (P i).Label) :
      (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ (P i).length a :=
    (hscale i).2.2.1.trans (by exact_mod_cast (hlength i a).1)
  have hcard (i : I) : (Fintype.card (P i).Label : ℝ) ≤ Real.exp (3 * p + 16) :=
    (P i).label_card_le_exp_of_length_lower (hNpos i) (hlower i)
  refine ⟨P, hstep, fun i a => (hscale i).1.trans_le (hlength i a).1, hlower,
    ?_, ?_, hcard, ?_⟩
  · intro i a j
    exact (P i).normalized_point_sub_start_le_of_bound a (hstep i a)
      (hlength i a).2 (hNpos i) (hscale i).2.2.2 j
  · intro i a j k
    exact (P i).normalized_point_sub_point_le_of_bound a (hstep i a)
      (hlength i a).2 (hNpos i) (hscale i).2.2.2 j k
  · calc
      _ = ∏ i, (Fintype.card (P i).Label : ℝ) := by rw [Fintype.card_pi, Nat.cast_prod]
      _ ≤ ∏ _i : I, Real.exp (3 * p + 16) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard i)
      _ = Real.exp ((Fintype.card I : ℝ) * (3 * p + 16)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ImageExtensionInverseBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem imageExtension_norm_le_one (φ : A →+ B) (Q : Finset A) (f : A → ℂ)
    (hφ : Set.InjOn φ (Q : Set A)) (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (y : B) :
    ‖imageExtension φ Q f y‖ ≤ 1 := by
  classical
  by_cases hy : y ∈ Q.image φ
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [imageExtension_apply hφ f hx]
    exact hf x hx
  · rw [imageExtension_eq_zero f (by
      rintro ⟨x, hx, hxy⟩
      exact hy (Finset.mem_image.mpr ⟨x, hx, hxy⟩))]
    simp

theorem sum_imageExtension_mul (φ : A →+ B) (Q : Finset A) (f : A → ℂ) (g : B → ℂ) :
    (∑ y : B, imageExtension φ Q f y * g y) = ∑ x ∈ Q, f x * g (φ x) := by
  classical
  simp only [imageExtension, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem expect_imageExtension_mul (φ : A →+ B) (Q : Finset A) (hQ : Q.Nonempty)
    (f : A → ℂ) (g : B → ℂ) :
    (𝔼 y : B, imageExtension φ Q f y * g y) =
      ((Q.card : ℂ) / Fintype.card B) * (𝔼 x ∈ Q, f x * g (φ x)) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, sum_imageExtension_mul, Finset.expect_eq_sum_div_card]
  have hq : (Q.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.card_pos.ne'
  field_simp

theorem norm_expect_imageExtension_mul_le (φ : A →+ B) (Q : Finset A) (hQ : Q.Nonempty)
    (hφ : Set.InjOn φ (Q : Set A)) (f : A → ℂ) (g : B → ℂ) :
    ‖𝔼 y : B, imageExtension φ Q f y * g y‖ ≤ ‖𝔼 x ∈ Q, f x * g (φ x)‖ := by
  classical
  rw [expect_imageExtension_mul φ Q hQ, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hc : Q.card ≤ Fintype.card B := by
    have h := (Q.image φ).card_le_univ
    rwa [Finset.card_image_of_injOn hφ] at h
  have hratio : (Q.card : ℝ) / Fintype.card B ≤ 1 :=
    (div_le_one (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card B)).mpr (by exact_mod_cast hc)
  exact mul_le_of_le_one_left (norm_nonneg _) hratio

theorem exp_le_gowers_imageExtension (j : ℕ) (φ : A →+ B) (Q : Finset A)
    (hφ : ReflectsPairSums φ (Q : Set A)) (f : A → ℂ) {p q : ℝ}
    (hQ : Real.exp (-q) ≤ (Q.card : ℝ) / Fintype.card B)
    (hf : Real.exp (-p) ≤ finiteSupportGowersNorm (j + 1) Q f) :
    Real.exp (-(p + q)) ≤ gowersNorm (j + 1) (imageExtension φ Q f) := by
  classical
  have hm := norm_expect_le_gowersNorm j (restrictTo (Q.image φ) (fun _ => (1 : ℂ)))
  rw [norm_expect_restrict_one, Finset.card_image_of_injOn hφ.injOn] at hm
  have hd := hQ.trans hm
  have hdpos := lt_of_lt_of_le (Real.exp_pos (-q)) hd
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm, restrictTo_imageExtension] at hf
  have hprod := (le_div_iff₀ hdpos).mp hf
  calc
    _ = Real.exp (-p) * Real.exp (-q) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-p) * gowersNorm (j + 1) (restrictTo (Q.image φ) (fun _ => (1 : ℂ))) :=
      mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
    _ ≤ _ := hprod

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrTorusApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicBohr.Set

open _root_.Finset
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

def ndilate (B : Set N) (t : ℝ≥0) : Set N := B.dilate t

@[simp] theorem radius_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).radius = t * B.radius := by simp [ndilate]

@[simp] theorem rank_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).rank = B.rank := rfl

@[simp] theorem ndilate_one (B : Set N) : B.ndilate 1 = B := by simp [ndilate]

@[simp] theorem ndilate_ndilate (B : Set N) (s t : ℝ≥0) :
    (B.ndilate s).ndilate t = B.ndilate (t * s) := by simp [ndilate]

theorem carrier_ndilate_mono {B : Set N} {s t : ℝ≥0} (hst : s ≤ t) :
    (B.ndilate s).carrier ⊆ (B.ndilate t).carrier :=
  B.dilate_mono s.coe_nonneg (by exact_mod_cast hst)

def IsRankRegular (B : Set N) : Prop :=
  let d : ℕ := 2 * max B.rank 1
  ∀ kappa : ℝ≥0,
    kappa ≤ 1 / (100 * (d : ℝ≥0)) →
      (1 - 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ) ≤
          ((B.ndilate (1 - kappa)).carrier.card : ℝ) ∧
      ((B.ndilate (1 + kappa)).carrier.card : ℝ) ≤
          (1 + 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ)

theorem isRankRegular_ndilate_iff (B : Set N) (rho : ℝ≥0) :
    (B.ndilate rho).IsRankRegular ↔
      let d : ℕ := 2 * max B.rank 1
      ∀ kappa : ℝ≥0,
        kappa ≤ 1 / (100 * (d : ℝ≥0)) →
          (1 - 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) ≤
              ((B.ndilate ((1 - kappa) * rho)).carrier.card : ℝ) ∧
          ((B.ndilate ((1 + kappa) * rho)).carrier.card : ℝ) ≤
              (1 + 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) := by
  simp [IsRankRegular, mul_comm]

theorem log_card_growth_lt_five_mul_rank (B : Set N) (hB : 0 < B.radius) :
    Real.log ((B.ndilate (5 / 4)).carrier.card : ℝ) -
        Real.log ((B.ndilate (1 / 4)).carrier.card : ℝ) <
      5 * (2 * max B.rank 1 : ℕ) := by
  classical
  let d : ℕ := 2 * max B.rank 1
  have hcard : (B.ndilate (5 / 4)).carrier.card ≤
      9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card := by
    calc
      (B.ndilate (5 / 4)).carrier.card ≤ (B.ndilate 2).carrier.card :=
        Finset.card_le_card (carrier_ndilate_mono
          (show (5 / 4 : NNReal) ≤ 2 by
            rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 4)]
            norm_num))
      _ ≤ 9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card :=
        by simpa [ndilate] using card_two_le_nine_pow_three_rank_mul_card_quarter B hB
  have hsmall_pos : (0 : ℝ) < (B.ndilate (1 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (1 / 4)).carrier_nonempty.card_pos
  have hlarge_pos : (0 : ℝ) < (B.ndilate (5 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (5 / 4)).carrier_nonempty.card_pos
  have hlog := Real.log_le_log hlarge_pos (show
      ((B.ndilate (5 / 4)).carrier.card : ℝ) ≤
        ((9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card : ℕ) : ℝ) by
      exact_mod_cast hcard)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hsmall_pos.ne',
    Real.log_pow] at hlog
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by simp [d])
  have hlog9 : Real.log (9 : ℝ) < 10 / 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (9 : ℝ) ≤ 2 ^ 4)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have hmain : (3 * B.rank : ℕ) * Real.log (9 : ℝ) < 5 * d := by
    have hpos : (0 : ℝ) < (max B.rank 1 : ℕ) := by positivity
    have hrank : (B.rank : ℝ) ≤ (max B.rank 1 : ℕ) := by exact_mod_cast le_max_left B.rank 1
    push_cast
    calc
      3 * (B.rank : ℝ) * Real.log 9 ≤ 3 * (max B.rank 1 : ℕ) * Real.log 9 := by gcongr
      _ < 3 * (max B.rank 1 : ℕ) * (10 / 3) := by gcongr
      _ = 5 * d := by dsimp [d]; push_cast; ring
  dsimp [d] at hmain ⊢
  linarith

noncomputable def normalizedLogCard (B : Set N) (s : ℝ) : ℝ :=
  Real.log ((B.ndilate s.toNNReal).carrier.card : ℝ) /
    (2 * max B.rank 1 : ℕ)

theorem normalizedLogCard_monotone (B : Set N) :
    Monotone B.normalizedLogCard := by
  intro s t hst
  dsimp [normalizedLogCard]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log
  · exact_mod_cast (B.ndilate s.toNNReal).carrier_nonempty.card_pos
  · exact_mod_cast Finset.card_le_card
      (carrier_ndilate_mono (B := B) (Real.toNNReal_mono hst))

theorem normalizedLogCard_buffer_growth (B : Set N) (hB : 0 < B.radius) :
    B.normalizedLogCard (5 / 4) - B.normalizedLogCard (1 / 4) < 5 := by
  classical
  have h := log_card_growth_lt_five_mul_rank B hB
  have hd : (0 : ℝ) < (2 * max B.rank 1 : ℕ) := by positivity
  have h54 : Real.toNNReal (5 / 4 : ℝ) = (5 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have h14 : Real.toNNReal (1 / 4 : ℝ) = (1 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  dsimp [normalizedLogCard]
  rw [h54, h14]
  rw [div_sub_div_same]
  exact (div_lt_iff₀ hd).2 (by simpa [mul_comm] using h)

theorem exists_rankRegular_ndilate (B : Set N) (hB : 0 < B.radius) :
    ∃ rho : NNReal, 1 / 2 ≤ rho ∧ rho ≤ 1 ∧
      (B.ndilate rho).IsRankRegular := by
  classical
  let d : ℕ := 2 * max B.rank 1
  obtain ⟨r, hr, hlip⟩ := exists_regular_point_of_monotone
    B.normalizedLogCard (normalizedLogCard_monotone B)
      (normalizedLogCard_buffer_growth B hB)
  let rho : NNReal := r.toNNReal
  have hrho : (rho : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hrho_half : (1 / 2 : NNReal) ≤ rho := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num
    exact hr.1
  have hrho_one : rho ≤ 1 := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num
    exact hr.2
  refine ⟨rho, hrho_half, hrho_one, ?_⟩
  rw [isRankRegular_ndilate_iff]
  dsimp only [rank_ndilate]
  intro kappa hkappa
  have hdposN : 0 < d := by simp [d]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hdposN
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * d by omega)
    · positivity
  have hkappa_real : (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := by
    exact_mod_cast hkappa
  let sminus : NNReal := (1 - kappa) * rho
  let splus : NNReal := (1 + kappa) * rho
  have hkreal : (kappa : ℝ) ≤ 1 / 100 := by
    calc
      (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := hkappa_real
      _ ≤ 1 / 100 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        have hd_one : (1 : ℝ) ≤ d := by
          exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
        nlinarith
  have hrho_real : (1 / 2 : ℝ) ≤ rho ∧ (rho : ℝ) ≤ 1 := by
    exact ⟨by exact_mod_cast hrho_half, by exact_mod_cast hrho_one⟩
  have hsminus_buf : (sminus : ℝ) ∈ _root_.Set.Icc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hk_lower : (99 / 100 : ℝ) ≤ 1 - (kappa : ℝ) := by
      nlinarith
    constructor
    · calc
        (1 / 4 : ℝ) ≤ (99 / 100) * (1 / 2) := by norm_num
        _ ≤ (1 - (kappa : ℝ)) * (rho : ℝ) := by
          exact mul_le_mul hk_lower hrho_real.1 (by norm_num)
            (sub_nonneg.mpr (by exact_mod_cast hkappa_one))
    · calc
        (1 - (kappa : ℝ)) * (rho : ℝ) ≤ 1 * rho :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hrho_real.2 (by norm_num)
        _ ≤ 5 / 4 := by norm_num
  have hsplus_buf : (splus : ℝ) ∈ _root_.Set.Icc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [splus]
    constructor <;> nlinarith
  have hdistminus : |(sminus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 - (kappa : ℝ)) * (rho : ℝ) - rho = -(kappa * rho) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hdistplus : |(splus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [splus]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 + (kappa : ℝ)) * (rho : ℝ) - rho = kappa * rho by ring,
      abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hlipminus := hlip (sminus : ℝ) hsminus_buf
  have hlipplus := hlip (splus : ℝ) hsplus_buf
  simp only [normalizedLogCard, Real.toNNReal_coe,
    show r.toNNReal = rho by rfl] at hlipminus hlipplus
  change
    |Real.log ((B.ndilate sminus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(sminus : ℝ) - r| at hlipminus
  change
    |Real.log ((B.ndilate splus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(splus : ℝ) - r| at hlipplus
  rw [div_sub_div_same, abs_div, abs_of_pos hdpos] at hlipminus hlipplus
  have hlogminus :
      Real.log ((B.ndilate rho).carrier.card : ℝ) -
          Real.log ((B.ndilate sminus).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipminus
    calc
      _ ≤ |Real.log ((B.ndilate sminus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ ≤ 60 * |(sminus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  have hlogplus :
      Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipplus
    calc
      _ ≤ |Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := le_abs_self _
      _ ≤ 60 * |(splus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  let u : ℝ := 100 * d * (kappa : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    calc
      100 * (d : ℝ) * (kappa : ℝ) ≤
          100 * d * (1 / (100 * d)) := by gcongr
      _ = 1 := by field_simp
  have hslope : 60 * d * (kappa : ℝ) = (3 / 5 : ℝ) * u := by
    dsimp [u]
    ring
  constructor
  · change (1 - u) * ((B.ndilate rho).carrier.card : ℝ) ≤
      ((B.ndilate sminus).carrier.card : ℝ)
    by_cases hu : u = 1
    · rw [hu]
      norm_num
    · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu
      have honeu : 0 < 1 - u := sub_pos.mpr hu_lt
      have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
        exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
      have hinner : (0 : ℝ) < (B.ndilate sminus).carrier.card := by
        exact_mod_cast (B.ndilate sminus).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos honeu hcenter) hinner]
      rw [Real.log_mul (sub_ne_zero.mpr (Ne.symm hu)) hcenter.ne']
      have hlogone := Real.log_le_sub_one_of_pos honeu
      rw [hslope] at hlogminus
      nlinarith
  · change ((B.ndilate splus).carrier.card : ℝ) ≤
      (1 + u) * ((B.ndilate rho).carrier.card : ℝ)
    have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
      exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
    have houter : (0 : ℝ) < (B.ndilate splus).carrier.card := by
      exact_mod_cast (B.ndilate splus).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff houter (mul_pos (by linarith) hcenter)]
    rw [Real.log_mul (by linarith) hcenter.ne']
    have hlogone := Real.le_log_one_add_of_nonneg hu0
    have hfrac : (3 / 5 : ℝ) * u ≤ 2 * u / (u + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [hslope] at hlogplus
    linarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def torusChordCutoff (a : ℝ) (h : ℝ≥0) (v : ι → CircleFourier.Circle) : ℝ :=
  chordBoxCutoff a h (fun i => CircleFourier.character (v i))

theorem torusChordCutoff_range (a : ℝ) (h : ℝ≥0) (v : ι → CircleFourier.Circle) :
    0 ≤ torusChordCutoff a h v ∧ torusChordCutoff a h v ≤ 1 := chordBoxCutoff_range _ _ _

theorem torus_character_map_lipschitz :
    LipschitzWith CircleFourier.characterLipConstant
      (fun v : ι → CircleFourier.Circle => fun i => CircleFourier.character (v i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm]
  change ‖(fun i => CircleFourier.character (v i)) - (fun i => CircleFourier.character (w i))‖ ≤
    (2 * Real.pi) * dist v w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖CircleFourier.character (v i) - CircleFourier.character (w i)‖ ≤ _
  have h : ‖CircleFourier.character (v i) - CircleFourier.character (w i)‖ ≤
      (2 * Real.pi) * dist (v i) (w i) := by
    simpa only [dist_eq_norm, CircleFourier.coe_characterLipConstant] using
      CircleFourier.character_lipschitz.dist_le_mul (v i) (w i)
  exact h.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist v w i)
    (show 0 ≤ 2 * Real.pi by positivity))

theorem torusChordCutoff_lipschitz (a : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith (((Fintype.card ι : ℝ≥0) * h⁻¹) * CircleFourier.characterLipConstant)
      (torusChordCutoff (ι := ι) a h) :=
  (chordBoxCutoff_lipschitz a h hh).comp torus_character_map_lipschitz

end Erdos3

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

noncomputable def approximationWidth (B : Set N) (rho : ℝ≥0) : ℝ≥0 :=
  rho * ⟨B.radius, B.radius_nonneg⟩

theorem approximationWidth_pos (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0) (hrho : 0 < rho) :
    0 < B.approximationWidth rho := mul_pos hrho hB

noncomputable def upperApprox (B : Set N) (rho : ℝ≥0) (x : ZMod N) : ℝ :=
  chordBoxCutoff B.radius (B.approximationWidth rho) (fun r : B.frequencies => character r x)

noncomputable def lowerApprox (B : Set N) (rho : ℝ≥0) (x : ZMod N) : ℝ :=
  chordBoxCutoff (B.radius - (rho : ℝ) * B.radius) (B.approximationWidth rho)
    (fun r : B.frequencies => character r x)

theorem upperApprox_range (B : Set N) (rho : ℝ≥0) (x : ZMod N) :
    0 ≤ B.upperApprox rho x ∧ B.upperApprox rho x ≤ 1 := chordBoxCutoff_range _ _ _

theorem lowerApprox_range (B : Set N) (rho : ℝ≥0) (x : ZMod N) :
    0 ≤ B.lowerApprox rho x ∧ B.lowerApprox rho x ≤ 1 := chordBoxCutoff_range _ _ _

theorem lowerApprox_le_upperApprox (B : Set N) (rho : ℝ≥0) (x : ZMod N) :
    B.lowerApprox rho x ≤ B.upperApprox rho x := by
  exact chordBoxCutoff_mono_center (by nlinarith [rho.coe_nonneg, B.radius_nonneg]) _ _

theorem upperApprox_eq_one (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0) (hrho : 0 < rho)
    {x : ZMod N} (hx : x ∈ B.carrier) : B.upperApprox rho x = 1 := by
  apply chordBoxCutoff_eq_one _ _ (B.approximationWidth_pos hB rho hrho)
  intro r
  exact (mem_carrier.mp hx) r r.property

theorem lowerApprox_eq_zero (B : Set N) (rho : ℝ≥0) {x : ZMod N} (hx : x ∉ B.carrier) :
    B.lowerApprox rho x = 0 := by
  rw [mem_carrier] at hx
  push Not at hx
  obtain ⟨r, hr, hbad⟩ := hx
  apply chordBoxCutoff_eq_zero
  refine ⟨⟨r, hr⟩, ?_⟩
  change B.radius - (rho : ℝ) * B.radius + (rho : ℝ) * B.radius ≤ ‖1 - character r x‖
  linarith

theorem lowerApprox_eq_one_inner (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {x : ZMod N} (hx : x ∈ (B.ndilate (1 - rho)).carrier) :
    B.lowerApprox rho x = 1 := by
  apply chordBoxCutoff_eq_one _ _ (B.approximationWidth_pos hB rho hrho)
  intro r
  have h := (mem_carrier.mp hx) r r.property
  rw [radius_ndilate, NNReal.coe_sub hrho1, NNReal.coe_one] at h
  change ‖1 - character r x‖ ≤ B.radius - (rho : ℝ) * B.radius
  nlinarith

theorem upperApprox_eq_zero_outer (B : Set N) (rho : ℝ≥0) {x : ZMod N}
    (hx : x ∉ (B.ndilate (1 + rho)).carrier) : B.upperApprox rho x = 0 := by
  rw [mem_carrier] at hx
  push Not at hx
  obtain ⟨r, hr, hbad⟩ := hx
  apply chordBoxCutoff_eq_zero
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [radius_ndilate, NNReal.coe_add, NNReal.coe_one] at hbad
  change B.radius + (rho : ℝ) * B.radius ≤ ‖1 - character r x‖
  nlinarith

theorem approximation_sandwich (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0) (hrho : 0 < rho)
    (x : ZMod N) :
    B.lowerApprox rho x ≤ (if x ∈ B.carrier then (1 : ℝ) else 0) ∧
      (if x ∈ B.carrier then (1 : ℝ) else 0) ≤ B.upperApprox rho x := by
  by_cases hx : x ∈ B.carrier
  · simp only [hx, ite_true]
    exact ⟨(B.lowerApprox_range rho x).2, (B.upperApprox_eq_one hB rho hrho hx).ge⟩
  · simp only [hx, ite_false]
    exact ⟨(B.lowerApprox_eq_zero rho hx).le, (B.upperApprox_range rho x).1⟩

theorem approximation_gap_le_shell (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (x : ZMod N) :
    B.upperApprox rho x - B.lowerApprox rho x ≤
      (if x ∈ (B.ndilate (1 + rho)).carrier then (1 : ℝ) else 0) -
        (if x ∈ (B.ndilate (1 - rho)).carrier then (1 : ℝ) else 0) := by
  by_cases hi : x ∈ (B.ndilate (1 - rho)).carrier
  · have ho : x ∈ (B.ndilate (1 + rho)).carrier :=
      carrier_ndilate_mono ((tsub_le_self : 1 - rho ≤ (1 : ℝ≥0)).trans le_self_add) hi
    simp only [hi, ho, ite_true]
    rw [B.lowerApprox_eq_one_inner hB rho hrho hrho1 hi]
    linarith [(B.upperApprox_range rho x).2]
  · simp only [hi, ite_false, sub_zero]
    by_cases ho : x ∈ (B.ndilate (1 + rho)).carrier
    · simp only [ho, ite_true]
      linarith [(B.upperApprox_range rho x).2, (B.lowerApprox_range rho x).1]
    · simp only [ho, ite_false]
      rw [B.upperApprox_eq_zero_outer rho ho]
      linarith [(B.lowerApprox_range rho x).1]

theorem approximation_observables_lipschitz (B : Set N) (hB : 0 < B.radius)
    (rho : ℝ≥0) (hrho : 0 < rho) :
    LipschitzWith (B.rank * (B.approximationWidth rho)⁻¹)
      (chordBoxCutoff (ι := B.frequencies) B.radius (B.approximationWidth rho)) ∧
    LipschitzWith (B.rank * (B.approximationWidth rho)⁻¹)
      (chordBoxCutoff (ι := B.frequencies) (B.radius - (rho : ℝ) * B.radius) (B.approximationWidth rho)) := by
  constructor <;> simpa only [rank, Fintype.card_coe] using
    chordBoxCutoff_lipschitz (ι := B.frequencies) _ _ (B.approximationWidth_pos hB rho hrho)

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem add_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : x ∈ B.ndilate r) (hy : y ∈ B.ndilate s) :
    x + y ∈ B.ndilate (r + s) := by
  simpa only [ndilate, NNReal.coe_add] using add_mem_dilate r.coe_nonneg s.coe_nonneg hx hy

theorem sub_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : x ∈ B.ndilate r) (hy : y ∈ B.ndilate s) :
    x - y ∈ B.ndilate (r + s) := by
  simpa only [ndilate, NNReal.coe_add] using sub_mem_dilate r.coe_nonneg s.coe_nonneg hx hy

theorem uniformMass_translation_le_shell (B : Set N) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1) {t : ZMod N} (ht : t ∈ B.ndilate kappa) :
    ∑ x : ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      (((B.ndilate (1 + kappa)).carrier.card : ℝ) - (B.ndilate (1 - kappa)).carrier.card) /
        B.carrier.card := by
  apply Erdos3.uniformMass_translation_le_shell
  · intro x hx
    constructor
    · have h := carrier_ndilate_mono (B := B) (show 1 - kappa ≤ 1 from tsub_le_self) hx
      simpa only [ndilate_one] using h
    · have h := sub_mem_ndilate (B := B) hx ht
      simpa only [tsub_add_cancel_of_le hkappa, ndilate_one, mem_iff, mem_carrier] using h
  · intro x hx
    rcases hx with hx | hx
    · have h := carrier_ndilate_mono (B := B) (show (1 : ℝ≥0) ≤ 1 + kappa from le_self_add)
      apply h
      simpa only [ndilate_one] using hx
    · have h := add_mem_ndilate (B := B) (r := 1) (s := kappa)
        (x := x - t) (y := t) (by simpa only [ndilate_one, mem_iff, mem_carrier] using hx) ht
      simpa only [sub_add_cancel, mem_iff, mem_carrier] using h

theorem uniformMass_translation_le_of_rankRegular {B : Set N} (hreg : B.IsRankRegular)
    {kappa : ℝ≥0} (hkappa : kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {t : ZMod N} (ht : t ∈ B.ndilate kappa) :
    ∑ x : ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      400 * ((max B.rank 1 : ℕ) : ℝ) * (kappa : ℝ) := by
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
    · positivity
  have hcards := hreg kappa hkappa
  have hcenter : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  apply (uniformMass_translation_le_shell B hkappa_one ht).trans
  rw [div_le_iff₀ hcenter]
  push_cast at hcards ⊢
  nlinarith [hcards.1, hcards.2]

theorem exists_regular_dilate_with_translation_bound (B : Set N) (hB : 0 < B.radius) :
    ∃ rho : ℝ≥0, 1 / 2 ≤ rho ∧ rho ≤ 1 ∧ (B.ndilate rho).IsRankRegular ∧
      ∀ kappa : ℝ≥0, kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) →
        ∀ t ∈ (B.ndilate rho).ndilate kappa,
          ∑ x : ZMod N,
            |realUniformMass (B.ndilate rho).carrier (x - t) - realUniformMass (B.ndilate rho).carrier x| ≤
              400 * ((max B.rank 1 : ℕ) : ℝ) * (kappa : ℝ) := by
  obtain ⟨rho, hrho0, hrho1, hreg⟩ := exists_rankRegular_ndilate B hB
  refine ⟨rho, hrho0, hrho1, hreg, ?_⟩
  intro kappa hkappa t ht
  simpa only [rank_ndilate] using uniformMass_translation_le_of_rankRegular hreg hkappa ht

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem sum_approximation_gap_le (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    (∑ x, (B.upperApprox rho x - B.lowerApprox rho x)) ≤
      (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) * B.carrier.card := by
  have hrho1 : rho ≤ 1 := by
    apply hsmall.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have hsum : (∑ x, (B.upperApprox rho x - B.lowerApprox rho x)) ≤
      ((B.ndilate (1 + rho)).carrier.card : ℝ) - (B.ndilate (1 - rho)).carrier.card := by
    calc
      _ ≤ ∑ x, ((if x ∈ (B.ndilate (1 + rho)).carrier then (1 : ℝ) else 0) -
          (if x ∈ (B.ndilate (1 - rho)).carrier then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun x _ => B.approximation_gap_le_shell hBpos rho hrho hrho1 x)
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcards := hB rho hsmall
  push_cast at hcards ⊢
  nlinarith [hcards.1, hcards.2]

theorem mean_approximation_gap_le (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    (𝔼 x, (B.upperApprox rho x - B.lowerApprox rho x)) ≤
      (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) * ((B.carrier.card : ℝ) / N) := by
  rw [Fintype.expect_eq_sum_div_card]
  have h := div_le_div_of_nonneg_right (B.sum_approximation_gap_le hBpos hB rho hrho hsmall)
    (Nat.cast_nonneg (Fintype.card (ZMod N)) : (0 : ℝ) ≤ Fintype.card (ZMod N))
  simpa only [ZMod.card, mul_div_assoc] using h

theorem mean_shifted_approximation_gap_le
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) (z : ZMod N) :
    (𝔼 x, (B.upperApprox rho (x - z) - B.lowerApprox rho (x - z))) ≤
      (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) * ((B.carrier.card : ℝ) / N) := by
  have heq : (𝔼 x, (B.upperApprox rho x - B.lowerApprox rho x)) =
      𝔼 x, (B.upperApprox rho (x - z) - B.lowerApprox rho (x - z)) := by
    apply Fintype.expect_equiv (Equiv.addRight z)
    intro x
    simp
  rw [← heq]
  exact B.mean_approximation_gap_le hBpos hB rho hrho hsmall

theorem mean_indicator_approximation_error_le
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    (𝔼 x, |(if x ∈ B.carrier then (1 : ℝ) else 0) - B.upperApprox rho x|) ≤
        (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) * ((B.carrier.card : ℝ) / N) ∧
    (𝔼 x, |(if x ∈ B.carrier then (1 : ℝ) else 0) - B.lowerApprox rho x|) ≤
        (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) * ((B.carrier.card : ℝ) / N) := by
  have hgap := B.mean_approximation_gap_le hBpos hB rho hrho hsmall
  constructor
  · apply le_trans _ hgap
    apply Finset.expect_le_expect
    intro x _
    obtain ⟨hlo, hhi⟩ := B.approximation_sandwich hBpos rho hrho x
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhi)]
    linarith
  · apply le_trans _ hgap
    apply Finset.expect_le_expect
    intro x _
    obtain ⟨hlo, hhi⟩ := B.approximation_sandwich hBpos rho hrho x
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem square_mean_le_local_add_boundary
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (C : Finset (ZMod N)) (hC : C.Nonempty) {kappa : ℝ≥0}
    (hCL : C ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.carrier.card ≤
      (𝔼 x ∈ L.carrier, (𝔼 c ∈ C, f (x + c)) ^ 2) +
        200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 := by
  let g : ZMod N → ℝ := fun x => 𝔼 c ∈ C, f (x + c)
  let U := (L.ndilate (1 + kappa)).carrier
  have hLc : (0 : ℝ) < L.carrier.card := by exact_mod_cast L.card_pos
  have hg (x : ZMod N) : 0 ≤ g x ∧ g x ≤ M := by
    constructor
    · exact Finset.expect_nonneg (fun c _ => (hf (x + c)).1)
    · exact (Finset.expect_le_expect (fun c (_ : c ∈ C) => (hf (x + c)).2)).trans_eq
        (Finset.expect_const hC M)
  have hgU : ∀ x, x ∉ U → g x = 0 := by
    intro x hx
    apply Finset.expect_eq_zero
    intro c hc
    apply hsupport
    intro hxc
    have h₁ : x + c ∈ L.ndilate (1 : ℝ≥0) := by
      simpa only [CyclicBohr.Set.ndilate_one, CyclicBohr.Set.mem_iff,
        CyclicBohr.Set.mem_carrier] using hxc
    have h₂ := CyclicBohr.Set.sub_mem_ndilate h₁ (hCL hc)
    exact hx (by simpa only [U, add_sub_cancel_right, CyclicBohr.Set.mem_iff,
      CyclicBohr.Set.mem_carrier] using h₂)
  have hLU : L.carrier ⊆ U := by
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := L) (show (1 : ℝ≥0) ≤ 1 + kappa from le_self_add)
  have hshell : (U.card : ℝ) - L.carrier.card ≤
      (200 * (max L.rank 1 : ℕ) * (kappa : ℝ)) * L.carrier.card := by
    have h := (hL kappa hkappa).2
    change ((L.ndilate (1 + kappa)).carrier.card : ℝ) - L.carrier.card ≤ _
    push_cast at h ⊢
    nlinarith
  have hsum := sum_le_local_sum_add_shell L.carrier U hLU (fun x => g x ^ 2)
    (fun x hx => by rw [hgU x hx]; norm_num)
    (fun x => pow_le_pow_left₀ (hg x).1 (hg x).2 2)
  have herror : M ^ 2 * (((U.card : ℝ) - L.carrier.card) / L.carrier.card) ≤
      200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hLc).mpr hshell) (sq_nonneg M)
    nlinarith
  change (∑ x, g x ^ 2) / L.carrier.card ≤
    (𝔼 x ∈ L.carrier, g x ^ 2) + 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2
  calc
    _ ≤ ((∑ x ∈ L.carrier, g x ^ 2) + M ^ 2 * ((U.card : ℝ) - L.carrier.card)) /
        L.carrier.card := div_le_div_of_nonneg_right hsum hLc.le
    _ = (𝔼 x ∈ L.carrier, g x ^ 2) +
        M ^ 2 * (((U.card : ℝ) - L.carrier.card) / L.carrier.card) := by
      rw [Finset.expect_eq_sum_div_card, add_div]
      ring
    _ ≤ _ := add_le_add le_rfl herror

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal

variable {N : ℕ} [NeZero N]

def whole : Set N := ofFrequencies {0} 1 (by norm_num)

@[simp] theorem rank_whole : (whole : Set N).rank = 1 := by simp [whole]

@[simp] theorem radius_whole : (whole : Set N).radius = 1 := rfl

@[simp] theorem carrier_whole : (whole : Set N).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [whole, mem_carrier, ofFrequencies]

theorem exists_controlled_regular_subdilate (B : Set N) (hB : 0 < B.radius)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : Set N, C.frequencies = B.frequencies ∧ C.IsRankRegular ∧
      (r : ℝ) * B.radius / 2 ≤ C.radius ∧ C.radius ≤ r * B.radius ∧
      C.carrier ⊆ (B.ndilate r).carrier ∧
      ((r : ℝ) / 4) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ C.carrier.card := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hB0 : 0 < (B.ndilate r).radius := by
    rw [radius_ndilate]
    exact mul_pos hrR hB
  obtain ⟨rho, hrho0, hrho1, hreg⟩ := exists_rankRegular_ndilate (B.ndilate r) hB0
  let C := (B.ndilate r).ndilate rho
  have hrho0R : (1 / 2 : ℝ) ≤ rho := by exact_mod_cast hrho0
  have hrho1R : (rho : ℝ) ≤ 1 := by exact_mod_cast hrho1
  have hC : C.radius = (rho : ℝ) * ((r : ℝ) * B.radius) := by simp only [C, radius_ndilate]
  refine ⟨C, rfl, hreg, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · have h := carrier_ndilate_mono (B := B.ndilate r) hrho1
    simpa only [ndilate_one] using h
  · have hprod : 0 < (rho : ℝ) * r := mul_pos (by linarith) hrR
    have hprod1 : (rho : ℝ) * r ≤ 1 := by nlinarith
    have hvol := relative_card_lower_bound B hB hprod hprod1
    have hlower : (r : ℝ) / 4 ≤ ((rho : ℝ) * r) / 2 := by nlinarith
    have hcost := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ r / 4 by positivity) hlower (4 * B.rank))
      (Nat.cast_nonneg B.carrier.card : (0 : ℝ) ≤ B.carrier.card)
    have hfull := hcost.trans hvol
    simpa only [C, ndilate, dilate_dilate] using hfull

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem average_sub_le_of_upperApprox
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) {W epsilon : ℝ} (hW : 0 ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W) (z : ZMod N)
    (hcompare : (𝔼 x, B.upperApprox rho (x - z) * (f x - g x)) ≤ epsilon) :
    (𝔼 x ∈ B.carrier, (f (z + x) - g (z + x))) ≤
      (N : ℝ) / B.carrier.card * epsilon + W * (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) := by
  have hmean : (𝔼 x, B.upperApprox rho x * (f (z + x) - g (z + x))) ≤ epsilon := by
    calc
      _ = 𝔼 x, B.upperApprox rho (x - z) * (f x - g x) := by
        apply Fintype.expect_equiv (Equiv.addLeft z)
        intro x
        simp
      _ ≤ epsilon := hcompare
  have hgap : (𝔼 x, (B.upperApprox rho x - B.lowerApprox rho x)) ≤
      (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) *
        ((B.carrier.card : ℝ) / Fintype.card (ZMod N)) := by
    simpa only [ZMod.card] using B.mean_approximation_gap_le hBpos hB rho hrho hsmall
  have h := local_average_le_of_approximation B.carrier B.carrier_nonempty
    (fun x => f (z + x)) (fun x => g (z + x)) (B.lowerApprox rho) (B.upperApprox rho)
    hW (fun x => hf (z + x)) (fun x => hg (z + x))
    (B.approximation_sandwich hBpos rho hrho) hmean hgap
  simpa only [ZMod.card] using h

theorem sum_average_sub_le_of_upperApprox
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) {W epsilon : ℝ} (hW : 0 ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hcompare : ∀ z, (𝔼 x, B.upperApprox rho (x - z) * (f x - g x)) ≤ epsilon)
    (z : ZMod N) :
    (𝔼 s ∈ B.carrier, 𝔼 t ∈ B.carrier, (f (z + s + t) - g (z + s + t))) ≤
      (N : ℝ) / B.carrier.card * epsilon + W * (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) := by
  have h := Finset.expect_le_expect (fun s (_ : s ∈ B.carrier) =>
    B.average_sub_le_of_upperApprox hBpos hB rho hrho hsmall f g hW hf hg (z + s) (hcompare (z + s)))
  simpa only [Finset.expect_const B.carrier_nonempty] using h

theorem small_sum_average_of_upperApprox
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (f g : ZMod N → ℝ) {W eta epsilon : ℝ} (hW : 0 ≤ W) (heta : 0 < eta)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hepsilon : epsilon ≤ (eta / 2) * ((B.carrier.card : ℝ) / N)) :
    let rho := localizedAverageScale B.rank W (eta / 2)
    (∀ z, (𝔼 x, B.upperApprox rho (x - z) * (f x - g x)) ≤ epsilon) →
      ∀ z, (𝔼 s ∈ B.carrier, 𝔼 t ∈ B.carrier, (f (z + s + t) - g (z + s + t))) ≤ eta := by
  intro rho hcompare z
  obtain ⟨hrho, hsmall, herror⟩ := localizedAverageScale_spec B.rank hW
    (show 0 < eta / 2 by positivity)
  change 0 < rho at hrho
  change rho ≤ _ at hsmall
  change W * (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) ≤ eta / 2 at herror
  have h := B.sum_average_sub_le_of_upperApprox hBpos hB rho hrho hsmall f g hW hf hg hcompare z
  have hcard : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have heps : (N : ℝ) / B.carrier.card * epsilon ≤ eta / 2 := by
    calc
      _ ≤ (N : ℝ) / B.carrier.card * ((eta / 2) * ((B.carrier.card : ℝ) / N)) :=
        mul_le_mul_of_nonneg_left hepsilon (by positivity)
      _ = eta / 2 := by field_simp
  linarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem carrier_eq_univ_of_rank_zero (B : Set N) (hB : B.rank = 0) :
    B.carrier = Finset.univ := by
  have hfreq : B.frequencies = ∅ := Finset.card_eq_zero.mp hB
  apply Finset.eq_univ_of_forall
  intro x
  simp [mem_carrier, hfreq]

@[simp] theorem carrier_ndilate_whole (t : ℝ≥0) :
    ((whole : Set N).ndilate t).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [mem_carrier, whole, ndilate, ofFrequencies, dilate]

theorem isRankRegular_whole : (whole : Set N).IsRankRegular := by
  intro kappa _
  simp only [rank_whole, max_self, Nat.mul_one, Nat.cast_ofNat, carrier_whole,
    carrier_ndilate_whole]
  have hcard : (0 : ℝ) ≤ (Finset.univ : Finset (ZMod N)).card := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg kappa.coe_nonneg hcard]

theorem exists_bounded_presentation (B : Set N) (hB : B.IsRankRegular)
    (hBpos : 0 < B.radius) {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {w : ℝ} (hw : w ≤ 1) (hwidth : w ≤ B.radius) :
    ∃ C : Set N, C.carrier = B.carrier ∧ C.IsRankRegular ∧
      0 < C.radius ∧ 1 ≤ C.rank ∧ C.rank ≤ d ∧ w ≤ C.radius ∧ C.radius ≤ 2 := by
  by_cases hwhole : B.rank = 0 ∨ 2 ≤ B.radius
  · have hcarrier : B.carrier = Finset.univ := hwhole.elim
      (carrier_eq_univ_of_rank_zero B) (carrier_eq_univ_of_two_le_radius B)
    refine ⟨whole, ?_, isRankRegular_whole, ?_, ?_, ?_, ?_, ?_⟩
    · rw [carrier_whole, hcarrier]
    · norm_num
    · norm_num
    · simpa only [rank_whole] using hd
    · simpa only [radius_whole] using hw
    · norm_num
  · push Not at hwhole
    exact ⟨B, rfl, hB, hBpos, by omega, hrank, hwidth, hwhole.2.le⟩

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

noncomputable def torusUpperApprox (B : Set N) (rho : ℝ≥0) :
    (B.frequencies → CircleFourier.Circle) → ℝ :=
  torusChordCutoff B.radius (B.approximationWidth rho)

noncomputable def torusLowerApprox (B : Set N) (rho : ℝ≥0) :
    (B.frequencies → CircleFourier.Circle) → ℝ :=
  torusChordCutoff (B.radius - (rho : ℝ) * B.radius) (B.approximationWidth rho)

theorem torus_approximation_ranges (B : Set N) (rho : ℝ≥0) (v : B.frequencies → CircleFourier.Circle) :
    (0 ≤ B.torusUpperApprox rho v ∧ B.torusUpperApprox rho v ≤ 1) ∧
      (0 ≤ B.torusLowerApprox rho v ∧ B.torusLowerApprox rho v ≤ 1) :=
  ⟨torusChordCutoff_range _ _ _, torusChordCutoff_range _ _ _⟩

theorem torus_approximations_lipschitz (B : Set N) (hB : 0 < B.radius)
    (rho : ℝ≥0) (hrho : 0 < rho) :
    LipschitzWith (((B.rank : ℝ≥0) * (B.approximationWidth rho)⁻¹) * CircleFourier.characterLipConstant)
      (B.torusUpperApprox rho) ∧
    LipschitzWith (((B.rank : ℝ≥0) * (B.approximationWidth rho)⁻¹) * CircleFourier.characterLipConstant)
      (B.torusLowerApprox rho) := by
  constructor <;> simpa only [rank, Fintype.card_coe, torusUpperApprox, torusLowerApprox] using
    torusChordCutoff_lipschitz (ι := B.frequencies) _ _ (B.approximationWidth_pos hB rho hrho)

theorem exists_torus_approximation_orbit (B : Set N) (rho : ℝ≥0) :
    ∃ theta : B.frequencies → ℝ, ∀ x z : ZMod N,
      B.torusUpperApprox rho
          (fun r => ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle)) =
        B.upperApprox rho (x - z) ∧
      B.torusLowerApprox rho
          (fun r => ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle)) =
        B.lowerApprox rho (x - z) := by
  obtain ⟨theta, htheta⟩ := exists_real_frequency_phases B
  refine ⟨theta, ?_⟩
  intro x z
  have hcoords :
      (fun r : B.frequencies => CircleFourier.character
        ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle)) =
      (fun r : B.frequencies => character r (x - z)) := funext (htheta x z)
  constructor <;> simp only [torusUpperApprox, torusLowerApprox, torusChordCutoff,
    upperApprox, lowerApprox, hcoords]

end Erdos3.CyclicBohr.Set

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AuxiliaryIntervalCells
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def intervalAuxiliaryCell (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N)
    (M d : ℕ) (hd : 0 < d) (u r b : ℤ)
    (hbase : ∀ x : ℤ, x ≡ b [ZMOD r] → x ≡ u [ZMOD (M : ℤ)])
    (x : ↥(Finset.filter (fun x => x ≡ b [ZMOD r]) (Finset.Ico a (a + N)))) :
    P.Label × CompatibleAuxResidue M d u :=
  (intervalResidueCell a P r b x,
    compatibleAuxResidueOfPoint M d hd u x.val (hbase x.val (Finset.mem_filter.mp x.property).2))

theorem intervalAuxiliaryCell_eq_iff (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (M d : ℕ) (hd : 0 < d) (u r b : ℤ)
    (hbase : ∀ x : ℤ, x ≡ b [ZMOD r] → x ≡ u [ZMOD (M : ℤ)])
    (x : ↥(Finset.filter (fun x => x ≡ b [ZMOD r]) (Finset.Ico a (a + N))))
    (k : P.Label × CompatibleAuxResidue M d u) :
    intervalAuxiliaryCell a P M d hd u r b hbase x = k ↔
      (intervalCellLower a P k.1 ≤ x.val ∧ x.val < intervalCellUpper a P k.1) ∧
        x.val ≡ (k.2.val.val : ℤ) [ZMOD (d : ℤ)] := by
  rcases k with ⟨j, v⟩
  simp only [intervalAuxiliaryCell, Prod.mk.injEq, intervalResidueCell_eq_iff a P hstep,
    compatibleAuxResidueOfPoint_eq_iff]

noncomputable def intervalAuxiliaryCellEquiv (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (hpos : ∀ k, 0 < P.length k)
    (M d : ℕ) (hd : 0 < d) (u r b : ℤ)
    (hbase : ∀ x : ℤ, x ≡ b [ZMOD r] → x ≡ u [ZMOD (M : ℤ)])
    (k : P.Label × CompatibleAuxResidue M d u) (R c : ℤ)
    (hcombine : ∀ x : ℤ,
      (x ≡ b [ZMOD r] ∧ x ≡ (k.2.val.val : ℤ) [ZMOD (d : ℤ)]) ↔ x ≡ c [ZMOD R]) :
    {x : ↥(Finset.filter (fun x => x ≡ b [ZMOD r]) (Finset.Ico a (a + N))) //
      intervalAuxiliaryCell a P M d hd u r b hbase x = k} ≃
      ↥(Finset.filter (fun x => x ≡ c [ZMOD R])
        (Finset.Ico (intervalCellLower a P k.1) (intervalCellUpper a P k.1))) where
  toFun x := by
    have hx := (intervalAuxiliaryCell_eq_iff a P hstep M d hd u r b hbase x.val k).mp x.property
    exact ⟨x.val.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx.1,
      (hcombine x.val.val).mp ⟨(Finset.mem_filter.mp x.val.property).2, hx.2⟩⟩⟩
  invFun x := by
    have hx := Finset.mem_filter.mp x.property
    have hinterval := Finset.mem_Ico.mp hx.1
    have hr := (hcombine x.val).mpr hx.2
    have hend := P.end_le_of_step_one hstep k.1 (hpos k.1)
    have hend' : (P.start k.1 : ℤ) + P.length k.1 ≤ N := by exact_mod_cast hend
    have hstart : (0 : ℤ) ≤ P.start k.1 := Int.natCast_nonneg _
    have houter : x.val ∈ Finset.Ico a (a + N) := by
      simp only [intervalCellLower, intervalCellUpper] at hinterval
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    let y : ↥(Finset.filter (fun z => z ≡ b [ZMOD r]) (Finset.Ico a (a + N))) :=
      ⟨x.val, Finset.mem_filter.mpr ⟨houter, hr.1⟩⟩
    exact ⟨y, (intervalAuxiliaryCell_eq_iff a P hstep M d hd u r b hbase y k).mpr
      ⟨hinterval, hr.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AuxiliaryBoxPartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

abbrev AuxiliaryBoxLabels {I : Type*} {N : I → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i)) (M d : I → ℕ) (u : I → ℤ) :=
  ∀ i, (P i).Label × CompatibleAuxResidue (M i) (d i) (u i)

noncomputable def boxAuxiliaryCell {I : Type*} (a : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (M d : I → ℕ) (hd : ∀ i, 0 < d i)
    (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (x : IntegerResidueBox a (fun i => a i + N i) r b) : AuxiliaryBoxLabels P M d u :=
  fun i => intervalAuxiliaryCell (a i) (P i) (M i) (d i) (hd i) (u i) (r i) (b i) (hbase i) (x i)

noncomputable def boxAuxiliaryCellEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (k : AuxiliaryBoxLabels P M d u) (R c : I → ℤ)
    (hcombine : ∀ i (x : ℤ),
      (x ≡ b i [ZMOD r i] ∧ x ≡ ((k i).2.val.val : ℤ) [ZMOD (d i : ℤ)]) ↔ x ≡ c i [ZMOD R i]) :
    ↥(partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k) ≃
      IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1) R c := by
  let e₁ : ↥(partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k) ≃
      {x : IntegerResidueBox a (fun i => a i + N i) r b //
        ∀ i, intervalAuxiliaryCell (a i) (P i) (M i) (d i) (hd i)
          (u i) (r i) (b i) (hbase i) (x i) = k i} :=
    Equiv.subtypeEquivRight (fun x => by
      simp only [mem_partitionCell, boxAuxiliaryCell, funext_iff])
  exact e₁.trans (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight (fun i =>
    intervalAuxiliaryCellEquiv (a i) (P i) (hstep i) (hpos i) (M i) (d i) (hd i)
      (u i) (r i) (b i) (hbase i) (k i) (R i) (c i) (hcombine i))))

theorem boxAuxiliaryCell_card {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (k : AuxiliaryBoxLabels P M d u) (R c : I → ℤ)
    (hcombine : ∀ i (x : ℤ),
      (x ≡ b i [ZMOD r i] ∧ x ≡ ((k i).2.val.val : ℤ) [ZMOD (d i : ℤ)]) ↔ x ≡ c i [ZMOD R i]) :
    (partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k).card =
      rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1) R c := by
  have he := Fintype.card_congr (boxAuxiliaryCellEquiv a N P hstep hpos M d hd u r b hbase k R c hcombine)
  calc
    _ = Fintype.card (IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1) R c) := by
      simpa only [Fintype.card_coe] using he
    _ = _ := (rectangularResidueCount_eq_card _ _ _ _).symm

theorem boxAuxiliaryCell_mixture {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (R : I → ℤ) (c : AuxiliaryBoxLabels P M d u → I → ℤ)
    (hcombine : ∀ k i (x : ℤ),
      (x ≡ b i [ZMOD r i] ∧ x ≡ ((k i).2.val.val : ℤ) [ZMOD (d i : ℤ)]) ↔ x ≡ c k i [ZMOD R i])
    (f : IntegerResidueBox a (fun i => a i + N i) r b → ℂ) :
    (𝔼 x, f x) = ∑ k : AuxiliaryBoxLabels P M d u,
      ((rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i).1)
          (fun i => intervalCellUpper (a i) (P i) (k i).1) R (c k) : ℝ) /
        (∑ j : AuxiliaryBoxLabels P M d u, (rectangularResidueCount
          (fun i => intervalCellLower (a i) (P i) (j i).1)
          (fun i => intervalCellUpper (a i) (P i) (j i).1) R (c j) : ℝ)) : ℂ) *
      (𝔼 x ∈ partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k, f x) := by
  have hcard (k : AuxiliaryBoxLabels P M d u) :=
    boxAuxiliaryCell_card a N P hstep hpos M d hd u r b hbase k R (c k) (hcombine k)
  simpa only [hcard] using
    complex_expect_partition_count_weights (boxAuxiliaryCell a N P M d hd u r b hbase) f

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AuxiliaryBoxLaws
noncomputable section
namespace OAI

section

namespace Erdos3

theorem refinedResidue_implies_base (M J : ℕ) (u w : ℤ)
    (hw : w ≡ u [ZMOD (M : ℤ)]) (x : ℤ) (hx : x ≡ w [ZMOD (M * J : ℕ)]) :
    x ≡ u [ZMOD (M : ℤ)] :=
  (Int.ModEq.of_dvd (by exact_mod_cast dvd_mul_right M J) hx).trans hw

noncomputable def baseAuxiliaryBoxCell {I : Type*} (a : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (M d : I → ℕ) (hd : ∀ i, 0 < d i)
    (u : I → ℤ) :
    IntegerResidueBox a (fun i => a i + N i) (fun i => (M i : ℤ)) u → AuxiliaryBoxLabels P M d u :=
  boxAuxiliaryCell a N P M d hd u (fun i => (M i : ℤ)) u (fun _ _ hx => hx)

noncomputable def refinedAuxiliaryBoxCell {I : Type*} (a : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (M d J : I → ℕ) (hd : ∀ i, 0 < d i)
    (u w : I → ℤ) (hw : ∀ i, w i ≡ u i [ZMOD (M i : ℤ)]) :
    IntegerResidueBox a (fun i => a i + N i) (fun i => (M i * J i : ℕ)) w → AuxiliaryBoxLabels P M d u :=
  boxAuxiliaryCell a N P M d hd u (fun i => (M i * J i : ℕ)) w
    (fun i => refinedResidue_implies_base (M i) (J i) (u i) (w i) (hw i))

theorem auxiliaryBoxLabels_nonempty {I : Type*} {N : I → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i)) (hP : Nonempty (∀ i, (P i).Label))
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u : I → ℤ) :
    Nonempty (AuxiliaryBoxLabels P M d u) := by
  obtain ⟨k⟩ := hP
  exact ⟨fun i => (k i, compatibleAuxResidueOfPoint (M i) (d i) (hd i)
    (u i) (u i) (Int.ModEq.refl (u i)))⟩

theorem baseAuxiliaryBoxCell_card {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u : I → ℤ) (k : AuxiliaryBoxLabels P M d u) :
    (partitionCell (baseAuxiliaryBoxCell a N P M d hd u) k).card =
      rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1)
        (fun i => (Nat.lcm (M i) (d i) : ℤ)) (fun i => (k i).2.baseValue) :=
  boxAuxiliaryCell_card a N P hstep hpos M d hd u (fun i => (M i : ℤ)) u
    (fun _ _ hx => hx) k (fun i => (Nat.lcm (M i) (d i) : ℤ)) (fun i => (k i).2.baseValue)
    (fun i => (k i).2.baseConstraint_iff)

theorem refinedAuxiliaryBoxCell_card {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d J : I → ℕ) (hd : ∀ i, 0 < d i) (u w : I → ℤ)
    (hw : ∀ i, w i ≡ u i [ZMOD (M i : ℤ)]) (hcop : ∀ i, (M i * d i).Coprime (J i))
    (k : AuxiliaryBoxLabels P M d u) :
    (partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k).card =
      rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1)
        (fun i => (Nat.lcm (M i) (d i) * J i : ℕ))
        (fun i => (k i).2.refinedValue (hcop i) (w i)) :=
  boxAuxiliaryCell_card a N P hstep hpos M d hd u (fun i => (M i * J i : ℕ)) w
    (fun i => refinedResidue_implies_base (M i) (J i) (u i) (w i) (hw i)) k
    (fun i => (Nat.lcm (M i) (d i) * J i : ℕ)) (fun i => (k i).2.refinedValue (hcop i) (w i))
    (fun i => (k i).2.refinedConstraint_iff (hcop i) (w i) (hw i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.EuclideanDerivativeDensityCovolume
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem euclideanDerivative_covolume_density_bound
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ)) :
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T (fun i => (hT i).ne') scale hscale Y A l hl
    let d := finrank ℝ (shortVectorSpan Λ ρ)
    ZLattice.covolume (shortVectorLattice Λ ρ) ≤
      (((d : ℝ) + 2) * ρ) ^ d / (δ * ∏ i, T i) := by
  obtain ⟨P, hcard, hP⟩ := exists_bounded_derivativeGridPoint_family T
    (fun i => (hT i).ne') scale Y (LinearMap.toMatrix' A.toLinearMap) l H 0 R
    (fun h hh => ⟨r h, hr h hh, by simpa only [sub_zero] using hnorm h hh⟩)
  apply euclideanDerivativeLattice_covolume_le T (fun i => (hT i).ne') scale hscale
    Y A l hl R (δ * ∏ i, T i) hR (mul_pos hδ (Finset.prod_pos (fun i _ => hT i))) P hP
  simpa only [hcard] using hdense

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedQuotientSection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

section Algebra

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
  (hP : P = Submodule.span K (b '' S))

noncomputable def supportedQuotientSection : (V ⧸ P) →ₗ[K] V :=
  (supportedQuotientBasis b P S hP).constr K (fun i => b i.val)

@[simp] theorem supportedQuotientSection_basis (i : {i // i ∉ S}) :
    supportedQuotientSection b P S hP (supportedQuotientBasis b P S hP i) = b i.val :=
  Basis.constr_basis _ _ _ i

theorem supportedQuotientSection_rightInverse (x : V ⧸ P) :
    P.mkQ (supportedQuotientSection b P S hP x) = x := by
  have he : P.mkQ.comp (supportedQuotientSection b P S hP) = LinearMap.id := by
    apply (supportedQuotientBasis b P S hP).ext
    intro i
    change P.mkQ (supportedQuotientSection b P S hP
      (supportedQuotientBasis b P S hP i)) = supportedQuotientBasis b P S hP i
    rw [supportedQuotientSection_basis, supportedQuotientBasis_apply]
  exact DFunLike.congr_fun he x

theorem supportedQuotientSection_coordinate (x : V ⧸ P) (i : {i // i ∉ S}) :
    b.repr (supportedQuotientSection b P S hP x) i =
      (supportedQuotientBasis b P S hP).repr x i := by
  rw [← supportedQuotientBasis_repr_mk b P S hP, supportedQuotientSection_rightInverse]

theorem supportedQuotientSection_coordinate_zero (x : V ⧸ P) (i : ι) (hi : i ∈ S) :
    b.repr (supportedQuotientSection b P S hP x) i = 0 := by
  have he : (b.coord i).comp (supportedQuotientSection b P S hP) = 0 := by
    apply (supportedQuotientBasis b P S hP).ext
    intro j
    change b.repr (supportedQuotientSection b P S hP
      (supportedQuotientBasis b P S hP j)) i = 0
    rw [supportedQuotientSection_basis, b.repr_self]
    apply Finsupp.single_eq_of_ne
    exact fun hij => j.property (hij ▸ hi)
  exact DFunLike.congr_fun he x

end Algebra

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V]
  (b : Basis ι ℚ V) (P : Submodule ℚ V) (S : Set ι)
  (hP : P = Submodule.span ℚ (b '' S))

theorem realSupportedQuotientSection_rightInverse (x : ℝ ⊗[ℚ] (V ⧸ P)) :
    P.mkQ.baseChange ℝ ((supportedQuotientSection b P S hP).baseChange ℝ x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      supportedQuotientSection_rightInverse]

theorem realSupportedQuotientSection_coordinate
    (x : ℝ ⊗[ℚ] (V ⧸ P)) (i : {i // i ∉ S}) :
    (b.baseChange ℝ).repr ((supportedQuotientSection b P S hP).baseChange ℝ x) i =
      ((supportedQuotientBasis b P S hP).baseChange ℝ).repr x i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul, supportedQuotientSection_coordinate]

theorem realSupportedQuotientSection_coordinate_zero
    (x : ℝ ⊗[ℚ] (V ⧸ P)) (i : ι) (hi : i ∈ S) :
    (b.baseChange ℝ).repr ((supportedQuotientSection b P S hP).baseChange ℝ x) i = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      supportedQuotientSection_coordinate_zero b P S hP x i hi]
    exact zero_smul ℚ r

theorem realSupportedQuotientSection_norm [Fintype ι] [DecidablePred (· ∈ S)]
    (x : ℝ ⊗[ℚ] (V ⧸ P)) :
    ‖(b.baseChange ℝ).equivFun ((supportedQuotientSection b P S hP).baseChange ℝ x)‖ =
      ‖((supportedQuotientBasis b P S hP).baseChange ℝ).equivFun x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    by_cases hi : i ∈ S
    · rw [Basis.equivFun_apply, realSupportedQuotientSection_coordinate_zero b P S hP x i hi,
        norm_zero]
      exact norm_nonneg _
    · rw [Basis.equivFun_apply,
        realSupportedQuotientSection_coordinate b P S hP x ⟨i, hi⟩]
      exact norm_le_pi_norm (((supportedQuotientBasis b P S hP).baseChange ℝ).equivFun x) ⟨i, hi⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Basis.equivFun_apply, ← realSupportedQuotientSection_coordinate b P S hP x i]
    exact norm_le_pi_norm ((b.baseChange ℝ).equivFun
      ((supportedQuotientSection b P S hP).baseChange ℝ x)) i.val

theorem realSupportedQuotientSection_grid [Fintype ι] [DecidablePred (· ∈ S)]
    (l : ℕ) (x : ℝ ⊗[ℚ] (V ⧸ P))
    (hx : ((supportedQuotientBasis b P S hP).baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    (b.baseChange ℝ).equivFun ((supportedQuotientSection b P S hP).baseChange ℝ x) ∈
      realDenominatorGrid l := by
  classical
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun i => if hi : i ∈ S then 0 else v ⟨i, hi⟩, ?_⟩
  funext i
  change ((if hi : i ∈ S then 0 else v ⟨i, hi⟩ : ℤ) : ℝ) =
    (l : ℝ) * (b.baseChange ℝ).repr ((supportedQuotientSection b P S hP).baseChange ℝ x) i
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, realSupportedQuotientSection_coordinate_zero b P S hP x i hi]
    simp only [Int.cast_zero, mul_zero]
  · rw [dite_eq_right hi, realSupportedQuotientSection_coordinate b P S hP x ⟨i, hi⟩]
    exact congrFun hv ⟨i, hi⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReindexedDerivativePoints
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem pi_norm_comp_equiv {ι : Type*} [Fintype ι] (x : ι → ℝ) (e : Equiv.Perm ι) :
    ‖x ∘ e‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm x (e i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h := norm_le_pi_norm (x ∘ e) (e.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

theorem derivativeGridPoint_reindex {σ κ : Type*} [Fintype κ]
    (T : σ → ℝ) (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ))
    (A : Matrix κ κ ℝ) (e : Equiv.Perm κ) (h : σ → ℤ) (r : κ → ℝ) :
    derivativeGridPoint T (scale ∘ e) ((LinearMap.funLeft ℝ ℝ e).comp Y)
      (A.submatrix e e) h (r ∘ e) =
        ((derivativeGridPoint T scale Y A h r).1, (derivativeGridPoint T scale Y A h r).2 ∘ e) := by
  have hm : (A.submatrix e e) *ᵥ (r ∘ e) = (A *ᵥ r) ∘ e := by
    simp only [Matrix.submatrix_mulVec_equiv, Function.comp_def, Equiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext i
    change scale (e i) * (Y (fun j => (h j : ℝ)) (e i) - ((A.submatrix e e) *ᵥ (r ∘ e)) i) =
      scale (e i) * (Y (fun j => (h j : ℝ)) (e i) - (A *ᵥ r) (e i))
    rw [hm]
    rfl

theorem derivativeGridPoint_reindex_norm {σ κ : Type*} [Fintype σ] [Fintype κ]
    (T : σ → ℝ) (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ))
    (A : Matrix κ κ ℝ) (e : Equiv.Perm κ) (h : σ → ℤ) (r : κ → ℝ) :
    ‖derivativeGridPoint T (scale ∘ e) ((LinearMap.funLeft ℝ ℝ e).comp Y)
      (A.submatrix e e) h (r ∘ e)‖ = ‖derivativeGridPoint T scale Y A h r‖ := by
  rw [derivativeGridPoint_reindex, Prod.norm_def, Prod.norm_def, pi_norm_comp_equiv]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankDependentInputBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def rankDependentInputBudget (z : ℝ) : ℝ :=
  2 * z + 2 * (z + ((z + 2) ^ 3 + (z + 2) ^ 36)) +
    ((z + 2) ^ 3 + (z + 2) ^ 18 + z) + 2

theorem rankDependentInputBudget_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ rankDependentInputBudget z ∧ z ≤ rankDependentInputBudget z ∧
      2 * z ≤ rankDependentInputBudget z ∧
      2 * (z + ((z + 2) ^ 3 + (z + 2) ^ 36)) ≤ rankDependentInputBudget z ∧
      2 * (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) ≤
        Real.exp (rankDependentInputBudget z) := by
  let D := 2 * (z + ((z + 2) ^ 3 + (z + 2) ^ 36))
  let L := (z + 2) ^ 3 + (z + 2) ^ 18 + z
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hzL : z ≤ L := by
    dsimp only [L]
    have h₁ : 0 ≤ (z + 2) ^ 3 := by positivity
    have h₂ : 0 ≤ (z + 2) ^ 18 := by positivity
    linarith
  have hL : 0 ≤ L := hz.trans hzL
  have hbudget : rankDependentInputBudget z = 2 * z + D + L + 2 := rfl
  have hLbudget : L + 2 ≤ rankDependentInputBudget z := by rw [hbudget]; linarith
  refine ⟨by rw [hbudget]; linarith, by rw [hbudget]; linarith,
    by rw [hbudget]; linarith, ?_, ?_⟩
  · change D ≤ _
    rw [hbudget]
    linarith
  · have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsum : Real.exp z + Real.exp L ≤ Real.exp (L + 1) := by
      calc
        Real.exp z + Real.exp L ≤ 2 * Real.exp L := by
          linarith [Real.exp_le_exp.mpr hzL]
        _ ≤ Real.exp 1 * Real.exp L := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ = Real.exp (L + 1) := (mul_comm _ _).trans (Real.exp_add L 1).symm
    calc
      2 * (Real.exp z + Real.exp L) ≤ 2 * Real.exp (L + 1) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ Real.exp 1 * Real.exp (L + 1) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp (L + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (rankDependentInputBudget z) := Real.exp_le_exp.mpr hLbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.TranslatedBohrDifference
noncomputable section
namespace OAI

section

open _root_.Finset
open scoped BigOperators

namespace Erdos3

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def massCoeff (w : G → ℝ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x : G, (w x : ℂ) * ψ x

theorem massCoeff_realUniformMass (A : Finset G) (ψ : AddChar G ℂ) :
    massCoeff (realUniformMass A) ψ =
      ((A.card : ℝ)⁻¹ : ℂ) * Chang.spectrumSum A ψ := by
  calc
    massCoeff (realUniformMass A) ψ =
        ∑ x ∈ A, ((A.card : ℝ)⁻¹ : ℂ) * ψ x := by
      rw [massCoeff, ← Finset.sum_subset (s₁ := A) (s₂ := Finset.univ)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [realUniformMass, hx]
      · simp
      · intro x hxU hxA
        simp [realUniformMass, hxA]
    _ = ((A.card : ℝ)⁻¹ : ℂ) * Chang.spectrumSum A ψ := by
      rw [Chang.spectrumSum, Finset.mul_sum]

theorem norm_massCoeff_realUniformMass_lt_half_of_not_mem_largeSpectrum
    (A : Finset G) (hA : A.Nonempty) (ψ : AddChar G ℂ)
    (hψ : ψ ∉ Chang.largeSpectrum A (1 / 2)) :
    ‖massCoeff (realUniformMass A) ψ‖ < 1 / 2 := by
  have hcard : (0 : ℝ) < A.card := by
    exact_mod_cast hA.card_pos
  have hspectrum :
      ‖Chang.spectrumSum A ψ‖ < (1 / 2 : ℝ) * A.card := by
    apply lt_of_not_ge
    intro h
    exact hψ (Chang.mem_largeSpectrum.mpr h)
  calc
    ‖massCoeff (realUniformMass A) ψ‖ =
        (A.card : ℝ)⁻¹ * ‖Chang.spectrumSum A ψ‖ := by
      rw [massCoeff_realUniformMass, norm_mul]
      simp [norm_inv]
    _ < (A.card : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * A.card) :=
      mul_lt_mul_of_pos_left hspectrum (inv_pos.mpr hcard)
    _ = 1 / 2 := by field_simp

omit [DecidableEq G] in

theorem massCoeff_massConvolution (f g : G → ℝ) (ψ : AddChar G ℂ) :
    massCoeff (massConvolution f g) ψ = massCoeff f ψ * massCoeff g ψ := by
  unfold massCoeff massConvolution
  push_cast
  calc
    ∑ x : G, (∑ y : G, (f y : ℂ) * (g (x - y) : ℂ)) * ψ x =
        ∑ x : G, ∑ y : G, (f y : ℂ) * (g (x - y) : ℂ) * ψ x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_mul]
    _ = ∑ y : G, ∑ x : G, (f y : ℂ) * (g (x - y) : ℂ) * ψ x :=
      Finset.sum_comm
    _ =
        ∑ y : G, ((f y : ℂ) * ψ y) *
          ∑ z : G, (g z : ℂ) * ψ z := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
      have hψ : ψ z = ψ y * ψ (z - y) := by
        calc
          ψ z = ψ (y + (z - y)) := congrArg ψ (by simp)
          _ = ψ y * ψ (z - y) := AddChar.map_add_eq_mul ψ y (z - y)
      simp only [Equiv.subRight_apply]
      rw [hψ]
      ring
    _ = (∑ y : G, (f y : ℂ) * ψ y) *
        ∑ z : G, (g z : ℂ) * ψ z := by
      simpa using
        (Finset.sum_mul (univ : Finset G) (fun y ↦ (f y : ℂ) * ψ y)
          (∑ z : G, (g z : ℂ) * ψ z)).symm

theorem massCoeff_convolutionPower (f : G → ℝ) (ψ : AddChar G ℂ) :
    ∀ n, massCoeff (convolutionPower f n) ψ = massCoeff f ψ ^ n := by
  intro n
  induction n with
  | zero =>
      unfold massCoeff
      rw [Fintype.sum_eq_single 0]
      · simp [realUniformMass]
      · intro y hy
        simp [realUniformMass, hy]
  | succ n ihn =>
      rw [convolutionPower_succ, massCoeff_massConvolution, ihn, pow_succ]

omit [DecidableEq G] in

theorem norm_massCoeff_le_sum {w : G → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ψ : AddChar G ℂ) :
    ‖massCoeff w ψ‖ ≤ ∑ x : G, w x := by
  unfold massCoeff
  calc
    ‖∑ x : G, (w x : ℂ) * ψ x‖ ≤
        ∑ x : G, ‖(w x : ℂ) * ψ x‖ := norm_sum_le _ _
    _ = ∑ x : G, w x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hw x]

end

end Erdos3

end

section

open _root_.Finset
open scoped BigOperators NNReal

namespace Erdos3

noncomputable section

variable {N : ℕ} [NeZero N]

theorem convolutionPower_realUniformMass_support
    (B : CyclicBohr.Set N) (σ : ℝ≥0) :
    ∀ n x, convolutionPower (realUniformMass (B.ndilate σ).carrier) n x ≠ 0 →
      x ∈ (B.ndilate ((n : ℝ≥0) * σ)).carrier := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx0 : x = 0 := by
        simpa using
          (realUniformMass_ne_zero_iff (singleton_nonempty 0) x).mp hx
      subst x
      simpa only [Nat.cast_zero, zero_mul, CyclicBohr.Set.mem_iff,
        CyclicBohr.Set.mem_carrier] using (B.ndilate 0).zero_mem
  | succ n ihn =>
      intro x hx
      rw [convolutionPower_succ, massConvolution] at hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hypow : convolutionPower (realUniformMass (B.ndilate σ).carrier) n y ≠ 0 :=
        (mul_ne_zero_iff.mp hy).1
      have hysmall : realUniformMass (B.ndilate σ).carrier (x - y) ≠ 0 :=
        (mul_ne_zero_iff.mp hy).2
      have hyB := ihn y hypow
      have hxyB : x - y ∈ (B.ndilate σ).carrier :=
        (realUniformMass_ne_zero_iff
          (B.ndilate σ).carrier_nonempty (x - y)).mp hysmall
      have hadd := CyclicBohr.Set.add_mem_ndilate hyB hxyB
      have hxsum : y + (x - y) = x := by simp
      rw [hxsum] at hadd
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        CyclicBohr.Set.mem_iff, CyclicBohr.Set.mem_carrier] using hadd

def bohrSmoothingMeasure (B : CyclicBohr.Set N) (σ : ℝ≥0) (n : ℕ) : (ZMod N) → ℝ :=
  massConvolution
    (realUniformMass (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier)
    (convolutionPower (realUniformMass (B.ndilate σ).carrier) n)

theorem bohrSmoothingMeasure_nonneg (B : CyclicBohr.Set N) (σ : ℝ≥0) (n : ℕ) (x : (ZMod N)) :
    0 ≤ bohrSmoothingMeasure B σ n x := by
  exact massConvolution_nonneg
    (realUniformMass_nonneg _)
    (convolutionPower_nonneg (realUniformMass_nonneg _) n) x

theorem sum_bohrSmoothingMeasure (B : CyclicBohr.Set N) (σ : ℝ≥0) (n : ℕ) :
    ∑ x : (ZMod N), bohrSmoothingMeasure B σ n x = 1 := by
  rw [bohrSmoothingMeasure, sum_massConvolution,
    sum_realUniformMass (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier_nonempty,
    sum_convolutionPower
      (sum_realUniformMass (B.ndilate σ).carrier_nonempty), one_mul]

theorem bohrSmoothingMeasure_apply_of_mem
    (B : CyclicBohr.Set N) (σ : ℝ≥0) (n : ℕ) {x : (ZMod N)} (hx : x ∈ B.carrier) :
    bohrSmoothingMeasure B σ n x =
      (((B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card : ℝ)⁻¹) := by
  rw [bohrSmoothingMeasure, massConvolution_comm]
  simp only [massConvolution]
  calc
    ∑ t : (ZMod N), convolutionPower (realUniformMass (B.ndilate σ).carrier) n t *
          realUniformMass (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier (x - t) =
        ∑ t : (ZMod N), convolutionPower (realUniformMass (B.ndilate σ).carrier) n t *
          (((B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hνt :
          convolutionPower (realUniformMass (B.ndilate σ).carrier) n t = 0
      · simp [hνt]
      · have htB : t ∈ (B.ndilate ((n : ℝ≥0) * σ)).carrier :=
          convolutionPower_realUniformMass_support B σ n t hνt
        have hxt : x - t ∈
            (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier := by
          exact CyclicBohr.Set.sub_mem_ndilate
            (B := B) (r := 1) (s := (n : ℝ≥0) * σ)
            (by simpa only [CyclicBohr.Set.ndilate_one, CyclicBohr.Set.mem_iff,
              CyclicBohr.Set.mem_carrier] using hx) htB
        rw [realUniformMass_apply_mem hxt]
    _ = (∑ t : (ZMod N),
          convolutionPower (realUniformMass (B.ndilate σ).carrier) n t) *
        (((B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card : ℝ)⁻¹) := by
      rw [Finset.sum_mul]
    _ = (((B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card : ℝ)⁻¹) := by
      rw [sum_convolutionPower
        (sum_realUniformMass (B.ndilate σ).carrier_nonempty)]
      simp

theorem card_dilate_one_add_le_two_mul
    {B : CyclicBohr.Set N} (hreg : B.IsRankRegular) {σ : ℝ≥0} (n : ℕ)
    (hsmall : (n : ℝ≥0) * σ ≤
      1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card ≤
      2 * B.carrier.card := by
  let κ : ℝ≥0 := (n : ℝ≥0) * σ
  let d : ℕ := 2 * max B.rank 1
  have hcards := hreg κ (by simpa [κ, d] using hsmall)
  have hfactor : (1 + 100 * (d : ℝ) * (κ : ℝ)) ≤ 2 := by
    have hsmallR : (κ : ℝ) ≤ 1 / (100 * (d : ℝ)) := by
      exact_mod_cast (show κ ≤ 1 / (100 * (d : ℝ≥0)) by
        simpa [κ, d] using hsmall)
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [d])
    calc
      1 + 100 * (d : ℝ) * (κ : ℝ) ≤
          1 + 100 * (d : ℝ) * (1 / (100 * (d : ℝ))) := by gcongr
      _ = 2 := by field_simp; ring
  have hcardR :
      ((B.ndilate (1 + κ)).carrier.card : ℝ) ≤
        2 * (B.carrier.card : ℝ) := by
    calc
      ((B.ndilate (1 + κ)).carrier.card : ℝ) ≤
          (1 + 100 * (d : ℝ) * (κ : ℝ)) * (B.carrier.card : ℝ) := by
        simpa [κ, d] using hcards.2
      _ ≤ 2 * (B.carrier.card : ℝ) := by gcongr
  exact_mod_cast hcardR

theorem realUniformMass_le_two_mul_bohrSmoothingMeasure
    {B : CyclicBohr.Set N} (hreg : B.IsRankRegular) {σ : ℝ≥0} (n : ℕ)
    (hsmall : (n : ℝ≥0) * σ ≤
      1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) (x : (ZMod N)) :
    realUniformMass B.carrier x ≤ 2 * bohrSmoothingMeasure B σ n x := by
  let κ : ℝ≥0 := (n : ℝ≥0) * σ
  by_cases hx : x ∈ B.carrier
  · rw [realUniformMass_apply_mem hx,
      bohrSmoothingMeasure_apply_of_mem B σ n hx]
    have hcard := card_dilate_one_add_le_two_mul hreg n hsmall
    have hcardR :
        (((B.ndilate (1 + κ)).carrier.card : ℕ) : ℝ) ≤
          2 * (B.carrier.card : ℝ) := by
      exact_mod_cast (show (B.ndilate (1 + κ)).carrier.card ≤
        2 * B.carrier.card by simpa [κ] using hcard)
    have hBpos : (0 : ℝ) < B.carrier.card := by
      exact_mod_cast B.carrier_nonempty.card_pos
    have hOuterPos : (0 : ℝ) < (B.ndilate (1 + κ)).carrier.card := by
      exact_mod_cast (B.ndilate (1 + κ)).carrier_nonempty.card_pos
    rw [show (1 + (n : ℝ≥0) * σ) = 1 + κ by rfl]
    have hdiv : 1 / (B.carrier.card : ℝ) ≤
        2 / ((B.ndilate (1 + κ)).carrier.card : ℝ) := by
      rw [div_le_div_iff₀ hBpos hOuterPos]
      simpa [mul_comm] using hcardR
    simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv
  · rw [realUniformMass_apply_not_mem hx]
    exact mul_nonneg (by norm_num) (bohrSmoothingMeasure_nonneg B σ n x)

theorem norm_massCoeff_bohrSmoothingMeasure_le
    (B : CyclicBohr.Set N) (σ : ℝ≥0) (n : ℕ) (ψ : AddChar (ZMod N) ℂ) :
    ‖massCoeff (bohrSmoothingMeasure B σ n) ψ‖ ≤
      ‖massCoeff (realUniformMass (B.ndilate σ).carrier) ψ‖ ^ n := by
  rw [bohrSmoothingMeasure, massCoeff_massConvolution,
    massCoeff_convolutionPower, norm_mul, norm_pow]
  have houter :
      ‖massCoeff (realUniformMass
        (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier) ψ‖ ≤ 1 := by
    simpa [sum_realUniformMass
      (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier_nonempty] using
      norm_massCoeff_le_sum
        (w := realUniformMass
          (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier)
        (realUniformMass_nonneg _) ψ
  exact mul_le_of_le_one_left (by positivity) houter

end

end Erdos3

end

section

open AddChar _root_.Finset
open scoped BigOperators NNReal

namespace Erdos3

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma normalizedSpectrum_eq (A : Finset G) (psi : AddChar G ℂ) :
    (∑ x : G, (realUniformMass A x : ℂ) * psi x) =
      ((A.card : ℂ)⁻¹) * Chang.spectrumSum A psi := by
  classical
  rw [Chang.spectrumSum, Finset.mul_sum]
  calc
    (∑ x : G, (realUniformMass A x : ℂ) * psi x) =
        ∑ x : G, if x ∈ A then ((A.card : ℂ)⁻¹) * psi x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [realUniformMass, hx]
    _ = ∑ x ∈ A, ((A.card : ℂ)⁻¹) * psi x := by
      rw [← Finset.sum_filter]
      have hfilter :
          (Finset.univ.filter fun x : G ↦ x ∈ A) = A := by
        ext x
        simp
      rw [hfilter]

private lemma normalizedSpectrum_translate (A : Finset G)
    (psi : AddChar G ℂ) (t : G) :
    (1 - psi t) * (∑ x : G, (realUniformMass A x : ℂ) * psi x) =
      ∑ x : G,
        ((realUniformMass A x - realUniformMass A (x - t) : ℝ) : ℂ) *
          psi x := by
  classical
  have htranslate :
      (∑ x : G, (realUniformMass A (x - t) : ℂ) * psi x) =
        psi t * ∑ x : G, (realUniformMass A x : ℂ) * psi x := by
    rw [← (Equiv.addRight t).sum_comp]
    · change
        (∑ x : G, (realUniformMass A ((x + t) - t) : ℂ) * psi (x + t)) =
          psi t * ∑ x : G, (realUniformMass A x : ℂ) * psi x
      simp_rw [add_sub_cancel_right, map_add_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    · simp
  push_cast
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, htranslate]
  ring

variable {N : ℕ} [NeZero N]

theorem norm_one_sub_le_of_mem_largeSpectrum
    {C : CyclicBohr.Set N} (hreg : C.IsRankRegular) {eta : ℝ} (heta : 0 < eta)
    {sigma : ℝ≥0}
    (hsigma : sigma ≤ 1 / (100 * (2 * max C.rank 1 : ℕ) : ℝ≥0))
    {psi : AddChar (ZMod N) ℂ} (hpsi : psi ∈ Chang.largeSpectrum C.carrier eta)
    {t : (ZMod N)} (ht : t ∈ (C.ndilate sigma).carrier) :
    ‖1 - psi t‖ ≤
      400 * ((max C.rank 1 : ℕ) : ℝ) * (sigma : ℝ) / eta := by
  classical
  let F : ℂ := ∑ x : (ZMod N), (realUniformMass C.carrier x : ℂ) * psi x
  have hcard : (0 : ℝ) < C.carrier.card := by
    exact_mod_cast C.carrier_nonempty.card_pos
  have hFnorm : ‖F‖ = ‖Chang.spectrumSum C.carrier psi‖ / C.carrier.card := by
    dsimp [F]
    rw [normalizedSpectrum_eq, norm_mul]
    simp [div_eq_inv_mul]
  have hlarge : eta ≤ ‖F‖ := by
    rw [hFnorm, le_div_iff₀ hcard]
    exact Chang.mem_largeSpectrum.mp hpsi
  have hphase :
      ‖1 - psi t‖ * ‖F‖ ≤
        ∑ x : (ZMod N),
          |realUniformMass C.carrier (x - t) -
            realUniformMass C.carrier x| := by
    rw [← norm_mul, normalizedSpectrum_translate C.carrier psi t]
    calc
      ‖∑ x : (ZMod N),
          ((realUniformMass C.carrier x -
              realUniformMass C.carrier (x - t) : ℝ) : ℂ) * psi x‖ ≤
          ∑ x : (ZMod N),
            ‖((realUniformMass C.carrier x -
                realUniformMass C.carrier (x - t) : ℝ) : ℂ) * psi x‖ :=
        norm_sum_le _ _
      _ = ∑ x : (ZMod N),
          |realUniformMass C.carrier (x - t) -
            realUniformMass C.carrier x| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [norm_mul]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        simp
  have htranslation :=
    CyclicBohr.Set.uniformMass_translation_le_of_rankRegular
      hreg hsigma ht
  have hmul :
      ‖1 - psi t‖ * eta ≤
        400 * ((max C.rank 1 : ℕ) : ℝ) * (sigma : ℝ) := by
    calc
      ‖1 - psi t‖ * eta ≤ ‖1 - psi t‖ * ‖F‖ :=
        mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
      _ ≤ ∑ x : (ZMod N),
          |realUniformMass C.carrier (x - t) -
            realUniformMass C.carrier x| := hphase
      _ ≤ 400 * ((max C.rank 1 : ℕ) : ℝ) * (sigma : ℝ) := htranslation
  exact (le_div_iff₀ heta).2 hmul

theorem norm_one_sub_le_of_mem_largeSpectrum_half
    {C : CyclicBohr.Set N} (hreg : C.IsRankRegular) {sigma : ℝ≥0}
    (hsigma : sigma ≤ 1 / (100 * (2 * max C.rank 1 : ℕ) : ℝ≥0))
    {psi : AddChar (ZMod N) ℂ} (hpsi : psi ∈ Chang.largeSpectrum C.carrier (1 / 2))
    {t : (ZMod N)} (ht : t ∈ (C.ndilate sigma).carrier) :
    ‖1 - psi t‖ ≤ 800 * ((max C.rank 1 : ℕ) : ℝ) * (sigma : ℝ) := by
  classical
  have h := norm_one_sub_le_of_mem_largeSpectrum hreg (eta := (1 / 2 : ℝ))
    (by norm_num) hsigma hpsi ht
  convert h using 1
  ring

end

end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_dense_sets_of_bohr_correlation_moment
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular) (S T K : Finset (ZMod N))
    (hS : S.Nonempty) (hT : T.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M alpha threshold epsilon : ℝ} (hM : 0 < M) (halpha : 0 < alpha)
    (hthreshold : 0 ≤ threshold) (hepsilon : 0 < epsilon)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (q : ℕ)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S, 𝔼 b ∈ T, correlation L.carrier f f (a - b) ^ q)
    (hbad : ∀ a ∈ S, ∀ b ∈ T, a - b ∉ K → correlation L.carrier f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      ((alpha / (2 * M ^ 2)) ^ q / 2) * S.card ≤ A.card ∧
      ((alpha / (2 * M ^ 2)) ^ q / 2) * T.card ≤ B.card ∧
      1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if a - b ∈ K then (1 : ℝ) else 0 := by
  let U := (L.ndilate (1 + kappa)).carrier
  have hU : U.Nonempty := (L.ndilate (1 + kappa)).carrier_nonempty
  have hUcard : U.card ≤ 2 * L.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hL 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  have hsupport : ∀ a ∈ S, ∀ b ∈ T, ∀ x, x ∉ U → f (x + a) * f (x + b) = 0 := by
    intro a ha b _ x hx
    have hxa : x + a ∉ L.carrier := by
      intro h
      have h₁ : x + a ∈ L.ndilate (1 : ℝ≥0) := by
        simpa only [CyclicBohr.Set.ndilate_one, CyclicBohr.Set.mem_iff,
          CyclicBohr.Set.mem_carrier] using h
      have h₂ := CyclicBohr.Set.sub_mem_ndilate h₁ (hSL ha)
      exact hx (by simpa only [U, add_sub_cancel_right, CyclicBohr.Set.mem_iff,
        CyclicBohr.Set.mem_carrier] using h₂)
    rw [hfsupport _ hxa, zero_mul]
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hprob⟩ :=
    exists_dense_sets_of_correlation_moment L.carrier U S T K L.carrier_nonempty hU hS hT
      f hM halpha hthreshold hepsilon hf hsupport q hmoment hbad hseparation
  have hLc : (0 : ℝ) < L.carrier.card := by exact_mod_cast L.card_pos
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hUcardR : (U.card : ℝ) ≤ 2 * L.carrier.card := by exact_mod_cast hUcard
  have hratio : 1 / (2 * M ^ 2) ≤ (L.carrier.card : ℝ) / ((U.card : ℝ) * M ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hUcardR (sq_nonneg M)]
  have hbase : alpha / (2 * M ^ 2) ≤
      (L.carrier.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
      mul_le_mul_of_nonneg_right hratio halpha.le
  have hdensity := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ alpha / (2 * M ^ 2)) hbase q)
    (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨A, hAS, B, hBT, hA, hB,
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg S.card)).trans hAdensity,
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg T.card)).trans hBdensity, hprob⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal Pointwise

variable {N : ℕ} [NeZero N]

theorem card_add_le_two_mul_of_small_bohr
    (B : Set N) (hBreg : B.IsRankRegular) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {A S : Finset (ZMod N)} (z : ZMod N)
    (hA : ∀ a ∈ A, a - z ∈ B.carrier) (hS : S ⊆ (B.ndilate kappa).carrier) :
    (A + S).card ≤ 2 * B.carrier.card := by
  have hsub : A + S ⊆ (B.ndilate (1 + kappa)).carrier.image (fun x => z + x) := by
    intro x hx
    obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
    have haB : a - z ∈ B.ndilate (1 : ℝ≥0) := by
      simpa only [ndilate_one, mem_iff, mem_carrier] using hA a ha
    have hadd := add_mem_ndilate haB (hS hs)
    refine Finset.mem_image.mpr ⟨(a - z) + s, hadd, ?_⟩
    abel
  have houter : (B.ndilate (1 + kappa)).carrier.card ≤ 2 * B.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hBreg 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans houter)

noncomputable def initialSamplingScale (B : Set N) : ℝ≥0 :=
  1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)

theorem initialSamplingScale_pos (B : Set N) : 0 < B.initialSamplingScale := by
  unfold initialSamplingScale
  positivity

theorem initialSamplingScale_le_one (B : Set N) : B.initialSamplingScale ≤ 1 := by
  unfold initialSamplingScale
  rw [div_le_one (by positivity)]
  exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)

theorem exists_initial_regular_sampling_bohr
    (B : Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular) :
    ∃ C : Set N, C.frequencies = B.frequencies ∧ C.IsRankRegular ∧
      (B.initialSamplingScale : ℝ) * B.radius / 2 ≤ C.radius ∧
      C.radius ≤ B.initialSamplingScale * B.radius ∧ C.carrier ⊆ B.carrier ∧
      ∀ (A : Finset (ZMod N)) (z : ZMod N),
        (∀ a ∈ A, a - z ∈ B.carrier) → (A + C.carrier).card ≤ 2 * B.carrier.card := by
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    exists_controlled_regular_subdilate B hBpos B.initialSamplingScale
      B.initialSamplingScale_pos B.initialSamplingScale_le_one
  have hCB : C.carrier ⊆ B.carrier := by
    apply hsub.trans
    simpa only [ndilate_one] using
      carrier_ndilate_mono (B := B) B.initialSamplingScale_le_one
  refine ⟨C, hfreq, hreg, hlo, hhi, hCB, ?_⟩
  intro A z hA
  exact card_add_le_two_mul_of_small_bohr B hBreg le_rfl z hA hsub

theorem sumset_le_exp_of_relative_density
    (B : Set N) {A S : Finset (ZMod N)} {p : ℝ}
    (hsum : (A + S).card ≤ 2 * B.carrier.card)
    (hdensity : Real.exp (-p) * B.carrier.card ≤ A.card) :
    ((A + S).card : ℝ) ≤ (2 * Real.exp p) * A.card := by
  have hsize : (B.carrier.card : ℝ) ≤ Real.exp p * A.card := by
    calc
      (B.carrier.card : ℝ) = Real.exp p * (Real.exp (-p) * B.carrier.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp p * A.card :=
        mul_le_mul_of_nonneg_left hdensity (Real.exp_pos p).le
  have hsumR : ((A + S).card : ℝ) ≤ 2 * B.carrier.card := by exact_mod_cast hsum
  nlinarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem card_sub_translated_small_le_two_mul
    (S : Set N) (hS : S.IsRankRegular) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1 / (100 * (2 * max S.rank 1 : ℕ) : ℝ≥0))
    (C : Finset (ZMod N)) (hC : C ⊆ (S.ndilate kappa).carrier) (z : ZMod N) :
    (S.carrier - C.image (fun t => z + t)).card ≤ 2 * S.carrier.card := by
  have hsub : S.carrier - C.image (fun t => z + t) ⊆
      (S.ndilate (1 + kappa)).carrier.image (fun x => x - z) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have haS : a ∈ S.ndilate (1 : ℝ≥0) := by
      simpa only [ndilate_one, mem_iff, mem_carrier] using ha
    have hdiff := sub_mem_ndilate haS (hC ht)
    refine Finset.mem_image.mpr ⟨a - t, hdiff, ?_⟩
    abel
  have houter : (S.ndilate (1 + kappa)).carrier.card ≤ 2 * S.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hS 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans houter)

end Erdos3.CyclicBohr.Set

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicRelativeChang
noncomputable section
namespace OAI

section

noncomputable section

open _root_.Finset Real
open scoped BigOperators ComplexConjugate

namespace Erdos3.RelativeChangSanders

variable {G : Type*} [Fintype G] [AddCommGroup G]

def AddDissociatedMod (S Delta : Finset (AddChar G ℂ)) : Prop :=
  ∀ t u : Finset (AddChar G ℂ), t ⊆ Delta → u ⊆ Delta →
    Disjoint t u → (t ∪ u).Nonempty →
      (∑ psi ∈ t, psi) - ∑ psi ∈ u, psi ∉ S

omit [Fintype G] in
theorem addDissociatedMod_empty (S : Finset (AddChar G ℂ)) :
    AddDissociatedMod S ∅ := by
  intro t u ht hu htu hne
  simp only [Finset.subset_empty] at ht hu
  subst t
  subst u
  simp at hne

omit [Fintype G] in
theorem AddDissociatedMod.mono {S : Finset (AddChar G ℂ)}
    {Delta Gamma : Finset (AddChar G ℂ)}
    (h : AddDissociatedMod S Delta) (hsub : Gamma ⊆ Delta) :
    AddDissociatedMod S Gamma := by
  intro t u ht hu
  exact h t u (ht.trans hsub) (hu.trans hsub)

omit [Fintype G] in

theorem exists_maximal_addDissociatedMod [Finite G]
    (S T : Finset (AddChar G ℂ))
    (hzero : 0 ∈ S)
    (hS : ∀ s, s ∈ S → -s ∈ S) :
    ∃ Delta : Finset (AddChar G ℂ),
      Delta ⊆ T ∧ AddDissociatedMod S Delta ∧
        ∀ psi ∈ T, ∃ z ∈ Delta.addSpan, ∃ s ∈ S, psi = z + s := by
  let := Fintype.ofFinite G
  classical
  let candidates := T.powerset.filter (AddDissociatedMod S)
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, addDissociatedMod_empty]
  obtain ⟨Delta, hDelta_mem, hDelta_max⟩ := candidates.exists_maximal hcandidates
  have hDelta := Finset.mem_filter.mp hDelta_mem
  refine ⟨Delta, Finset.mem_powerset.mp hDelta.1, hDelta.2, ?_⟩
  intro psi hpsiT
  by_cases hpsiDelta : psi ∈ Delta
  · exact ⟨psi, Finset.subset_addSpan hpsiDelta, 0, hzero, by simp⟩
  · have hinsert_subset : insert psi Delta ⊆ T :=
      Finset.insert_subset hpsiT (Finset.mem_powerset.mp hDelta.1)
    have hnot : ¬ AddDissociatedMod S (insert psi Delta) := by
      intro hins
      have hinsert_mem : insert psi Delta ∈ candidates := by
        simp [candidates, hinsert_subset, hins]
      have hsub := hDelta_max hinsert_mem (Finset.subset_insert psi Delta)
      exact hpsiDelta (hsub (Finset.mem_insert_self psi Delta))
    rw [AddDissociatedMod] at hnot
    push Not at hnot
    obtain ⟨t, u, ht, hu, htu, hne, hsumS⟩ := hnot
    have hpsi_tu : psi ∈ t ∪ u := by
      by_contra hpsi
      have htDelta : t ⊆ Delta := by
        intro a ha
        have ha' := ht ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi (h ▸ Finset.mem_union_left u ha))
      have huDelta : u ⊆ Delta := by
        intro a ha
        have ha' := hu ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi (h ▸ Finset.mem_union_right t ha))
      exact hDelta.2 t u htDelta huDelta htu hne hsumS
    rw [Finset.mem_union] at hpsi_tu
    rcases hpsi_tu with hpsi_t | hpsi_u
    · have hpsi_not_u : psi ∉ u := fun h ↦ Finset.disjoint_left.mp htu hpsi_t h
      have htErase : t.erase psi ⊆ Delta := by
        intro a ha
        have ha' := ht (Finset.mem_of_mem_erase ha)
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (Finset.ne_of_mem_erase ha)
      have huDelta : u ⊆ Delta := by
        intro a ha
        have ha' := hu ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi_not_u (h ▸ ha))
      let z := (∑ a ∈ u, a) - ∑ a ∈ t.erase psi, a
      have hz : z ∈ Delta.addSpan := by
        exact Finset.sum_sub_sum_mem_addSpan huDelta htErase
      refine ⟨z, hz, (∑ a ∈ t, a) - ∑ a ∈ u, a, hsumS, ?_⟩
      dsimp [z]
      rw [← Finset.sum_erase_add _ _ hpsi_t]
      abel
    · have hpsi_not_t : psi ∉ t := fun h ↦ Finset.disjoint_left.mp htu h hpsi_u
      have huErase : u.erase psi ⊆ Delta := by
        intro a ha
        have ha' := hu (Finset.mem_of_mem_erase ha)
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (Finset.ne_of_mem_erase ha)
      have htDelta : t ⊆ Delta := by
        intro a ha
        have ha' := ht ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi_not_t (h ▸ ha))
      let z := (∑ a ∈ t, a) - ∑ a ∈ u.erase psi, a
      have hz : z ∈ Delta.addSpan := by
        exact Finset.sum_sub_sum_mem_addSpan htDelta huErase
      let s := -((∑ a ∈ t, a) - ∑ a ∈ u, a)
      have hs : s ∈ S := hS _ hsumS
      refine ⟨z, hz, s, hs, ?_⟩
      dsimp [z, s]
      rw [← Finset.sum_erase_add _ _ hpsi_u]
      abel

omit [Fintype G] in

theorem exists_maximal_addDissociatedMod_card_le [Finite G]
    (S T : Finset (AddChar G ℂ)) (hzero : 0 ∈ S)
    (hS : ∀ s, s ∈ S → -s ∈ S) (D : ℝ) (k : ℕ)
    (hDk : D < k)
    (hdim : ∀ Gamma : Finset (AddChar G ℂ), Gamma ⊆ T →
      AddDissociatedMod S Gamma → Gamma.card ≤ k →
        (Gamma.card : ℝ) ≤ D) :
    ∃ Delta : Finset (AddChar G ℂ),
      Delta ⊆ T ∧ AddDissociatedMod S Delta ∧
        (Delta.card : ℝ) ≤ D ∧
        ∀ psi ∈ T, ∃ z ∈ Delta.addSpan, ∃ s ∈ S, psi = z + s := by
  let := Fintype.ofFinite G
  obtain ⟨Delta, hDeltaT, hDelta, hcover⟩ :=
    exists_maximal_addDissociatedMod S T hzero hS
  have hcard : Delta.card ≤ k := by
    by_contra hnot
    have hkDelta : k ≤ Delta.card := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
    obtain ⟨Gamma, hGammaDelta, hGammaCard⟩ :=
      Finset.exists_subset_card_eq hkDelta
    have hGammaReal : (Gamma.card : ℝ) ≤ D :=
      hdim Gamma (hGammaDelta.trans hDeltaT) (hDelta.mono hGammaDelta)
        (by omega)
    have hkD : (k : ℝ) ≤ D := by simpa [hGammaCard] using hGammaReal
    exact (not_le_of_gt hDk) hkD
  exact ⟨Delta, hDeltaT, hDelta, hdim Delta hDeltaT hDelta hcard, hcover⟩

private def signedFrequency (t u : Finset (AddChar G ℂ)) : AddChar G ℂ :=
  (∑ psi ∈ u, psi) - ∑ psi ∈ t \ u, psi

private def signedCoefficient (v : AddChar G ℂ → ℂ)
    (t u : Finset (AddChar G ℂ)) : ℂ :=
  ((∏ psi ∈ u, v psi) * ∏ psi ∈ t \ u, conj (v psi)) /
    (2 : ℂ) ^ t.card

omit [Fintype G] in
private lemma rieszProduct_eq_signedExpansion [Finite G]
    (Delta : Finset (AddChar G ℂ)) (v : AddChar G ℂ → ℂ) (x : G) :
    ∏ psi ∈ Delta, ((1 + (v psi * psi x).re : ℝ) : ℂ) =
      ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u * signedFrequency t u x := by
  let := Fintype.ofFinite G
  calc
    ∏ psi ∈ Delta, ((1 + (v psi * psi x).re : ℝ) : ℂ) =
        ∏ psi ∈ Delta,
          (((v psi * psi x) + conj (v psi * psi x)) / 2 + 1) := by
      apply Finset.prod_congr rfl
      intro psi hpsi
      rw [add_comm, ← Complex.re_eq_add_conj]
      push_cast
      rfl
    _ = ∑ t ∈ Delta.powerset,
        ∏ psi ∈ t, ((v psi * psi x) + conj (v psi * psi x)) / 2 := by
      rw [Finset.prod_add]
      simp
    _ = ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u * signedFrequency t u x := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.prod_div_distrib]
      rw [Finset.prod_add]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      rw [signedCoefficient, signedFrequency]
      simp only [AddChar.sum_apply, AddChar.sub_apply,
        AddChar.map_neg_eq_conj]
      simp only [Finset.prod_const]
      simp_rw [map_mul, Finset.prod_mul_distrib]
      rw [map_prod]
      ring

private lemma weightedRiesz_eq_signedExpansion
    (w : G → ℝ) (Delta : Finset (AddChar G ℂ))
    (v : AddChar G ℂ → ℂ) :
    ((∑ x : G, w x *
        ∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) =
      ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u *
          Erdos3.massCoeff w (signedFrequency t u) := by
  simp_rw [Complex.ofReal_prod]
  simp_rw [rieszProduct_eq_signedExpansion]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Erdos3.massCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

omit [Fintype G] in
private lemma signedFrequency_not_mem
    {S Delta t u : Finset (AddChar G ℂ)}
    (hDelta : AddDissociatedMod S Delta)
    (ht : t ⊆ Delta) (ht0 : t.Nonempty) (hu : u ⊆ t) :
    signedFrequency t u ∉ S := by
  apply hDelta u (t \ u)
  · exact hu.trans ht
  · exact Finset.sdiff_subset.trans ht
  · rw [Finset.disjoint_left]
    intro psi hpsiu hpsitu
    exact (Finset.mem_sdiff.mp hpsitu).2 hpsiu
  · simpa [Finset.union_sdiff_of_subset hu] using ht0

omit [Fintype G] in
private lemma norm_signedCoefficient_le
    {v : AddChar G ℂ → ℂ} {t u : Finset (AddChar G ℂ)}
    (hu : u ⊆ t) (hv : ∀ psi ∈ t, ‖v psi‖ ≤ 1) :
    ‖signedCoefficient v t u‖ ≤ ((2 : ℝ) ^ t.card)⁻¹ := by
  have hvu : ‖∏ psi ∈ u, v psi‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun psi hpsi ↦ norm_nonneg _)
      (fun psi hpsi ↦ hv psi (hu hpsi))
  have hvtu : ‖∏ psi ∈ t \ u, conj (v psi)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun psi hpsi ↦ norm_nonneg _)
      (fun psi hpsi ↦ by
        rw [RCLike.norm_conj]
        exact hv psi (Finset.sdiff_subset hpsi))
  have hnum :
      ‖(∏ psi ∈ u, v psi) * ∏ psi ∈ t \ u, conj (v psi)‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul hvu hvtu (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  rw [signedCoefficient, norm_div]
  calc
    _ ≤ 1 / ‖(2 : ℂ) ^ t.card‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ = ((2 : ℝ) ^ t.card)⁻¹ := by
      rw [norm_pow]
      norm_num

theorem AddDissociatedMod.weighted_riesz_randomisation_le
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ}
    (hDelta : AddDissociatedMod S Delta)
    (_hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (v : AddChar G ℂ → ℂ) (hv : ∀ psi ∈ Delta, ‖v psi‖ ≤ 1) :
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re) ≤
      1 + q * (2 : ℝ) ^ Delta.card := by
  classical
  let F : Finset (AddChar G ℂ) → ℂ := fun t ↦
    ∑ u ∈ t.powerset, signedCoefficient v t u *
      Erdos3.massCoeff w (signedFrequency t u)
  let E : ℂ := ∑ t ∈ Delta.powerset.erase ∅, F t
  have hempty : (∅ : Finset (AddChar G ℂ)) ∈ Delta.powerset := by simp
  have hw1c : ∑ x : G, (w x : ℂ) = 1 := by exact_mod_cast hw1
  have hFempty : F ∅ = 1 := by
    simp [F, signedCoefficient, signedFrequency, Erdos3.massCoeff, hw1c]
  have hexp :
      ((∑ x : G, w x *
          ∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) = 1 + E := by
    rw [weightedRiesz_eq_signedExpansion]
    rw [← Finset.sum_erase_add _ _ hempty]
    simp only [hFempty, E, F]
    ring
  have hinner (t : Finset (AddChar G ℂ))
      (ht : t ∈ Delta.powerset.erase ∅) : ‖F t‖ ≤ q := by
    have htDelta : t ⊆ Delta := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
    have ht0 : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht)
    calc
      ‖F t‖ ≤ ∑ u ∈ t.powerset,
          ‖signedCoefficient v t u *
            Erdos3.massCoeff w (signedFrequency t u)‖ := by
        exact norm_sum_le _ _
      _ ≤ ∑ _u ∈ t.powerset, ((2 : ℝ) ^ t.card)⁻¹ * q := by
        apply Finset.sum_le_sum
        intro u hu
        rw [norm_mul]
        apply mul_le_mul
        · exact norm_signedCoefficient_le (Finset.mem_powerset.mp hu)
            (fun psi hpsi ↦ hv psi (htDelta hpsi))
        · exact hq _ (signedFrequency_not_mem hDelta htDelta ht0
            (Finset.mem_powerset.mp hu))
        · exact norm_nonneg _
        · exact inv_nonneg.mpr (pow_nonneg (by norm_num) _)
      _ = q := by
        rw [Finset.sum_const, Finset.card_powerset]
        simp [nsmul_eq_mul]
  have hEnorm : ‖E‖ ≤ q * (2 : ℝ) ^ Delta.card := by
    calc
      ‖E‖ ≤ ∑ t ∈ Delta.powerset.erase ∅, ‖F t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Delta.powerset.erase ∅, q := by
        exact Finset.sum_le_sum fun t ht ↦ hinner t ht
      _ ≤ ∑ _t ∈ Delta.powerset, q := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ hq0)
      _ = q * (2 : ℝ) ^ Delta.card := by
        simp [Finset.card_powerset]
        ring
  let R : ℝ :=
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re)
  have hexpR : (R : ℂ) = 1 + E := by
    calc
      (R : ℂ) = ∑ x : G, (w x : ℂ) *
          (↑(∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) := by
        dsimp [R]
        push_cast
        rfl
      _ = 1 + E := hexp
  have hre : R = 1 + E.re := by
    have := congrArg Complex.re hexpR
    simpa using this
  change R ≤ 1 + q * (2 : ℝ) ^ Delta.card
  calc
    R = 1 + E.re := hre
    _ ≤ 1 + ‖E‖ := add_le_add (le_refl 1) (Complex.re_le_norm E)
    _ ≤ 1 + q * (2 : ℝ) ^ Delta.card := add_le_add (le_refl 1) hEnorm

theorem AddDissociatedMod.isWeightedDissociated
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ} {k : ℕ}
    (hDelta : AddDissociatedMod S Delta)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (hcard : Delta.card ≤ k) (hqk : q * (2 : ℝ) ^ k ≤ 1) :
    IsWeightedDissociated w 1 Delta := by
  intro v hv
  have hpowNat : 2 ^ Delta.card ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have hpow : (2 : ℝ) ^ Delta.card ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hpowNat
  have htail : q * (2 : ℝ) ^ Delta.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow hq0).trans hqk
  calc
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re) ≤
        1 + q * (2 : ℝ) ^ Delta.card :=
      hDelta.weighted_riesz_randomisation_le hw0 hw1 hq0 hq v hv
    _ ≤ 2 := by linarith
    _ ≤ exp 1 := Real.exp_one_gt_two.le

theorem AddDissociatedMod.isWeightedDissociated_of_le_quarter_pow
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ} {k : ℕ}
    (hDelta : AddDissociatedMod S Delta)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (hcard : Delta.card ≤ k) (hq_quarter : q ≤ (1 / 4 : ℝ) ^ k) :
    IsWeightedDissociated w 1 Delta := by
  apply hDelta.isWeightedDissociated hw0 hw1 hq0 hq hcard
  calc
    q * (2 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hq_quarter (pow_nonneg (by norm_num) _)
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; congr 1; norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem zero_mem_chang_largeSpectrum_half (A : Finset G) :
    (0 : AddChar G ℂ) ∈ Erdos3.Chang.largeSpectrum A (1 / 2 : ℝ) := by
  rw [Erdos3.Chang.mem_largeSpectrum]
  simp [Erdos3.Chang.spectrumSum]
  have hcard : (0 : ℝ) ≤ A.card := by exact_mod_cast Nat.zero_le A.card
  nlinarith

theorem neg_mem_chang_largeSpectrum {A : Finset G} {eta : ℝ}
    {psi : AddChar G ℂ}
    (hpsi : psi ∈ Erdos3.Chang.largeSpectrum A eta) :
    -psi ∈ Erdos3.Chang.largeSpectrum A eta := by
  rw [Erdos3.Chang.mem_largeSpectrum] at hpsi ⊢
  have hsum : Erdos3.Chang.spectrumSum A (-psi) =
      conj (Erdos3.Chang.spectrumSum A psi) := by
    unfold Erdos3.Chang.spectrumSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  rw [hsum, RCLike.norm_conj]
  exact hpsi

end Erdos3.RelativeChangSanders

end

end

section

open _root_.Finset Real
open scoped BigOperators NNReal

namespace Erdos3.RelativeChangSanders

noncomputable section

variable {N : ℕ} [NeZero N]

def localChangDimension (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℝ :=
  2 * (1 + log (2 * (B.carrier.card : ℝ) / X.card)) / eta ^ 2

def localChangCap (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℕ :=
  ⌈localChangDimension B X eta⌉₊ + 1

def localChangBaseScale (B : CyclicBohr.Set N) (X : Finset (ZMod N))
    (eta : ℝ) : NNReal :=
  (100 * ((2 * max B.rank 1 : ℕ) : NNReal) *
    (((2 * localChangCap B X eta + 1 : ℕ) : NNReal)))⁻¹

theorem exists_relativeLargeSpectrum_cover
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    (X : Finset (ZMod N)) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ rho : NNReal, ∃ C : CyclicBohr.Set N,
      ∃ Delta : Finset (AddChar (ZMod N) ℂ),
        1 / 2 ≤ rho ∧ rho ≤ 1 ∧
        C = B.ndilate (rho * localChangBaseScale B X eta) ∧
        C.IsRankRegular ∧
        (Delta.card : ℝ) ≤ localChangDimension B X eta ∧
        Delta ⊆ Chang.largeSpectrum X eta ∧
        ∀ psi ∈ Chang.largeSpectrum X eta,
          ∃ z ∈ Delta.addSpan,
            ∃ s ∈ Chang.largeSpectrum C.carrier (1 / 2), psi = z + s := by
  classical
  let D : ℝ := localChangDimension B X eta
  let k : ℕ := localChangCap B X eta
  let d : ℕ := 2 * max B.rank 1
  let a : NNReal := localChangBaseScale B X eta
  have haPos : 0 < a := by
    dsimp [a, localChangBaseScale]
    positivity
  have haposR : (0 : ℝ) < a := by exact_mod_cast haPos
  have hbasePos : 0 < (B.ndilate a).radius := by
    rw [CyclicBohr.Set.radius_ndilate]
    exact mul_pos haposR hBpos
  obtain ⟨rho, hrhoHalf, hrhoOne, hregular⟩ :=
    CyclicBohr.Set.exists_rankRegular_ndilate (B.ndilate a) hbasePos
  let tau : NNReal := rho * a
  let C : CyclicBohr.Set N := B.ndilate tau
  have hCreg : C.IsRankRegular := by
    simpa [C, tau] using hregular
  have hd : 0 < d := by simp [d]
  have hk : 0 < k := by simp [k, localChangCap]
  have ha : a =
      (100 * (d : NNReal) * (((2 * k + 1 : ℕ) : NNReal)))⁻¹ := by
    simp [a, localChangBaseScale, d, k]
  have hsmall : (((2 * k : ℕ) : NNReal) * tau) ≤
      1 / (100 * (d : NNReal)) := by
    have hkden : (0 : NNReal) < (((2 * k + 1 : ℕ) : NNReal)) := by positivity
    have hdb : (0 : NNReal) < 100 * (d : NNReal) := by positivity
    calc
      (((2 * k : ℕ) : NNReal) * tau) =
          ((2 * k : ℕ) : NNReal) * (rho * a) := rfl
      _ ≤ ((2 * k : ℕ) : NNReal) * (1 * a) := by gcongr
      _ = (((2 * k : ℕ) : NNReal) /
          (((2 * k + 1 : ℕ) : NNReal))) /
            (100 * (d : NNReal)) := by rw [ha]; field_simp
      _ ≤ 1 / (100 * (d : NNReal)) := by
        gcongr
        exact (div_le_one hkden).2 (by
          exact_mod_cast Nat.le_add_right (2 * k) 1)
  let T : Finset (AddChar (ZMod N) ℂ) := Chang.largeSpectrum X eta
  let S : Finset (AddChar (ZMod N) ℂ) :=
    Chang.largeSpectrum C.carrier (1 / 2)
  let w : (ZMod N) → ℝ := Erdos3.bohrSmoothingMeasure B tau (2 * k)
  let outer : Finset (ZMod N) :=
    (B.ndilate (1 + (((2 * k : ℕ) : NNReal) * tau))).carrier
  let c : ℝ := (outer.card : ℝ)⁻¹
  let R : ℝ := 2 * (B.carrier.card : ℝ) / X.card
  have hw0 : ∀ x, 0 ≤ w x := by
    intro x
    exact Erdos3.bohrSmoothingMeasure_nonneg B tau (2 * k) x
  have hw1 : ∑ x : (ZMod N), w x = 1 := by
    exact Erdos3.sum_bohrSmoothingMeasure B tau (2 * k)
  have hwconst : ∀ x ∈ B.carrier, w x = c := by
    intro x hx
    simpa [w, c, outer] using
      (Erdos3.bohrSmoothingMeasure_apply_of_mem B tau (2 * k) hx)
  have hOuterCard : outer.card ≤ 2 * B.carrier.card := by
    simpa [outer, d] using
      (Erdos3.card_dilate_one_add_le_two_mul hBreg (2 * k) hsmall)
  have hOuterPos : 0 < outer.card := by
    exact outer.card_pos.mpr (by
      simpa [outer] using
        (B.ndilate (1 + (((2 * k : ℕ) : NNReal) * tau))).carrier_nonempty)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hR : (c * X.card)⁻¹ ≤ R := by
    have hOr : (0 : ℝ) < outer.card := by exact_mod_cast hOuterPos
    have hXr : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    have hOr' : (outer.card : ℝ) ≤ 2 * B.carrier.card := by
      exact_mod_cast hOuterCard
    calc
      (c * (X.card : ℝ))⁻¹ = (outer.card : ℝ) / X.card := by
        dsimp [c]
        field_simp
      _ ≤ (2 * B.carrier.card : ℝ) / X.card :=
        (div_le_div_iff_of_pos_right hXr).2 hOr'
      _ = R := by simp [R]
  have hzero : (0 : AddChar (ZMod N) ℂ) ∈ S := by
    exact zero_mem_chang_largeSpectrum_half C.carrier
  have hneg : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    exact neg_mem_chang_largeSpectrum hs
  have hDk : D < (k : ℝ) := by
    calc
      D ≤ (⌈D⌉₊ : ℝ) := Nat.le_ceil D
      _ < ((⌈D⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self ⌈D⌉₊
      _ = (k : ℝ) := by simp [k, localChangCap, D]
  have hdim : ∀ Gamma, Gamma ⊆ T → AddDissociatedMod S Gamma →
      Gamma.card ≤ k → (Gamma.card : ℝ) ≤ D := by
    intro Gamma hGammaT hGammaMod hGammaCard
    have hq : ∀ psi, psi ∉ S →
        ‖Erdos3.massCoeff w psi‖ ≤ (1 / 2 : ℝ) ^ (2 * k) := by
      intro psi hpsi
      calc
        ‖Erdos3.massCoeff w psi‖ ≤
            ‖Erdos3.massCoeff
              (realUniformMass (B.ndilate tau).carrier) psi‖ ^ (2 * k) := by
          exact Erdos3.norm_massCoeff_bohrSmoothingMeasure_le
            B tau (2 * k) psi
        _ ≤ (1 / 2 : ℝ) ^ (2 * k) := by
          gcongr
          exact (Erdos3.norm_massCoeff_realUniformMass_lt_half_of_not_mem_largeSpectrum
            (B.ndilate tau).carrier (B.ndilate tau).carrier_nonempty psi
              (by simpa [S, C] using hpsi)).le
    have hweighted : IsWeightedDissociated w 1 Gamma := by
      apply hGammaMod.isWeightedDissociated_of_le_quarter_pow
        hw0 hw1 (by positivity) hq hGammaCard
      rw [pow_mul]
      norm_num
    have hcard := card_weightedDissociated_realFinsetIndicator_le
      B.carrier X hXB hX w c R eta hw0 hwconst hc hR heta Gamma
        hweighted (by simpa [T] using hGammaT)
    simpa [D, localChangDimension, R] using hcard
  obtain ⟨Delta, hDeltaT, _, hDeltaCard, hcover⟩ :=
    exists_maximal_addDissociatedMod_card_le S T hzero hneg D k hDk hdim
  refine ⟨rho, C, Delta, hrhoHalf, hrhoOne, ?_, hCreg, ?_, ?_, ?_⟩
  · simp [C, tau, a]
  · simpa [D] using hDeltaCard
  · simpa [T] using hDeltaT
  · simpa [T, S] using hcover

end

end Erdos3.RelativeChangSanders

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LocalSpectrumBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal Pointwise

theorem samplingDensity_le_of_smallDoubling
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A S T : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) (k : ℕ)
    {K : ℝ} (hK : 0 < K) (hdoubling : ((A + S).card : ℝ) ≤ K * A.card)
    (hcount : (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card)) :
    (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
  have hsumpos : (0 : ℝ) < (A + S).card := by exact_mod_cast (hA.add hS).card_pos
  have hden : 0 < ((A + S).card : ℝ) ^ k := pow_pos hsumpos _
  have hKden : 0 < 2 * K ^ k := mul_pos (by norm_num) (pow_pos hK _)
  apply le_trans _ hcount
  apply (div_le_div_iff₀ hKden hden).mpr
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubling k
  calc
    _ ≤ (S.card : ℝ) * (K * A.card) ^ k :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring

namespace RelativeChangSanders

variable {N : ℕ} [NeZero N]

theorem localChangDimension_half_le_of_card
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {K : ℝ} (hK : 0 < K) (k : ℕ)
    (hcount : (B.carrier.card : ℝ) / (2 * K ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + k * Real.log K) := by
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hBpos : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  have hden : 0 < 2 * K ^ k := by positivity
  have hprod := (div_le_iff₀ hden).mp hcount
  have hratio : 2 * (B.carrier.card : ℝ) / T.card ≤ 4 * K ^ k := by
    rw [div_le_iff₀ hTpos]
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 * (B.carrier.card : ℝ) / T.card) hratio
  rw [Real.log_mul (by norm_num) (pow_ne_zero k hK.ne'), Real.log_pow] at hlog
  unfold localChangDimension
  norm_num
  linarith

theorem localChangBaseScale_ge_of_dimension_le
    (B : CyclicBohr.Set N) (T : Finset (ZMod N)) (eta D : ℝ)
    (hD : localChangDimension B T eta ≤ D) :
    (100 * ((2 * max B.rank 1 : ℕ) : ℝ≥0) *
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹ ≤ localChangBaseScale B T eta := by
  have hcap : localChangCap B T eta ≤ ⌈D⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono hD) 1
  have hcap' : ((2 * localChangCap B T eta + 1 : ℕ) : ℝ≥0) ≤
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcap) 1
  unfold localChangBaseScale
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hcap' (by positivity))

end RelativeChangSanders
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrLocalizedAverage
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_localized_difference_average_at_scale (S : Set N)
    (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular) (f : ZMod N → ℝ)
    {R epsilon : ℝ} (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R) (hepsilon : 0 < epsilon)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank R epsilon) :
    ∃ C : Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier, (𝔼 a ∈ S.carrier, 𝔼 x ∈ S.carrier, f (a - x)) - epsilon ≤
        𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, f (a - (b + t)) := by
  obtain ⟨_, hlimit, hbound⟩ := localizedAverageScale_spec S.rank hR hepsilon
  have hkappa := hscale.trans hlimit
  have hscaleR : (kappa : ℝ) ≤ localizedAverageScale S.rank R epsilon := by
    exact_mod_cast hscale
  have herror : R * (400 * (max S.rank 1 : ℕ) * (kappa : ℝ)) ≤ epsilon := by
    apply le_trans _ hbound
    gcongr
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max S.rank 1) by omega)
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    S.exists_controlled_regular_subdilate hSpos kappa hkappa0 hkappa1
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hCpos : 0 < C.radius := (show 0 < (kappa : ℝ) * S.radius / 2 by positivity).trans_le hlo
  have hTV : ∀ t ∈ C.carrier,
      (∑ x, |realUniformMass S.carrier (x - t) - realUniformMass S.carrier x|) ≤
        400 * (max S.rank 1 : ℕ) * (kappa : ℝ) := by
    intro t ht
    exact uniformMass_translation_le_of_rankRegular hSreg hkappa (hsub ht)
  obtain ⟨b, hb, havg⟩ := exists_translated_local_average S.carrier C.carrier
    S.carrier_nonempty C.carrier_nonempty f hR hf hTV
  refine ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, ?_⟩
  linarith

theorem exists_localized_difference_average (S : Set N)
    (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular) (f : ZMod N → ℝ)
    {R epsilon : ℝ} (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R) (hepsilon : 0 < epsilon) :
    let kappa := localizedAverageScale S.rank R epsilon
    ∃ C : Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier, (𝔼 a ∈ S.carrier, 𝔼 x ∈ S.carrier, f (a - x)) - epsilon ≤
        𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, f (a - (b + t)) := by
  exact S.exists_localized_difference_average_at_scale hSpos hSreg f hR hf hepsilon
    (localizedAverageScale S.rank R epsilon)
    (localizedAverageScale_spec S.rank hR hepsilon).1 le_rfl

end Erdos3.CyclicBohr.Set

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.QuarticSamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

noncomputable def samplingCubicFactor (epsilon : ℝ) : ℝ :=
  2 * (256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2) * spectralIterationFactor epsilon ^ 2 + 1

theorem samplingCubicFactor_pos (epsilon : ℝ) : 0 < samplingCubicFactor epsilon := by
  unfold samplingCubicFactor
  positivity

theorem local_sample_size_le_cubic {N : ℕ} (M L : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p)) :
    (crootSisaskSampleSize (convolutionMomentOrder M L)
      (((epsilon / 8) / spectralIterations epsilon p) / Real.exp 1) : ℝ) ≤
        samplingCubicFactor epsilon * (p + 1) ^ 3 := by
  let q := spectralIterations epsilon p
  let H := 256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2
  have hH : 0 ≤ H := by positivity
  have hq := spectralIterations_le hepsilon hepsilon1 hp
  have hraw := localBoostedSampleSize_le M L (p := 2 * p) (by positivity) hratio
    (by positivity : 0 < epsilon / 8) q (spectralIterations_pos epsilon p)
  have hp1 : 1 ≤ p + 1 := by linarith
  have hp3 : 1 ≤ (p + 1) ^ 3 := one_le_pow₀ hp1
  calc
    _ ≤ H * (2 * p + 2) * (q : ℝ) ^ 2 + 1 := hraw
    _ ≤ H * (2 * p + 2) * (spectralIterationFactor epsilon * (p + 1)) ^ 2 + 1 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2) (mul_nonneg hH (by positivity))) le_rfl
    _ = (2 * H * spectralIterationFactor epsilon ^ 2) * (p + 1) ^ 3 + 1 := by ring
    _ ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 := by
      unfold samplingCubicFactor
      dsimp [H]
      nlinarith

noncomputable def rankQuarticFactor (epsilon : ℝ) : ℝ :=
  8 * (1 + Real.log 4 + samplingCubicFactor epsilon)

theorem rankQuarticFactor_pos (epsilon : ℝ) : 0 < rankQuarticFactor epsilon := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC := samplingCubicFactor_pos epsilon
  unfold rankQuarticFactor
  positivity

end Erdos3.CyclicCrootSisask

namespace Erdos3.RelativeChangSanders

variable {N : ℕ} [NeZero N]

theorem local_dimension_le_quartic_of_cubic_sampling
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {p C : ℝ} (hp : 0 ≤ p) (_hC : 0 ≤ C) (k : ℕ)
    (hk : (k : ℝ) ≤ C * (p + 1) ^ 3)
    (hcount : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + C) * (p + 1) ^ 4 := by
  have hdim := localChangDimension_half_le_of_card B hT
    (by positivity : 0 < 2 * Real.exp p) k hcount
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogK : Real.log (2 * Real.exp p) ≤ p + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero p), Real.log_exp]
    linarith
  have hprod : (k : ℝ) * Real.log (2 * Real.exp p) ≤ C * (p + 1) ^ 4 := by
    calc
      _ ≤ (k : ℝ) * (p + 1) := mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg _)
      _ ≤ (C * (p + 1) ^ 3) * (p + 1) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = C * (p + 1) ^ 4 := by ring
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hconst : 1 + Real.log 4 ≤ (1 + Real.log 4) * (p + 1) ^ 4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 1 + Real.log 4)
  nlinarith

end Erdos3.RelativeChangSanders

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalizedCorrelationMoment
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_localized_correlation_moment_at_scale
    (L : Finset (ZMod N)) (hL : L.Nonempty)
    (S : CyclicBohr.Set N) (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular)
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M c : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hc : 0 < c)
    (q : ℕ) (hq : 0 < q) (heven : Even q)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L f f) q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier,
        (1 + c / 2) ^ q ≤
          (𝔼 a ∈ S.carrier, 𝔼 y ∈ C.carrier.image (fun t => b + t), correlation L f f (a - y) ^ q) ∧
        (S.carrier - C.carrier.image (fun t => b + t)).card ≤ 2 * S.carrier.card := by
  have hM : 0 ≤ M := (hf 0).1.trans (hf 0).2
  have hR : 0 ≤ M ^ (2 * q) := pow_nonneg hM _
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  have hmoment : (1 + c) ^ q ≤ differenceMoment S.carrier (correlation L f f) q := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + c by linarith) hlarge q
    rwa [differenceLp_pow S.carrier (correlation L f f) hq heven] at h
  obtain ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, havg⟩ :=
    S.exists_localized_difference_average_at_scale hSpos hSreg (fun x => correlation L f f x ^ q)
      hR (fun x => abs_correlation_self_pow_le L hL f hsupport hf x q) hgap kappa hkappa0 hscale
  have hlocalized : (1 + c / 2) ^ q ≤
      𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, correlation L f f (a - (b + t)) ^ q := by
    unfold differenceMoment at hmoment
    linarith
  refine ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, ?_, ?_⟩
  · have himage :
        (𝔼 a ∈ S.carrier, 𝔼 y ∈ C.carrier.image (fun t => b + t), correlation L f f (a - y) ^ q) =
          𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, correlation L f f (a - (b + t)) ^ q := by
      apply Finset.expect_congr rfl
      intro a _
      exact Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)
    exact hlocalized.trans_eq himage.symm
  · have hkappa := hscale.trans (localizedAverageScale_spec S.rank hR hgap).2.1
    exact S.card_sub_translated_small_le_two_mul hSreg hkappa C.carrier hsub b

theorem exists_localized_correlation_moment
    (L : Finset (ZMod N)) (hL : L.Nonempty)
    (S : CyclicBohr.Set N) (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular)
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M c : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hc : 0 < c)
    (q : ℕ) (hq : 0 < q) (heven : Even q)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L f f) q) :
    let kappa := localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q)
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier,
        (1 + c / 2) ^ q ≤
          (𝔼 a ∈ S.carrier, 𝔼 y ∈ C.carrier.image (fun t => b + t), correlation L f f (a - y) ^ q) ∧
        (S.carrier - C.carrier.image (fun t => b + t)).card ≤ 2 * S.carrier.card := by
  have hM : 0 ≤ M := (hf 0).1.trans (hf 0).2
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  exact exists_localized_correlation_moment_at_scale L hL S hSpos hSreg f hsupport
    hf hc q hq heven hlarge _
    (localizedAverageScale_spec S.rank (pow_nonneg hM _) hgap).1 le_rfl

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorPhaseCoordinateDenominator
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {η σ : Type*} [Fintype η]

theorem majorPhaseCoordinateDenominator_pos (q : η → ℕ)
    (hq : ∀ i, 0 < q i) : 0 < ∏ i, q i :=
  Finset.prod_pos (fun i _ => hq i)

theorem majorPhaseCoordinateDenominator_le_exp (q : η → ℕ) (B : ℝ)
    (hq : ∀ i, (q i : ℝ) ≤ Real.exp B) :
    ((∏ i, q i : ℕ) : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * B) := by
  classical
  rw [Nat.cast_prod]
  calc
    (∏ i, (q i : ℝ)) ≤ ∏ _i : η, Real.exp B :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (q i)) (fun i _ => hq i)
    _ = Real.exp ((Fintype.card η : ℝ) * B) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

theorem majorPhaseCoordinateDenominator_grid (q : η → ℕ)
    (R : η → MvPolynomial σ ℚ)
    (hR : ∀ i, (fun α => (R i).coeff α) ∈ denominatorGrid (q i)) (i : η) :
    (fun α => (R i).coeff α) ∈ denominatorGrid (∏ j, q j) := by
  classical
  exact denominatorGrid_subset_of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    (hR i)

theorem majorPhaseCoordinateDenominator_joint_grid (q : η → ℕ)
    (R : η → MvPolynomial σ ℚ)
    (hR : ∀ i, (fun α => (R i).coeff α) ∈ denominatorGrid (q i)) :
    (fun p : η × (σ →₀ ℕ) => (R p.1).coeff p.2) ∈ denominatorGrid (∏ j, q j) := by
  classical
  have h := fun i => majorPhaseCoordinateDenominator_grid q R hR i
  choose z hz using h
  exact ⟨fun p => z p.1 p.2, fun p => hz p.1 p.2⟩

theorem majorPhaseCoordinateDenominator_coeff_den_dvd (q : η → ℕ)
    (hq : ∀ i, 0 < q i) (R : η → MvPolynomial σ ℚ)
    (hR : ∀ i, (fun α => (R i).coeff α) ∈ denominatorGrid (q i))
    (i : η) (α : σ →₀ ℕ) :
    ((R i).coeff α).den ∣ ∏ j, q j :=
  den_dvd_of_mem_denominatorGrid (majorPhaseCoordinateDenominator_pos q hq)
    (majorPhaseCoordinateDenominator_grid q R hR i) α

theorem majorPhaseCoordinateDenominator_bounds (q : η → ℕ)
    (hq : ∀ i, 0 < q i) (B : ℝ) (hqB : ∀ i, (q i : ℝ) ≤ Real.exp B)
    (R : η → MvPolynomial σ ℚ)
    (hR : ∀ i, (fun α => (R i).coeff α) ∈ denominatorGrid (q i)) :
    0 < ∏ i, q i ∧
      ((∏ i, q i : ℕ) : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * B) ∧
      (∀ i, (fun α => (R i).coeff α) ∈ denominatorGrid (∏ j, q j)) ∧
      ∀ i α, ((R i).coeff α).den ∣ ∏ j, q j ∧
        ((R i).coeff α).den ≤ ∏ j, q j := by
  refine ⟨majorPhaseCoordinateDenominator_pos q hq,
    majorPhaseCoordinateDenominator_le_exp q B hqB,
    majorPhaseCoordinateDenominator_grid q R hR, ?_⟩
  intro i α
  have hdvd := majorPhaseCoordinateDenominator_coeff_den_dvd q hq R hR i α
  exact ⟨hdvd, Nat.le_of_dvd (majorPhaseCoordinateDenominator_pos q hq) hdvd⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTIntegerRepresentative
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators
open MvPolynomial

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtIntegerCoefficient (j : J) : ℤ :=
  ((ZMod.prodEquivPi N hN).symm (Pi.single j (1 : ZMod (N j)))).val

noncomputable def crtIntegerRepresentative (u : J → ℤ) : ℤ :=
  ∑ j, crtIntegerCoefficient N hN j * u j

theorem crtIntegerRepresentative_cast (u : J → ℤ) :
    (crtIntegerRepresentative N hN u : ZMod (∏ j, N j)) =
      (ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j))) := by
  let E := ZMod.prodEquivPi N hN
  have hcoeff (j : J) : (crtIntegerCoefficient N hN j : ZMod (∏ j, N j)) =
      E.symm (Pi.single j (1 : ZMod (N j))) := by
    simp only [crtIntegerCoefficient, Int.cast_natCast, ZMod.natCast_zmod_val, E]
  calc
    _ = ∑ j, E.symm (Pi.single j (1 : ZMod (N j))) * (u j : ZMod (∏ j, N j)) := by
      simp only [crtIntegerRepresentative, Int.cast_sum, Int.cast_mul, hcoeff]
    _ = E.symm (∑ j, Pi.single j (1 : ZMod (N j)) * (u j : (j : J) → ZMod (N j))) := by
      simp only [map_sum, map_mul, map_intCast]
    _ = _ := by
      congr 1
      funext j
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul]
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij.symm, zero_mul]
      · simp

noncomputable def crtRepresentativePolynomial : MvPolynomial J ℝ :=
  ∑ j, ((crtIntegerCoefficient N hN j : ℝ) / (∏ i, N i : ℕ)) • X j

omit [NeZero (∏ j, N j)] in
theorem crtRepresentativePolynomial_degree :
    crtRepresentativePolynomial N hN ∈ weightedSupportLE (fun _ => 1) 1 := by
  apply Submodule.sum_mem
  intro j _
  exact (weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ j)

omit [NeZero (∏ j, N j)] in
theorem crtRepresentativePolynomial_eval (u : J → ℤ) :
    aeval (fun j => (u j : ℝ)) (crtRepresentativePolynomial N hN) =
      (crtIntegerRepresentative N hN u : ℝ) / (∏ i, N i : ℕ) := by
  simp only [crtRepresentativePolynomial, map_sum, map_smul, aeval_X,
    smul_eq_mul, crtIntegerRepresentative, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrLocalMomentAlternatives
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem local_alternatives_of_regular_bohr
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (S : Finset (ZMod N)) (hS : S.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    (hfsum : ∑ x, f x = L.carrier.card) (hgsum : ∑ x, g x = L.carrier.card)
    {M delta : ℝ} (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hdelta : 0 < delta)
    (hsmall : 1200 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ) * M ≤
      min (delta / 2) (localMomentGain delta))
    {m : ℕ} (hm : 0 < m) :
    sumLp S (fun x => convolution L.carrier f g x - 1) (2 * m) ≤ delta ∨
      ∃ h : ZMod N → ℝ, (h = f ∨ h = g) ∧ ∃ m' : ℕ,
        0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
        1 + localMomentGain delta ≤ differenceLp S (correlation L.carrier h h) (2 * m') := by
  have hM1 := normalized_cap_ge_one L.carrier_nonempty f hfsupport hfsum hf
  have hM : 0 ≤ M := by linarith
  let eta : ℝ := 400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have hbudget : 3 * M * eta ≤ min (delta / 2) (localMomentGain delta) := by
    calc
      _ = 1200 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ) * M := by
        dsimp [eta]
        ring
      _ ≤ _ := hsmall
  have hTV (t : ZMod N) (ht : t ∈ L.ndilate (kappa + kappa)) :
      (∑ x, |realUniformMass L.carrier (x - t) - realUniformMass L.carrier x|) ≤ eta :=
    CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hkappa ht
  apply local_alternatives_of_boundary L.carrier S hS f g hdelta hm
  · intro s hs t ht
    have hsum : s + t ∈ L.ndilate (kappa + kappa) :=
      CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht)
    have hsymm : ∀ x, -x ∈ L.carrier ↔ x ∈ L.carrier := fun x => L.neg_mem_iff x
    calc
      _ ≤ M * ∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x| :=
        convolution_indicator_sub_one_le L.carrier_nonempty hsymm g hgsupport hgsum hg (s + t)
      _ ≤ M * eta := mul_le_mul_of_nonneg_left (hTV _ hsum) hM
      _ ≤ 3 * M * eta := by nlinarith [mul_nonneg hM heta]
      _ ≤ delta / 2 := hbudget.trans (min_le_left _ _)
  · intro s hs t ht
    have hsub : s - t ∈ L.ndilate (kappa + kappa) :=
      CyclicBohr.Set.sub_mem_ndilate (hSL hs) (hSL ht)
    have hneg : -(s - t) ∈ L.ndilate (kappa + kappa) :=
      ((L.ndilate (kappa + kappa)).neg_mem_iff _).2 hsub
    exact (centered_correlation_error_le L.carrier_nonempty f hfsupport hfsum hf heta
      (s - t) (hTV _ hsub) (hTV _ hneg)).trans (hbudget.trans (min_le_right _ _))

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrMatchingScales
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_parent_truncated_comparison
    (B L S : CyclicBohr.Set N) (hB : B.IsRankRegular) (hL : L.IsRankRegular)
    {ell sigma delta : ℝ≥0}
    (hLB : L.carrier ⊆ (B.ndilate ell).carrier)
    (hSB : S.carrier ⊆ (B.ndilate sigma).carrier)
    (hSL : S.carrier ⊆ (L.ndilate delta).carrier)
    (hparent : ell + sigma + sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hlocal : delta + delta ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (a f g : ZMod N → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |bilinearIntegral B.carrier B.carrier a f g -
      parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤
      M * (2 * (400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ)) +
        400 * (max L.rank 1 : ℕ) * ((delta + delta : ℝ≥0) : ℝ)) := by
  have hsymm : -L.carrier = L.carrier := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
      exact (L.neg_mem_iff y).2 hy
    · intro h
      exact Finset.mem_neg.mpr ⟨-x, (L.neg_mem_iff x).2 h, neg_neg x⟩
  have hfirst : ∀ r ∈ L.carrier,
      (∑ x, |realUniformMass B.carrier (x - r) - realUniformMass B.carrier x|) ≤
        400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ) := by
    intro r hr
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hparent
    exact CyclicBohr.Set.carrier_ndilate_mono
      (show ell ≤ ell + sigma + sigma from (le_self_add).trans le_self_add) (hLB hr)
  have hsecond : ∀ r ∈ L.carrier, ∀ s ∈ S.carrier, ∀ t ∈ S.carrier,
      (∑ x, |realUniformMass B.carrier (x - (-r + s + t)) - realUniformMass B.carrier x|) ≤
        400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ) := by
    intro r hr s hs t ht
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hparent
    have hmem := CyclicBohr.Set.sub_mem_ndilate
      (CyclicBohr.Set.add_mem_ndilate (hSB hs) (hSB ht)) (hLB hr)
    have hscale : sigma + sigma + ell = ell + sigma + sigma := by ac_rfl
    have hpoint : (s + t) - r = -r + s + t := by abel
    rwa [hscale, hpoint] at hmem
  have hboundary : ∀ s ∈ S.carrier, ∀ t ∈ S.carrier,
      (∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x|) ≤
        400 * (max L.rank 1 : ℕ) * ((delta + delta : ℝ≥0) : ℝ) := by
    intro s hs t ht
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hlocal
      (CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht))
  have h := parent_integral_truncated_comparison B.carrier B.carrier L.carrier S.carrier
    B.carrier_nonempty B.carrier_nonempty L.carrier_nonempty S.carrier_nonempty hsymm
    a f g hM ha hf hg hfirst hsecond hboundary
  simpa only [two_mul] using h

theorem bohr_matched_independent_integral_error
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (C : Finset (ZMod N)) (hC : C.Nonempty) {ell sigma : ℝ≥0}
    (hCL : C ⊆ (L.ndilate ell).carrier) (hCS : C ⊆ (S.ndilate sigma).carrier)
    (hell : ell ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hsigma : sigma + sigma ≤ 1 / (100 * (2 * max S.rank 1 : ℕ) : ℝ≥0))
    (a f g : ZMod N → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
      matchedIntegral L.carrier S.carrier a f g| ≤
      M * (400 * (max L.rank 1 : ℕ) * (ell : ℝ) +
        400 * (max S.rank 1 : ℕ) * ((sigma + sigma : ℝ≥0) : ℝ)) := by
  have hfirst : ∀ u ∈ C,
      (∑ x, |realUniformMass L.carrier (x - u) - realUniformMass L.carrier x|) ≤
        400 * (max L.rank 1 : ℕ) * (ell : ℝ) := by
    intro u hu
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hell (hCL hu)
  have hsecond : ∀ u ∈ C, ∀ v ∈ C,
      (∑ x, |realUniformMass S.carrier (x - (u + v)) - realUniformMass S.carrier x|) ≤
        400 * (max S.rank 1 : ℕ) * ((sigma + sigma : ℝ≥0) : ℝ) := by
    intro u hu v hv
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hS hsigma
      (CyclicBohr.Set.add_mem_ndilate (hCS hu) (hCS hv))
  have h := abs_matchedIndependentAverage_sub_le L.carrier S.carrier C L.carrier_nonempty
    S.carrier_nonempty hC (fun x y => f x * g y * a (x + y)) hM
    (fun x y => abs_unit_weighted_mul_le (hf x) (hg y) (ha (x + y))) hfirst hsecond
  rw [matchedIndependentAverage_eq_cells] at h
  exact h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_matching_scales_with_scales
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {M epsilon : ℝ} (hM : 0 ≤ M) (hepsilon : 0 < epsilon)
    (kappa tau : ℝ≥0) (hkappa0 : 0 < kappa)
    (hkappaScale : kappa ≤ localizedAverageScale B.rank M (epsilon / 4))
    (htau0 : 0 < tau) (htau : tau ≤ kappa / 2) :
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = B.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      (kappa : ℝ) * B.radius / 6 ≤ L.radius ∧ L.radius ≤ (kappa : ℝ) * B.radius / 3 ∧
      (kappa : ℝ) * (tau : ℝ) * B.radius / 12 ≤ S.radius ∧ S.radius ≤ (tau : ℝ) * L.radius ∧
      L.carrier ⊆ (B.ndilate (kappa / 3)).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ M) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ epsilon := by
  obtain ⟨_, hlimit, hbound⟩ := localizedAverageScale_spec B.rank hM
    (show 0 < epsilon / 4 by positivity)
  have hkappa := hkappaScale.trans hlimit
  have hscaleR : (kappa : ℝ) ≤ localizedAverageScale B.rank M (epsilon / 4) := by
    exact_mod_cast hkappaScale
  have herror : M * (400 * (max B.rank 1 : ℕ) * (kappa : ℝ)) ≤ epsilon / 4 := by
    apply le_trans _ hbound
    gcongr
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have hell0 : 0 < kappa / 3 := div_pos hkappa0 (by norm_num)
  have hell1 : kappa / 3 ≤ 1 :=
    (div_le_self (by positivity) (by norm_num)).trans hkappa1
  obtain ⟨L, hLfreq, hLreg, hLlo, hLhi, hLB, _⟩ :=
    B.exists_controlled_regular_subdilate hBpos (kappa / 3) hell0 hell1
  change (kappa : ℝ) / 3 * B.radius / 2 ≤ L.radius at hLlo
  change L.radius ≤ (kappa : ℝ) / 3 * B.radius at hLhi
  have hLlower : (kappa : ℝ) * B.radius / 6 ≤ L.radius := by nlinarith [hLlo]
  have hLupper : L.radius ≤ (kappa : ℝ) * B.radius / 3 := by nlinarith [hLhi]
  have hLpos : 0 < L.radius := (show 0 < (kappa : ℝ) * B.radius / 6 by positivity).trans_le hLlower
  have hLrank : L.rank = B.rank := by simp only [CyclicBohr.Set.rank, hLfreq]
  have htau1 : tau ≤ 1 := htau.trans
    ((div_le_self (by positivity) (by norm_num)).trans hkappa1)
  have htauR : (0 : ℝ) < tau := by exact_mod_cast htau0
  obtain ⟨S, hSfreq, hSreg, hSlo, hShi, hSL, _⟩ :=
    L.exists_controlled_regular_subdilate hLpos tau htau0 htau1
  have hSpos : 0 < S.radius :=
    (show 0 < (tau : ℝ) * L.radius / 2 by positivity).trans_le hSlo
  have hSlower : (kappa : ℝ) * (tau : ℝ) * B.radius / 12 ≤ S.radius := by
    have h := mul_le_mul_of_nonneg_left hLlower (show (0 : ℝ) ≤ tau / 2 by positivity)
    nlinarith [hSlo]
  have hSLbase : S.carrier ⊆ L.carrier := by
    have h := hSL.trans (CyclicBohr.Set.carrier_ndilate_mono (B := L) htau1)
    simpa only [CyclicBohr.Set.ndilate_one] using h
  refine ⟨L, S, hLfreq, hSfreq.trans hLfreq, hLreg, hSreg, hLpos, hSpos,
    hLlower, hLupper, hSlower, hShi, hLB, hSL, ?_⟩
  intro a f g ha hf hg
  have hthirds : kappa / 3 + kappa / 3 + kappa / 3 = kappa := by ring
  have htaus : tau + tau ≤ kappa := by
    have h := add_le_add htau htau
    simpa only [add_halves] using h
  have hparent : kappa / 3 + kappa / 3 + kappa / 3 ≤
      1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) := by rwa [hthirds]
  have hlocal : tau + tau ≤
      1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) := by
    rw [hLrank]
    exact htaus.trans hkappa
  have h := bohr_parent_truncated_comparison B L S hB hLreg hLB (hSLbase.trans hLB) hSL
    hparent hlocal a f g hM ha hf hg
  rw [hthirds, hLrank] at h
  have htausR : ((tau + tau : ℝ≥0) : ℝ) ≤ kappa := by exact_mod_cast htaus
  have hlocalError : M * (400 * (max B.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ epsilon / 4 := by
    apply le_trans _ herror
    gcongr
  exact h.trans (by nlinarith [herror, hlocalError])

theorem exists_bohr_matching_scales
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {M epsilon : ℝ} (hM : 0 ≤ M) (hepsilon : 0 < epsilon) :
    let kappa := localizedAverageScale B.rank M (epsilon / 4)
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = B.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      (kappa : ℝ) * B.radius / 6 ≤ L.radius ∧ L.radius ≤ (kappa : ℝ) * B.radius / 3 ∧
      (kappa : ℝ) ^ 2 * B.radius / 24 ≤ S.radius ∧ S.radius ≤ (kappa : ℝ) * L.radius / 2 ∧
      L.carrier ⊆ (B.ndilate (kappa / 3)).carrier ∧
      S.carrier ⊆ (L.ndilate (kappa / 2)).carrier ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ M) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ epsilon := by
  intro kappa
  have hkappa0 : 0 < kappa :=
    (localizedAverageScale_spec B.rank hM (show 0 < epsilon / 4 by positivity)).1
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
      hLlo, hLhi, hSlo, hShi, hLB, hSL, hcompare⟩ :=
    exists_bohr_matching_scales_with_scales B hBpos hB hM hepsilon kappa (kappa / 2)
      hkappa0 le_rfl (div_pos hkappa0 (by norm_num)) le_rfl
  refine ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
    hLlo, hLhi, ?_, ?_, hLB, hSL, hcompare⟩
  · change (kappa : ℝ) * ((kappa : ℝ) / 2) * B.radius / 12 ≤ S.radius at hSlo
    nlinarith [hSlo]
  · change S.radius ≤ (kappa : ℝ) / 2 * L.radius at hShi
    nlinarith [hShi]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentReturnScale
noncomputable section
namespace OAI

section

namespace Erdos3

theorem localizedAverageScale_mono_error (rank : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Monotone (fun epsilon : ℝ => localizedAverageScale rank R epsilon) := by
  intro a b hab
  unfold localizedAverageScale
  apply Real.toNNReal_mono
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hab (by positivity))

theorem localizedAverageScale_exp_lower_of_error (rank : ℕ) {W A E epsilon : ℝ}
    (hW : 0 ≤ W) (hWA : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hepsilon : Real.exp (-E) / 2 ≤ epsilon) :
    Real.exp (-((rank : ℝ) + A + E + 1600)) ≤ (localizedAverageScale rank W epsilon : ℝ) := by
  apply (localizedAverageScale_exp_lower rank hW hWA hA hE).trans
  exact_mod_cast localizedAverageScale_mono_error rank hW hepsilon

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped NNReal

noncomputable def outerMatchingScale (rank : ℕ) (W epsilon : ℝ) (scale : ℝ≥0) : ℝ≥0 :=
  min scale (localizedAverageScale rank W (epsilon / 4))

theorem outerMatchingScale_spec (rank : ℕ) {W epsilon : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hepsilon : 0 < epsilon) (hscale : 0 < scale) :
    0 < outerMatchingScale rank W epsilon scale ∧
      outerMatchingScale rank W epsilon scale ≤ scale ∧
      outerMatchingScale rank W epsilon scale ≤ localizedAverageScale rank W (epsilon / 4) := by
  exact ⟨lt_min hscale (localizedAverageScale_spec rank hW (show 0 < epsilon / 4 by positivity)).1,
    min_le_left _ _, min_le_right _ _⟩

noncomputable def outerMatchingScaleLoss (rank : ℕ) (A E T : ℝ) : ℝ :=
  T + rank + A + E + 1602

theorem outerMatchingScaleLoss_nonneg (rank : ℕ) {A E T : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    0 ≤ outerMatchingScaleLoss rank A E T := by
  unfold outerMatchingScaleLoss
  positivity

theorem outerMatchingScale_exp_lower (rank : ℕ) {W A E T : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    Real.exp (-outerMatchingScaleLoss rank A E T) ≤
      (outerMatchingScale rank W (Real.exp (-E)) scale : ℝ) := by
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have herror : Real.exp (-(E + 2)) / 2 ≤ Real.exp (-E) / 4 := by
    have h := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg (-E))
    rw [← Real.exp_add] at h
    have heq : -E + -2 = -(E + 2) := by ring
    rw [heq] at h
    linarith
  have hlocal := localizedAverageScale_exp_lower_of_error rank hW hcap hA
    (show 0 ≤ E + 2 by positivity) herror
  change _ ≤ min (scale : ℝ) (localizedAverageScale rank W (Real.exp (-E) / 4) : ℝ)
  apply le_min
  · apply le_trans _ hscale
    apply Real.exp_le_exp.mpr
    unfold outerMatchingScaleLoss
    have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
    linarith
  · apply le_trans _ hlocal
    apply Real.exp_le_exp.mpr
    unfold outerMatchingScaleLoss
    linarith

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped NNReal

noncomputable def controlledLocalMomentScale (rank : ℕ) (M delta : ℝ) : ℝ≥0 :=
  localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) / 2

noncomputable def localMomentErrorBudget (delta : ℝ) : ℝ :=
  -Real.log (2 * min (delta / 2) (localMomentGain delta) / 3)

theorem controlledLocalMomentScale_spec (rank : ℕ) {M delta : ℝ}
    (hM : 0 ≤ M) (hdelta : 0 < delta) :
    0 < controlledLocalMomentScale rank M delta ∧
      controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      1200 * (max rank 1 : ℕ) *
          ((controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta : ℝ≥0) : ℝ) * M ≤
        min (delta / 2) (localMomentGain delta) := by
  have hc : 0 < min (delta / 2) (localMomentGain delta) :=
    lt_min (by positivity) (localMomentGain_pos delta)
  obtain ⟨hr, hsmall, herror⟩ := localizedAverageScale_spec rank hM
    (show 0 < min (delta / 2) (localMomentGain delta) / 3 by positivity)
  have heq : controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta =
      localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) := by
    unfold controlledLocalMomentScale
    ring
  refine ⟨div_pos hr (by norm_num), ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    nlinarith

theorem localMomentErrorBudget_spec {delta : ℝ} (hdelta : 0 < delta) :
    0 ≤ localMomentErrorBudget delta ∧
      Real.exp (-localMomentErrorBudget delta) / 2 = min (delta / 2) (localMomentGain delta) / 3 := by
  have hc : 0 < min (delta / 2) (localMomentGain delta) :=
    lt_min (by positivity) (localMomentGain_pos delta)
  have hc1 : min (delta / 2) (localMomentGain delta) ≤ 1 / 2 :=
    (min_le_right _ _).trans (localMomentGain_le_half delta)
  unfold localMomentErrorBudget
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))
  · rw [neg_neg, Real.exp_log (by positivity)]
    ring

theorem controlledLocalMomentScale_exp_lower (rank : ℕ) {M delta A : ℝ}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp A) (hA : 0 ≤ A) (hdelta : 0 < delta) :
    Real.exp (-((rank : ℝ) + A + localMomentErrorBudget delta + 1602)) ≤
      (controlledLocalMomentScale rank M delta : ℝ) := by
  obtain ⟨hE, hEeq⟩ := localMomentErrorBudget_spec hdelta
  have hbase := localizedAverageScale_exp_lower rank hM hcap hA hE
  rw [hEeq] at hbase
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  calc
    _ = Real.exp (-((rank : ℝ) + A + localMomentErrorBudget delta + 1600)) * Real.exp (-2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) : ℝ) * (1 / 2) :=
      mul_le_mul hbase htwo (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      change _ = (localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) : ℝ) / 2
      ring

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem normalized_local_alternatives_at_scale
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (S : Finset (ZMod N)) (hS : S.Nonempty)
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M delta : ℝ} (hu : 0 < u) (hv : 0 < v) (hM : 0 ≤ M) (hdelta : 0 < delta)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) = u) (hmeang : (𝔼 x ∈ L.carrier, g x) = v)
    (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (hSL : S ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier)
    (m : ℕ) (hm : 0 < m) :
    sumLp S (fun x => convolution L.carrier (fun y => f y / u) (fun y => g y / v) x - 1)
        (2 * m) ≤ delta ∨
      ∃ h : ZMod N → ℝ, (h = (fun x => f x / u) ∨ h = (fun x => g x / v)) ∧
        ∃ m' : ℕ, 0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
          1 + localMomentGain delta ≤ differenceLp S (correlation L.carrier h h) (2 * m') := by
  have hfnorm := normalized_mass_one L.carrier f hfsupport hu hmeanf
  have hgnorm := normalized_mass_one L.carrier g hgsupport hv hmeang
  have hcard : (L.carrier.card : ℝ) ≠ 0 := by exact_mod_cast L.card_pos.ne'
  have hfsum : (∑ x, f x / u) = L.carrier.card := by
    simpa only [one_mul] using (div_eq_iff hcard).mp hfnorm
  have hgsum : (∑ x, g x / v) = L.carrier.card := by
    simpa only [one_mul] using (div_eq_iff hcard).mp hgnorm
  obtain ⟨_, hsmall, herror⟩ := controlledLocalMomentScale_spec L.rank hM hdelta
  apply local_alternatives_of_regular_bohr L hL S hS hSL hsmall
    (fun x => f x / u) (fun x => g x / v) _ _ hfsum hgsum _ _ hdelta herror hm
  · intro x hx
    rw [hfsupport x hx, zero_div]
  · intro x hx
    rw [hgsupport x hx, zero_div]
  · intro x
    exact (abs_of_nonneg (div_nonneg (hf x) hu.le)).le.trans (hcapf x)
  · intro x
    exact (abs_of_nonneg (div_nonneg (hg x) hv.le)).le.trans (hcapg x)

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

noncomputable def independentReturnScale (rank : ℕ) (M epsilon : ℝ) : ℝ≥0 :=
  localizedAverageScale rank M (epsilon / 2) / 2

theorem independentReturnScale_spec (rank : ℕ) {M epsilon : ℝ}
    (hM : 0 ≤ M) (hepsilon : 0 < epsilon) :
    0 < independentReturnScale rank M epsilon ∧
      independentReturnScale rank M epsilon ≤ 1 ∧
      independentReturnScale rank M epsilon + independentReturnScale rank M epsilon ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      M * (400 * (max rank 1 : ℕ) * (independentReturnScale rank M epsilon : ℝ) +
        400 * (max rank 1 : ℕ) *
          ((independentReturnScale rank M epsilon + independentReturnScale rank M epsilon : ℝ≥0) : ℝ)) ≤
        epsilon := by
  obtain ⟨hr, hsmall, herror⟩ := localizedAverageScale_spec rank hM
    (show 0 < epsilon / 2 by positivity)
  have heq : independentReturnScale rank M epsilon + independentReturnScale rank M epsilon =
      localizedAverageScale rank M (epsilon / 2) := by
    unfold independentReturnScale
    ring
  have hone : independentReturnScale rank M epsilon ≤ 1 := by
    change localizedAverageScale rank M (epsilon / 2) / 2 ≤ 1
    exact (div_le_self (by positivity) (by norm_num : (1 : ℝ≥0) ≤ 2)).trans
      (localizedAverageScale_le_one rank hM (show 0 < epsilon / 2 by positivity))
  refine ⟨div_pos hr (by norm_num), hone, ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    change M * (400 * (max rank 1 : ℕ) *
      ((localizedAverageScale rank M (epsilon / 2) : ℝ) / 2) +
      400 * (max rank 1 : ℕ) * (localizedAverageScale rank M (epsilon / 2) : ℝ)) ≤ epsilon
    nlinarith

theorem independentReturnScale_exp_lower (rank : ℕ) {M A E : ℝ}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    Real.exp (-((rank : ℝ) + A + E + 1602)) ≤
      (independentReturnScale rank M (Real.exp (-E)) : ℝ) := by
  have hbase := localizedAverageScale_exp_lower rank hM hcap hA hE
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  calc
    _ = Real.exp (-((rank : ℝ) + A + E + 1600)) * Real.exp (-2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (localizedAverageScale rank M (Real.exp (-E) / 2) : ℝ) * (1 / 2) :=
      mul_le_mul hbase htwo (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      change _ = (localizedAverageScale rank M (Real.exp (-E) / 2) : ℝ) / 2
      ring

variable {N : ℕ} [NeZero N]

theorem bohr_matched_independent_at_return_scale
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    (C : Finset (ZMod N)) (hC : C.Nonempty)
    (a f g : ZMod N → ℝ) {M epsilon : ℝ} (hM : 0 ≤ M) (hepsilon : 0 < epsilon)
    (hCS : C ⊆ (S.ndilate (independentReturnScale S.rank M epsilon)).carrier)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
      matchedIntegral L.carrier S.carrier a f g| ≤ epsilon := by
  let zeta := independentReturnScale S.rank M epsilon
  have hrank : L.rank = S.rank := (congrArg Finset.card hfreq).symm
  have hSL : (S.ndilate zeta).carrier ⊆ (L.ndilate zeta).carrier := by
    apply CyclicBohr.Set.carrier_mono
    · change L.frequencies ⊆ S.frequencies
      rw [hfreq]
    · simp only [CyclicBohr.Set.radius_ndilate]
      exact mul_le_mul_of_nonneg_left hwidth zeta.coe_nonneg
  obtain ⟨_, _, hsmall, herror⟩ := independentReturnScale_spec S.rank hM hepsilon
  have hell : zeta ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) := by
    rw [hrank]
    exact le_trans le_self_add hsmall
  have h := bohr_matched_independent_integral_error L S hL hS C hC (hCS.trans hSL) hCS
    hell hsmall a f g hM ha hf hg
  rw [hrank] at h
  exact h.trans herror

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FamilyDerivativeCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_many_family_derivative_correlations {I G : Type*}
    [Fintype I] [Nonempty I] [AddCommGroup G] [Fintype G]
    (f g : I → G → ℂ) (H : Finset I)
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (hg : ∀ i n, ‖g i n‖ ≤ 1)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hdense : α * Fintype.card I ≤ (H.card : ℝ))
    (hcorr : ∀ i ∈ H, δ ≤ ‖finiteCorrelation Finset.univ (f i) (g i)‖) :
    ∃ Q : Finset (I × G), Q.Nonempty ∧
      α * δ ^ 2 / 2 * Fintype.card I * Fintype.card G ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.1 ∈ H ∧ α * δ ^ 2 / 2 ≤
        ‖finiteCorrelation Finset.univ
          (multiplicativeDerivative (f t.1) t.2) (multiplicativeDerivative (g t.1) t.2)‖ := by
  classical
  let value (t : I × G) := if t.1 ∈ H then
    ‖finiteCorrelation Finset.univ
      (multiplicativeDerivative (f t.1) t.2) (multiplicativeDerivative (g t.1) t.2)‖ else 0
  have hrow (i : I) : (if i ∈ H then δ ^ 2 else 0) ≤ 𝔼 k : G, value (i, k) := by
    by_cases hi : i ∈ H
    · simp only [value, hi, ite_true]
      exact (pow_le_pow_left₀ hδ.le (hcorr i hi) 2).trans
        (correlation_sq_le_expect_norm_derivative (f i) (g i))
    · simp only [value, hi, ite_false, Fintype.expect_const, le_refl]
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hindicator : (𝔼 i : I, if i ∈ H then δ ^ 2 else 0) =
      (H.card : ℝ) * δ ^ 2 / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  have hmean : α * δ ^ 2 ≤ 𝔼 t : I × G, value t := by
    calc
      _ ≤ (H.card : ℝ) * δ ^ 2 / Fintype.card I := by
        apply (le_div_iff₀ hcard).mpr
        nlinarith [mul_le_mul_of_nonneg_right hdense (sq_nonneg δ)]
      _ = (𝔼 i : I, if i ∈ H then δ ^ 2 else 0) := hindicator.symm
      _ ≤ 𝔼 i : I, 𝔼 k : G, value (i, k) := Finset.expect_le_expect (fun i _ => hrow i)
      _ = _ := by rw [← Finset.expect_product, Finset.univ_product_univ]
  have hcap (t : I × G) : value t ≤ 1 := by
    by_cases ht : t.1 ∈ H
    · simp only [value, ht, ite_true]
      simpa only [one_pow] using norm_derivativeCorrelation_le (f t.1) (g t.1) (hf t.1) (hg t.1) t.2
    · simp only [value, ht, ite_false, zero_le_one]
  obtain ⟨Q, hQsize, hQcorr⟩ :=
    exists_dense_level_set value (by positivity : 0 ≤ α * δ ^ 2) hcap hmean
  have hsize : α * δ ^ 2 / 2 * Fintype.card I * Fintype.card G ≤ (Q.card : ℝ) := by
    simpa only [Fintype.card_prod, Nat.cast_mul, mul_assoc] using hQsize
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le
      (by positivity : 0 < α * δ ^ 2 / 2 * (Fintype.card I : ℝ) * Fintype.card G) hsize
  refine ⟨Q, hQ, hsize, ?_⟩
  intro t ht
  have hm : t.1 ∈ H := by
    by_contra hn
    have hpos : 0 < value t := lt_of_lt_of_le (by positivity) (hQcorr t ht)
    simp only [value, hn, ite_false, lt_self_iff_false] at hpos
  exact ⟨hm, by simpa only [value, hm, ite_true] using hQcorr t ht⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrMatchedContraction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_matched_potential_contraction
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular) (S C : Finset (ZMod N))
    (hS : S.Nonempty) (hC : C.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hc1 : c ≤ 1)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hcapg : ∀ x, g x / v ≤ M)
    (hcellf : ∀ x, cellAverage C f x / u ≤ K)
    (hcellg : ∀ x, cellAverage C g x / v ≤ K)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 2)
    (hsecond : (1 + c ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => g y / v) x ^ 2)) :
    let rho := 1 - c / (8 * (1 + Real.sqrt K) ^ 2)
    3 / 4 ≤ rho ∧ rho < 1 ∧
      (𝔼 z ∈ matchedCellSpace L.carrier S,
        (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
        rho * (u * v) ^ (1 / 4 : ℝ) := by
  intro rho
  let eta : ℝ := 400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have hsymm : -L.carrier = L.carrier := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
      exact (L.neg_mem_iff y).2 hy
    · intro h
      exact Finset.mem_neg.mpr ⟨-x, (L.neg_mem_iff x).2 h, neg_neg x⟩
  have hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x|) ≤ eta := by
    intro s hs t ht
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hkappa
      (CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht))
  have hsecond' :
      (1 + c / 2 + M ^ 2 * eta ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c / 2 + M ^ 2 * eta ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => g y / v) x ^ 2) := by
    change M ^ 2 * eta ≤ c / 2 at herror
    rcases hsecond with hsecond | hsecond
    · left; linarith
    · right; linarith
  have h := matched_potential_contraction L.carrier S C L.carrier_nonempty hsymm hS hC f g hf hg
    hfsupport hgsupport hu hv heta hmeanf hmeang hcapg hcellf hcellg hTV hsecond'
  have heq : c / 2 / (4 * (1 + Real.sqrt K) ^ 2) = c / (8 * (1 + Real.sqrt K) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  rw [heq] at h
  have hbounds := quarter_contraction_factor_bounds (M := K) (c := c / 2)
    (by linarith) (by linarith)
  rw [heq] at hbounds
  exact ⟨hbounds.1, hbounds.2, h⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CrossRowCharacterDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def characterCrossRow (f g : G → ℂ) (χ : G → AddChar G ℂ) (h n : G) : ℂ :=
  (f n * star (g (n + h))) * star (χ h n)

theorem characterCrossRow_norm (f g : G → ℂ) (χ : G → AddChar G ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (h n : G) :
    ‖characterCrossRow f g χ h n‖ ≤ 1 := by
  simp only [characterCrossRow, norm_mul, norm_star, AddChar.norm_apply, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (hg (n + h))

theorem characterCrossRow_derivative (f g : G → ℂ) (χ : G → AddChar G ℂ) (h k n : G) :
    multiplicativeDerivative (characterCrossRow f g χ h) k n =
      (multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) * χ h k := by
  have hcancel : χ h n * star (χ h n) = 1 := by
    change χ h n * (starRingEnd ℂ) (χ h n) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    norm_num
  have hshift : n + k + h = n + h + k := by abel
  simp only [characterCrossRow, multiplicativeDerivative, star_mul, star_star,
    (χ h).map_add_eq_mul, hshift]
  calc
    _ = (((f n * star (f (n + k))) * (star (g (n + h)) * g (n + h + k))) * χ h k) *
        (χ h n * star (χ h n)) := by ring
    _ = _ := by rw [hcancel, mul_one]; ring

theorem characterCrossRow_derivative_correlation_norm (f g : G → ℂ)
    (χ : G → AddChar G ℂ) (h k : G) (K : G → ℂ) :
    ‖𝔼 n, multiplicativeDerivative (characterCrossRow f g χ h) k n * star (K n)‖ =
      ‖𝔼 n, (multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) *
        star (K n)‖ := by
  have heq : (𝔼 n, multiplicativeDerivative (characterCrossRow f g χ h) k n * star (K n)) =
      χ h k * (𝔼 n, (multiplicativeDerivative f k n *
        star (multiplicativeDerivative g k (n + h))) * star (K n)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    rw [characterCrossRow_derivative]
    ring
  rw [heq, norm_mul, AddChar.norm_apply, one_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ParametricQuarterTorusExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_parametric_quarter_torus_extension
    {Y D : Type*} [PseudoMetricSpace Y] [Fintype D]
    (F : Y × (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hL : LipschitzWith L F) (hB : ∀ p, ‖F p‖ ≤ B) :
    ∃ g : Y × (D → AddCircle (1 : ℝ)) → ℂ,
      LipschitzWith (2 * L) g ∧ (∀ z, ‖g z‖ ≤ 2 * B) ∧
      ∀ y (v : D → ℝ), (∀ i, |v i| ≤ 1 / 4) →
        g (y, fun i => (v i : AddCircle (1 : ℝ))) = F (y, v) := by
  let Q : Set (Y × (D → AddCircle (1 : ℝ))) := {p | ∀ i, ‖p.2 i‖ ≤ 1 / 4}
  let H : Y × (D → AddCircle (1 : ℝ)) → ℂ := fun p => F (p.1, centeredTorusLift p.2)
  have hH : LipschitzOnWith L H Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hc : dist (centeredTorusLift x.2) (centeredTorusLift y.2) ≤ dist x.2 y.2 := by
      simpa only [NNReal.coe_one, one_mul] using centeredTorusLift_lipschitzOn.dist_le_mul x.2 hx y.2 hy
    have hp : dist (x.1, centeredTorusLift x.2) (y.1, centeredTorusLift y.2) ≤ dist x y :=
      max_le_max le_rfl hc
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg)
  obtain ⟨g, hg, heq, hgb⟩ := exists_complex_bounded_lipschitz_extension H Q L B hH
    (fun p _ => hB (p.1, centeredTorusLift p.2))
  refine ⟨g, hg, hgb, ?_⟩
  intro y v hv
  have hQ : (y, fun i => (v i : AddCircle (1 : ℝ))) ∈ Q := by
    intro i
    rw [norm_eq_abs_centeredCircleLift, centeredCircleLift_coe (hv i)]
    exact hv i
  rw [← heq hQ]
  apply congrArg F
  apply Prod.ext
  · rfl
  · funext i
    exact centeredCircleLift_coe (hv i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueQuarterExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal Classical

variable {A : Type*} [Fintype A] (q : A → ℕ) [∀ a, NeZero (q a)]

noncomputable def residueTuplePoint (r : ∀ a, ZMod (q a)) : A → AddCircle (1 : ℝ) :=
  fun a => ZMod.toAddCircle (r a)

theorem residueTuplePoint_separated (D : ℝ≥0) (hD : ∀ a, (q a : ℝ) ≤ D)
    {r s : ∀ a, ZMod (q a)} (hrs : r ≠ s) :
    (1 : ℝ) ≤ D * dist (residueTuplePoint q r) (residueTuplePoint q s) := by
  obtain ⟨a, ha⟩ := not_forall.mp (fun h : ∀ a, r a = s a => hrs (funext h))
  have h := CircleFourier.one_le_mul_dist_toAddCircle ha
  exact h.trans ((mul_le_mul_of_nonneg_right (hD a) dist_nonneg).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist (residueTuplePoint q r) (residueTuplePoint q s) a) D.coe_nonneg))

theorem exists_residue_tuple_extension {X : Type*} [PseudoMetricSpace X]
    (D L B : ℝ≥0) (hD : ∀ a, (q a : ℝ) ≤ D)
    (f : (∀ a, ZMod (q a)) → X → ℂ)
    (hf : ∀ r, LipschitzWith L (f r)) (hb : ∀ r x, ‖f r x‖ ≤ B) :
    ∃ g : (A → AddCircle (1 : ℝ)) × X → ℂ,
      LipschitzWith (2 * max L (2 * B * D)) g ∧
      (∀ r x, g (residueTuplePoint q r, x) = f r x) ∧ ∀ z, ‖g z‖ ≤ 2 * B :=
  exists_bounded_extension_on_separated_labels (residueTuplePoint q) D L B
    (fun _ _ h => residueTuplePoint_separated q D hD h) f hf hb

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_residue_quarter_extension {A D : Type*} [Fintype A] [Fintype D]
    (q : A → ℕ) [∀ a, NeZero (q a)] (V L : ℝ≥0) (hV : ∀ a, (q a : ℝ) ≤ V)
    (f : (∀ a, ZMod (q a)) → (D → ℝ) → ℂ)
    (hf : ∀ r, LipschitzWith L (f r)) (hb : ∀ r x, ‖f r x‖ ≤ 1) :
    ∃ g : (A → AddCircle (1 : ℝ)) × (D → AddCircle (1 : ℝ)) → ℂ,
      LipschitzWith (4 * max L (2 * V)) g ∧ (∀ z, ‖g z‖ ≤ 4) ∧
      ∀ r (v : D → ℝ), (∀ i, |v i| ≤ 1 / 4) →
        g (residueTuplePoint q r, fun i => (v i : AddCircle (1 : ℝ))) = f r v := by
  obtain ⟨F, hF, hFeq, hFb⟩ := exists_residue_tuple_extension q V L 1 hV f hf hb
  have hF' : LipschitzWith (2 * max L (2 * V)) F := by simpa only [mul_one] using hF
  have hFb' : ∀ z, ‖F z‖ ≤ (2 : ℝ≥0) := by simpa using hFb
  obtain ⟨g, hg, hgb, hgeq⟩ := exists_parametric_quarter_torus_extension F
    (2 * max L (2 * V)) 2 hF' hFb'
  refine ⟨g, ?_, ?_, ?_⟩
  · convert hg using 1
    ring
  · convert hgb using 1
    norm_num
  · intro r v hv
    exact (hgeq (residueTuplePoint q r) v hv).trans (hFeq r v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteSectionPermutation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

noncomputable def finiteWeightedLp (w : X → ℝ) (p : ℝ) (f : X → ℝ) : ℝ :=
  (∑ x, w x * |f x| ^ p) ^ (1 / p)

theorem finiteWeightedMoment_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : ℝ) (f : X → ℝ) : 0 ≤ ∑ x, w x * |f x| ^ p :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _))

theorem finiteWeightedLp_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : ℝ) (f : X → ℝ) : 0 ≤ finiteWeightedLp w p f :=
  Real.rpow_nonneg (finiteWeightedMoment_nonneg w hw p f) _

theorem finiteWeightedLp_mono (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (f g : X → ℝ) (hfg : ∀ x, |f x| ≤ |g x|) :
    finiteWeightedLp w p f ≤ finiteWeightedLp w p g := by
  unfold finiteWeightedLp
  apply Real.rpow_le_rpow (finiteWeightedMoment_nonneg w hw p f)
  · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hfg x) hp.le) (hw x))
  · positivity

theorem finiteWeightedLp_smul (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (f : X → ℝ) :
    finiteWeightedLp w p (fun x => c * f x) = c * finiteWeightedLp w p f := by
  have hm : (∑ x, w x * |c * f x| ^ p) = c ^ p * ∑ x, w x * |f x| ^ p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    ring
  unfold finiteWeightedLp
  rw [hm, Real.mul_rpow (Real.rpow_nonneg hc _) (finiteWeightedMoment_nonneg w hw p f),
    ← Real.rpow_mul hc]
  have he : p * (1 / p) = 1 := by field_simp
  rw [he, Real.rpow_one]

theorem finiteWeightedLp_rpow (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    finiteWeightedLp w p (fun x => f x ^ a) =
      finiteWeightedLp w (a * p) f ^ a := by
  have hpoint (x : X) : |f x ^ a| ^ p = |f x| ^ (a * p) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hf x) _), abs_of_nonneg (hf x), Real.rpow_mul (hf x)]
  unfold finiteWeightedLp
  simp_rw [hpoint]
  rw [← Real.rpow_mul (finiteWeightedMoment_nonneg w hw (a * p) f)]
  congr 1
  field_simp

theorem finiteWeightedLp_two (w : X → ℝ) (f : X → ℝ) :
    finiteWeightedLp w 2 f = Real.sqrt (∑ x, w x * f x ^ 2) := by
  simp only [finiteWeightedLp, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

noncomputable def finiteMixedLp (w : ℕ → X → ℝ) (p : ℕ → ℝ) :
    (n : ℕ) → ((Fin n → X) → ℝ) → ℝ
  | 0, f => |f (fun i => Fin.elim0 i)|
  | n + 1, f => finiteMixedLp w p n
      (fun v => finiteWeightedLp (w n) (p n) (fun a => f (Fin.snoc v a)))

theorem finiteMixedLp_nonneg (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (f : (Fin n → X) → ℝ) : 0 ≤ finiteMixedLp w p n f := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact ih _

theorem finiteMixedLp_mono (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (hp : ∀ i < n, 0 < p i)
    (f g : (Fin n → X) → ℝ) (hfg : ∀ v, |f v| ≤ |g v|) :
    finiteMixedLp w p n f ≤ finiteMixedLp w p n g := by
  induction n with
  | zero => exact hfg _
  | succ n ih =>
    apply ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega))
    intro v
    rw [abs_of_nonneg (finiteWeightedLp_nonneg (w n) (hw n (by omega)) _ _),
      abs_of_nonneg (finiteWeightedLp_nonneg (w n) (hw n (by omega)) _ _)]
    exact finiteWeightedLp_mono (w n) (hw n (by omega)) (hp n (by omega)) _ _
      (fun a => hfg (Fin.snoc v a))

theorem finiteMixedLp_smul (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (hp : ∀ i < n, 0 < p i)
    {c : ℝ} (hc : 0 ≤ c) (f : (Fin n → X) → ℝ) :
    finiteMixedLp w p n (fun v => c * f v) = c * finiteMixedLp w p n f := by
  induction n with
  | zero =>
    change |c * f _| = c * |f _|
    rw [abs_mul, abs_of_nonneg hc]
  | succ n ih =>
    simp only [finiteMixedLp,
      finiteWeightedLp_smul (w n) (hw n (by omega)) (hp n (by omega)) hc]
    exact ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega)) _

theorem finiteMixedLp_rpow (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (hp : ∀ i < n, 0 < p i)
    {a : ℝ} (ha : 0 < a) (f : (Fin n → X) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    finiteMixedLp w p n (fun v => f v ^ a) =
      finiteMixedLp w (fun i => a * p i) n f ^ a := by
  induction n with
  | zero => simp only [finiteMixedLp, abs_of_nonneg (hf _),
      abs_of_nonneg (Real.rpow_nonneg (hf _) _)]
  | succ n ih =>
    simp only [finiteMixedLp,
      finiteWeightedLp_rpow (w n) (hw n (by omega)) (hp n (by omega)) ha _
        (fun x => hf _)]
    exact ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega)) _
      (fun v => finiteWeightedLp_nonneg (w n) (hw n (by omega)) _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

noncomputable def finiteSectionIntegral (w : ℕ → X → ℝ) :
    (n : ℕ) → (Fin n → Bool) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ
  | 0, _, f, _ => f (fun i => Fin.elim0 i)
  | n + 1, s, f, z =>
      if s (Fin.last n) then
        finiteSectionIntegral w n (Fin.init s)
          (fun v => f (Fin.snoc v (z (Fin.last n)))) (Fin.init z)
      else
        finiteSectionIntegral w n (Fin.init s)
          (fun v => ∑ a, w n a * f (Fin.snoc v a)) (Fin.init z)

noncomputable def finiteSectionL2Norm (w : ℕ → X → ℝ) (n : ℕ)
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X) : ℝ :=
  Real.sqrt (finiteSectionIntegral w n s (fun v => f v ^ 2) z)

def finiteSectionCount {n : ℕ} (s : Fin n → Bool) : ℕ :=
  ∑ i, if s i then 1 else 0

theorem finiteSectionCount_succ (n : ℕ) (s : Fin (n + 1) → Bool) :
    finiteSectionCount s = finiteSectionCount (Fin.init s) +
      (if s (Fin.last n) then 1 else 0) :=
  Fin.sum_univ_castSucc _

theorem finiteSectionIntegral_nonneg (w : ℕ → X → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (s : Fin n → Bool)
    (f : (Fin n → X) → ℝ) (hf : ∀ v, 0 ≤ f v) (z : Fin n → X) :
    0 ≤ finiteSectionIntegral w n s f z := by
  induction n with
  | zero => exact hf _
  | succ n ih =>
    simp only [finiteSectionIntegral]
    split
    · exact ih (fun i hi => hw i (by omega)) _ _ (fun v => hf _) _
    · exact ih (fun i hi => hw i (by omega)) _ _
        (fun v => Finset.sum_nonneg (fun x _ => mul_nonneg (hw n (by omega) x) (hf _))) _

theorem finiteSectionL2Norm_zero (w : ℕ → X → ℝ) (s : Fin 0 → Bool)
    (f : (Fin 0 → X) → ℝ) (z : Fin 0 → X) :
    finiteSectionL2Norm w 0 s f z = |f (fun i => Fin.elim0 i)| := by
  simp only [finiteSectionL2Norm, finiteSectionIntegral, Real.sqrt_sq_eq_abs]

theorem finiteSectionL2Norm_fix (w : ℕ → X → ℝ) (n : ℕ)
    (s : Fin (n + 1) → Bool) (hs : s (Fin.last n) = true)
    (f : (Fin (n + 1) → X) → ℝ) (z : Fin (n + 1) → X) :
    finiteSectionL2Norm w (n + 1) s f z =
      finiteSectionL2Norm w n (Fin.init s)
        (fun v => f (Fin.snoc v (z (Fin.last n)))) (Fin.init z) := by
  simp only [finiteSectionL2Norm, finiteSectionIntegral, hs, ite_true]

theorem finiteSectionL2Norm_integrate (w : ℕ → X → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w n x) (s : Fin (n + 1) → Bool) (hs : s (Fin.last n) = false)
    (f : (Fin (n + 1) → X) → ℝ) (z : Fin (n + 1) → X) :
    finiteSectionL2Norm w (n + 1) s f z =
      finiteSectionL2Norm w n (Fin.init s)
        (fun v => finiteWeightedLp (w n) 2 (fun a => f (Fin.snoc v a))) (Fin.init z) := by
  have hB : (fun v => finiteWeightedLp (w n) 2 (fun a => f (Fin.snoc v a)) ^ 2) =
      (fun v => ∑ a, w n a * f (Fin.snoc v a) ^ 2) := by
    funext v
    rw [finiteWeightedLp_two, Real.sq_sqrt]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
  simp only [finiteSectionL2Norm, finiteSectionIntegral, hs, Bool.false_eq_true, ite_false, hB]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedLp_interpolate_two (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p C : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ C) :
    finiteWeightedLp w p f ≤ C ^ (1 - 2 / p) * finiteWeightedLp w 2 f ^ (2 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hm : (∑ x, w x * |f x| ^ p) ≤ C ^ (p - 2) * ∑ x, w x * |f x| ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have he : p = (p - 2) + 2 := by ring
    have hxp : |f x| ^ p = |f x| ^ (p - 2) * |f x| ^ (2 : ℝ) := by
      conv_lhs => rw [he]
      exact Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hp) (by norm_num)
    rw [hxp]
    calc
      w x * (|f x| ^ (p - 2) * |f x| ^ (2 : ℝ)) ≤
          w x * (C ^ (p - 2) * |f x| ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hf x) (sub_nonneg.mpr hp))
          (Real.rpow_nonneg (abs_nonneg _) _)) (hw x)
      _ = C ^ (p - 2) * (w x * |f x| ^ (2 : ℝ)) := by ring
  have hpow := Real.rpow_le_rpow (finiteWeightedMoment_nonneg w hw p f) hm
    (show 0 ≤ 1 / p by positivity)
  have he : (p - 2) * (1 / p) = 1 - 2 / p := by field_simp
  have he2 : (1 / (2 : ℝ)) * (2 / p) = 1 / p := by ring
  simpa only [finiteWeightedLp,
    Real.mul_rpow (Real.rpow_nonneg hC _) (finiteWeightedMoment_nonneg w hw 2 f),
    ← Real.rpow_mul hC, he,
    ← Real.rpow_mul (finiteWeightedMoment_nonneg w hw 2 f), he2] using hpow

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

noncomputable def finiteWeightedL2Map (w : X → ℝ) : (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X where
  toFun f := WithLp.toLp 2 (fun x => Real.sqrt (w x) * f x)
  map_add' f g := by
    ext x
    change Real.sqrt (w x) * (f x + g x) = Real.sqrt (w x) * f x + Real.sqrt (w x) * g x
    ring
  map_smul' c f := by
    ext x
    change Real.sqrt (w x) * (c * f x) = c * (Real.sqrt (w x) * f x)
    ring

theorem norm_finiteWeightedL2Map (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    ‖finiteWeightedL2Map w f‖ = finiteWeightedLp w 2 f := by
  rw [EuclideanSpace.norm_eq, finiteWeightedLp_two]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change |Real.sqrt (w x) * f x| ^ 2 = w x * f x ^ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hw x)]

theorem finiteWeightedLp_two_sum_le {J : Type*} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (D : Finset J) (f : J → X → ℝ) :
    finiteWeightedLp w 2 (fun x => ∑ j ∈ D, f j x) ≤ ∑ j ∈ D, finiteWeightedLp w 2 (f j) := by
  have he : (fun x => ∑ j ∈ D, f j x) = ∑ j ∈ D, f j := by
    funext x
    simp only [Finset.sum_apply]
  rw [he, ← norm_finiteWeightedL2Map w hw, map_sum]
  exact (norm_sum_le D (fun j => finiteWeightedL2Map w (f j))).trans_eq
    (Finset.sum_congr rfl (fun j _ => norm_finiteWeightedL2Map w hw (f j)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedLp_rpow_self (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    finiteWeightedLp w p f ^ p = ∑ x, w x * |f x| ^ p := by
  unfold finiteWeightedLp
  rw [one_div, Real.rpow_inv_rpow (finiteWeightedMoment_nonneg w hw p f) hp.ne']

theorem finiteWeightedLp_zero_support (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (f : X → ℝ) (h : finiteWeightedLp w p f = 0)
    (x : X) (hx : w x ≠ 0) : f x = 0 := by
  have hm : (∑ x, w x * |f x| ^ p) = 0 := by
    rw [← finiteWeightedLp_rpow_self w hw hp f, h, Real.zero_rpow hp.ne']
  have ht : w x * |f x| ^ p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (hw y) (Real.rpow_nonneg (abs_nonneg _) _))).mp hm x (Finset.mem_univ x)
  have ha : |f x| ^ p = 0 := (mul_eq_zero.mp ht).resolve_left hx
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp ha)

theorem finiteWeightedLp_abs (w : X → ℝ) (p : ℝ) (f : X → ℝ) :
    finiteWeightedLp w p (fun x => |f x|) = finiteWeightedLp w p f := by
  simp only [finiteWeightedLp, abs_abs]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

noncomputable def finiteMaskedLpStep (w : X → ℝ) (p : ℝ) (b : Bool) (x₀ : X)
    (n : ℕ) (f : (Fin (n + 1) → X) → ℝ) (v : Fin n → X) : ℝ :=
  if b then finiteWeightedLp w p (fun a => f (Fin.snoc v a)) else f (Fin.snoc v x₀)

noncomputable def finiteMaskedMixedLp (w : ℕ → X → ℝ) (p : ℕ → ℝ)
    (s : ℕ → Bool) (x₀ : X) : (n : ℕ) → ((Fin n → X) → ℝ) → ℝ
  | 0, f => |f (fun i => Fin.elim0 i)|
  | n + 1, f => finiteMaskedMixedLp w p s x₀ n (finiteMaskedLpStep (w n) (p n) (s n) x₀ n f)

theorem finiteMaskedMixedLp_nonneg (w : ℕ → X → ℝ) (p : ℕ → ℝ)
    (s : ℕ → Bool) (x₀ : X) (n : ℕ) (f : (Fin n → X) → ℝ) :
    0 ≤ finiteMaskedMixedLp w p s x₀ n f := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact ih _

theorem finiteMaskedMixedLp_all (w : ℕ → X → ℝ) (p : ℕ → ℝ)
    (x₀ : X) (n : ℕ) (f : (Fin n → X) → ℝ) :
    finiteMaskedMixedLp w p (fun _ => true) x₀ n f = finiteMixedLp w p n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteMaskedMixedLp, finiteMixedLp, ih]
    rfl

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

def finiteSectionL2Control (w : ℕ → X → ℝ) :
    (n : ℕ) → ((Fin n → X) → ℝ) → (ℕ → ℝ) → Prop
  | 0, f, E => |f (fun i => Fin.elim0 i)| ≤ E 0
  | n + 1, f, E =>
      (∀ a, finiteSectionL2Control w n (fun v => f (Fin.snoc v a))
        (fun j => E (j + 1))) ∧
      finiteSectionL2Control w n
        (fun v => finiteWeightedLp (w n) 2 (fun a => f (Fin.snoc v a))) E

theorem finiteSectionL2Control_pointwise (w : ℕ → X → ℝ) (n : ℕ)
    (f : (Fin n → X) → ℝ) (E : ℕ → ℝ) (h : finiteSectionL2Control w n f E) :
    ∀ v, |f v| ≤ E n := by
  induction n generalizing E with
  | zero =>
    intro v
    have hv : v = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
    simpa only [hv, finiteSectionL2Control] using h
  | succ n ih =>
    intro v
    have hs := ih _ _ (h.1 (v (Fin.last n))) (Fin.init v)
    simpa only [Fin.snoc_init_self] using hs

theorem finiteSectionL2Control_norm (w : ℕ → X → ℝ) (n : ℕ)
    (f : (Fin n → X) → ℝ) (E : ℕ → ℝ) (h : finiteSectionL2Control w n f E) :
    finiteMixedLp w (fun _ => 2) n f ≤ E 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih _ h.2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteSectionCount_eq_card (n : ℕ) (s : Fin n → Bool) :
    finiteSectionCount s = Fintype.card {i : Fin n // s i = true} := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem finiteSection_free_card (n : ℕ) (s : Fin n → Bool) :
    Fintype.card {i : Fin n // s i ≠ true} = n - finiteSectionCount s := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, finiteSectionCount_eq_card]

noncomputable def finiteSectionFreeOrder (n : ℕ) (s : Fin n → Bool) :
    Fin (n - finiteSectionCount s) ≃o {i : Fin n // s i ≠ true} :=
  Fintype.orderIsoFinOfCardEq _ (finiteSection_free_card n s)

noncomputable def finiteSectionFill {X : Type*} (n : ℕ) (s : Fin n → Bool)
    (z : Fin n → X) (v : Fin (n - finiteSectionCount s) → X) : Fin n → X :=
  finiteSplitPoint (fun i => s i = true) (fun i => z i)
    (fun i => v ((finiteSectionFreeOrder n s).symm i))

theorem finiteSectionFill_fixed {X : Type*} (n : ℕ) (s : Fin n → Bool)
    (z : Fin n → X) (v : Fin (n - finiteSectionCount s) → X) (i : Fin n) (hi : s i = true) :
    finiteSectionFill n s z v i = z i := by
  exact finiteSplitPoint_fixed (fun i => s i = true) _ _ ⟨i, hi⟩

theorem finiteSectionFill_free {X : Type*} (n : ℕ) (s : Fin n → Bool)
    (z : Fin n → X) (v : Fin (n - finiteSectionCount s) → X) (i : Fin (n - finiteSectionCount s)) :
    finiteSectionFill n s z v (finiteSectionFreeOrder n s i) = v i := by
  unfold finiteSectionFill
  rw [finiteSplitPoint_free, OrderIso.symm_apply_apply]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

noncomputable def finiteSectionWeight (w : X → ℝ) (b : Bool) (z x : X) : ℝ := by
  classical
  exact if b then (if x = z then 1 else 0) else w x

omit [Fintype X] in
theorem finiteSectionWeight_false (w : X → ℝ) (z x : X) :
    finiteSectionWeight w false z x = w x := by
  simp only [finiteSectionWeight, Bool.false_eq_true, ite_false]

theorem finiteSectionWeight_sum_true (w : X → ℝ) (z : X) (f : X → ℝ) :
    (∑ x, finiteSectionWeight w true z x * f x) = f z := by
  classical
  simp [finiteSectionWeight]

theorem finiteSectionIntegral_eq_product (w : ℕ → X → ℝ) (n : ℕ)
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionIntegral w n s f z =
      finiteProductIntegral (fun i : Fin n => finiteSectionWeight (w i) (s i) (z i)) f := by
  induction n with
  | zero => rw [finiteSectionIntegral, finiteProductIntegral_zero]
  | succ n ih =>
    rw [finiteProductIntegral_snoc]
    cases hs : s (Fin.last n) with
    | false =>
      simp only [finiteSectionIntegral, hs, Bool.false_eq_true, ite_false,
        finiteSectionWeight_false, Fin.val_last, ih]
      rfl
    | true =>
      simp only [finiteSectionIntegral, hs, ite_true, finiteSectionWeight_sum_true, ih]
      rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω J L : Type*} [Fintype Ω]

theorem FiniteProbabilityWeights.familyL2_eq (p : FiniteProbabilityWeights Ω)
    (E : Finset L) (g : L → Ω → ℝ) :
    finiteWeightedLp (fun v : ↥E × Ω => p.weight v.2) 2 (fun v => g v.1 v.2) =
      Real.sqrt (∑ l ∈ E, p.mean (fun x => g l x ^ 2)) := by
  rw [finiteWeightedLp_two, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_coe_sort E (fun l => p.mean (fun x => g l x ^ 2))

theorem FiniteProbabilityWeights.sqrt_sum_mean_sq_triangle (p : FiniteProbabilityWeights Ω)
    (D : Finset J) (E : Finset L) (f : J → L → Ω → ℝ) :
    Real.sqrt (∑ l ∈ E, p.mean (fun x => (∑ j ∈ D, f j l x) ^ 2)) ≤
      ∑ j ∈ D, Real.sqrt (∑ l ∈ E, p.mean (fun x => f j l x ^ 2)) := by
  have h := finiteWeightedLp_two_sum_le (fun v : ↥E × Ω => p.weight v.2)
    (fun v => p.nonneg v.2) D (fun j v => f j v.1 v.2)
  rw [p.familyL2_eq E (fun l x => ∑ j ∈ D, f j l x)] at h
  simpa only [p.familyL2_eq] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteSectionCount_permute {n : ℕ} (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    finiteSectionCount (fun i => s (e i)) = finiteSectionCount s := by
  unfold finiteSectionCount
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem finiteSectionIntegral_permute (w : X → ℝ) (n : ℕ) (e : Equiv.Perm (Fin n))
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionIntegral (fun _ => w) n s (fun v => f (fun i => v (e i))) z =
      finiteSectionIntegral (fun _ => w) n (fun i => s (e i)) f (fun i => z (e i)) := by
  rw [finiteSectionIntegral_eq_product, finiteSectionIntegral_eq_product]
  have h := finiteProductIntegral_reindex e
    (fun i => finiteSectionWeight w (s i) (z i)) (fun v => f (fun i => v (e i)))
  simpa only [Equiv.symm_apply_apply] using h.symm

theorem finiteSectionL2Norm_permute (w : X → ℝ) (n : ℕ) (e : Equiv.Perm (Fin n))
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionL2Norm (fun _ => w) n s (fun v => f (fun i => v (e i))) z =
      finiteSectionL2Norm (fun _ => w) n (fun i => s (e i)) f (fun i => z (e i)) := by
  exact congrArg Real.sqrt
    (finiteSectionIntegral_permute w n e s (fun v => f v ^ 2) z)

theorem finiteSectionL2Bounds_permute (w : X → ℝ) (n : ℕ) (e : Equiv.Perm (Fin n))
    (f : (Fin n → X) → ℝ) (E : ℕ → ℝ)
    (h : ∀ s z, finiteSectionL2Norm (fun _ => w) n s f z ≤ E (finiteSectionCount s)) :
    ∀ s z, finiteSectionL2Norm (fun _ => w) n s (fun v => f (fun i => v (e i))) z ≤
      E (finiteSectionCount s) := by
  intro s z
  rw [finiteSectionL2Norm_permute]
  have hh := h (fun i => s (e i)) (fun i => z (e i))
  simpa only [finiteSectionCount_permute] using hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AlgebraicMajorWeightedDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B R : Type*} [CommRing R]

theorem majorShiftCoordinates_weightedSupportLE (v : U → ℕ) (w : B → ℕ)
    (e : B → MvPolynomial U R)
    (he : ∀ j, e j ∈ weightedSupportLE v (w j)) (j : B) :
    majorShiftCoordinates e j ∈ weightedSupportLE (Sum.elim v w) (w j) := by
  exact (weightedSupportLE _ _).add_mem
    (weightedSupportLE_X (Sum.elim v w) (Sum.inr j))
    (weightedSupportLE_rename_inl_ring v w (he j))

theorem majorShiftSubstitution_weightedSupportLE (v : U → ℕ) (w : B → ℕ)
    (e : B → MvPolynomial U R)
    (he : ∀ j, e j ∈ weightedSupportLE v (w j)) (i : U ⊕ B) :
    majorShiftSubstitution e i ∈ weightedSupportLE (Sum.elim v w) (Sum.elim v w i) := by
  cases i with
  | inl i => exact weightedSupportLE_X (Sum.elim v w) (Sum.inl i)
  | inr j => exact majorShiftCoordinates_weightedSupportLE v w e he j

theorem majorSlowPolynomial_weightedSupportLE (v : U → ℕ) (w : B → ℕ)
    (D0 : MvPolynomial B R) (E : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (e : B → MvPolynomial U R) {d : ℕ}
    (hD0 : D0 ∈ weightedSupportLE w d)
    (hE : E ∈ weightedSupportLE (Sum.elim v w) d)
    (hV : V ∈ weightedSupportLE w d)
    (he : ∀ j, e j ∈ weightedSupportLE v (w j)) :
    majorSlowPolynomial D0 E V e ∈ weightedSupportLE (Sum.elim v w) d := by
  unfold majorSlowPolynomial
  apply (weightedSupportLE _ _).sub_mem
  · apply (weightedSupportLE _ _).add_mem (weightedSupportLE_rename_inr_ring v w hD0)
    exact weightedSupportLE_aeval (Sum.elim v w) (Sum.elim v w)
      (majorShiftSubstitution e) (majorShiftSubstitution_weightedSupportLE v w e he) hE
  · exact weightedSupportLE_aeval w (Sum.elim v w) (majorShiftCoordinates e)
      (majorShiftCoordinates_weightedSupportLE v w e he) hV

theorem majorRationalPolynomial_weightedSupportLE (v : U → ℕ) (w : B → ℕ)
    (Q : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (a : B → MvPolynomial U R) {d : ℕ}
    (hQ : Q ∈ weightedSupportLE (Sum.elim v w) d)
    (hV : V ∈ weightedSupportLE w d)
    (ha : ∀ j, a j ∈ weightedSupportLE v (w j)) :
    majorRationalPolynomial Q V a ∈ weightedSupportLE (Sum.elim v w) d := by
  apply (weightedSupportLE _ _).add_mem hQ
  exact weightedSupportLE_aeval w (Sum.elim v w) (majorShiftCoordinates (-a))
    (majorShiftCoordinates_weightedSupportLE v w (-a)
      (fun j => (weightedSupportLE v (w j)).neg_mem (ha j))) hV

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RationalPolynomialFromRealGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem exists_rationalPolynomial_of_realCoefficientGrid
    {σ : Type*} (P : MvPolynomial σ ℝ) {q : ℕ} (hq : 0 < q)
    (hP : realPolynomialCoefficientGrid q P) :
    ∃ Q : MvPolynomial σ ℚ,
      MvPolynomial.map (algebraMap ℚ ℝ) Q = P ∧
      (fun α => Q.coeff α) ∈ denominatorGrid q ∧ Q.totalDegree = P.totalDegree := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨z, hz⟩ := hP
  have hrange : P ∈ (MvPolynomial.map (algebraMap ℚ ℝ)).range := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨α, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine ⟨(z α : ℚ) / (q : ℚ), ?_⟩
    have hα : (z α : ℝ) = (q : ℝ) * P.coeff α := congrFun hz α
    simp only [map_div₀, map_intCast, map_natCast, hα, mul_div_cancel_left₀ _ hq0]
  obtain ⟨Q, hQ⟩ := hrange
  refine ⟨Q, hQ, ?_, ?_⟩
  · apply (realPolynomialCoefficientGrid_ratCast_iff q Q).mp
    rw [hQ]
    exact ⟨z, hz⟩
  · rw [← hQ]
    unfold totalDegree
    rw [MvPolynomial.support_map_of_injective Q (algebraMap ℚ ℝ).injective]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProductMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem finiteProductIntegral_const (w : I → X → ℝ) (c : ℝ) :
    finiteProductIntegral w (fun _ => c) = (∏ i, ∑ x, w i x) * c := by
  unfold finiteProductIntegral
  rw [← Finset.sum_mul]
  exact congrArg (fun t : ℝ => t * c) (Fintype.prod_sum w).symm

theorem finiteProductIntegral_const_of_mass_one (w : I → X → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) (c : ℝ) :
    finiteProductIntegral w (fun _ => c) = c := by
  rw [finiteProductIntegral_const]
  simp only [hw, Finset.prod_const_one, one_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteMixedPermutation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteMixedLpCore (p E : ℕ → ℝ) : ℕ → ℝ
  | 0 => E 0 ^ (2 / p 0)
  | n + 1 => finiteMixedLpCore p E n * E (n + 1) ^ (2 / p (n + 1) - 2 / p n)

noncomputable def finiteMixedLpBound (p E : ℕ → ℝ) : ℕ → ℝ
  | 0 => E 0
  | n + 1 => finiteMixedLpCore p E n * E (n + 1) ^ (1 - 2 / p n)

theorem finiteMixedLpCore_nonneg (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (n : ℕ) :
    0 ≤ finiteMixedLpCore p E n := by
  induction n with
  | zero => exact Real.rpow_nonneg (hE _) _
  | succ n ih => exact mul_nonneg ih (Real.rpow_nonneg (hE _) _)

theorem finiteMixedLpBound_nonneg (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (n : ℕ) :
    0 ≤ finiteMixedLpBound p E n := by
  cases n with
  | zero => exact hE 0
  | succ n =>
    exact mul_nonneg (finiteMixedLpCore_nonneg p E hE n)
      (Real.rpow_nonneg (hE _) _)

theorem finiteMixedLpCore_eq_product (p E : ℕ → ℝ) (n : ℕ) :
    finiteMixedLpCore p E n = E 0 ^ (2 / p 0) *
      ∏ j ∈ Finset.range n, E (j + 1) ^ (2 / p (j + 1) - 2 / p j) := by
  induction n with
  | zero => simp [finiteMixedLpCore]
  | succ n ih => simp only [finiteMixedLpCore, ih, Finset.prod_range_succ, mul_assoc]

theorem scaled_reciprocal_exponent {a p : ℝ} (ha : a ≠ 0) (hp : p ≠ 0) :
    (2 / (a * p)) * a = 2 / p := by
  field_simp

theorem finiteMixedLpCore_scale (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (n : ℕ) (hp : ∀ i ≤ n, 0 < p i) {a : ℝ} (ha : 0 < a) :
    finiteMixedLpCore (fun i => a * p i) E n ^ a = finiteMixedLpCore p E n := by
  induction n with
  | zero =>
    simp only [finiteMixedLpCore, ← Real.rpow_mul (hE 0)]
    rw [scaled_reciprocal_exponent ha.ne' (hp 0 (by omega)).ne']
  | succ n ih =>
    rw [finiteMixedLpCore, finiteMixedLpCore,
      Real.mul_rpow (finiteMixedLpCore_nonneg _ E hE n) (Real.rpow_nonneg (hE _) _),
      ih (fun i hi => hp i (by omega)), ← Real.rpow_mul (hE (n + 1))]
    congr 2
    rw [sub_mul, scaled_reciprocal_exponent ha.ne' (hp (n + 1) (by omega)).ne',
      scaled_reciprocal_exponent ha.ne' (hp n (by omega)).ne']

theorem finiteMixedLpBound_step (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (n : ℕ) (hp : ∀ i ≤ n, 0 < p i) :
    finiteMixedLpBound p E (n + 1) =
      E (n + 1) ^ (1 - 2 / p n) *
        finiteMixedLpBound (fun i => (2 / p n) * p i) E n ^ (2 / p n) := by
  cases n with
  | zero => simp only [finiteMixedLpBound, finiteMixedLpCore, mul_comm]
  | succ n =>
    have ha : 0 < 2 / p (n + 1) := div_pos (by norm_num) (hp (n + 1) (by omega))
    simp only [finiteMixedLpBound]
    rw [finiteMixedLpCore,
      Real.mul_rpow (finiteMixedLpCore_nonneg _ E hE n) (Real.rpow_nonneg (hE _) _),
      finiteMixedLpCore_scale p E hE n (fun i hi => hp i (by omega)) ha,
      ← Real.rpow_mul (hE (n + 1))]
    have he : (1 - 2 / ((2 / p (n + 1)) * p n)) * (2 / p (n + 1)) =
        2 / p (n + 1) - 2 / p n := by
      rw [sub_mul, one_mul, scaled_reciprocal_exponent ha.ne' (hp n (by omega)).ne']
    rw [he]
    ring

end Erdos3

end

section

namespace Erdos3

theorem finiteMixedLpCore_le_constant (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (n : ℕ) (hp : ∀ i ≤ n, 0 < p i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → p j ≤ p i)
    {C : ℝ} (hC : 0 ≤ C) (hEC : ∀ i ≤ n, E i ≤ C) :
    finiteMixedLpCore p E n ≤ C ^ (2 / p n) := by
  induction n with
  | zero =>
    exact Real.rpow_le_rpow (hE 0) (hEC 0 (by omega))
      (le_of_lt (div_pos (by norm_num) (hp 0 (by omega))))
  | succ n ih =>
    have hd : 0 ≤ 2 / p (n + 1) - 2 / p n := by
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (hp n (by omega)) (hp (n + 1) (by omega))).2
      nlinarith [hmono n (n + 1) (by omega) (by omega)]
    have hi := ih (fun i hi => hp i (by omega))
      (fun i j hij hj => hmono i j hij (by omega)) (fun i hi => hEC i (by omega))
    calc
      finiteMixedLpCore p E (n + 1) =
          finiteMixedLpCore p E n * E (n + 1) ^ (2 / p (n + 1) - 2 / p n) := rfl
      _ ≤ C ^ (2 / p n) * C ^ (2 / p (n + 1) - 2 / p n) :=
        mul_le_mul hi (Real.rpow_le_rpow (hE _) (hEC _ (by omega)) hd)
          (Real.rpow_nonneg (hE _) _) (Real.rpow_nonneg hC _)
      _ = C ^ (2 / p (n + 1)) := by
        rw [← Real.rpow_add_of_nonneg hC (le_of_lt (div_pos (by norm_num) (hp n (by omega)))) hd]
        congr 1
        ring

theorem finiteMixedLpBound_le_constant (p E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (n : ℕ) (hp : ∀ i < n, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n → p j ≤ p i)
    {C : ℝ} (hC : 0 ≤ C) (hEC : ∀ i ≤ n, E i ≤ C) :
    finiteMixedLpBound p E n ≤ C := by
  cases n with
  | zero => exact hEC 0 (by omega)
  | succ n =>
    have hp0 : ∀ i ≤ n, 0 < p i := fun i hi => lt_of_lt_of_le (by norm_num) (hp i (by omega))
    have hd : 0 ≤ 1 - 2 / p n := by
      apply sub_nonneg.mpr
      apply (div_le_one (hp0 n (by omega))).2
      exact hp n (by omega)
    have hi := finiteMixedLpCore_le_constant p E hE n hp0
      (fun i j hij hj => hmono i j hij (by omega)) hC (fun i hi => hEC i (by omega))
    calc
      finiteMixedLpBound p E (n + 1) =
          finiteMixedLpCore p E n * E (n + 1) ^ (1 - 2 / p n) := rfl
      _ ≤ C ^ (2 / p n) * C ^ (1 - 2 / p n) :=
        mul_le_mul hi (Real.rpow_le_rpow (hE _) (hEC _ (by omega)) hd)
          (Real.rpow_nonneg (hE _) _) (Real.rpow_nonneg hC _)
      _ = C := by
        rw [← Real.rpow_add_of_nonneg hC (le_of_lt (div_pos (by norm_num) (hp0 n (by omega)))) hd]
        have he : 2 / p n + (1 - 2 / p n) = 1 := by ring
        rw [he, Real.rpow_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteMixedLp_le_bound (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (hp : ∀ i < n, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n → p j ≤ p i)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (f : (Fin n → X) → ℝ)
    (h : finiteSectionL2Control w n f E) :
    finiteMixedLp w p n f ≤ finiteMixedLpBound p E n := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    have hp0 : ∀ i < n + 1, 0 < p i := fun i hi => lt_of_lt_of_le (by norm_num) (hp i hi)
    have hpn : 0 < p n := hp0 n (by omega)
    let a := 2 / p n
    have ha : 0 < a := div_pos (by norm_num) hpn
    let B := fun v : Fin n → X => finiteWeightedLp (w n) 2 (fun x => f (Fin.snoc v x))
    have hB : ∀ v, 0 ≤ B v := fun v => finiteWeightedLp_nonneg _ (hw n (by omega)) _ _
    have hscaled : ∀ i < n, 2 ≤ a * p i := by
      intro i hi
      dsimp [a]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpn).2
      nlinarith [hmono i n (by omega) (by omega)]
    have hscaledmono : ∀ i j, i ≤ j → j < n → a * p j ≤ a * p i := by
      intro i j hij hj
      exact mul_le_mul_of_nonneg_left (hmono i j hij (by omega)) ha.le
    have hih := ih (fun i => a * p i) (fun i hi => hw i (by omega)) hscaled
      hscaledmono B h.2
    have hpoint (v : Fin n → X) :
        finiteWeightedLp (w n) (p n) (fun x => f (Fin.snoc v x)) ≤
          E (n + 1) ^ (1 - a) * B v ^ a := by
      exact finiteWeightedLp_interpolate_two (w n) (hw n (by omega)) (hp n (by omega))
        (hE (n + 1)) _ (fun x => finiteSectionL2Control_pointwise w (n + 1) f E h _)
    have hC : 0 ≤ E (n + 1) ^ (1 - a) := Real.rpow_nonneg (hE _) _
    calc
      finiteMixedLp w p (n + 1) f ≤
          finiteMixedLp w p n (fun v => E (n + 1) ^ (1 - a) * B v ^ a) := by
        apply finiteMixedLp_mono w p n (fun i hi => hw i (by omega))
          (fun i hi => hp0 i (by omega))
        intro v
        rw [abs_of_nonneg (finiteWeightedLp_nonneg _ (hw n (by omega)) _ _),
          abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (hB v) _))]
        exact hpoint v
      _ = E (n + 1) ^ (1 - a) *
          (finiteMixedLp w (fun i => a * p i) n B) ^ a := by
        rw [finiteMixedLp_smul w p n (fun i hi => hw i (by omega))
          (fun i hi => hp0 i (by omega)) hC]
        rw [finiteMixedLp_rpow w p n (fun i hi => hw i (by omega))
          (fun i hi => hp0 i (by omega)) ha B hB]
      _ ≤ E (n + 1) ^ (1 - a) * finiteMixedLpBound (fun i => a * p i) E n ^ a :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (finiteMixedLp_nonneg _ _ _ _) hih ha.le) hC
      _ = finiteMixedLpBound p E (n + 1) :=
        (finiteMixedLpBound_step p E hE n (fun i hi => hp0 i (by omega))).symm

theorem finiteMixedLp_interpolation (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n + 1, ∀ x, 0 ≤ w i x) (hp : ∀ i < n + 1, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n + 1 → p j ≤ p i)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (f : (Fin (n + 1) → X) → ℝ)
    (h : finiteSectionL2Control w (n + 1) f E) :
    finiteMixedLp w p (n + 1) f ≤ E 0 ^ (2 / p 0) *
      (∏ j ∈ Finset.range n, E (j + 1) ^ (2 / p (j + 1) - 2 / p j)) *
      E (n + 1) ^ (1 - 2 / p n) := by
  simpa only [finiteMixedLpBound, finiteMixedLpCore_eq_product] using
    finiteMixedLp_le_bound w p (n + 1) hw hp hmono E hE f h

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

theorem finiteSectionCount_snoc {n : ℕ} (s : Fin n → Bool) (b : Bool) :
    finiteSectionCount (Fin.snoc s b) = finiteSectionCount s + (if b then 1 else 0) := by
  simp only [finiteSectionCount_succ, Fin.init_snoc, Fin.snoc_last]

theorem finiteSectionL2Control_sections (w : ℕ → X → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (f : (Fin n → X) → ℝ) (E : ℕ → ℝ)
    (h : finiteSectionL2Control w n f E) (s : Fin n → Bool) (z : Fin n → X) :
    finiteSectionL2Norm w n s f z ≤ E (finiteSectionCount s) := by
  induction n generalizing E with
  | zero => simpa only [finiteSectionL2Control, finiteSectionL2Norm_zero, finiteSectionCount, Fin.sum_univ_zero] using h
  | succ n ih =>
    cases hs : s (Fin.last n) with
    | false =>
      rw [finiteSectionL2Norm_integrate w n (hw n (by omega)) s hs]
      have hi := ih (fun i hi => hw i (by omega)) _ E h.2 (Fin.init s) (Fin.init z)
      simpa only [finiteSectionCount_succ, hs, Bool.false_eq_true, ite_false, Nat.add_zero] using hi
    | true =>
      rw [finiteSectionL2Norm_fix w n s hs]
      have hi := ih (fun i hi => hw i (by omega)) _ (fun j => E (j + 1))
        (h.1 (z (Fin.last n))) (Fin.init s) (Fin.init z)
      simpa only [finiteSectionCount_succ, hs, ite_true] using hi

theorem finiteSectionL2Control_of_sections [Nonempty X] (w : ℕ → X → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (f : (Fin n → X) → ℝ) (E : ℕ → ℝ)
    (h : ∀ s z, finiteSectionL2Norm w n s f z ≤ E (finiteSectionCount s)) :
    finiteSectionL2Control w n f E := by
  induction n generalizing E with
  | zero =>
    have hh := h (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simpa only [finiteSectionL2Control, finiteSectionL2Norm_zero, finiteSectionCount, Fin.sum_univ_zero] using hh
  | succ n ih =>
    constructor
    · intro a
      apply ih (fun i hi => hw i (by omega))
      intro s z
      have hh := h (Fin.snoc s true) (Fin.snoc z a)
      rw [finiteSectionL2Norm_fix w n _ (by simp only [Fin.snoc_last])] at hh
      simpa only [Fin.init_snoc, Fin.snoc_last, finiteSectionCount_snoc, ite_true] using hh
    · apply ih (fun i hi => hw i (by omega))
      intro s z
      let a : X := Classical.choice inferInstance
      have hh := h (Fin.snoc s false) (Fin.snoc z a)
      rw [finiteSectionL2Norm_integrate w n (hw n (by omega)) _
        (by simp only [Fin.snoc_last])] at hh
      simpa only [Fin.init_snoc, finiteSectionCount_snoc, Bool.false_eq_true, ite_false,
        Nat.add_zero] using hh

theorem finiteSectionL2Control_iff_sections [Nonempty X] (w : ℕ → X → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (f : (Fin n → X) → ℝ) (E : ℕ → ℝ) :
    finiteSectionL2Control w n f E ↔
      ∀ s z, finiteSectionL2Norm w n s f z ≤ E (finiteSectionCount s) :=
  ⟨fun h => finiteSectionL2Control_sections w n hw f E h,
    finiteSectionL2Control_of_sections w n hw f E⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X] [Nonempty X]

theorem finiteMixedLp_interpolation_of_sections (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n + 1, ∀ x, 0 ≤ w i x) (hp : ∀ i < n + 1, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n + 1 → p j ≤ p i)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (f : (Fin (n + 1) → X) → ℝ)
    (h : ∀ s z, finiteSectionL2Norm w (n + 1) s f z ≤ E (finiteSectionCount s)) :
    finiteMixedLp w p (n + 1) f ≤ E 0 ^ (2 / p 0) *
      (∏ j ∈ Finset.range n, E (j + 1) ^ (2 / p (j + 1) - 2 / p j)) *
      E (n + 1) ^ (1 - 2 / p n) :=
  finiteMixedLp_interpolation w p n hw hp hmono E hE f
    (finiteSectionL2Control_of_sections w (n + 1) hw f E h)

theorem finiteMixedLp_le_constant_of_sections (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x) (hp : ∀ i < n, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n → p j ≤ p i)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) (f : (Fin n → X) → ℝ)
    (h : ∀ s z, finiteSectionL2Norm w n s f z ≤ E (finiteSectionCount s))
    {C : ℝ} (hC : 0 ≤ C) (hEC : ∀ i ≤ n, E i ≤ C) :
    finiteMixedLp w p n f ≤ C :=
  (finiteMixedLp_le_bound w p n hw hp hmono E hE f
    (finiteSectionL2Control_of_sections w n hw f E h)).trans
      (finiteMixedLpBound_le_constant p E hE n hp hmono hC hEC)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X] [Nonempty X]

theorem finiteMixedLp_permuted_le_constant (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : ℕ → ℝ) (n : ℕ) (hp : ∀ i < n, 2 ≤ p i)
    (hmono : ∀ i j, i ≤ j → j < n → p j ≤ p i)
    (e : Equiv.Perm (Fin n)) (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (f : (Fin n → X) → ℝ)
    (h : ∀ s z, finiteSectionL2Norm (fun _ => w) n s f z ≤ E (finiteSectionCount s))
    {C : ℝ} (hC : 0 ≤ C) (hEC : ∀ i ≤ n, E i ≤ C) :
    finiteMixedLp (fun _ => w) p n (fun v => f (fun i => v (e i))) ≤ C :=
  finiteMixedLp_le_constant_of_sections (fun _ => w) p n (fun _ _ => hw) hp hmono E hE _
    (finiteSectionL2Bounds_permute w n e f E h) hC hEC

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FinitePointMassLp
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem finiteSectionWeight_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (b : Bool) (z x : X) : 0 ≤ finiteSectionWeight w b z x := by
  classical
  unfold finiteSectionWeight
  split_ifs <;> first | positivity | exact hw x

theorem finiteWeightedLp_pointMass (w : X → ℝ) (z : X) {p : ℝ}
    (hp : 0 < p) (f : X → ℝ) :
    finiteWeightedLp (finiteSectionWeight w true z) p f = |f z| := by
  unfold finiteWeightedLp
  rw [finiteSectionWeight_sum_true, ← Real.rpow_mul (abs_nonneg _)]
  have he : p * (1 / p) = 1 := by field_simp
  rw [he, Real.rpow_one]

theorem finiteMixedLp_abs (w : ℕ → X → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (f : (Fin n → X) → ℝ) :
    finiteMixedLp w p n (fun v => |f v|) = finiteMixedLp w p n f := by
  cases n with
  | zero => simp only [finiteMixedLp, abs_abs]
  | succ n => simp only [finiteMixedLp, finiteWeightedLp, abs_abs]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteSectionWeightMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteSectionWeight_mass_true (w : X → ℝ) (z : X) :
    (∑ x, finiteSectionWeight w true z x) = 1 := by
  simpa only [mul_one] using finiteSectionWeight_sum_true w z (fun _ => 1)

theorem finiteSectionWeight_mass_one (w : X → ℝ) (hw : ∑ x, w x = 1) (b : Bool) (z : X) :
    (∑ x, finiteSectionWeight w b z x) = 1 := by
  cases b with
  | false => simpa only [finiteSectionWeight_false] using hw
  | true => exact finiteSectionWeight_mass_true w z

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteHypergraphAbstract
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_antitone_permutation {n : ℕ} (d : Fin n → ℕ) :
    ∃ e : Equiv.Perm (Fin n), Antitone (fun i => d (e i)) := by
  exact ⟨Tuple.sort (fun i => OrderDual.toDual (d i)),
    Tuple.monotone_sort (fun i => OrderDual.toDual (d i))⟩

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

def FiniteTupleDependsOn (s : ℕ → Bool) (n : ℕ) (f : (Fin n → X) → ℝ) : Prop :=
  ∀ v u, (∀ i : Fin n, s i = true → v i = u i) → f v = f u

theorem FiniteTupleDependsOn.snoc {s : ℕ → Bool} {n : ℕ}
    {f : (Fin (n + 1) → X) → ℝ} (hf : FiniteTupleDependsOn s (n + 1) f)
    {v u : Fin n → X} {a b : X}
    (hvu : ∀ i : Fin n, s i = true → v i = u i) (hab : s n = true → a = b) :
    f (Fin.snoc v a) = f (Fin.snoc u b) := by
  apply hf
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hs
    simpa only [Fin.snoc_last] using hab hs
  · intro hs
    simpa only [Fin.snoc_castSucc] using hvu j hs

theorem FiniteTupleDependsOn.last_inactive {s : ℕ → Bool} {n : ℕ}
    {f : (Fin (n + 1) → X) → ℝ} (hf : FiniteTupleDependsOn s (n + 1) f)
    (hs : s n = false) (v : Fin n → X) (a b : X) :
    f (Fin.snoc v a) = f (Fin.snoc v b) := by
  apply hf.snoc (fun _ _ => rfl)
  intro h
  simp only [hs, Bool.false_eq_true] at h

end Erdos3

end

section

namespace Erdos3

variable {n k : ℕ}

noncomputable def finiteSlotMask (a : Fin k → Fin n) (i : ℕ) : Bool := by
  classical
  exact decide (∃ j, (a j).val = i)

theorem finiteSlotMask_active (a : Fin k → Fin n) (j : Fin k) :
    finiteSlotMask a (a j) = true := by
  classical
  simp only [finiteSlotMask, decide_eq_true_eq]
  exact ⟨j, rfl⟩

theorem finiteSlotMask_inactive (a : Fin k → Fin n) (i : Fin n)
    (hi : ¬∃ j, a j = i) : finiteSlotMask a i = false := by
  classical
  simp only [finiteSlotMask, decide_eq_false_iff_not]
  rintro ⟨j, hj⟩
  exact hi ⟨j, Fin.ext hj⟩

theorem finiteSlotMask_depends {X : Type*} (a : Fin k → Fin n) (f : (Fin k → X) → ℝ) :
    FiniteTupleDependsOn (finiteSlotMask a) n (fun v => f (fun j => v (a j))) := by
  intro v u h
  apply congrArg f
  funext j
  exact h (a j) (finiteSlotMask_active a j)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem finiteProductIntegral_restrict (p : I → Prop) [DecidablePred p]
    (w : I → X → ℝ) (hw : ∀ i, ¬p i → ∑ x, w i x = 1)
    (g : ({i // p i} → X) → ℝ) :
    finiteProductIntegral w (fun x => g (fun i => x i)) =
      finiteProductIntegral (fun i : {i // p i} => w i) g := by
  rw [finiteProductIntegral_split p]
  congr 1
  funext u
  have he : (fun v => g (fun i => finiteSplitPoint p u v i)) = fun _ => g u := by
    funext v
    congr 1
    funext i
    exact finiteSplitPoint_fixed p u v i
  rw [he]
  exact finiteProductIntegral_const_of_mass_one (fun i : {i // ¬p i} => w i)
    (fun i => hw i i.property) (g u)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [Fintype X]

theorem finiteWeightedHolder_normalized (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hsum : (∑ i, 1 / p i) = 1)
    (f : I → X → ℝ) (hnorm : ∀ i, (∑ x, w x * |f i x| ^ p i) ≤ 1) :
    (∑ x, w x * ∏ i, |f i x|) ≤ 1 := by
  have hpoint (x : X) : (∏ i, |f i x|) ≤ ∑ i, (1 / p i) * |f i x| ^ p i := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => 1 / p i)
      (fun i => |f i x| ^ p i) (fun i _ => le_of_lt (one_div_pos.mpr (hp i))) hsum
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    have he (i : I) : (|f i x| ^ p i) ^ (1 / p i) = |f i x| := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      have hc : p i * (1 / p i) = 1 := by field_simp [(hp i).ne' ]
      rw [hc, Real.rpow_one]
    simpa only [he] using h
  calc
    (∑ x, w x * ∏ i, |f i x|) ≤ ∑ x, w x * ∑ i, (1 / p i) * |f i x| ^ p i :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x))
    _ = ∑ i, (1 / p i) * ∑ x, w x * |f i x| ^ p i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ i, 1 / p i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hnorm i) (le_of_lt (one_div_pos.mpr (hp i)))
    _ = 1 := hsum

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

theorem finiteProductIntegral_pullback (a : J → I) (ha : Function.Injective a)
    (w : I → X → ℝ) (hw : ∀ i, (¬∃ j, a j = i) → ∑ x, w i x = 1)
    (g : (J → X) → ℝ) :
    finiteProductIntegral w (fun x => g (fun j => x (a j))) =
      finiteProductIntegral (fun j => w (a j)) g := by
  classical
  let : Fintype (Set.range a) := Subtype.fintype (fun i => ∃ j, a j = i)
  let e := Equiv.ofInjective a ha
  have h := finiteProductIntegral_restrict (fun i => ∃ j, a j = i) w hw
    (fun u => g (fun j => u (e j)))
  exact h.trans (finiteProductIntegral_pullback_equiv e (fun i => w i) g)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

theorem finiteMaskedLpStep_depends (w : X → ℝ) (p : ℝ) (s : ℕ → Bool)
    (x₀ : X) (n : ℕ) (f : (Fin (n + 1) → X) → ℝ)
    (hf : FiniteTupleDependsOn s (n + 1) f) :
    FiniteTupleDependsOn s n (finiteMaskedLpStep w p (s n) x₀ n f) := by
  intro v u hvu
  have he (a : X) : f (Fin.snoc v a) = f (Fin.snoc u a) :=
    hf.snoc hvu (fun _ => rfl)
  cases hs : s n with
  | false =>
    simp only [finiteMaskedLpStep, Bool.false_eq_true, ite_false]
    exact he x₀
  | true =>
    simp only [finiteMaskedLpStep, ite_true]
    apply congrArg (finiteWeightedLp w p)
    funext a
    exact he a

theorem finiteMaskedMixedLp_basepoint (w : ℕ → X → ℝ) (p : ℕ → ℝ) (s : ℕ → Bool)
    (x₀ y₀ : X) (n : ℕ) (f : (Fin n → X) → ℝ) (hf : FiniteTupleDependsOn s n f) :
    finiteMaskedMixedLp w p s x₀ n f = finiteMaskedMixedLp w p s y₀ n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : finiteMaskedLpStep (w n) (p n) (s n) x₀ n f =
        finiteMaskedLpStep (w n) (p n) (s n) y₀ n f := by
      funext v
      cases hs : s n with
      | false =>
        simp only [finiteMaskedLpStep, Bool.false_eq_true, ite_false]
        exact hf.last_inactive hs v x₀ y₀
      | true => simp only [finiteMaskedLpStep, ite_true]
    calc
      finiteMaskedMixedLp w p s x₀ (n + 1) f =
          finiteMaskedMixedLp w p s x₀ n (finiteMaskedLpStep (w n) (p n) (s n) y₀ n f) :=
        congrArg (finiteMaskedMixedLp w p s x₀ n) he
      _ = finiteMaskedMixedLp w p s y₀ n (finiteMaskedLpStep (w n) (p n) (s n) y₀ n f) :=
        ih _ (finiteMaskedLpStep_depends (w n) (p n) s y₀ n f hf)
      _ = finiteMaskedMixedLp w p s y₀ (n + 1) f := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [Fintype X]

theorem finiteWeightedHolder (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hsum : (∑ i, 1 / p i) = 1)
    (f : I → X → ℝ) :
    (∑ x, w x * ∏ i, |f i x|) ≤ ∏ i, finiteWeightedLp w (p i) (f i) := by
  classical
  by_cases hz : ∃ i, finiteWeightedLp w (p i) (f i) = 0
  · obtain ⟨i, hi⟩ := hz
    have hleft : (∑ x, w x * ∏ j, |f j x|) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : w x = 0
      · rw [hx, zero_mul]
      · have hix := finiteWeightedLp_zero_support w hw (hp i) (f i) hi x hx
        have hprod : (∏ j, |f j x|) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hix, abs_zero])
        rw [hprod, mul_zero]
    rw [hleft]
    exact Finset.prod_nonneg (fun j _ => finiteWeightedLp_nonneg w hw (p j) (f j))
  · push Not at hz
    let M : I → ℝ := fun i => finiteWeightedLp w (p i) (f i)
    have hM : ∀ i, 0 < M i := fun i =>
      lt_of_le_of_ne (finiteWeightedLp_nonneg w hw (p i) (f i)) (Ne.symm (hz i))
    let g : I → X → ℝ := fun i x => (M i)⁻¹ * f i x
    have hg (i : I) : finiteWeightedLp w (p i) (g i) = 1 := by
      change finiteWeightedLp w (p i) (fun x => (M i)⁻¹ * f i x) = 1
      rw [finiteWeightedLp_smul w hw (hp i) (inv_nonneg.mpr (hM i).le)]
      exact inv_mul_cancel₀ (hM i).ne'
    have hnorm (i : I) : (∑ x, w x * |g i x| ^ p i) ≤ 1 := by
      rw [← finiteWeightedLp_rpow_self w hw (hp i) (g i), hg, Real.one_rpow]
    have hnormal := finiteWeightedHolder_normalized w hw p hp hsum g hnorm
    have hpoint (i : I) (x : X) : |f i x| = M i * |g i x| := by
      dsimp [g]
      rw [abs_mul, abs_inv, abs_of_pos (hM i), ← mul_assoc,
        mul_inv_cancel₀ (hM i).ne', one_mul]
    have hprod (x : X) : (∏ i, |f i x|) = (∏ i, M i) * ∏ i, |g i x| := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hpoint i x)
    calc
      (∑ x, w x * ∏ i, |f i x|) = (∏ i, M i) * ∑ x, w x * ∏ i, |g i x| := by
        simp_rw [hprod]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∏ i, M i := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnormal
          (Finset.prod_nonneg (fun i _ => (hM i).le))
      _ = _ := rfl

theorem finiteWeightedHolder_card (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hI : 0 < Fintype.card I) (f : I → X → ℝ) :
    (∑ x, w x * ∏ i, |f i x|) ≤ ∏ i, finiteWeightedLp w (Fintype.card I : ℝ) (f i) := by
  have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hI
  apply finiteWeightedHolder w hw (fun _ : I => (Fintype.card I : ℝ)) (fun _ => hp) _ f
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem finiteWeightedHolder_abs (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hsum : (∑ i, 1 / p i) = 1)
    (f : I → X → ℝ) :
    |∑ x, w x * ∏ i, f i x| ≤ ∏ i, finiteWeightedLp w (p i) (f i) := by
  calc
    |∑ x, w x * ∏ i, f i x| ≤ ∑ x, |w x * ∏ i, f i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, w x * ∏ i, |f i x| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (hw x), Finset.abs_prod]
    _ ≤ _ := finiteWeightedHolder w hw p hp hsum f

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

noncomputable def finiteMaskedWeights (w : ℕ → X → ℝ) (s : ℕ → Bool)
    (x₀ : X) (i : ℕ) : X → ℝ :=
  finiteSectionWeight (w i) (!(s i)) x₀

omit [Fintype X] in
theorem finiteMaskedWeights_active (w : ℕ → X → ℝ) (s : ℕ → Bool)
    (x₀ : X) (i : ℕ) (hi : s i = true) : finiteMaskedWeights w s x₀ i = w i := by
  funext x
  simp only [finiteMaskedWeights, hi, Bool.not_true, finiteSectionWeight_false]

omit [Fintype X] in
theorem finiteMaskedWeights_inactive (w : ℕ → X → ℝ) (s : ℕ → Bool)
    (x₀ : X) (i : ℕ) (hi : s i = false) :
    finiteMaskedWeights w s x₀ i = finiteSectionWeight (w i) true x₀ := by
  simp only [finiteMaskedWeights, hi, Bool.not_false]

omit [Fintype X] in
theorem finiteMaskedWeights_nonneg (w : ℕ → X → ℝ) (s : ℕ → Bool)
    (x₀ : X) (i : ℕ) (hw : ∀ x, 0 ≤ w i x) (x : X) :
    0 ≤ finiteMaskedWeights w s x₀ i x :=
  finiteSectionWeight_nonneg (w i) hw (!(s i)) x₀ x

theorem finiteMaskedMixedLp_eq_mixed (w : ℕ → X → ℝ) (p : ℕ → ℝ) (s : ℕ → Bool)
    (x₀ : X) (n : ℕ) (hp : ∀ i < n, 0 < p i) (f : (Fin n → X) → ℝ) :
    finiteMaskedMixedLp w p s x₀ n f = finiteMixedLp (finiteMaskedWeights w s x₀) p n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hs : s n with
    | false =>
      simp only [finiteMaskedMixedLp, hs, finiteMixedLp]
      rw [ih (fun i hi => hp i (by omega)), finiteMaskedWeights_inactive w s x₀ n hs]
      simp_rw [finiteWeightedLp_pointMass (w n) x₀ (hp n (by omega))]
      exact (finiteMixedLp_abs (finiteMaskedWeights w s x₀) p n (fun v => f (Fin.snoc v x₀))).symm
    | true =>
      simp only [finiteMaskedMixedLp, hs, finiteMixedLp]
      rw [ih (fun i hi => hp i (by omega)), finiteMaskedWeights_active w s x₀ n hs]
      rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedHolder_pair (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1)
    (f g : X → ℝ) :
    |∑ x, w x * (f x * g x)| ≤ finiteWeightedLp w p f * finiteWeightedLp w q g := by
  have h := finiteWeightedHolder_abs w hw (fun b : Bool => cond b p q)
    (fun b => by cases b <;> assumption) (by simpa [add_comm] using hpq)
    (fun b x => cond b (f x) (g x))
  simpa [mul_comm] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteWeightedHolder_finset {J X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (D : Finset J) (hD : 0 < D.card)
    (f : J → X → ℝ) :
    (∑ x, w x * ∏ j ∈ D, |f j x|) ≤ ∏ j ∈ D, finiteWeightedLp w (D.card : ℝ) (f j) := by
  have h := finiteWeightedHolder_card (I := D) w hw (by simpa only [Fintype.card_coe] using hD)
    (fun j => f j.1)
  calc
    (∑ x, w x * ∏ j ∈ D, |f j x|) = ∑ x, w x * ∏ j : D, |f j.1 x| := by
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg (fun t => w x * t) (Finset.prod_coe_sort D (fun j => |f j x|)).symm
    _ ≤ ∏ j : D, finiteWeightedLp w (D.card : ℝ) (f j.1) := by
      simpa only [Fintype.card_coe] using h
    _ = ∏ j ∈ D, finiteWeightedLp w (D.card : ℝ) (f j) :=
      Finset.prod_coe_sort D (fun j => finiteWeightedLp w (D.card : ℝ) (f j))

theorem finiteWeightedHolder_with_constants {J X : Type*}
    [Fintype J] [DecidableEq J] [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (D : Finset J) (hD : 0 < D.card)
    (x₀ : X) (f : J → X → ℝ) (hf : ∀ j, j ∉ D → ∀ x, f j x = f j x₀) :
    (∑ x, w x * ∏ j, |f j x|) ≤
      (∏ j ∈ Dᶜ, |f j x₀|) * ∏ j ∈ D, finiteWeightedLp w (D.card : ℝ) (f j) := by
  have hpoint (x : X) : (∏ j, |f j x|) =
      (∏ j ∈ Dᶜ, |f j x₀|) * ∏ j ∈ D, |f j x| := by
    rw [← Finset.prod_compl_mul_prod D]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hf j (Finset.mem_compl.mp hj) x]
  calc
    (∑ x, w x * ∏ j, |f j x|) =
        (∏ j ∈ Dᶜ, |f j x₀|) * ∑ x, w x * ∏ j ∈ D, |f j x| := by
      simp_rw [hpoint]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finiteWeightedHolder_finset w hw D hD f)
      (Finset.prod_nonneg (fun j _ => abs_nonneg _))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteSectionL2Norm_masked_pullback (w : X → ℝ) (s : ℕ → Bool) (x₀ : X)
    (n k : ℕ) (a : Fin k → Fin n) (ha : Function.Injective a)
    (hs : ∀ j, s (a j) = true) (hn : ∀ i : Fin n, (¬∃ j, a j = i) → s i = false)
    (t : Fin n → Bool) (f : (Fin k → X) → ℝ) (z : Fin n → X) :
    finiteSectionL2Norm (finiteMaskedWeights (fun _ => w) s x₀) n t
      (fun v => f (fun j => v (a j))) z =
        finiteSectionL2Norm (fun _ => w) k (fun j => t (a j)) f (fun j => z (a j)) := by
  simp only [finiteSectionL2Norm, finiteSectionIntegral_eq_product]
  apply congrArg Real.sqrt
  calc
    _ = finiteProductIntegral
        (fun j => finiteSectionWeight (finiteMaskedWeights (fun _ => w) s x₀ (a j)) (t (a j)) (z (a j)))
        (fun v => f v ^ 2) := by
      refine finiteProductIntegral_pullback a ha
        (fun i : Fin n => finiteSectionWeight (finiteMaskedWeights (fun _ => w) s x₀ i) (t i) (z i))
        ?_ (fun v => f v ^ 2)
      intro i hi
      rw [finiteMaskedWeights_inactive (fun _ => w) s x₀ i (hn i hi)]
      exact finiteSectionWeight_mass_one _ (finiteSectionWeight_mass_true w x₀) (t i) (z i)
    _ = _ := by
      congr 1
      funext j x
      rw [finiteMaskedWeights_active (fun _ => w) s x₀ (a j) (hs j)]

theorem finiteSectionL2Norm_slot_pullback (w : X → ℝ) (x₀ : X)
    (n k : ℕ) (a : Fin k → Fin n) (ha : Function.Injective a)
    (t : Fin n → Bool) (f : (Fin k → X) → ℝ) (z : Fin n → X) :
    finiteSectionL2Norm (finiteMaskedWeights (fun _ => w) (finiteSlotMask a) x₀) n t
      (fun v => f (fun j => v (a j))) z =
        finiteSectionL2Norm (fun _ => w) k (fun j => t (a j)) f (fun j => z (a j)) :=
  finiteSectionL2Norm_masked_pullback w (finiteSlotMask a) x₀ n k a ha
    (finiteSlotMask_active a) (finiteSlotMask_inactive a) t f z

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J X : Type*} [Fintype J] [Fintype X]

def finiteFactorMultiplicity (b : J → Bool) : ℕ :=
  (Finset.univ.filter (fun j => b j = true)).card

theorem finiteHypergraph_step [DecidableEq J] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : J → ℕ → Bool) (x₀ : X) (n : ℕ) (f : J → (Fin (n + 1) → X) → ℝ)
    (hf : ∀ j, FiniteTupleDependsOn (s j) (n + 1) (f j))
    (hdeg : 0 < finiteFactorMultiplicity (fun j => s j n)) (v : Fin n → X) :
    (∑ a, w a * ∏ j, |f j (Fin.snoc v a)|) ≤
      ∏ j, |finiteMaskedLpStep w (finiteFactorMultiplicity (fun j => s j n) : ℝ)
        (s j n) x₀ n (f j) v| := by
  let D : Finset J := Finset.univ.filter (fun j => s j n = true)
  have hinactive (j : J) (hj : j ∉ D) : s j n = false := by
    cases h : s j n <;> simp_all [D]
  have hactive (j : J) (hj : j ∈ D) : s j n = true := (Finset.mem_filter.mp hj).2
  have hbound := finiteWeightedHolder_with_constants w hw D hdeg x₀
    (fun j a => f j (Fin.snoc v a))
    (fun j hj a => (hf j).last_inactive (hinactive j hj) v a x₀)
  have hprod : (∏ j, |finiteMaskedLpStep w (D.card : ℝ) (s j n) x₀ n (f j) v|) =
      (∏ j ∈ Dᶜ, |f j (Fin.snoc v x₀)|) *
        ∏ j ∈ D, finiteWeightedLp w (D.card : ℝ) (fun a => f j (Fin.snoc v a)) := by
    rw [← Finset.prod_compl_mul_prod D]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [finiteMaskedLpStep, hinactive j (Finset.mem_compl.mp hj), Bool.false_eq_true,
        ite_false]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [finiteMaskedLpStep, hactive j hj, ite_true,
        abs_of_nonneg (finiteWeightedLp_nonneg w hw _ _)]
  change (∑ a, w a * ∏ j, |f j (Fin.snoc v a)|) ≤
    ∏ j, |finiteMaskedLpStep w (D.card : ℝ) (s j n) x₀ n (f j) v|
  rw [hprod]
  exact hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]

theorem finiteHypergraph_holder (w : ℕ → X → ℝ) (s : J → ℕ → Bool) (x₀ : X) (n : ℕ)
    (hw : ∀ i < n, ∀ x, 0 ≤ w i x)
    (hdeg : ∀ i < n, 0 < finiteFactorMultiplicity (fun j => s j i))
    (f : J → (Fin n → X) → ℝ) (hf : ∀ j, FiniteTupleDependsOn (s j) n (f j)) :
    finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, |f j v|) ≤
      ∏ j, finiteMaskedMixedLp w (fun i => (finiteFactorMultiplicity (fun j => s j i) : ℝ))
        (s j) x₀ n (f j) := by
  induction n with
  | zero =>
    simp only [finiteProductIntegral_zero, finiteMaskedMixedLp]
    exact le_rfl
  | succ n ih =>
    let g := fun j => finiteMaskedLpStep (w n)
      (finiteFactorMultiplicity (fun j => s j n) : ℝ) (s j n) x₀ n (f j)
    have hg : ∀ j, FiniteTupleDependsOn (s j) n (g j) :=
      fun j => finiteMaskedLpStep_depends (w n) _ (s j) x₀ n (f j) (hf j)
    rw [finiteProductIntegral_snoc]
    calc
      finiteProductIntegral (fun i : Fin n => w i.castSucc)
          (fun v => ∑ a, w (Fin.last n) a * ∏ j, |f j (Fin.snoc v a)|) ≤
          finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, |g j v|) := by
        apply finiteProductIntegral_mono (fun i : Fin n => w i)
          (fun i x => hw i (by omega) x)
        intro v
        exact finiteHypergraph_step (w n) (hw n (by omega)) s x₀ n f hf (hdeg n (by omega)) v
      _ ≤ ∏ j, finiteMaskedMixedLp w
          (fun i => (finiteFactorMultiplicity (fun j => s j i) : ℝ)) (s j) x₀ n (g j) :=
        ih (fun i hi => hw i (by omega)) (fun i hi => hdeg i (by omega)) g hg
      _ = _ := rfl

end Erdos3

end

section

namespace Erdos3

theorem finiteSlotMask_reindex {n k : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin k → Fin n) (i : Fin n) :
    finiteSlotMask (fun j => e.symm (a j)) i = finiteSlotMask a (e i) := by
  classical
  simp only [finiteSlotMask, ← Fin.ext_iff, Equiv.symm_apply_eq]

theorem finiteSlotMultiplicity_reindex {J : Type*} [Fintype J]
    {n k : ℕ} (e : Equiv.Perm (Fin n)) (a : J → Fin k → Fin n) (i : Fin n) :
    finiteFactorMultiplicity (fun j => finiteSlotMask (fun l => e.symm (a j l)) i) =
      finiteFactorMultiplicity (fun j => finiteSlotMask (a j) (e i)) := by
  congr 1
  funext j
  exact finiteSlotMask_reindex e (a j) i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]

theorem finiteHypergraph_section_bound (w : ℕ → X → ℝ) (s : J → ℕ → Bool)
    (x₀ : X) (n : ℕ) (hw : ∀ i < n, ∀ x, 0 ≤ w i x)
    (hdeg : ∀ i < n, 2 ≤ finiteFactorMultiplicity (fun j => s j i))
    (hmono : ∀ i k, i ≤ k → k < n →
      finiteFactorMultiplicity (fun j => s j k) ≤ finiteFactorMultiplicity (fun j => s j i))
    (f : J → (Fin n → X) → ℝ) (hf : ∀ j, FiniteTupleDependsOn (s j) n (f j))
    (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (finiteMaskedWeights w (s j) x₀) n t (f j) z ≤ C j) :
    finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, |f j v|) ≤ ∏ j, C j := by
  have hp : ∀ i < n, (2 : ℝ) ≤ (finiteFactorMultiplicity (fun j => s j i) : ℝ) := by
    intro i hi
    exact_mod_cast hdeg i hi
  have hp0 : ∀ i < n, (0 : ℝ) < (finiteFactorMultiplicity (fun j => s j i) : ℝ) :=
    fun i hi => lt_of_lt_of_le (by norm_num) (hp i hi)
  apply (finiteHypergraph_holder w s x₀ n hw (fun i hi => by have := hdeg i hi; omega) f hf).trans
  apply Finset.prod_le_prod₀
  · intro j _
    exact finiteMaskedMixedLp_nonneg _ _ _ _ _ _
  · intro j _
    rw [finiteMaskedMixedLp_eq_mixed w _ (s j) x₀ n hp0]
    apply finiteMixedLp_le_constant_of_sections (finiteMaskedWeights w (s j) x₀) _ n
      (fun i hi x => finiteMaskedWeights_nonneg w (s j) x₀ i (hw i hi) x) hp
      (fun i k hik hk => by exact_mod_cast hmono i k hik hk)
      (fun _ => C j) (fun _ => hC j) (f j) (hsection j) (hC j)
    intro i _
    exact le_rfl

theorem finiteHypergraph_abs_section_bound (w : ℕ → X → ℝ) (s : J → ℕ → Bool)
    (x₀ : X) (n : ℕ) (hw : ∀ i < n, ∀ x, 0 ≤ w i x)
    (hdeg : ∀ i < n, 2 ≤ finiteFactorMultiplicity (fun j => s j i))
    (hmono : ∀ i k, i ≤ k → k < n →
      finiteFactorMultiplicity (fun j => s j k) ≤ finiteFactorMultiplicity (fun j => s j i))
    (f : J → (Fin n → X) → ℝ) (hf : ∀ j, FiniteTupleDependsOn (s j) n (f j))
    (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (finiteMaskedWeights w (s j) x₀) n t (f j) z ≤ C j) :
    |finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, f j v)| ≤ ∏ j, C j := by
  calc
    |finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, f j v)| ≤
        finiteProductIntegral (fun i : Fin n => w i) (fun v => ∏ j, |f j v|) := by
      unfold finiteProductIntegral
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro v _
      dsimp only
      have hweight : 0 ≤ ∏ i : Fin n, w i (v i) :=
        Finset.prod_nonneg (fun i _ => hw i i.isLt (v i))
      rw [abs_mul, abs_of_nonneg hweight, Finset.abs_prod]
    _ ≤ _ := finiteHypergraph_section_bound w s x₀ n hw hdeg hmono f hf C hC hsection

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]

theorem finiteHypergraph_pullback_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : X)
    (n k : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i < n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (hmono : ∀ i l, i ≤ l → l < n →
      finiteFactorMultiplicity (fun j => finiteSlotMask (a j) l) ≤
        finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (f : J → (Fin k → X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (fun _ => w) k t (f j) z ≤ C j) :
    finiteProductIntegral (fun _ : Fin n => w)
      (fun v => ∏ j, |f j (fun l => v (a j l))|) ≤ ∏ j, C j := by
  let : Nonempty X := ⟨x₀⟩
  apply finiteHypergraph_section_bound (fun _ => w) (fun j => finiteSlotMask (a j)) x₀ n
    (fun _ _ => hw) hdeg hmono (fun j v => f j (fun l => v (a j l)))
    (fun j => finiteSlotMask_depends (a j) (f j)) C hC
  intro j t z
  rw [finiteSectionL2Norm_slot_pullback w x₀ n k (a j) (ha j)]
  exact hsection j _ _

theorem finiteHypergraph_abs_pullback_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : X)
    (n k : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i < n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (hmono : ∀ i l, i ≤ l → l < n →
      finiteFactorMultiplicity (fun j => finiteSlotMask (a j) l) ≤
        finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (f : J → (Fin k → X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (fun _ => w) k t (f j) z ≤ C j) :
    |finiteProductIntegral (fun _ : Fin n => w)
      (fun v => ∏ j, f j (fun l => v (a j l)))| ≤ ∏ j, C j := by
  let : Nonempty X := ⟨x₀⟩
  apply finiteHypergraph_abs_section_bound (fun _ => w) (fun j => finiteSlotMask (a j)) x₀ n
    (fun _ _ => hw) hdeg hmono (fun j v => f j (fun l => v (a j l)))
    (fun j => finiteSlotMask_depends (a j) (f j)) C hC
  intro j t z
  rw [finiteSectionL2Norm_slot_pullback w x₀ n k (a j) (ha j)]
  exact hsection j _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]

theorem finiteHypergraph_unordered_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : X)
    (n k : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i : Fin n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (f : J → (Fin k → X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (fun _ => w) k t (f j) z ≤ C j) :
    finiteProductIntegral (fun _ : Fin n => w)
      (fun v => ∏ j, |f j (fun l => v (a j l))|) ≤ ∏ j, C j := by
  let d : Fin n → ℕ := fun i => finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i)
  obtain ⟨e, he⟩ := exists_antitone_permutation d
  have hd : ∀ i < n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (fun l => e.symm (a j l)) i) := by
    intro i hi
    change 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (fun l => e.symm (a j l)) (⟨i, hi⟩ : Fin n))
    rw [finiteSlotMultiplicity_reindex]
    exact hdeg _
  have hm : ∀ i l, i ≤ l → l < n →
      finiteFactorMultiplicity (fun j => finiteSlotMask (fun b => e.symm (a j b)) l) ≤
        finiteFactorMultiplicity (fun j => finiteSlotMask (fun b => e.symm (a j b)) i) := by
    intro i l hil hl
    have hi : i < n := lt_of_le_of_lt hil hl
    change finiteFactorMultiplicity (fun j => finiteSlotMask (fun b => e.symm (a j b)) (⟨l, hl⟩ : Fin n)) ≤
      finiteFactorMultiplicity (fun j => finiteSlotMask (fun b => e.symm (a j b)) (⟨i, hi⟩ : Fin n))
    rw [finiteSlotMultiplicity_reindex, finiteSlotMultiplicity_reindex]
    exact he (show (⟨i, hi⟩ : Fin n) ≤ ⟨l, hl⟩ from hil)
  have h := finiteHypergraph_pullback_bound w hw x₀ n k (fun j l => e.symm (a j l))
    (fun j => e.symm.injective.comp (ha j)) hd hm f C hC hsection
  exact (finiteProductIntegral_reindex e (fun _ : Fin n => w)
    (fun v => ∏ j, |f j (fun l => v (a j l))|)).symm.trans_le h

theorem finiteHypergraph_abs_unordered_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : X)
    (n k : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i : Fin n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i))
    (f : J → (Fin k → X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (fun _ => w) k t (f j) z ≤ C j) :
    |finiteProductIntegral (fun _ : Fin n => w)
      (fun v => ∏ j, f j (fun l => v (a j l)))| ≤ ∏ j, C j := by
  calc
    |finiteProductIntegral (fun _ : Fin n => w) (fun v => ∏ j, f j (fun l => v (a j l)))| ≤
        finiteProductIntegral (fun _ : Fin n => w) (fun v => ∏ j, |f j (fun l => v (a j l))|) := by
      unfold finiteProductIntegral
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro v _
      dsimp only
      have hp : 0 ≤ ∏ i : Fin n, w (v i) := Finset.prod_nonneg (fun i _ => hw (v i))
      rw [abs_mul, abs_of_nonneg hp, Finset.abs_prod]
    _ ≤ _ := finiteHypergraph_unordered_bound w hw x₀ n k a ha hdeg f C hC hsection

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {J B X : Type*} [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype X]

theorem finiteHypergraph_abstract_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : X)
    (k : ℕ) (a : J → Fin k → B) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ b, 2 ≤ (Finset.univ.filter (fun j => ∃ l, a j l = b)).card)
    (f : J → (Fin k → X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z, finiteSectionL2Norm (fun _ => w) k t (f j) z ≤ C j) :
    finiteProductIntegral (fun _ : B => w)
      (fun v => ∏ j, |f j (fun l => v (a j l))|) ≤ ∏ j, C j := by
  classical
  let e := (Fintype.equivFin B).symm
  have hd : ∀ i : Fin (Fintype.card B),
      2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (fun l => e.symm (a j l)) i) := by
    intro i
    have he : (Finset.univ.filter (fun j => finiteSlotMask (fun l => e.symm (a j l)) i = true)) =
        Finset.univ.filter (fun j => ∃ l, a j l = e i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, finiteSlotMask,
        decide_eq_true_eq, ← Fin.ext_iff, Equiv.symm_apply_eq]
    change 2 ≤ (Finset.univ.filter (fun j => finiteSlotMask (fun l => e.symm (a j l)) i = true)).card
    rw [he]
    exact hdeg (e i)
  have h := finiteHypergraph_unordered_bound w hw x₀ (Fintype.card B) k
    (fun j l => e.symm (a j l)) (fun j => e.symm.injective.comp (ha j)) hd f C hC hsection
  exact (finiteProductIntegral_reindex e (fun _ : B => w)
    (fun v => ∏ j, |f j (fun l => v (a j l))|)).symm.trans_le h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AuxiliaryCellMeans
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem boxAuxiliaryCell_expect {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (k : AuxiliaryBoxLabels P M d u) (R c : I → ℤ)
    (hcombine : ∀ i (x : ℤ),
      (x ≡ b i [ZMOD r i] ∧ x ≡ ((k i).2.val.val : ℤ) [ZMOD (d i : ℤ)]) ↔ x ≡ c i [ZMOD R i])
    (f : (I → ℤ) → ℂ) :
    (𝔼 x ∈ partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k,
      f (fun i => (x i).val)) =
      𝔼 x : IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1) R c,
        f (fun i => (x i).val) := by
  let B := partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k
  let g : IntegerResidueBox a (fun i => a i + N i) r b → ℂ := fun x => f (fun i => (x i).val)
  have he := Fintype.expect_equiv (boxAuxiliaryCellEquiv a N P hstep hpos M d hd u r b hbase k R c hcombine)
    (fun x => g x.val) (fun x => f (fun i => (x i).val)) (fun _ => rfl)
  have hcoe : (𝔼 x : ↥B, g x.val) = 𝔼 x ∈ B, g x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      Fintype.card_coe, Finset.sum_coe_sort]
  exact hcoe.symm.trans he

theorem baseAuxiliaryBoxCell_expect {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u : I → ℤ)
    (k : AuxiliaryBoxLabels P M d u) (f : (I → ℤ) → ℂ) :
    (𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell a N P M d hd u) k,
      f (fun i => (x i).val)) =
      𝔼 x : IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1)
        (fun i => (Nat.lcm (M i) (d i) : ℤ)) (fun i => (k i).2.baseValue),
        f (fun i => (x i).val) :=
  boxAuxiliaryCell_expect a N P hstep hpos M d hd u (fun i => (M i : ℤ)) u
    (fun _ _ hx => hx) k (fun i => (Nat.lcm (M i) (d i) : ℤ)) (fun i => (k i).2.baseValue)
    (fun i => (k i).2.baseConstraint_iff) f

theorem refinedAuxiliaryBoxCell_expect {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (M d J : I → ℕ) (hd : ∀ i, 0 < d i) (u w : I → ℤ)
    (hw : ∀ i, w i ≡ u i [ZMOD (M i : ℤ)]) (hcop : ∀ i, (M i * d i).Coprime (J i))
    (k : AuxiliaryBoxLabels P M d u) (f : (I → ℤ) → ℂ) :
    (𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k,
      f (fun i => (x i).val)) =
      𝔼 x : IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i).1)
        (fun i => intervalCellUpper (a i) (P i) (k i).1)
        (fun i => (Nat.lcm (M i) (d i) * J i : ℕ))
        (fun i => (k i).2.refinedValue (hcop i) (w i)),
        f (fun i => (x i).val) :=
  boxAuxiliaryCell_expect a N P hstep hpos M d hd u (fun i => (M i * J i : ℕ)) w
    (fun i => refinedResidue_implies_base (M i) (J i) (u i) (w i) (hw i)) k
    (fun i => (Nat.lcm (M i) (d i) * J i : ℕ)) (fun i => (k i).2.refinedValue (hcop i) (w i))
    (fun i => (k i).2.refinedConstraint_iff (hcop i) (w i) (hw i)) f

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LowestPolynomialLayer
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {D : ℕ} {R : Type*} [CommRing R]

noncomputable def earlierSlotMatrix (m : (i : Fin D) → Fin i.val → R) :
    Matrix (Fin D) (Fin D) R := fun i j =>
  ∑ k : Fin i.val, if earlierSlot i k = j then m i k else 0

theorem earlierSlotMatrix_strict (m : (i : Fin D) → Fin i.val → R)
    (i j : Fin D) (hij : i ≤ j) : earlierSlotMatrix m i j = 0 := by
  classical
  have hne (k : Fin i.val) : earlierSlot i k ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    have hi := k.isLt
    change k.val = j.val at hval
    change i.val ≤ j.val at hij
    omega
  simp [earlierSlotMatrix, hne]

theorem earlierSlotMatrix_mulVec (m : (i : Fin D) → Fin i.val → R)
    (x : Fin D → R) (i : Fin D) :
    (earlierSlotMatrix m).mulVec x i = ∑ k : Fin i.val, m i k * x (earlierSlot i k) := by
  classical
  simp only [earlierSlotMatrix, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul, zero_mul]
  simp

theorem det_one_sub_strictLower (M : Matrix (Fin D) (Fin D) R)
    (hM : ∀ i j, i ≤ j → M i j = 0) : (1 - M).det = 1 := by
  have htri : (1 - M).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [Matrix.sub_apply, hM i j hij.le, Matrix.one_apply_ne hij.ne]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp [Matrix.sub_apply, hM i i le_rfl]

variable {σ : Type*}

noncomputable def polynomialMatrixAction (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) : Fin D → MvPolynomial σ R :=
  fun i => ∑ j, M i j • C₀ j

theorem polynomialMatrixAction_degree (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) {h : ℕ}
    (hC : ∀ i, C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h) :
    ∀ i, polynomialMatrixAction M C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h := by
  intro i
  exact (weightedSupportLE _ _).sum_mem
    (fun j _ => (weightedSupportLE _ _).smul_mem _ (hC j))

theorem polynomialMatrixAction_eval (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) (t : σ → R) :
    (fun i => aeval t (polynomialMatrixAction M C₀ i)) =
      M.mulVec (fun i => aeval t (C₀ i)) := by
  ext i
  simp [polynomialMatrixAction, Matrix.mulVec, dotProduct]

theorem polynomial_affine_origin (M : Matrix (Fin D) (Fin D) R)
    (hM : ∀ i j, i ≤ j → M i j = 0)
    (C₀ : Fin D → MvPolynomial σ R) {h : ℕ}
    (hC : ∀ i, C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h) :
    ∃ P : Fin D → MvPolynomial σ R,
      (∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) h) ∧
      ∀ t : σ → R, (1 - M).mulVec (fun i => aeval t (P i)) =
        (fun i => aeval t (C₀ i)) := by
  refine ⟨polynomialMatrixAction (1 - M)⁻¹ C₀,
    polynomialMatrixAction_degree _ C₀ hC, ?_⟩
  intro t
  rw [polynomialMatrixAction_eval, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (by rw [det_one_sub_strictLower M hM]; exact isUnit_one),
    Matrix.one_mulVec]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

namespace PolynomialSlots

variable {σ : Type*} {D E : ℕ} {w : Fin (D + E) → ℕ}

theorem lowest_prefix_slotAffine (A : PolynomialSlots σ (D + E) w)
    {h : ℕ} (hh : 0 < h) (hw : ∀ i : Fin D, w (i.castAdd E) = h) (i : Fin D) :
    SlotAffine h (A.center (i.castAdd E)) := by
  apply slotAffine_of_weightedSupport hh
  have hweight : patchVariableWeight w (i.castAdd E) =
      lowestSlotWeight (σ := σ) (τ := Fin i.val) h := by
    funext v
    cases v with
    | inl a => rfl
    | inr j =>
      exact hw ⟨j.val, lt_trans j.isLt i.isLt⟩
  rw [← hweight, ← hw i]
  exact A.degree (i.castAdd E)

theorem exists_lowest_affine_prefix (A : PolynomialSlots σ (D + E) w)
    {h : ℕ} (hh : 0 < h) (hw : ∀ i : Fin D, w (i.castAdd E) = h) :
    ∃ (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
      (P : Fin D → MvPolynomial σ ℝ),
      (∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) h) ∧
      ∀ t : σ → ℝ, (A.slots t).takePrefix =
        TriangularSlots.affineBlock M hM (fun i => aeval t (P i)) := by
  classical
  have hrows := A.lowest_prefix_slotAffine hh hw
  choose C₀ m hC hrow using hrows
  let M := earlierSlotMatrix m
  have hM : ∀ i j, i ≤ j → M i j = 0 := earlierSlotMatrix_strict m
  have hcenter (t : σ → ℝ) (x : Fin D → ℝ) (i : Fin D) :
      (A.slots t).takePrefix.center x i = aeval t (C₀ i) + M.mulVec x i := by
    change aeval (Sum.elim t (fun j =>
      Fin.append x 0 (earlierSlot (i.castAdd E) j))) (A.center (i.castAdd E)) = _
    have hargs : (fun j : Fin i.val => Fin.append x 0 (earlierSlot (i.castAdd E) j)) =
        (fun j => x (earlierSlot i j)) := by
      funext j
      change Fin.append x 0 ((earlierSlot i j).castAdd E) = _
      exact Fin.append_left _ _ _
    calc
      _ = aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center (i.castAdd E)) :=
        congrArg (fun f : Fin i.val → ℝ => aeval (Sum.elim t f) (A.center (i.castAdd E))) hargs
      _ = aeval t (C₀ i) + ∑ j, m i j * x (earlierSlot i j) := hrow i t _
      _ = _ := congrArg (fun z => aeval t (C₀ i) + z) (earlierSlotMatrix_mulVec m x i).symm
  obtain ⟨P, hP, hsolve⟩ := polynomial_affine_origin M hM C₀ hC
  refine ⟨M, hM, P, hP, ?_⟩
  intro t
  apply TriangularSlots.ext
  intro x i
  rw [hcenter]
  change aeval t (C₀ i) + M.mulVec x i =
    aeval t (P i) + M.mulVec (x - fun j => aeval t (P j)) i
  rw [Matrix.mulVec_sub]
  have hs := hsolve t
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hs
  have hi := congrFun hs i
  simp only [Pi.sub_apply] at hi ⊢
  linarith

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s D E h : ℕ}

structure LowestLayerModel (A : PolynomialPatch σ s (D + E)) (h : ℕ) where
  matrix : Matrix (Fin D) (Fin D) ℝ
  strict : ∀ i j, i ≤ j → matrix i j = 0
  origin : Fin D → MvPolynomial σ ℝ
  degree : ∀ i, origin i ∈ weightedSupportLE (fun _ : σ => 1) h
  weights : ∀ i : Fin D, A.weight (i.castAdd E) = h
  form_eq : ∀ t : σ → ℝ, (A.form.slots t).takePrefix =
    TriangularSlots.affineBlock matrix strict (fun i => aeval t (origin i))

theorem nonempty_lowestLayerModel (A : PolynomialPatch σ s (D + E))
    (hh : 0 < h) (hw : ∀ i : Fin D, A.weight (i.castAdd E) = h) :
    Nonempty (A.LowestLayerModel h) := by
  obtain ⟨M, hM, P, hP, heq⟩ := A.form.exists_lowest_affine_prefix hh hw
  exact ⟨⟨M, hM, P, hP, hw, heq⟩⟩

noncomputable def lowestLayerModel (A : PolynomialPatch σ s (D + E))
    (hh : 0 < h) (hw : ∀ i : Fin D, A.weight (i.castAdd E) = h) :
    A.LowestLayerModel h := Classical.choice (A.nonempty_lowestLayerModel hh hw)

theorem LowestLayerModel.exists_freeze (A : PolynomialPatch σ s (D + E))
    (L : A.LowestLayerModel h) (U : Set (σ → ℝ))
    (I : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hint : ∀ t ∈ U, ∀ i, aeval t (I i) = (v t i : ℝ))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(1 - L.matrix).mulVec
      ((fun i => aeval t (L.origin i) - aeval t (I i)) -
        (fun i => aeval t₀ (L.origin i) - aeval t₀ (I i)))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ε := by
  apply A.exists_freeze_affine_layer L.matrix L.strict U
    (fun t i => aeval t (L.origin i)) I v
    (fun i => by rw [L.weights i]; exact hI i) hint
    (fun t _ => L.form_eq t) t₀ ht₀ bref href hε
  exact hosc

end PolynomialPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteSectionVanishing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteSectionIntegral_eq_zero_of_fixed (w : ℕ → X → ℝ) (n : ℕ)
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X)
    (j : Fin n) (hj : s j = true) (hf : ∀ v, v j = z j → f v = 0) :
    finiteSectionIntegral w n s f z = 0 := by
  classical
  rw [finiteSectionIntegral_eq_product]
  unfold finiteProductIntegral
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v j = z j
  · rw [hf v hv, mul_zero]
  · have hz : finiteSectionWeight (w j) (s j) (z j) (v j) = 0 := by
      simp only [finiteSectionWeight, hj, ite_true, hv, ite_false]
    have hp : (∏ i : Fin n, finiteSectionWeight (w i) (s i) (z i) (v i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hp, zero_mul]

theorem finiteSectionL2Norm_eq_zero_of_fixed (w : ℕ → X → ℝ) (n : ℕ)
    (s : Fin n → Bool) (f : (Fin n → X) → ℝ) (z : Fin n → X)
    (j : Fin n) (hj : s j = true) (hf : ∀ v, v j = z j → f v = 0) :
    finiteSectionL2Norm w n s f z = 0 := by
  unfold finiteSectionL2Norm
  rw [finiteSectionIntegral_eq_zero_of_fixed w n s _ z j hj
    (fun v hv => by rw [hf v hv]; norm_num), Real.sqrt_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProductPointMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem finiteProductIntegral_pointMass (w : I → X → ℝ) (z : I → X) (f : (I → X) → ℝ) :
    finiteProductIntegral (fun i => finiteSectionWeight (w i) true (z i)) f = f z := by
  classical
  unfold finiteProductIntegral
  rw [Finset.sum_eq_single z]
  · simp [finiteSectionWeight]
  · intro v _ hv
    have hne : ∃ i, v i ≠ z i := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hne
    have hz : finiteSectionWeight (w i) true (z i) (v i) = 0 := by
      simp only [finiteSectionWeight, ite_true, hi, ite_false]
    have hp : (∏ j, finiteSectionWeight (w j) true (z j) (v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hp, zero_mul]
  · simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteEvenMomentTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedLp_le_of_nat_moment (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (q : ℕ) (hq : 0 < q) (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : (∑ x, w x * |f x| ^ q) ≤ B ^ q) :
    finiteWeightedLp w (q : ℝ) f ≤ B := by
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  apply (Real.rpow_le_rpow_iff (finiteWeightedLp_nonneg w hw _ f) hB hqr).mp
  rw [finiteWeightedLp_rpow_self w hw hqr f]
  simpa only [Real.rpow_natCast] using hm

theorem FiniteProbabilityWeights.even_moment_lp_le (p : FiniteProbabilityWeights X)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : |p.mean (fun x => f x ^ q)| ≤ B ^ q) :
    finiteWeightedLp p.weight (q : ℝ) f ≤ B := by
  apply finiteWeightedLp_le_of_nat_moment p.weight p.nonneg q hq f B hB
  have he : (∑ x, p.weight x * |f x| ^ q) = p.mean (fun x => f x ^ q) := by
    simp only [heven.pow_abs, FiniteProbabilityWeights.mean]
  exact he.trans_le ((le_abs_self _).trans hm)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedLp_le_of_moment_error (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (q : ℕ) (hq : 0 < q) (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : (∑ x, w x * |f x| ^ q) ≤ B ^ q + 1) :
    finiteWeightedLp w (q : ℝ) f ≤ B + 1 := by
  apply finiteWeightedLp_le_of_nat_moment w hw q hq f (B + 1) (by linarith)
  apply hm.trans
  simpa only [one_pow] using pow_add_pow_le hB (by norm_num : (0 : ℝ) ≤ 1) hq.ne'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeightedLp_transfer_even (w v : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : |∑ x, v x * f x ^ q| ≤ B ^ q)
    (herr : |(∑ x, w x * f x ^ q) - ∑ x, v x * f x ^ q| ≤ 1) :
    finiteWeightedLp w (q : ℝ) f ≤ B + 1 := by
  apply finiteWeightedLp_le_of_moment_error w hw q hq f B hB
  simp only [heven.pow_abs]
  have hdiff := (abs_le.mp herr).2
  have hmain := (le_abs_self (∑ x, v x * f x ^ q)).trans hm
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteSectionCountBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteSectionCount_le (n : ℕ) (s : Fin n → Bool) : finiteSectionCount s ≤ n := by
  rw [finiteSectionCount_eq_card]
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin n => s i = true)

theorem finiteSectionCount_eq_zero_iff (n : ℕ) (s : Fin n → Bool) :
    finiteSectionCount s = 0 ↔ ∀ i, s i = false := by
  constructor
  · intro h i
    apply Bool.eq_false_iff.mpr
    intro hi
    have hb : (if s i then 1 else 0) ≤ finiteSectionCount s :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (if s j then 1 else 0)) (Finset.mem_univ i)
    simp only [hi, ite_true, h] at hb
    omega
  · intro h
    simp only [finiteSectionCount, h, Bool.false_eq_true, ite_false, Finset.sum_const_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteSectionOrderedFree
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem finiteProductIntegral_section_free (s : I → Bool) (w : I → X → ℝ)
    (f : (I → X) → ℝ) (z : I → X) :
    finiteProductIntegral (fun i => finiteSectionWeight (w i) (s i) (z i)) f =
      finiteProductIntegral (fun i : {i // s i ≠ true} => w i)
        (fun v => f (finiteSplitPoint (fun i => s i = true) (fun i => z i) v)) := by
  classical
  rw [finiteProductIntegral_split (fun i => s i = true)]
  have hfix : (fun i : {i // s i = true} => finiteSectionWeight (w i) (s i) (z i)) =
      (fun i : {i // s i = true} => finiteSectionWeight (w i) true (z i)) := by
    funext i x
    rw [i.property]
  have hfree : (fun i : {i // s i ≠ true} => finiteSectionWeight (w i) (s i) (z i)) =
      (fun i : {i // s i ≠ true} => w i) := by
    funext i x
    have hi : s i = false := Bool.eq_false_iff.mpr i.property
    rw [hi, finiteSectionWeight_false]
  rw [hfix, hfree, finiteProductIntegral_pointMass]

theorem finiteSectionIntegral_free (w : ℕ → X → ℝ) (n : ℕ) (s : Fin n → Bool)
    (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionIntegral w n s f z =
      finiteProductIntegral (fun i : {i : Fin n // s i ≠ true} => w i)
        (fun v => f (finiteSplitPoint (fun i => s i = true) (fun i => z i) v)) := by
  rw [finiteSectionIntegral_eq_product, finiteProductIntegral_section_free]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*} [Fintype X]

theorem finiteSectionIntegral_orderedFree (w : ℕ → X → ℝ) (n : ℕ) (s : Fin n → Bool)
    (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionIntegral w n s f z =
      finiteProductIntegral (fun i : Fin (n - finiteSectionCount s) => w (finiteSectionFreeOrder n s i))
        (fun v => f (finiteSectionFill n s z v)) := by
  rw [finiteSectionIntegral_free]
  exact (finiteProductIntegral_reindex (finiteSectionFreeOrder n s).toEquiv
    (fun i : {i : Fin n // s i ≠ true} => w i)
    (fun v => f (finiteSplitPoint (fun i => s i = true) (fun i => z i) v))).symm

theorem finiteSectionL2Norm_orderedFree (w : ℕ → X → ℝ) (n : ℕ) (s : Fin n → Bool)
    (f : (Fin n → X) → ℝ) (z : Fin n → X) :
    finiteSectionL2Norm w n s f z =
      Real.sqrt (finiteProductIntegral
        (fun i : Fin (n - finiteSectionCount s) => w (finiteSectionFreeOrder n s i))
        (fun v => f (finiteSectionFill n s z v) ^ 2)) := by
  rw [finiteSectionL2Norm, finiteSectionIntegral_orderedFree]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteWeightedConjugate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem finiteWeighted_conjugate_lp_exp_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (q : ℝ) (hq : 1 < q)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfcap : ∀ x, f x ≤ Real.exp q)
    (hm : (∑ x, w x * f x) ≤ 1) :
    finiteWeightedLp w (q / (q - 1)) f ≤ Real.exp 1 := by
  let s := q / (q - 1)
  have hq1 : 0 < q - 1 := by linarith
  have hs : 0 < s := div_pos (by linarith) hq1
  have hs1 : 0 ≤ s - 1 := by
    dsimp [s]
    have h : 1 ≤ q / (q - 1) := (le_div_iff₀ hq1).mpr (by linarith)
    linarith
  have he : q * (s - 1) = s := by
    dsimp [s]
    field_simp
    ring
  have hp (x : X) : |f x| ^ s ≤ (Real.exp 1) ^ s * f x := by
    rw [abs_of_nonneg (hf0 x)]
    calc
      f x ^ s = f x ^ (s - 1) * f x := by
        simpa only [sub_add_cancel] using
          Real.rpow_add_one' (hf0 x) (show s - 1 + 1 ≠ 0 by linarith)
      _ ≤ (Real.exp q) ^ (s - 1) * f x :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf0 x) (hfcap x) hs1) (hf0 x)
      _ = (Real.exp 1) ^ s * f x := by
        rw [← Real.exp_mul, he, ← Real.exp_mul, one_mul]
  apply (Real.rpow_le_rpow_iff (finiteWeightedLp_nonneg w hw s f)
    (Real.exp_pos 1).le hs).mp
  rw [finiteWeightedLp_rpow_self w hw hs f]
  calc
    (∑ x, w x * |f x| ^ s) ≤ ∑ x, w x * ((Real.exp 1) ^ s * f x) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hp x) (hw x))
    _ = (Real.exp 1) ^ s * (∑ x, w x * f x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ (Real.exp 1) ^ s := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (Real.exp_pos 1).le s)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteDensityConjugate
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X : Type*} [Fintype X]

theorem conjugate_lp_exp_bound (μ : FiniteProbabilityWeights X) (q : ℝ) (hq : 1 < q)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfcap : ∀ x, f x ≤ Real.exp q)
    (hm : μ.mean f ≤ 1) :
    finiteWeightedLp μ.weight (q / (q - 1)) f ≤ Real.exp 1 := by
  let s := q / (q - 1)
  have hq1 : 0 < q - 1 := by linarith
  have hs : 0 < s := div_pos (by linarith) hq1
  have hs1 : 0 ≤ s - 1 := by
    dsimp [s]
    have h : 1 ≤ q / (q - 1) := (le_div_iff₀ hq1).mpr (by linarith)
    linarith
  have he : q * (s - 1) = s := by
    dsimp [s]
    field_simp
    ring
  have hp (x : X) : |f x| ^ s ≤ (Real.exp 1) ^ s * f x := by
    rw [abs_of_nonneg (hf0 x)]
    calc
      f x ^ s = f x ^ (s - 1) * f x := by
        simpa only [sub_add_cancel] using
          Real.rpow_add_one' (hf0 x) (show s - 1 + 1 ≠ 0 by linarith)
      _ ≤ (Real.exp q) ^ (s - 1) * f x :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf0 x) (hfcap x) hs1) (hf0 x)
      _ = (Real.exp 1) ^ s * f x := by
        rw [← Real.exp_mul, he, ← Real.exp_mul, one_mul]
  apply (Real.rpow_le_rpow_iff (finiteWeightedLp_nonneg μ.weight μ.nonneg s f)
    (Real.exp_pos 1).le hs).mp
  rw [finiteWeightedLp_rpow_self μ.weight μ.nonneg hs f]
  calc
    (∑ x, μ.weight x * |f x| ^ s) ≤ ∑ x, μ.weight x * ((Real.exp 1) ^ s * f x) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hp x) (μ.nonneg x))
    _ = (Real.exp 1) ^ s * μ.mean f := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ (Real.exp 1) ^ s := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (Real.exp_pos 1).le s)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DiagonalSliceBounds
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι : Type*} [Fintype ι]

theorem coordinateScaleEquiv_norm_le (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ i, |w i| ≤ C) :
    ‖(coordinateScaleEquiv w hw).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))).2
  intro i
  change ‖w i * x i‖ ≤ C * ‖x‖
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hcap i) (norm_le_pi_norm x i) (norm_nonneg _) hC

theorem coordinateScaleEquiv_inverse_norm_le (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ |w i|) :
    ‖(coordinateScaleEquiv w hw).toContinuousLinearEquiv.symm.toContinuousLinearMap‖ ≤ δ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le)
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg x))).2
  intro i
  change ‖x i / w i‖ ≤ δ⁻¹ * ‖x‖
  rw [norm_div, Real.norm_eq_abs (w i), div_eq_mul_inv, mul_comm]
  exact mul_le_mul (inv_anti₀ hδ (hlow i)) (norm_le_pi_norm x i) (norm_nonneg _)
    (inv_nonneg.mpr hδ.le)

theorem coordinateScaleEquiv_scaled_inverse_norm_le (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ |w i|) :
    δ * ‖(coordinateScaleEquiv w hw).toContinuousLinearEquiv.symm.toContinuousLinearMap‖ ≤ 1 := by
  exact (mul_le_mul_of_nonneg_left (coordinateScaleEquiv_inverse_norm_le w hw hδ hlow) hδ.le).trans_eq
    (mul_inv_cancel₀ hδ.ne')

theorem coordinateScaleEquiv_affine_box (b w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (hbox : ∀ i, |b i| + |w i| ≤ 1) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∀ i, |(b + (coordinateScaleEquiv w hw).toContinuousLinearEquiv x) i| ≤ 1 := by
  intro i
  change |b i + w i * x i| ≤ 1
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hx i))).trans (hbox i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SortedLayerCoordinateEnumeration
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {m : ℕ} (E : Fin m → Type) [∀ j, Fintype (E j)]

noncomputable def sortedLayerCoordinateEquiv :
    Fin (Fintype.card (Σ j, E j)) ≃ (Σ j, E j) :=
  (Tuple.sort (fun i : Fin (Fintype.card (Σ j, E j)) =>
    ((Fintype.equivFin (Σ j, E j)).symm i).1.val + 1)).trans
    (Fintype.equivFin (Σ j, E j)).symm

noncomputable def sortedLayerCoordinateWeight (i : Fin (Fintype.card (Σ j, E j))) : ℕ :=
  (sortedLayerCoordinateEquiv E i).1.val + 1

theorem sortedLayerCoordinateWeight_pos (i : Fin (Fintype.card (Σ j, E j))) :
    1 ≤ sortedLayerCoordinateWeight E i := Nat.succ_le_succ (Nat.zero_le _)

theorem sortedLayerCoordinateWeight_le (i : Fin (Fintype.card (Σ j, E j))) :
    sortedLayerCoordinateWeight E i ≤ m :=
  Nat.succ_le_of_lt (sortedLayerCoordinateEquiv E i).1.isLt

theorem sortedLayerCoordinateWeight_mono : Monotone (sortedLayerCoordinateWeight E) :=
  Tuple.monotone_sort (fun i : Fin (Fintype.card (Σ j, E j)) =>
    ((Fintype.equivFin (Σ j, E j)).symm i).1.val + 1)

theorem sum_sortedLayerCoordinateEquiv {A : Type*} [AddCommMonoid A]
    (f : (Σ j, E j) → A) :
    (∑ i, f (sortedLayerCoordinateEquiv E i)) = ∑ a, f a := by
  apply Fintype.sum_equiv (sortedLayerCoordinateEquiv E)
  intro _
  rfl

noncomputable def sortedLayerCoordinatePatch {X : Type} {s : ℕ}
    (hm : m ≤ s) (P : (j : Fin m) → E j → MvPolynomial X ℝ)
    (hP : ∀ j i, P j i ∈ weightedSupportLE (fun _ : X => 1) (j.val + 1))
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    PolynomialPatch X s (Fintype.card (Σ j, E j)) :=
  PolynomialPatch.ofCoordinates (sortedLayerCoordinateWeight E)
    (sortedLayerCoordinateWeight_pos E)
    (fun i => (sortedLayerCoordinateWeight_le E i).trans hm)
    (sortedLayerCoordinateWeight_mono E)
    (fun i => P (sortedLayerCoordinateEquiv E i).1 (sortedLayerCoordinateEquiv E i).2)
    (fun i => hP (sortedLayerCoordinateEquiv E i).1 (sortedLayerCoordinateEquiv E i).2) Φ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueBlockLongSideBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem residueBlock_long_side_budget {θ : ℝ} {N q Q H : ℕ}
    (hθ : 0 < θ) (hN : 0 < N) (hq : 0 < q) (hQ : 0 < Q)
    (hH : (N : ℝ) / (2 * q * Q) ≤ H) (n : ℕ) :
    θ * N / (4 * q * Q * (n + 1 : ℝ)) ≤ θ * H / (2 * (n + 1 : ℝ)) ∧
      0 < θ * H / (2 * (n + 1 : ℝ)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := (by positivity : 0 < (N : ℝ) / (2 * q * Q)).trans_le hH
  refine ⟨?_, by positivity⟩
  calc
    _ = (θ / (2 * (n + 1 : ℝ))) * ((N : ℝ) / (2 * q * Q)) := by
      field_simp
      ring
    _ ≤ (θ / (2 * (n + 1 : ℝ))) * H :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by ring

theorem residueBlock_long_side_budget_of_inverse_mesh {θ : ℝ} {N q Q H : ℕ}
    (hθ : 0 < θ) (hN : 0 < N) (hq : 0 < q) (hQ : 0 < Q)
    (hH : (1 / (Q : ℝ)) * N / (2 * q) ≤ H) (n : ℕ) :
    θ * N / (4 * q * Q * (n + 1 : ℝ)) ≤ θ * H / (2 * (n + 1 : ℝ)) ∧
      0 < θ * H / (2 * (n + 1 : ℝ)) := by
  apply residueBlock_long_side_budget hθ hN hq hQ _ n
  convert hH using 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NormalizedResidueBlockCells
noncomputable section
namespace OAI

section

namespace Erdos3

namespace ResidueBoxSlice

theorem exists_affine_normalized_cell_of_width {ι : Type*} {N : ι → ℕ} {q Q : ℕ}
    (A : ResidueBoxSlice N q)
    (origin : ι → ℝ) (step : ℝ) (hstep : 0 ≤ step)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i) (hQ : 0 < Q)
    (hparent : ∀ i n, n < N i → |origin i + step * n| ≤ T i)
    (hwidth : ∀ i, step * q * A.length i ≤ 2 * T i / Q) :
    ∃ z : ι → Fin (Q + 1), ∀ j : ∀ i, Fin (A.length i), ∀ i,
      |origin i + step * (A.point j i).val - normalizedRealBoxGrid T Q z i| ≤
        T i * (2 / Q) := by
  classical
  by_cases hlen : ∀ i, 0 < A.length i
  · exact A.exists_affine_normalized_cell hlen origin step hstep T hT hQ hparent hwidth
  · push Not at hlen
    obtain ⟨i, hi⟩ := hlen
    refine ⟨fun _ => ⟨0, Nat.succ_pos _⟩, ?_⟩
    intro j
    have hj := (j i).isLt
    omega

end ResidueBoxSlice

theorem normalized_residue_block_cell {ι : Type*} (N : ι → ℕ) (q Q : ℕ)
    (H : ι → ℕ) (hq : 0 < q) (hQ : 0 < Q) (hH : ∀ i, 0 < H i)
    (hwidth : ∀ i, (q : ℝ) * H i ≤ (N i : ℝ) / Q)
    (origin : ι → ℝ) (step : ℝ) (hstep : 0 ≤ step)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    (hparent : ∀ i n, n < N i → |origin i + step * n| ≤ T i)
    (hparentwidth : ∀ i, step * N i ≤ 2 * T i)
    (a : ∀ i, (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).Label) :
    ∃ z : ι → Fin (Q + 1),
      ∀ j : ∀ i, Fin ((ResidueBoxSlice.ofBlocks H hq hH a).length i), ∀ i,
      |origin i + step * ((ResidueBoxSlice.ofBlocks H hq hH a).point j i).val -
        normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
  apply ResidueBoxSlice.exists_affine_normalized_cell_of_width _ origin step hstep T hT hQ hparent
  intro i
  have hlen : ((ResidueBoxSlice.ofBlocks H hq hH a).length i : ℝ) ≤ H i := by
    exact_mod_cast truncatedProgressionLength_le (N i) (progressionBlockStart (a i)) q (H i)
  calc
    _ ≤ step * q * H i := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = step * ((q : ℝ) * H i) := by ring
    _ ≤ step * ((N i : ℝ) / Q) := mul_le_mul_of_nonneg_left (hwidth i) hstep
    _ = (step * N i) / Q := by ring
    _ ≤ 2 * T i / Q := div_le_div_of_nonneg_right (hparentwidth i) (Nat.cast_nonneg _)

theorem exists_normalized_residue_block_cells {ι : Type*} (N : ι → ℕ) (q Q : ℕ)
    (hq : 0 < q) (hQ : 0 < Q)
    (origin : ι → ℝ) (step : ℝ) (hstep : 0 ≤ step)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    (hparent : ∀ i n, n < N i → |origin i + step * n| ≤ T i)
    (hparentwidth : ∀ i, step * N i ≤ 2 * T i)
    (hlarge : ∀ i, 2 * (q : ℝ) ≤ (1 / (Q : ℝ)) * N i) :
    ∃ (H : ι → ℕ) (hH : ∀ i, 0 < H i),
      (∀ i, q * H i ≤ N i) ∧
      (∀ i, (q : ℝ) * H i ≤ (N i : ℝ) / Q) ∧
      (∀ i, (N i : ℝ) / (2 * q * Q) ≤ H i) ∧
      ∀ a : ∀ i, (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).Label,
        ∃ z : ι → Fin (Q + 1),
          ∀ j : ∀ i, Fin ((ResidueBoxSlice.ofBlocks H hq hH a).length i), ∀ i,
          |origin i + step * ((ResidueBoxSlice.ofBlocks H hq hH a).point j i).val -
            normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hρ : (0 : ℝ) < 1 / Q := by positivity
  have hρ1 : (1 : ℝ) / Q ≤ 1 := (div_le_one hQr).mpr (by exact_mod_cast hQ)
  obtain ⟨H, hH, hfit, hwidth, hlower⟩ := exists_box_block_mesh N q hq hρ hρ1 hlarge
  have hwidth' (i) : (q : ℝ) * H i ≤ (N i : ℝ) / Q := by
    calc
      _ ≤ (1 / (Q : ℝ)) * N i := hwidth i
      _ = _ := by ring
  refine ⟨H, hH, hfit, hwidth', ?_, ?_⟩
  · intro i
    have he : (1 / (Q : ℝ)) * N i / (2 * q) = (N i : ℝ) / (2 * q * Q) := by ring
    rw [← he]
    exact hlower i
  · exact normalized_residue_block_cell N q Q H hq hQ hH hwidth'
      origin step hstep T hT hparent hparentwidth

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.NativeMarkedFreezingSliceScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal
open BoxProgressionPartition

theorem exists_long_frozen_box {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i)) (hN : ∀ i, 0 < N i)
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (score W : (∀ i, Fin (N i)) → ℝ) (V : (∀ i, (P i).Label) → (∀ i, Fin (N i)) → ℝ)
    {C τ ε S : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hscoreBound : ∀ x, |score x| ≤ 1) (hW : ∀ x, score x * W x ≤ C)
    (hclose : ∀ x, dist (W x) (V (cell P x) x) ≤ ε)
    (hscore : S ≤ 𝔼 x, score x * W x)
    (hbudget : τ + ε + C * (∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i) < S) :
    ∃ a : ∀ i, (P i).Label, (∀ i, L i ≤ ((P i).length (a i) : ℝ)) ∧
      τ < 𝔼 j : (∀ i, Fin ((P i).length (a i))), score (point P a j) * V a (point P a j) := by
  classical
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hN i⟩⟩
  obtain ⟨a, ha, hs⟩ := exists_good_frozen_partition_score (cell P)
    (fun a => ∀ i, L i ≤ ((P i).length (a i) : ℝ)) score W V hC hτ hε hscoreBound hW
    (short_box_side_mass_le P hN L hL) hclose hscore hbudget
  exact ⟨a, ha, by simpa only [expect_cell] using hs⟩

theorem exists_long_spatially_frozen_box {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i)) (hN : ∀ i, 0 < N i)
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (score : (∀ i, Fin (N i)) → ℝ) (F : (ι → ℝ) → (∀ i, Fin (N i)) → ℝ)
    (Λ : ℝ≥0) (hF : ∀ x, LipschitzWith Λ (fun z => F z x))
    {C τ ρ S : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hscoreBound : ∀ x, |score x| ≤ 1)
    (hcap : ∀ x, F (normalizedPoint x) x ∈ Set.Icc (0 : ℝ) C)
    (hwidth : ∀ a : ∀ i, (P i).Label, ∀ i,
      ((P i).step (a i) : ℝ) * (P i).length (a i) ≤ ρ * N i)
    (hscore : S ≤ 𝔼 x, score x * F (normalizedPoint x) x)
    (hbudget : τ + Λ * ρ + C * (∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i) < S) :
    ∃ a : ∀ i, (P i).Label, (∀ i, L i ≤ ((P i).length (a i) : ℝ)) ∧
      τ < 𝔼 j : (∀ i, Fin ((P i).length (a i))),
        score (point P a j) * F (normalizedStart P a) (point P a j) := by
  apply exists_long_frozen_box P hN L hL score (fun x => F (normalizedPoint x) x)
    (fun a x => F (normalizedStart P a) x) hC hτ (mul_nonneg Λ.coe_nonneg hρ) hscoreBound
    _ _ hscore hbudget
  · intro x
    have hs : score x ≤ 1 := (le_abs_self _).trans (hscoreBound x)
    exact (mul_le_mul_of_nonneg_right hs (hcap x).1).trans (by simpa using (hcap x).2)
  · intro x
    have hid : point P (cell P x) (fun i => (P i).offset (x i)) = x := by
      funext i
      exact (P i).point_cell_offset (x i)
    have hd := normalizedPoint_dist_start P hN hρ (cell P x) (hwidth (cell P x))
      (fun i => (P i).offset (x i))
    rw [hid] at hd
    exact ((hF x).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd Λ.coe_nonneg)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open BoxProgressionPartition

theorem exists_long_residue_cell_frozen_score
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (q Q : ℕ) (hq : 0 < q) (hQ : 0 < Q)
    (origin : ι → ℝ) (step : ℝ) (hstep : 0 ≤ step)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    (hparent : ∀ i n, n < N i → |origin i + step * n| ≤ T i)
    (hparentwidth : ∀ i, step * N i ≤ 2 * T i)
    (hlarge : ∀ i, 2 * (q : ℝ) ≤ (1 / (Q : ℝ)) * N i)
    (score W : (∀ i, Fin (N i)) → ℝ)
    (V : (ι → ZMod q) → (ι → Fin (Q + 1)) → (∀ i, Fin (N i)) → ℝ)
    {B τ ε θ S : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hscoreBound : ∀ x, |score x| ≤ 1) (hcap : ∀ x, score x * W x ≤ B)
    (hclose : ∀ r z x, (∀ i, ((x i).val : ZMod q) = r i) →
      (∀ i, |origin i + step * (x i).val - normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q)) →
      dist (W x) (V r z x) ≤ ε)
    (hscore : S ≤ 𝔼 x, score x * W x) (hbudget : τ + ε + B * θ < S) :
    ∃ A : ResidueBoxSlice N q, (∀ i, 0 < A.length i) ∧
      (∀ i, θ * N i / (4 * q * Q * (Fintype.card ι + 1 : ℝ)) ≤ A.length i) ∧
      ∃ r : ι → ZMod q, ∃ z : ι → Fin (Q + 1),
        (∀ j : ∀ i, Fin (A.length i), ∀ i, ((A.point j i).val : ZMod q) = r i) ∧
        (∀ j : ∀ i, Fin (A.length i), ∀ i,
          |origin i + step * (A.point j i).val - normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q)) ∧
        τ < 𝔼 j : (∀ i, Fin (A.length i)), score (A.point j) * V r z (A.point j) := by
  classical
  obtain ⟨H, hH, hfit, hwidth, hHlower, hcells⟩ :=
    exists_normalized_residue_block_cells N q Q hq hQ origin step hstep T hT hparent
      hparentwidth hlarge
  let P := fun i => FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)
  choose z hz using hcells
  let r := fun a : ∀ i, (P i).Label => fun i => ((P i).start (a i) : ZMod q)
  let Vcell := fun a : ∀ i, (P i).Label => V (r a) (z a)
  let L := fun i => θ * H i / (2 * (Fintype.card ι + 1 : ℝ))
  have hL (i) : 0 < L i :=
    (residueBlock_long_side_budget hθ (hN i) hq hQ (hHlower i) (Fintype.card ι)).2
  have hres (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) (i) :
      ((point P a j i).val : ZMod q) = r a i := by
    rw [point_val]
    change (((P i).start (a i) + q * (j i).val : ℕ) : ZMod q) = _
    simp [r]
  have hcellclose (x : ∀ i, Fin (N i)) : dist (W x) (Vcell (cell P x) x) ≤ ε := by
    let a := cell P x
    let j := fun i => (P i).offset (x i)
    have hid : point P a j = x := by
      funext i
      exact (P i).point_cell_offset (x i)
    apply hclose (r a) (z a) x
    · intro i
      rw [← hid]
      exact hres a j i
    · have hp : (ResidueBoxSlice.ofBlocks H hq hH a).point j = x :=
        (ResidueBoxSlice.ofBlocks_point H hq hH a j).trans hid
      simpa only [hp] using hz a j
  have hshort : (∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i) ≤ θ :=
    boxBlock_short_side_budget N H q hN hH hfit hθ.le
  have hbudget' : τ + ε + B * (∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i) < S :=
    by linarith [mul_le_mul_of_nonneg_left hshort hB]
  obtain ⟨a, ha, hs⟩ := exists_long_frozen_box P hN L (fun i => (hL i).le)
    score W Vcell hB hτ hε hscoreBound hcap hcellclose hscore hbudget'
  let A := ResidueBoxSlice.ofBlocks H hq hH a
  have hlength (i) : 0 < A.length i := by
    have hpos : (0 : ℝ) < (P i).length (a i) := (hL i).trans_le (ha i)
    exact_mod_cast hpos
  refine ⟨A, hlength, ?_, r a, z a, ?_, hz a, ?_⟩
  · intro i
    exact (residueBlock_long_side_budget hθ (hN i) hq hQ (hHlower i)
      (Fintype.card ι)).1.trans (ha i)
  · intro j i
    rw [ResidueBoxSlice.ofBlocks_point]
    exact hres a j i
  · simpa only [A, ResidueBoxSlice.ofBlocks_point] using hs

end Erdos3

end

end OAI
end

