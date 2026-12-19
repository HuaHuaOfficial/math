import Mathlib

namespace ReciprocalSums.CubeCorners

open Finset

variable {s H R : ℕ}

def corner {A : Type} [AddCommMonoid A] (u : A × (Fin s → A)) (e : Fin s → Bool) : A :=
  u.1 + ∑ i, if e i then u.2 i else 0

def onBox (H : ℕ) (u : ℤ × (Fin s → ℤ)) : Prop :=
  ∀ e, 1 ≤ corner u e ∧ corner u e ≤ (H : ℤ)

def onMod (H : ℕ) (u : ZMod R × (Fin s → ZMod R)) : Prop :=
  ∀ e, 1 ≤ (corner u e).val ∧ (corner u e).val ≤ H

def project (R : ℕ) (u : ℤ × (Fin s → ℤ)) : ZMod R × (Fin s → ZMod R) :=
  ((u.1 : ZMod R), fun i => (u.2 i : ZMod R))

def restore (u : ZMod R × (Fin s → ZMod R)) : ℤ × (Fin s → ℤ) :=
  ((u.1.val : ℤ), fun i => ((u.1 + u.2 i).val : ℤ) - u.1.val)

theorem corner_set {A : Type} [AddCommMonoid A] (u : A × (Fin s → A)) (S : Finset (Fin s)) :
    corner u (fun i => decide (i ∈ S)) = u.1 + ∑ i ∈ S, u.2 i := by
  simp [corner]

theorem onBox.bounds {u : ℤ × (Fin s → ℤ)} (hu : onBox H u) :
    (1 ≤ u.1 ∧ u.1 ≤ (H : ℤ)) ∧
      ∀ i, -((H : ℤ) - 1) ≤ u.2 i ∧ u.2 i ≤ (H : ℤ) - 1 := by
  have base := hu (fun i => decide (i ∈ (∅ : Finset (Fin s))))
  rw [corner_set, sum_empty, add_zero] at base
  refine ⟨base, fun i => ?_⟩
  have edge := hu (fun j => decide (j ∈ ({i} : Finset (Fin s))))
  rw [corner_set, sum_singleton] at edge
  omega

variable [NeZero R]

theorem project_restore (u : ZMod R × (Fin s → ZMod R)) :
    project R (restore u) = u := by
  apply Prod.ext
  · simp [project, restore]
  · funext i
    simp [project, restore]

theorem int_val {n : ℤ} (hR : 4 * H < R) (hn : 1 ≤ n ∧ n ≤ (H : ℤ)) :
    (((n : ZMod R).val : ℕ) : ℤ) = n := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]

theorem restore_project (hR : 4 * H < R) {u : ℤ × (Fin s → ℤ)} (hu : onBox H u) :
    restore (project R u) = u := by
  have base := int_val hR hu.bounds.1
  apply Prod.ext
  · exact base
  · funext i
    have edge := hu (fun j => decide (j ∈ ({i} : Finset (Fin s))))
    rw [corner_set, sum_singleton] at edge
    change (((u.1 : ZMod R) + (u.2 i : ZMod R)).val : ℤ) - ((u.1 : ZMod R).val : ℤ) = u.2 i
    rw [← Int.cast_add, int_val hR edge, base, add_sub_cancel_left]

theorem project_corner (hR : 4 * H < R) {u : ℤ × (Fin s → ℤ)} (hu : onBox H u)
    (e : Fin s → Bool) : ((corner (project R u) e).val : ℤ) = corner u e := by
  have he : corner (project R u) e = ((corner u e : ℤ) : ZMod R) := by
    simp [corner, project, Int.cast_sum]
  rw [he, int_val hR (hu e)]

theorem add_val_eq {x y z w : ZMod R} (hx : x.val ≤ H) (hy : y.val ≤ H)
    (hz : z.val ≤ H) (hw : w.val ≤ H) (hR : 4 * H < R) (h : x + y = z + w) :
    x.val + y.val = z.val + w.val := by
  have aux : ((x.val + y.val : ℕ) : ZMod R) = ((z.val + w.val : ℕ) : ZMod R) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using h
  simpa only [ZMod.val_natCast_of_lt (show x.val + y.val < R by omega),
    ZMod.val_natCast_of_lt (show z.val + w.val < R by omega)] using congrArg ZMod.val aux

theorem restore_onBox (hR : 4 * H < R) {u : ZMod R × (Fin s → ZMod R)}
    (hu : onMod H u) : onBox H (restore u) := by
  have hs (S : Finset (Fin s)) : (u.1 + ∑ i ∈ S, u.2 i).val ≤ H := by
    rw [← corner_set]
    exact (hu _).2
  have h0 : u.1.val ≤ H := by simpa using hs ∅
  have expand (S : Finset (Fin s)) :
      (restore u).1 + ∑ i ∈ S, (restore u).2 i = ((u.1 + ∑ i ∈ S, u.2 i).val : ℤ) := by
    induction S using Finset.induction_on with
    | empty => simp [restore]
    | @insert i S hi ih =>
      have h1 : (u.1 + u.2 i).val ≤ H := by simpa using hs {i}
      have h2 := hs (insert i S)
      rw [sum_insert hi] at h2
      have hsum := add_val_eq (hs S) h1 h2 h0 hR (by abel)
      rw [sum_insert hi, sum_insert hi]
      change (u.1.val : ℤ) + ((((u.1 + u.2 i).val : ℤ) - u.1.val) +
        ∑ j ∈ S, (restore u).2 j) = _
      change (u.1.val : ℤ) + _ = _ at ih
      omega
  intro e
  have he := hu e
  unfold corner at he ⊢
  rw [← sum_filter, expand]
  rw [← sum_filter] at he
  omega

end ReciprocalSums.CubeCorners

namespace ReciprocalSums.CubeCorners
open Finset Polynomial

private def twistCount {s : ℕ} (eps : Fin s → Bool) : ℕ :=
  ∑ i, if eps i then 1 else 0

private def twistStep {s : ℕ} (h : Fin s → ℤ) (eps : Fin s → Bool) : ℤ :=
  ∑ i, if eps i then h i else 0

private theorem twistSum (s : ℕ) (P : Polynomial ℝ) (hd : P.degree < ↑s)
    (x : ℤ) (h : Fin s → ℤ) :
    (∑ eps : Fin s → Bool, (-1 : ℝ) ^ twistCount eps *
      P.eval ((x + twistStep h eps : ℤ) : ℝ)) = 0 := by
  induction s generalizing P with
  | zero =>
    have hp : P = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hd
      exact (Nat.not_lt_zero P.natDegree) (by exact_mod_cast hd)
    simp [hp]
  | succ s ih =>
    by_cases hn : P = 0
    · simp [hn]
    have hnat : P.natDegree < s + 1 := by
      rw [degree_eq_natDegree hn] at hd
      exact_mod_cast hd
    have hle : P.degree ≤ (s : WithBot ℕ) :=
      degree_le_natDegree.trans (by exact_mod_cast Nat.le_of_lt_succ hnat)
    have hdiff : (P - taylor (h 0 : ℝ) P).degree < (s : WithBot ℕ) :=
      (degree_sub_lt_left (degree_taylor _ _).symm hn (leadingCoeff_taylor _ _).symm).trans_le hle
    rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine Eq.trans ?_ (ih _ hdiff (fun i => h i.succ))
    apply sum_congr rfl
    intro eps _
    simp only [Fin.consEquiv_apply, twistCount, twistStep, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, zero_add, pow_add, pow_one,
      eval_sub, taylor_eval, Int.cast_add]
    simp only [add_left_comm, add_comm]
    ring

private theorem twistExp (k : ℕ) (r : ℝ) :
    (let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))
     if Odd k then star z else z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-1 : ℝ) ^ k * r : ℝ) : ℂ)) := by
  by_cases hk : Odd k
  · simp only [hk, ite_true, hk.neg_one_pow, Complex.star_def, ← Complex.exp_conj,
      map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  · simp [hk, (Nat.not_odd_iff_even.mp hk).neg_one_pow]

theorem twist (s : ℕ) (P : Polynomial ℝ) (hd : P.natDegree < s) (x : ℤ) (h : Fin s → ℤ) :
    (∏ eps : Fin s → Bool,
      let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((P.eval ((x + ∑ i : Fin s, if eps i then h i else 0 : ℤ) : ℝ) : ℝ) : ℂ))
      if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star z else z) = 1 := by
  have hs := twistSum s P (degree_le_natDegree.trans_lt (by exact_mod_cast hd)) x h
  have hc (eps : Fin s → Bool) :
      (Finset.univ.filter (fun i : Fin s => eps i)).card = twistCount eps := by
    simp [twistCount, sum_boole]
  calc
    _ = ∏ eps : Fin s → Bool, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((-1 : ℝ) ^ twistCount eps * P.eval ((x + twistStep h eps : ℤ) : ℝ) : ℝ) : ℂ)) := by
      apply prod_congr rfl
      intro eps _
      rw [hc]
      exact twistExp _ _
    _ = 1 := by
      rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, hs]
      simp

end ReciprocalSums.CubeCorners

open ReciprocalSums.CubeCorners

namespace ReciprocalSums.CubeCorners

set_option maxHeartbeats 500000 in
theorem core : (
∀ (s H R : ℕ) [NeZero R],
  2 ≤ s → 1 ≤ H → 4 * H < R →
  let B : Finset (Fin s → Bool) := Finset.univ
  let Q_box : Finset (ℤ × (Fin s → ℤ)) :=
    (Finset.Icc 1 (H : ℤ) ×ˢ
      (Fintype.piFinset (fun _ : Fin s => Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)))).filter
      (fun nh => ∀ eps ∈ B,
        let pt : ℤ := nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)
        1 ≤ pt ∧ pt ≤ (H : ℤ))
  let cubeInt : (ℕ → ℂ) → ℂ := fun v =>
    Q_box.sum (fun nh =>
      B.prod (fun eps =>
        let pt : ℕ := (nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)).toNat
        let val : ℂ := v pt
        if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val))
  let cubeMod : (ZMod R → ℂ) → ℂ := fun w =>
    (Finset.univ : Finset (ZMod R)).sum (fun x =>
      (Finset.univ : Finset (Fin s → ZMod R)).sum (fun h =>
        B.prod (fun eps =>
          let val : ℂ := w (x + Finset.univ.sum (fun i : Fin s => if eps i then h i else 0))
          if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val)))
  (∀ v : ℕ → ℂ,
    let v0 : ZMod R → ℂ := fun x => if 1 ≤ x.val ∧ x.val ≤ H then v x.val else 0
    cubeInt v = cubeMod v0) ∧
  (∀ (v : ℕ → ℂ) (P : Polynomial ℝ),
    P.natDegree < s →
    let eP : ℕ → ℂ := fun n =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))
    cubeInt (fun n => v n * eP n) = cubeInt v)) := by
  classical
  intro s H R _ _ _ hR B Q_box cubeInt cubeMod
  have hbox (u : ℤ × (Fin s → ℤ)) : u ∈ Q_box ↔ onBox H u := by
    unfold Q_box
    rw [Finset.mem_filter]
    constructor
    · exact fun h e => h.2 e (Finset.mem_univ _)
    · intro hu
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hu.bounds.1, ?_⟩,
        fun e _ => hu e⟩
      exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hu.bounds.2 i))
  constructor
  · intro v v0
    unfold cubeInt cubeMod
    rw [← Fintype.sum_prod_type']
    let S := (Finset.univ : Finset (ZMod R × (Fin s → ZMod R))).filter (onMod H)
    have hs (u : ZMod R × (Fin s → ZMod R)) : u ∈ S ↔ onMod H u := by
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    have hproj {u : ℤ × (Fin s → ℤ)} (hu : u ∈ Q_box) : onMod H (project R u) := by
      intro e
      have ha := project_corner hR ((hbox u).mp hu) e
      have hb := (hbox u).mp hu e
      omega
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ S) ?_)
    · refine Finset.sum_nbij' (project R) restore
        (fun u hu => (hs _).mpr (hproj hu))
        (fun u hu => (hbox _).mpr (restore_onBox hR ((hs _).mp hu)))
        (fun u hu => restore_project hR ((hbox _).mp hu))
        (fun u _ => project_restore u) ?_
      intro u hu
      apply Finset.prod_congr rfl
      intro e _
      have he : v0 (corner (project R u) e) = v (corner u e).toNat := by
        unfold v0
        rw [ite_eq_left (hproj hu e), ← project_corner hR ((hbox u).mp hu) e, Int.toNat_natCast]
      change (if Odd ((Finset.univ.filter (fun i : Fin s => e i)).card) then star (v (corner u e).toNat) else v (corner u e).toNat) =
        (if Odd ((Finset.univ.filter (fun i : Fin s => e i)).card) then star (v0 (corner (project R u) e)) else v0 (corner (project R u) e))
      rw [he]
    · intro u _ hu
      rw [hs] at hu
      obtain ⟨e, he⟩ := not_forall.mp hu
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      have hz : v0 (corner u e) = 0 := ite_eq_right he
      change (if Odd ((Finset.univ.filter (fun i : Fin s => e i)).card) then star (v0 (corner u e)) else v0 (corner u e)) = 0
      simp [hz]
  · intro v P hd eP
    unfold cubeInt
    apply Finset.sum_congr rfl
    intro u hu
    let a (e : Fin s → Bool) : ℂ :=
      if Odd ((Finset.univ.filter (fun i : Fin s => e i)).card) then
        star (v (corner u e).toNat) else v (corner u e).toNat
    let b (e : Fin s → Bool) : ℂ :=
      if Odd ((Finset.univ.filter (fun i : Fin s => e i)).card) then
        star (eP (corner u e).toNat) else eP (corner u e).toNat
    have hb : (∏ e ∈ B, b e) = 1 := by
      refine Eq.trans ?_ (twist s P hd u.1 u.2)
      apply Finset.prod_congr rfl
      intro e _
      have hn : (((corner u e).toNat : ℕ) : ℝ) = ((corner u e : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := ((hbox u).mp hu e).1; omega)]
      dsimp only [b, eP]
      rw [hn]
      rfl
    calc
      _ = ∏ e ∈ B, a e * b e := by
        apply Finset.prod_congr rfl
        intro e _
        dsimp only [a, b, corner]
        split_ifs <;> simp [star_mul, mul_comm]
      _ = _ := by
        rw [Finset.prod_mul_distrib, hb, mul_one]
        rfl

end ReciprocalSums.CubeCorners

set_option maxHeartbeats 500000 in
theorem Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist : (letI := Classical.propDecidable;
∀ (s H R : ℕ) [NeZero R],
  2 ≤ s → 1 ≤ H → 4 * H < R →
  let B : Finset (Fin s → Bool) := Finset.univ
  let Q_box : Finset (ℤ × (Fin s → ℤ)) :=
    (Finset.Icc 1 (H : ℤ) ×ˢ
      (Fintype.piFinset (fun _ : Fin s => Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)))).filter
      (fun nh => ∀ eps ∈ B,
        let pt : ℤ := nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)
        1 ≤ pt ∧ pt ≤ (H : ℤ))
  let cubeInt : (ℕ → ℂ) → ℂ := fun v =>
    Q_box.sum (fun nh =>
      B.prod (fun eps =>
        let pt : ℕ := (nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)).toNat
        let val : ℂ := v pt
        if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val))
  let cubeMod : (ZMod R → ℂ) → ℂ := fun w =>
    (Finset.univ : Finset (ZMod R)).sum (fun x =>
      (Finset.univ : Finset (Fin s → ZMod R)).sum (fun h =>
        B.prod (fun eps =>
          let val : ℂ := w (x + Finset.univ.sum (fun i : Fin s => if eps i then h i else 0))
          if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val)))
  (∀ v : ℕ → ℂ,
    let v0 : ZMod R → ℂ := fun x => if 1 ≤ x.val ∧ x.val ≤ H then v x.val else 0
    cubeInt v = cubeMod v0) ∧
  (∀ (v : ℕ → ℂ) (P : Polynomial ℝ),
    P.natDegree < s →
    let eP : ℕ → ℂ := fun n =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))
    cubeInt (fun n => v n * eP n) = cubeInt v)) := by
  intro s H R _ hs hH hR
  have h := core s H R hs hH hR
  dsimp only at h ⊢
  convert h using 1 <;> congr!

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
