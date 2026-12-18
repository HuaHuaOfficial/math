import ReceiverTubeLaw
import Mathlib.Algebra.Category.Grp.Injective

/-! RR20d. Genuine convergent additive readout on the 2-integral tube.
Only the extension *outside* the tube is chosen by divisibility. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace DotsCurve.Center.Receiver.Tube
open CM.Tate Filter Topology IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {m : K₂} {P Q : Points m} {r : ℝ}

theorem neg (hr : r≤1) (hp : ball r P) : ball r (-P) := by
  cases P with
  | zero => simpa only [show (Affine.Point.zero : Points m)=0 from rfl,neg_zero] using hp
  | some x y P =>
    obtain ⟨w,C,hw⟩ := chart_of hp.1
    have h := hp.2.trans hr
    have H := reflection C h
    rw [show -(y-(x-1))-2*(x-1)=(E m).negY x y-(x-1) by rw [neg_y];ring] at H
    rw [Affine.Point.neg_some]
    have hu := of_chart ((Affine.nonsingular_neg ..).mpr P) H (by
      rw [norm_div,norm_neg,unit_lin h,div_one];exact hw)
    exact ⟨hu.1,(congrArg norm hu.2).trans_le ((norm_refl h).trans_le hp.2)⟩

def sectionAt (P : Points m) (n : ℕ) : K₂ := spot ((2^n:ℕ) • P) / (2:K₂)^n

variable (hm : ‖1-m‖≤1/4)
include hm

theorem shrink (hr : r≤1) (hp : ball r P) : ball (r/2) (P+P) := by
  obtain ⟨h,herr⟩ := sum hm hr hp hp
  refine ⟨h.1,?_⟩
  have hz := (norm_nonneg _).trans hp.2
  have hh := add_norm_le (herr.trans (div_le_div_of_nonneg_right (rr hz hr) (by norm_num)))
    (show ‖spot P+spot P‖≤r/2 by rw [←two_mul];exact small2 hp.2)
  rwa [sub_add_cancel] at hh

theorem at_radius (hr : r≤1) (hp : ball r P) (n : ℕ) :
    ball (r*(1/2:ℝ)^n) ((2^n:ℕ) • P) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one,one_smul] using hp
  | succ n ih =>
    rw [pow_succ' (2:ℕ),mul_smul,two_smul,pow_succ,←mul_assoc,←div_eq_mul_one_div]
    exact shrink hm (mul_le_one₀ hr (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))) ih

theorem at_level (hp : ball 1 P) (n : ℕ) :
    ball ((1/2:ℝ)^n) ((2^n:ℕ) • P) := by
  simpa only [one_mul] using at_radius hm le_rfl hp n

theorem add_err (hp : ball 1 P) (hq : ball 1 Q) (n : ℕ) :
    ‖sectionAt (P+Q) n-(sectionAt P n+sectionAt Q n)‖ ≤ (1/2:ℝ)^n/2 := by
  have hi := (sum hm (pow_le_one₀ (by norm_num) (by norm_num)) (at_level hm hp n)
    (at_level hm hq n)).2
  rw [sectionAt,sectionAt,sectionAt,smul_add,←add_div,←sub_div,norm_div,norm_pow,two_norm]
  exact (div_le_iff₀ (by positivity : 0<(1/2:ℝ)^n)).mpr (hi.trans (by nlinarith))

theorem increment_radius (hr : r≤1) (hp : ball r P) (n : ℕ) :
    ‖sectionAt P (n+1)-sectionAt P n‖ ≤ r^2*(1/2:ℝ)^n := by
  have hi := at_radius hm hr hp n
  have h := (sum hm (mul_le_one₀ hr (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))) hi hi).2
  have h₂ : (2:K₂)^n ≠ 0 := pow_ne_zero _ two_ne_zero
  have he : sectionAt P (n+1)-sectionAt P n =
      (spot ((2^n:ℕ) • P + (2^n:ℕ) • P) -
        (spot ((2^n:ℕ) • P)+spot ((2^n:ℕ) • P)))/((2:K₂)^n*2) := by
    rw [sectionAt,sectionAt,pow_succ' (2:ℕ),mul_smul,two_smul,pow_succ]
    field_simp
    <;> ring
  rw [he,norm_div,norm_mul,norm_pow,two_norm]
  exact (div_le_iff₀ (by positivity : 0<(1/2:ℝ)^n*(1/2))).mpr
    (h.trans (le_of_eq (by ring)))

theorem increment (hp : ball 1 P) (n : ℕ) :
    ‖sectionAt P (n+1)-sectionAt P n‖ ≤ (1/2:ℝ)^n := by
  simpa only [one_pow,one_mul] using increment_radius hm le_rfl hp n

theorem converges (hp : ball 1 P) : ∃ z, Tendsto (sectionAt P) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_dist_le_of_summable (fun n => (1/2:ℝ)^n) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [dist_comm,dist_eq_norm]
  exact increment hm hp n

def bounded (hm : ‖1-m‖≤1/4) : AddSubgroup (Points m) where
  carrier := {P | ball 1 P}
  zero_mem' := zero_in zero_le_one
  add_mem' hp hq := (sum hm le_rfl hp hq).1
  neg_mem' hp := neg le_rfl hp

def limit (hm : ‖1-m‖≤1/4) (P : bounded hm) : K₂ :=
  (converges hm (P:=P.val) P.property).choose

theorem actual (P : bounded hm) :
    Tendsto (sectionAt P.val) atTop (𝓝 (limit hm P)) :=
  (converges hm (P:=P.val) P.property).choose_spec

theorem linear (P : bounded hm) :
    ‖limit hm P-spot P.val‖ ≤ ‖spot P.val‖^2 := by
  have hP : ball 1 P.val := P.property
  have hp : ball ‖spot P.val‖ P.val := ⟨hP.1,le_rfl⟩
  have h (n : ℕ) : ‖sectionAt P.val n-spot P.val‖ ≤ ‖spot P.val‖^2 := by
    induction n with
    | zero =>
      rw [sectionAt,pow_zero,pow_zero,one_smul,div_one,sub_self,norm_zero]
      positivity
    | succ n ih =>
      have hg := add_norm_le ((increment_radius hm hP.2 hp n).trans
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))) ih
      rwa [sub_add_sub_cancel] at hg
  exact le_of_tendsto ((actual hm P).sub_const (spot P.val)).norm
    (Eventually.of_forall h)

def read (hm : ‖1-m‖≤1/4) : bounded hm →+ K₂ :=
  AddMonoidHom.mk' (limit hm) (by
    intro P Q
    have h : Tendsto (fun n => sectionAt (P.val+Q.val) n -
        (sectionAt P.val n+sectionAt Q.val n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun n => norm_nonneg _) (add_err hm (P:=P.val) (Q:=Q.val)
          P.property Q.property) ?_)
      simpa only [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
          (by norm_num)).div_const 2
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((actual hm (P+Q)).sub ((actual hm P).add (actual hm Q))) h))

/-- Restriction is the explicit doubling limit; no continuity statement
or choice of an analytic branch elsewhere is needed or asserted. -/
theorem extend :
    ∃ L : Points m →+ K₂, ∀ P : Points m, ball 1 P →
      Tendsto (sectionAt P) atTop (𝓝 (L P)) ∧
      ‖L P-spot P‖ ≤ ‖spot P‖^2 := by
  let i : bounded hm →ₗ[ℤ] Points m := (bounded hm).subtype.toIntLinearMap
  have hinj : Function.Injective i := by intro x y he; exact Subtype.ext he
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible K₂).injective.out i hinj
    (read hm).toIntLinearMap
  refine ⟨L.toAddMonoidHom,?_⟩
  intro P hp
  let u : bounded hm := ⟨P,hp⟩
  have he : L.toAddMonoidHom P = limit hm u := hL u
  rw [he]
  exact ⟨actual hm u,linear hm u⟩

#print axioms at_level
#print axioms add_err
#print axioms increment
#print axioms converges
#print axioms linear
#print axioms read
#print axioms extend
end DotsCurve.Center.Receiver.Tube