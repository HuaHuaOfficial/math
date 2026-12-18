import ReceiverTraceCusp
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Polynomial.Bivariate

/-! RR21b. A leading-coefficient descent for every relation of degree at
most r at the unramified formal cusp; no modular equation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial
open scoped Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r : ℕ}

def spec (x : S) : k[X] →+* S := eval₂RingHom PowerSeries.C x
def pair (x y : S) : Polynomial (k[X]) →+* S := eval₂RingHom (spec x) y

@[simp] theorem spec_C (x : S) (a : k) : spec x (C a) = PowerSeries.C a :=
  eval₂_C _ _
@[simp] theorem spec_X (x : S) : spec x X = x := eval₂_X _ _
@[simp] theorem pair_C (x y : S) (a : k[X]) : pair x y (C a) = spec x a :=
  eval₂_C _ _
@[simp] theorem pair_X (x y : S) : pair x y X = y := eval₂_X _ _

theorem spec_inj {x : S} {t : ℕ} (ht : t≠0) (hx : x.order=t) :
    Function.Injective (spec x) := by
  have hzero : PowerSeries.constantCoeff x=0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.order_eq_nat.mp hx).2 0 (Nat.pos_of_ne_zero ht)
  have hpos : x≠0 := fun h =>
    (PowerSeries.order_eq_nat.mp hx).1 (by rw [h,map_zero])
  have he : PowerSeries.constantCoeff.comp (spec x)=Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,spec_X,hzero]
    change (0:k)=(X:k[X]).coeff 0
    simp
  have hz (p : k[X]) : spec x p=0 → p=0 := by
    induction p using Polynomial.recOnHorner with
    | M0 => simp
    | MC p a hp ha _ =>
      intro h
      have ht : (p+C a).coeff 0=0 := by
        change Polynomial.constantCoeff (p+C a)=0
        rw [←he,RingHom.comp_apply,h,map_zero]
      rw [coeff_add,hp,zero_add,coeff_C_zero] at ht
      exact (ha ht).elim
    | MX p _ ih =>
      intro h
      rw [map_mul,spec_X] at h
      rw [ih ((mul_eq_zero.mp h).resolve_right hpos),zero_mul]
  intro p q hp
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,hp,sub_self]))

theorem spec_j : Function.Injective (spec reducedJ) :=
  spec_inj (t:=1) (by decide) ordJ

theorem spec_col (hr : r ≠ 0) : Function.Injective (spec (col r)) :=
  spec_inj hr (ord_col hr)

theorem descend {a b : k[X]} (hr : r ≠ 0)
    (h : spec (col r) a + spec (col r) b*col (r^2)=0) :
    spec reducedJ a + spec reducedJ b*col r=0 := by
  let U := PowerSeries.expand (R:=k) r hr
  have hu : Function.Injective U := by
    intro v w hv
    apply PowerSeries.ext
    intro i
    simpa only [U,PowerSeries.coeff_expand_mul] using
      congrArg (PowerSeries.coeff (r*i)) hv
  have hc : U reducedJ=col r := by rw [col,dite_eq_left hr]
  have hv : U (col r)=col (r^2) := by
    rw [sq,col,dite_eq_left hr,col,dite_eq_left (Nat.mul_ne_zero hr hr),PowerSeries.expand_mul]
  have he : U.toRingHom.comp (spec reducedJ)=spec (col r) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,spec_X,spec_X]
    exact hc
  have ht (z : k[X]) : U (spec reducedJ z) = spec (col r) z := RingHom.congr_fun he z
  apply hu
  rw [map_add,map_mul,map_zero,ht,ht,hv,h]

theorem traced {p : Polynomial (k[X])} (hp : p≠0) (hd : p.natDegree≤r)
    (hr : r.Prime) (ho : Odd r) (hz : pair (col r) reducedJ p = 0) :
    p.natDegree=r ∧ spec reducedJ (p.coeff (r-1)) + spec reducedJ (p.coeff r)*col r=0 := by
  letI : NeZero (r:k) := ⟨(ZMod.natCast_eq_one_iff_odd.mpr ho).trans_ne one_ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C₂ r
  let ι := emb.comp (spec (col r))
  have hi : Function.Injective ι := emb_inj.comp (spec_col hr.ne_zero)
  have hn : p.map ι ≠ 0 := mt (Polynomial.map_eq_zero_iff hi).mp hp
  have hm : (p.map ι).natDegree=p.natDegree := natDegree_map_eq_of_injective hi p
  have hv (i : ℕ) : (p.map ι).eval (rot ζ i reducedJ)=0 := by
    have hk : (rot ζ i).comp (spec (col r))=ι := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      rw [RingHom.comp_apply,spec_X]
      exact (fixed hζ hr.ne_zero i).trans
        (congrArg emb (spec_X (col r)).symm)
    change p.eval₂ (spec (col r)) reducedJ=0 at hz
    rw [eval_map,←hk,←hom_eval₂,hz,map_zero]
  obtain ⟨hdeg,hco⟩ := vieta hn (hm.le.trans hd) hr ho hζ hv
  refine ⟨hm.symm.trans hdeg,descend hr.ne_zero ?_⟩
  have hh : 0 < (p.map ι).natDegree := hdeg.symm ▸ hr.pos
  rw [nextCoeff_of_natDegree_pos hh,leadingCoeff,hdeg,coeff_map,coeff_map,
    neg_mul] at hco
  apply emb_inj
  rw [map_add,map_mul,map_zero,add_eq_zero_iff_eq_neg]
  exact hco

#print axioms spec_inj
#print axioms descend
#print axioms traced
end DotsCurve.Center.Receiver.CM.QSeries.Spoke