import ReciprocalSums.Descent.Norms.Grid
import ReciprocalSums.Descent.Norms.Q

/-! One primitive integral relation for all complex r-neighbours
and every specialization of their true cusp identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet
open Polynomial Polynomial.Bivariate Wheel Wheel.ChartRatio UpperHalfPlane
open scoped Classical
local notation "k" => ZMod 2
variable {r : ℕ} [Fact r.Prime] {d : ℕ}

theorem integral (hr : r.Prime) (ho : Odd r) :
    ∃ b : Grid (r+1) ℤ,
      Spoke.Equation r (sheet (fun j i => (b j i : k))) ∧
      ∀ z, ok r z →
      (sheet (fun j i => (b j i:ℂ))).evalEval (chartFn (tile r none z)) (chartFn z)=0 := by
  obtain ⟨H,h0,h1,h2,h⟩ := Wheel.equation r
  let a := grid (r+1) H
  have ha : sheet a=H := sheet_grid h1 h2
  have hc : layers inverseJ (dil r) a := by
    constructor
    · rw [layer_equiv,ha]
      exact (Wheel.transfer r H).mpr (fun z hz => (h z hz.1 hz.2).1)
    rw [layer_equiv,ha]
    exact (Wheel.dual r H).mpr (fun z hz => (h z hz.1 hz.2).2)
  have he : ∃ j i, a j i≠0 := by
    by_contra! he
    apply h0
    rw [←ha]
    simp [sheet,row,he]
  obtain ⟨j,i,hji⟩ := he
  obtain ⟨b,hb,l,n,hln⟩ := Sheet.primitive hc hji
  refine ⟨b,⟨hr,ho,?_,sheet_deg _,sheet_lat _,?_,?_⟩,?_⟩
  · intro hh
    have hv := congrArg (fun a : Grid (r+1) k => a l n)
      (grid_sheet (fun j i => (b j i:k)))
    rw [hh] at hv
    apply hln
    exact hv.symm.trans (by simp [grid])
  · have hz := (layer_equiv _ _ _).mp (morph hb.2 (algebraMap ℤ k))
    rw [dil,PowerSeries.map_expand] at hz
    rw [col,dite_eq_left hr.ne_zero]
    exact hz
  · have hz := (layer_equiv _ _ _).mp (morph hb.1 (algebraMap ℤ k))
    rw [dil,PowerSeries.map_expand] at hz
    rw [col,dite_eq_left hr.ne_zero]
    exact hz
  exact (Wheel.dual r _).mp ((layer_equiv _ _ _).mp (morph hb.2 (algebraMap ℤ ℂ)))

theorem read (x y : ℂ) (a : Grid d ℂ) :
    (sheet a).evalEval x y = ∑ j, ∑ i, a j i*(x^i.val*y^j.val) := by
  simp only [sheet,row,evalEval_finsetSum,evalEval_mul,evalEval_pow,
    evalEval_C,evalEval_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,mul_assoc]

theorem specialize {B : Type} [CommRing B] (inc₂ : k →+* B)
    (hr : r.Prime) (ho : Odd r) (z : ℍ) (hz : ok r z)
    {x y : B} (hs : ∀ c : Grid (r+1) ℤ,
      (∑ j, ∑ i, (c j i : ℂ)*(chartFn (tile r none z)^i.val*chartFn z^j.val))=0 →
      ∑ j, ∑ i, (c j i : B)*(x^i.val*y^j.val)=0)
    (a : Grid d k)
    (hg : ∑ j, ∑ i, PowerSeries.C (a j i)*(col r^i.val*reducedJ^j.val) =0) :
    ∑ j, ∑ i, inc₂ (a j i)*(x^i.val*y^j.val)=0 := by
  obtain ⟨b,he,h⟩ := integral hr ho
  let F := eval₂RingHom (eval₂RingHom inc₂ x) y
  have hv : F (sheet (fun j i => (b j i:k)))=0 := by
    rw [show F=eval₂RingHom (eval₂RingHom inc₂ x) y from rfl,assemble]
    simp only [map_intCast]
    exact hs b ((read _ _ _).symm.trans (h z hz))
  rw [← assemble inc₂ x y a]
  exact he.specialize F hv (p:=sheet a) (by
    rw [Spoke.pair,Spoke.spec,assemble]
    exact hg)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet
end

/-! Work modulo the actual ideal (2) of the completed algebraic closure,
not its maximal ideal. The quotient can have nilpotents; that is why the
result is a half-unit estimate even at ramified specializations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open Tate IsUltrametricDist Wheel Wheel.ChartRatio UpperHalfPlane
open scoped Classical
local notation "k" => ZMod 2
local notation "K₂" => ℂ_[2]

def integers : Subring K₂ where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := norm_one.le
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  zero_mem' := by simp
  add_mem' {x y} hx hy := (norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := (norm_neg x).le.trans hx

def even : Ideal integers where
  carrier := {x | ‖integers.subtype x‖ ≤ 1/2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq,map_add]
    exact (norm_add_le_max _ _).trans (max_le hx hy)
  smul_mem' x y hy := by
    rw [Set.mem_ofPred_eq,smul_eq_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) x.property).trans hy

abbrev B := ↥integers ⧸ even
def red : integers →+* B := Ideal.Quotient.mk even
def n₂ : ℤ_[2] →+* integers :=
  incl.codRestrict integers (fun z => show ‖incl z‖≤1 from
    (incl_norm z).le.trans (PadicInt.norm_le_one _))

theorem red_zero (x : integers) :
    red x=0 ↔ ‖integers.subtype x‖ ≤ 1/2 := Ideal.Quotient.eq_zero_iff_mem

theorem surj : Function.Surjective (PadicInt.toZMod (p:=2)) := by
  intro a
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  exact ⟨z,map_intCast ..⟩

theorem ker : RingHom.ker (PadicInt.toZMod (p:=2)) ≤ RingHom.ker (red.comp n₂) := by
  intro z hz
  exact (red_zero _).mpr (even_norm (RingHom.mem_ker.mp hz))

def descend : k →+* B :=
  (PadicInt.toZMod (p:=2)).liftOfSurjective surj ⟨red.comp n₂,ker⟩

theorem commute (z : ℤ_[2]) : descend (PadicInt.toZMod z) = red (n₂ z) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ z

variable {r d : ℕ} [Fact r.Prime]
theorem lift_int (σ : ℂ →+* K₂) (x y : integers) (u v : ℂ)
    (hx : integers.subtype x = σ u) (hy : integers.subtype y = σ v)
    (c : Grid d ℤ) (hc : (∑ j, ∑ i, (c j i : ℂ)*(u^i.val*v^j.val))=0) :
    ∑ j, ∑ i, (c j i : B)*((red x)^i.val*(red y)^j.val)=0 := by
  have h : ∑ j, ∑ i, (c j i : integers)*(x^i.val*y^j.val)=0 := by
    apply Subtype.ext
    change integers.subtype _=integers.subtype 0
    simpa only [map_sum,map_mul,map_intCast,map_pow,map_zero,hx,hy] using congrArg σ hc
  simpa only [map_sum,map_mul,map_intCast,map_pow,map_zero] using congrArg red h

theorem half (hr : r.Prime) (ho : Odd r) (z : ℍ) (hz : ok r z)
    (σ : ℂ →+* K₂) (x y : integers)
    (hx : integers.subtype x = σ (chartFn (tile r none z)))
    (hy : integers.subtype y = σ (chartFn z))
    (a : Grid d ℤ_[2])
    (hg : ∑ j, ∑ i, reduceCoeff (a j i)*(col r^i.val*reducedJ^j.val) =0) :
    ‖∑ j, ∑ i, incl (a j i)*((integers.subtype x)^i.val*(integers.subtype y)^j.val)‖ ≤ 1/2 := by
  have h := specialize descend hr ho z hz (lift_int σ x y _ _ hx hy)
    (fun j i => PadicInt.toZMod (a j i)) hg
  have hh : red (∑ j, ∑ i, n₂ (a j i)*(x^i.val*y^j.val))=0 := by
    simpa only [map_sum,map_mul,map_pow,commute] using h
  have hi := (red_zero _).mp hh
  simp only [map_sum,map_mul,map_pow] at hi
  exact hi

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
