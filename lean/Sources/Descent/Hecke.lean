import ReceiverPairs
import ReceiverFullOrder

/-! Hecke's split-prime relation for the actual level-pair cycles.
The operator sums over all sublattices of cyclic quotient of size q.
Equality holds for *every* evaluation of the complex homothety classes,
before applying a modular parametrization or a Kummer map. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
variable {p N q : ℕ} {f : Form p N}
variable (πN : A →+* ZMod N) (o : Oriented A f) (R : Reps A N q)
variable (e : Split A q) [hq : Fact q.Prime]

def base (c : ClassGroup A) := point πN o (R.rep c).val.toAddSubgroup

theorem horizontal_left (h : q.Coprime N) (c : ClassGroup A) :
    point πN o (e.sublat (R.rep c).val (some 0)) = base πN o R (e.left c) := by
  rw [(e.horizontal (R.hq c)).1]
  refine point_eq πN o (I := R.rep c * Split.ideal e.l)
    ((R.hN c).mul_left (prime_clean e.l h)) (R.hN (e.left c)) ?_
  rw [map_mul,R.at_class,R.at_class];rfl

theorem horizontal_right (h : q.Coprime N) (c : ClassGroup A) :
    point πN o (e.sublat (R.rep c).val none) = base πN o R (e.right c) := by
  rw [(e.horizontal (R.hq c)).2]
  refine point_eq πN o (I := R.rep c * Split.ideal e.r)
    ((R.hN c).mul_left (prime_clean e.r h)) (R.hN (e.right c)) ?_
  rw [map_mul,R.at_class,R.at_class];rfl

variable {B : Type*} [AddCommGroup B] (v : PairClass → B)

def hecke (I : Ideal A) (h : Clean I q) : B :=
  letI := Fintype.ofEquiv _ (e.lines h)
  ∑ H : Split.Neighbour I q, v (point πN o (ambient I H.val))

theorem hecke_sum (I : Ideal A) (h : Clean I q) :
    hecke πN o e v I h = ∑ d, v (point πN o (e.sublat I d)) := by
  letI := Fintype.ofEquiv _ (e.lines h)
  exact ((e.lines h).sum_comp (fun H => v (point πN o (ambient I H.val)))).symm

def descend (c : ClassGroup A) : B :=
  ∑ t : {x : ZMod q // x ≠ 0}, v (point πN o (e.sublat (R.rep c).val (some t.val)))

theorem split_formula (h : q.Coprime N) (c : ClassGroup A) :
    hecke πN o e v (R.rep c).val (R.hq c) =
      v (base πN o R (e.right c)) + (v (base πN o R (e.left c)) + descend πN o R e v c) := by
  rw [hecke_sum,Fintype.sum_option,horizontal_right πN o R e h,
    Fintype.sum_eq_add_sum_subtype_ne _ (0:ZMod q),horizontal_left πN o R e h]
  rfl

variable [Fintype (ClassGroup A)]

def oldTrace : B := ∑ c, v (base πN o R c)

def newTrace : B := ∑ c, descend πN o R e v c

theorem orbit_formula (h : q.Coprime N) :
    (∑ c, hecke πN o e v (R.rep c).val (R.hq c)) =
      2 • oldTrace πN o R v + newTrace πN o R e v := by
  simp_rw [split_formula πN o R e v h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← add_assoc]
  rw [e.right.sum_comp (fun c => v (base πN o R c)),
      e.left.sum_comp (fun c => v (base πN o R c)),two_nsmul]
  rfl

theorem eigen_formula (h : q.Coprime N) (a : ℤ)
    (he : ∀ c, hecke πN o e v (R.rep c).val (R.hq c) = a • v (base πN o R c)) :
    newTrace πN o R e v = (a-2) • oldTrace πN o R v := by
  have hh := orbit_formula πN o R e v h
  simp_rw [he] at hh
  rw [← Finset.smul_sum] at hh
  rw [sub_smul,show (2:ℤ) • oldTrace πN o R v = (2:ℕ) • oldTrace πN o R v by
    rw [two_zsmul,two_nsmul]]
  change a • oldTrace πN o R v = _ at hh
  rw [hh,add_sub_cancel_left]

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.horizontal_left
#print axioms DotsCurve.Center.Receiver.CM.horizontal_right
#print axioms DotsCurve.Center.Receiver.CM.split_formula
#print axioms DotsCurve.Center.Receiver.CM.orbit_formula
#print axioms DotsCurve.Center.Receiver.CM.eigen_formula