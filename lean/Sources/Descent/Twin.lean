import ReceiverEis
import ReceiverUnits

/-! Both orientations of each prime of the tame level are genuine
residue maps of the same order.  Complex conjugation on the order
transports one to the other. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
variable {A : Type} [CommRing A] {p q N : ℕ} {f : Form p N}

namespace Oriented
variable (o : Oriented A f)
theorem ext {B : Type} [CommRing B] (g h : A →+* B) (hw : g o.root = h o.root) :
    g = h := by
  ext z
  obtain ⟨a,b,rfl⟩ := o.coords z
  rw [map_add,map_add,map_mul,map_mul,map_intCast,map_intCast,map_intCast,map_intCast,hw]

theorem quadratic :
    o.root^2 + f.b*o.root + N*(f.c:A)=0 := by
  apply o.inj
  simp only [map_add,map_mul,map_pow,map_natCast,map_zero,o.at_root]
  exact f.quadratic

theorem twin_exists :
    ∃ τ : A →+* A, τ o.root = -(f.b:A) - o.root := by
  apply o.eval
  linear_combination o.quadratic

def twin : A →+* A := o.twin_exists.choose
@[simp] theorem twin_root : o.twin o.root = -(f.b:A) - o.root :=
  o.twin_exists.choose_spec

@[simp] theorem twin_twin (a : A) : o.twin (o.twin a) = a := by
  have he : o.twin.comp o.twin = RingHom.id A :=
    o.ext _ _ (by simp)
  exact DFunLike.congr_fun he a

theorem interchange [Fact q.Prime] (P : Split A q) :
    P.l.comp o.twin = P.r ∧ P.r.comp o.twin = P.l := by
  have hne : P.l o.root ≠ P.r o.root := by
    intro he
    obtain ⟨x,hx,hx'⟩ := P.onto 1 0
    exact one_ne_zero (hx.symm.trans ((DFunLike.congr_fun (o.ext _ _ he) x).trans hx'))
  have h₁ := congrArg P.l o.quadratic
  have h₂ := congrArg P.r o.quadratic
  simp only [map_add,map_mul,map_pow,map_natCast,map_zero] at h₁ h₂
  have hs : P.l o.root + P.r o.root + f.b=0 := by
    apply (mul_eq_zero.mp (show (P.l o.root-P.r o.root)*(P.l o.root+P.r o.root+f.b)=0 by
      linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr hne)
  constructor <;> apply o.ext <;>
    rw [RingHom.comp_apply,twin_root,map_sub,map_neg,map_natCast] <;>
    linear_combination -hs

theorem split_level [Fact q.Prime] (π : A →+* ZMod N)
    (hπ : π o.root=0) (hd : q ∣ N) :
    ∃ P : Split A q, P.l = (ZMod.castHom hd (ZMod q)).comp π := by
  have hN : (N:ZMod q)=0 := (CharP.cast_eq_zero_iff _ q _).mpr hd
  have hb : (f.b:ZMod q) ≠ 0 := fun h =>
    (Fact.out : q.Prime).not_dvd_one (by
      have := Nat.dvd_gcd ((CharP.cast_eq_zero_iff _ q _).mp h) hd
      rwa [f.primitive] at this)
  obtain ⟨P,hl,_⟩ := paired o (Ne.symm (neg_ne_zero.mpr hb))
    (by simp [hN]) (by rw [hN];ring)
  exact ⟨P,o.ext _ _ (by rw [hl,RingHom.comp_apply,hπ,map_zero])⟩

end Oriented

open NumberField
theorem Realized.root_zero {L : Type} [Field L] [NumberField L] [Fact q.Prime]
    (X : Realized L p N q) : X.πN X.o.root = 0 :=
  (X.ker _).mpr ⟨(0,1),by simp [X.o.at_root]⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Oriented.interchange
#print axioms DotsCurve.Center.Receiver.CM.Oriented.split_level
#print axioms DotsCurve.Center.Receiver.CM.Realized.root_zero