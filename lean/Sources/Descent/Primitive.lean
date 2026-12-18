import ReceiverDyadicOrbit
import ReceiverPeriods

/-! Coordinates on actual vertical lattices for the two-neighbour
distribution.  No ideal class is replaced by a free abstract orbit. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])

def diff (u : ℤ_[2]) (x : A) := e x - u*e (o.twin x)

def H (I : Ideal A) (m : ℕ) (u : ℤ_[2]) : AddSubgroup A where
  carrier := {x | x ∈ I ∧ (2:ℤ_[2])^m ∣ diff o e u x}
  zero_mem' := ⟨I.zero_mem,by simp [diff]⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨I.add_mem hx hy,?_⟩
    rw [show diff o e u (x+y) = diff o e u x + diff o e u y by
      simp only [diff,map_add];ring];exact dvd_add hx' hy'
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨I.neg_mem hx,?_⟩
    rw [show diff o e u (-x) = -diff o e u x by
      simp only [diff,map_neg];ring];exact dvd_neg.mpr hx'

theorem linked (D : Fibre e o n) (I : Ideal A) (u : ℤ_[2]ˣ) :
    H o e I (n+2) u = D.orbit I (redU (n+2) u) := by
  ext x
  rw [Fibre.orbit,D.mem_left,D.left_eq,D.right_eq]
  change (_ ∧ (2:ℤ_[2])^(n+2) ∣ _) ↔ _
  rw [← red_zero,diff,map_sub,map_mul,sub_eq_zero]
  rfl

def Coordinates (I : Ideal A) (c : ℤ) (Y : A) :=
  ∀ x : A, x∈I ↔ ∃ r s : ℤ, x = r * (-(c:A)) + s*Y

theorem coordinates [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    (I : (Ideal A)⁰) :
    ∃ c : ℤ, ∃ Y : A, 0<c ∧ 0<(o.i Y).im ∧ Coordinates I.val c Y := by
  obtain ⟨a,b,c,hb,hc,h⟩ := periods o I
  refine ⟨c,a+b*o.root,hc,?_,fun x => ?_⟩
  · have hb' : 0<(b:ℝ) := by exact_mod_cast hb
    simpa [o.at_root] using mul_pos hb' f.w_im
  rw [h]
  constructor
  · rintro ⟨r,s,rfl⟩; refine ⟨-s,r,?_⟩; push_cast; ring
  · rintro ⟨r,s,rfl⟩; refine ⟨s,-r,?_⟩; push_cast; ring

theorem diff_pair (u : ℤ_[2]) (x y : A) (r s : ℤ) :
    diff o e u (r*x+s*y) = r*diff o e u x+s*diff o e u y := by
  simp only [diff,map_add,map_mul,map_intCast]
  ring

theorem red_one {x : ℤ_[2]} (hx : IsUnit x) : red 1 x = 1 := by
  have h := (even_iff _).mp (unit_odd hx)
  rwa [map_sub,map_one,sub_eq_zero] at h

theorem split_one (hd : 2∣N) {I : Ideal A} (hi : Clean I 2)
    (u : ℤ_[2]) (hu : IsUnit u) (a b : ZMod 2) :
    ∃ x ∈ I, red 1 (diff o e u x) = a ∧ red 1 (e (o.twin x)) = b := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd e 1
  obtain ⟨x,hx,hx'⟩ := P.pair_onto hi (a+b) b
  rw [hl,RingHom.comp_apply] at hx
  rw [hr,RingHom.comp_apply,RingHom.comp_apply] at hx'
  exact ⟨x,x.property,by rw [diff,map_sub,map_mul,red_one hu,hx,hx',one_mul,add_sub_cancel_right],hx'⟩

theorem diff_X (c : ℤ) {u : ℤ_[2]} (hu : IsUnit u) :
    red 1 (diff o e u (-(c:A))) = 0 := by
  simp only [diff,map_neg,map_intCast,map_sub,map_mul,red_one hu,one_mul,sub_self]

theorem diff_Y (hd : 2∣N) {I : Ideal A} (hi : Clean I 2)
    {c : ℤ} {Y : A} (h : Coordinates I c Y) {u : ℤ_[2]} (hu : IsUnit u) :
    IsUnit (diff o e u Y) := by
  obtain ⟨x,hx,hx',_⟩ := split_one o e hd hi u hu 1 0
  obtain ⟨r,s,rfl⟩ := (h x).mp hx
  rw [diff_pair,map_add,map_mul,map_mul,diff_X o e c hu,mul_zero,zero_add] at hx'
  apply odd_unit
  rw [even_iff,map_sub,map_one,sub_eq_zero]
  exact (by decide : ∀ a b : ZMod 2, a*b=1 → b=1) _ _ hx'

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.linked
#print axioms DotsCurve.Center.Receiver.CM.Tate.coordinates
#print axioms DotsCurve.Center.Receiver.CM.Tate.diff_Y