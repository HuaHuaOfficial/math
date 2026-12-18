import ReceiverMarkedLevel
import ReceiverProduct

/-! A single normalized basis for a disk center, its pure conductor-two
lift, and the two genuine horizontal quotients. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])
variable {I : Ideal A} {c : ℤ} {Y : A}

def normalized (I : Ideal A) (c : ℤ) (Y : A) : Prop :=
  Coordinates I c Y ∧ 0<c ∧ 0<(o.i Y).im ∧
  red 1 (e c) = 1 ∧ red 1 (e Y) = 0 ∧ red 1 (e (o.twin Y)) = 1

theorem normalize [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) :
    ∃ c Y, normalized o e J.val c Y := by
  obtain ⟨c,Y,hc,hw,h⟩ := coordinates o J
  have h0 : (2:ℤ_[2])^1 ∣ diff o e 1 (-(c:A)+(0:ℤ)*Y) := by
    rw [← red_zero,Int.cast_zero,zero_mul,add_zero];exact diff_X o e c isUnit_one
  have hx := coe_Y o e hd hi h isUnit_one le_rfl h0
  have hxc : red 1 (e c) = 1 := by
    simpa using (show red 1 (e (o.twin (-(c:A)+(0:ℤ)*Y))) = -1 from
      hx.trans (by decide))
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective (red 1 (e Y))
  have h' : Coordinates J.val c (Y-j*c) := by
    intro x
    rw [h]
    constructor
    · rintro ⟨r,s,rfl⟩; refine ⟨r-s*j,s,?_⟩;push_cast;ring
    rintro ⟨r,s,rfl⟩; refine ⟨r+s*j,s,?_⟩;push_cast;ring
  have he : red 1 (e (Y-j*c))=0 := by
    rw [map_sub,map_sub,map_mul,map_mul,hxc,mul_one,map_intCast,map_intCast,hj,sub_self]
  refine ⟨c,Y-j*c,h',hc,by simpa using hw,hxc,he,?_⟩
  have hu := red_one (diff_Y o e hd hi h' isUnit_one)
  rw [diff,one_mul,map_sub,he,zero_sub,neg_eq_iff_eq_neg] at hu
  exact hu.trans (by decide)

theorem first_basis (hd : 2∣N) (hi : Clean I 2) (h : normalized o e I c Y)
    (x : A) :
    x ∈ H o e I 1 1 ↔ ∃ r s : ℤ, x = r*(2*Y)+s*c := by
  have h0 : (2:ℤ_[2])^1 ∣ diff o e 1 (-(c:A)+(0:ℤ)*Y) := by
    rw [← red_zero,Int.cast_zero,zero_mul,add_zero];exact diff_X o e c isUnit_one
  rw [lattice_basis o e h.1 (diff_Y o e hd hi h.1 isUnit_one) h0]
  constructor
  · rintro ⟨r,s,rfl⟩;refine ⟨s,-r,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩;refine ⟨-s,r,?_⟩;push_cast;ring

theorem axis_basis (h : Coordinates I c Y) (hi : Clean I 2)
    (π : A →+* ZMod 2) (hπ : π c = 1) (hY : π Y = 0) (x : A) :
    x ∈ I * RingHom.ker π ↔ ∃ r s : ℤ, x = r*Y+s*(2*c) := by
  rw [hi.ker_inf π]
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨r,s,rfl⟩ := (h x).mp hx
    change π (r*(-(c:A))+s*Y) = 0 at hx'
    rw [map_add,map_mul,map_mul,map_neg,hπ,hY,mul_zero,add_zero,
      mul_neg,mul_one,neg_eq_zero,map_intCast,CharP.intCast_eq_zero_iff _ 2] at hx'
    obtain ⟨a,rfl⟩ := hx'
    refine ⟨s,-a,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩
  refine ⟨(h _).mpr ⟨-2*s,r,?_⟩,?_⟩
  · push_cast;ring
  change π (r*Y+s*(2*c)) = 0
  rw [map_add,map_mul,map_mul,map_mul,hπ,hY,map_ofNat,
    show (2:ZMod 2)=0 by decide,mul_zero,zero_mul,mul_zero,zero_add]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.normalize
#print axioms DotsCurve.Center.Receiver.CM.Tate.axis_basis