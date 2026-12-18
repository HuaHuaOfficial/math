import ReceiverTwin
import ReceiverDigit

/-! Every dyadic fibre is computed in the actual ring, not by an
abstract cardinality hypothesis. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N} (o : Oriented A f)

theorem split_pair {M : ℕ} (l r : A →+* ZMod M) (hu : IsUnit (l o.root-r o.root)) :
    ∃ P : Split A M, P.l=l ∧ P.r=r := by
  refine ⟨⟨l,r,?_,?_⟩,rfl,rfl⟩
  · intro x y
    obtain ⟨t,ht⟩ := (hu.dvd : l o.root-r o.root ∣ x-y)
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (x-t*l o.root)
    obtain ⟨b,hb⟩ := ZMod.intCast_surjective t
    refine ⟨(a:A)+b*o.root,?_,?_⟩
    · rw [map_add,map_mul,map_intCast,map_intCast,ha,hb,sub_add_cancel]
    rw [map_add,map_mul,map_intCast,map_intCast,ha,hb]
    linear_combination ht
  · intro z h₁ h₂
    obtain ⟨a,b,rfl⟩ := o.coords z
    rw [map_add,map_mul,map_intCast,map_intCast] at h₁ h₂
    have hb : (b:ZMod M) = 0 :=
      hu.mul_left_cancel (show (l o.root-r o.root)*(b:ZMod M)=(l o.root-r o.root)*0 by
        linear_combination h₁-h₂)
    have ha : (a:ZMod M) = 0 := by simpa [hb] using h₁
    have aux (i : ℤ) (hi : (i:ZMod M) = 0) : (M:A) ∣ i := by
      have hv := (CharP.intCast_eq_zero_iff (ZMod M) M i).mp hi
      simpa using map_dvd (Int.castRingHom A) hv
    exact dvd_add (aux a ha) (dvd_mul_of_dvd_left (aux b hb) _)

theorem dyadic_pair (hd : 2 ∣ N) (e : A →+* ℤ_[2]) (n : ℕ) :
    ∃ P : Split A (2^n), P.l=(red n).comp e ∧ P.r=(red n).comp (e.comp o.twin) := by
  have hb : ¬ 2 ∣ f.b := fun h =>
    Nat.prime_two.not_dvd_one (by have := Nat.dvd_gcd h hd;rwa [f.primitive] at this)
  obtain ⟨a,ha⟩ := Nat.odd_iff.mpr (by omega : f.b%2=1)
  have hu : IsUnit (e o.root - e (o.twin o.root)) := by
    apply odd_unit
    rw [o.twin_root,map_sub,map_neg,map_natCast,ha]
    exact ⟨e o.root+a,by push_cast;ring⟩
  apply split_pair o
  simpa only [RingHom.comp_apply,map_sub] using hu.map (red n)

theorem all_vertical {M : ℕ} {I : Ideal A} (P : Split A M)
    (hi : Clean I M) (t : (ZMod M)ˣ) (z : A) :
    Stable (P.sublat I (some (t:ZMod M))) z ↔ Suborder M z := by
  rw [← P.reduce_order]
  constructor
  · intro hs
    obtain ⟨x,hx,hx'⟩ := P.pair_onto hi t 1
    have hz := ((P.mem_left _ _).mp (hs x ((P.mem_left _ _).mpr
      ⟨x.property,by rw [hx,hx',mul_one]⟩))).2
    rw [map_mul,hx,map_mul,hx',mul_one,mul_comm (t:ZMod M)] at hz
    exact t.isUnit.mul_right_cancel hz
  intro hz x hx
  obtain ⟨hm,he⟩ := (P.mem_left _ _).mp hx
  refine (P.mem_left _ _).mpr ⟨I.mul_mem_left z hm,?_⟩
  rw [map_mul,map_mul,hz,he]; ring

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.dyadic_pair
#print axioms DotsCurve.Center.Receiver.CM.all_vertical