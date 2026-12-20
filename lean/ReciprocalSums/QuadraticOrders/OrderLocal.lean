import ReciprocalSums.QuadraticOrders.OrderEmbedding
import ReciprocalSums.QuadraticOrders.OrderResidue
import ReciprocalSums.QuadraticOrders.OrderBits

/-!
# The conjugate generator contributes the missing unit squareclass
-/
noncomputable section
namespace ReciprocalSums.QuadraticOrders
open Algebra Ideal ReciprocalSums.HilbertSymbols

theorem unit_residue {u : ℤ_[2]}
    (hu : PadicInt.toZModPow 3 u=3 ∨ PadicInt.toZModPow 3 u=5) :
    ‖(u:ℚ_[2])‖=1 ∧ omg (u:ℚ_[2])=1 := by
  have hn : ‖u‖=1 := by
    by_contra ht
    have hd := (PadicInt.norm_lt_one_iff_dvd u).mp
      (lt_of_le_of_ne (PadicInt.norm_le_one _) ht)
    obtain ⟨v,hv⟩ := hd
    rw [hv,map_mul,map_natCast] at hu
    exact (by decide : ∀ x : ZMod 8, ¬ (((2:ℕ):ZMod 8)*x=3 ∨ ((2:ℕ):ZMod 8)*x=5)) _ hu
  have hr : ‖(u:ℚ_[2])‖=1 := hn
  have he : part (u:ℚ_[2])=u := PadicInt.ext (part_unit hr)
  refine ⟨hr,?_⟩
  rw [omg,digit8,he]
  rcases hu with hu|hu <;> rw [hu] <;> decide

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A] {p : ℕ} {r ω : A}

omit [IsDedekindDomain A] [CharZero A] in
theorem conj_divides {x : A} {n : ℕ} (hn : Algebra.norm ℤ x=2^n) :
    x*(((trace ℤ A x : ℤ):A)-x)=2^n := by
  have h := char_eq x
  rw [hn,Int.cast_pow,Int.cast_ofNat] at h
  linear_combination -h

omit [IsDedekindDomain A] [CharZero A] [IsQuadraticExtension ℤ A] in
theorem conjugate_omg {x : A} {n : ℕ} (hn : 3≤n) (hx : dyadic ω^n=span {x})
    (ht : (trace ℤ A x:ZMod 8)=3 ∨ (trace ℤ A x:ZMod 8)=5)
    {f : A →+* ℤ_[2]} (hf : (2:ℤ_[2])∣f ω) :
    let y := ((trace ℤ A x:ℤ):A)-x
    ‖(f y:ℚ_[2])‖=1 ∧ omg (f y:ℚ_[2])=1 := by
  have hu : PadicInt.toZModPow 3 (f x)=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,mem_span_singleton,Nat.cast_ofNat]
    exact dvd_trans (pow_dvd_pow _ hn) (image_generator hf hx).symm.dvd
  apply unit_residue
  rw [map_sub,map_intCast,map_sub,map_intCast,hu,sub_zero]
  exact ht

variable [Module.Finite ℤ A] [Fintype (ClassGroup A)]

theorem local_generator (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p)
    (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {f : A →+* ℤ_[2]} (hf : (2:ℤ_[2])∣f ω) :
    let h := Fintype.card (ClassGroup A)
    ∃ x y : A, dyadic ω^h=span {x} ∧ x*y=2^h ∧
      ‖(f y:ℚ_[2])‖=1 ∧ omg (f y:ℚ_[2])=1 := by
  obtain ⟨x,b,hx,hn,_,he,_,hb⟩ := generator hp (by omega) hr hw
  obtain ⟨hh,_,ht⟩ := norm_residue hm hp7 (class_odd hp hr hw) hb he
  exact ⟨x,_,hx,conj_divides hn,conjugate_omg hh hx ht hf⟩

end ReciprocalSums.QuadraticOrders
