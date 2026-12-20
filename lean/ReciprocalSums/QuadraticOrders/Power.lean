import ReciprocalSums.QuadraticOrders.Generator
import ReciprocalSums.QuadraticOrders.Coordinates
import ReciprocalSums.QuadraticOrders.Sign
import ReciprocalSums.QuadraticOrders.Symbols
import ReciprocalSums.QuadraticOrders.OrderResidue

/-! The common residue data produces an ideal generator, primary at
    both dyadic places, with nonsquare conjugate at its own place. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.TameSymbols ReciprocalSums.QuadraticOrders
variable {d r n : ℕ} [Fact r.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {δ ω α : A} {f : A →+* ZMod r} {a b : ℤ}

theorem primary_power (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hw : 2*ω=1+δ) (hr : r%8=1)
    (hn : Odd n) (ha : Algebra.norm ℤ α=2^n)
    (ha' : 2*α=(a:A)+(b:A)*δ) (he : a^2+(d:ℤ)*b^2=2^(n+2))
    (hao : ¬(2:ℤ)∣a) (hbo : ¬(2:ℤ)∣b)
    (hs : ¬IsSquare (f δ)) (ht : IsSquare (f α))
    {x : A} (hx : (RingHom.ker f)^n=span {x}) :
    ∃ y : A, (RingHom.ker f)^n=span {y} ∧ Algebra.norm ℤ y=(r:ℤ)^n ∧
      (8:A)∣y-1 ∧ ¬IsSquare (f (bar A y)) := by
  have hxN := generator_norm hd hδ hx
  obtain ⟨B,C,hπ,hN⟩ := coordinates_integral hd hm hδ hr hxN
  have hz := ReciprocalSums.Primary.image_generator hn hx
  have hbar := conjugate_eq hd hδ hπ hz
  have hC : (C:ZMod r)≠0 := by
    intro h
    apply conjugate_nonzero hd hδ hr hs hx
    rw [hbar,h,mul_zero,zero_mul]
  have hcs := coefficient_square hr hn hN
  have hns := nonsquare_conjugate hr hs hcs hC hbar
  have hD := residue_det hπ hz ha'
  have hDu := hD.trans_ne
    (mul_ne_zero (mul_ne_zero (nonzero_two hr) hC) (residue_unit hr ha))
  have hDs : IsSquare ((a*C-b*B:ℤ):ZMod r) := by
    rw [hD]
    exact ((two_square hr).mul hcs).mul ht
  obtain ⟨hB2,hC4⟩ := odd_pair hm hr hN
  have hd8 := det_mod_eight hr hn hN he (det_odd hbo hB2 hC4) hDu hDs
  have hb8 := (norm_residue hm hd7 hn hbo he).2.1
  rcases primary_sign hw hπ hC4 (choose_sign hao hb8 hC4 hd8) with hy|hy
  · exact ⟨x,hx,hxN,hy,hns⟩
  have hx' : RingHom.ker f ^ n=span {-x} := by rw [span_singleton_neg,hx]
  refine ⟨-x,hx',generator_norm hd hδ hx',hy,?_⟩
  rw [map_neg,map_neg]
  intro h
  exact hns (by simpa using neg_square hr h)

end ReciprocalSums.Primary
