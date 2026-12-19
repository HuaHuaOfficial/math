import ReciprocalSums.Descent.Orientation

/-! The same dyadic prime is used on the finite level and at the
integral logarithm. The unit comes from the conjugate generator. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.QuadraticOrders Algebra NumberField Ideal
open scoped Classical nonZeroDivisors

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {p N : ℕ}

def Dyadic.prime (ω : A) : (Ideal A)⁰ :=
  ⟨dyadic ω,mem_nonZeroDivisors_of_ne_zero (by
    intro he
    have h := dyadic_two ω
    rw [he] at h
    exact (by norm_num : (2:A) ≠ 0) h)⟩

structure DyadicAt (p : ℕ) (π : A →+* ZMod N) where
  r : A
  ω : A
  root : r^2= -(p:A)
  half : 2*ω=1+r
  e : A →+* ℤ_[2]
  faithful : Function.Injective e
  even : (2:ℤ_[2]) ∣ e ω
  level : ∀ n : ℕ, ∀ hn : 2^n ∣ N, dyadic ω^n =
    RingHom.ker ((ZMod.castHom hn (ZMod (2^n))).comp π)
  place : ∀ n : ℕ, dyadic ω^n = RingHom.ker ((PadicInt.toZModPow n).comp e)
  α : A
  y : A
  principal : dyadic ω^Fintype.card (ClassGroup A) = span {α}
  dual : dyadic (1-ω)^Fintype.card (ClassGroup A) = span {y}
  norm : α*y = 2^Fintype.card (ClassGroup A)
  L : ℤ_[2]
  log : Dyadic.Log48 ((e y)^12) L
  unit : IsUnit L

theorem realize_two [hp : Fact p.Prime] (hm : p%16=7) (hp7 : 7<p)
    {r w : A} (hr : r^2= -(p:A)) (hw : 2*w=1+r)
    (π : A →+* ZMod N) (hd : 2 ∣ N) : Nonempty (DyadicAt p π) := by
  obtain ⟨r,ω,hr,hw,h⟩ := oriented_two hr hw ((ZMod.castHom hd (ZMod 2)).comp π)
  have h₈ : p%8=7 := by omega
  have hn := (dyadic_norm hp.out h₈ hr hw).1
  obtain ⟨e,hi,he⟩ := even_embedding hp.out h₈ hr hw
  obtain ⟨x,y,hx,hy,hu,ho⟩ := local_generator hp.out hm hp7 hr hw he
  obtain ⟨L,hL,hunit⟩ := Dyadic.unit_log48 hu ho
  refine ⟨⟨r,ω,hr,hw,e,hi,he,?_,?_,x,y,hx,conj_power
    (omega_even h₈ hr hw) (by norm_num) hx hy,hy,L,hL,hunit⟩⟩
  · intro n h'
    apply dyadic_kernel hn
    have ha := even_projection π hd (ω:=ω) h
    simpa only [RingHom.comp_apply,map_ofNat] using
      map_dvd (ZMod.castHom h' (ZMod (2^n))) ha
  · intro n
    apply dyadic_kernel hn
    simpa only [RingHom.comp_apply,map_ofNat] using map_dvd (PadicInt.toZModPow n) he

end ReciprocalSums.EllipticCurves.Center.Receiver.CM
