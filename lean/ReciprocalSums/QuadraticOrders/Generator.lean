import ReciprocalSums.QuadraticOrders.OrderGenerator

/-! The class-number power of a degree-one ideal has a generator
    whose norm is precisely r^h (no sign ambiguity). -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.QuadraticOrders
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {r n d : ℕ} [hp : Fact r.Prime] {δ ω x : A} {f : A →+* ZMod r}

omit [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] in
theorem norm_kernel [Module.Free ℤ A] (f : A →+* ZMod r) :
    absNorm (RingHom.ker f)=r := by
  rw [absNorm_apply]
  change Nat.card (A ⧸ RingHom.ker f)=r
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective f)).toEquiv,Nat.card_eq_fintype_card,ZMod.card]

theorem generator_norm (hd : d.Prime) (hδ : δ^2= -(d:A))
    (hx : (RingHom.ker f)^n=span {x}) : Algebra.norm ℤ x=(r:ℤ)^n := by
  have he := congrArg absNorm hx
  rw [map_pow,norm_kernel,absNorm_span_singleton] at he
  rw [←Int.natAbs_of_nonneg (norm_nonneg hd hδ x),←he,Nat.cast_pow]

theorem powered_place [Fintype (ClassGroup A)] (hd : d.Prime) (hδ : δ^2= -(d:A))
    (hw : 2*ω=1+δ) (f : A →+* ZMod r) :
    let h := Fintype.card (ClassGroup A)
    Odd h ∧ ∃ x : A, (RingHom.ker f)^h=span {x} ∧ Algebra.norm ℤ x=(r:ℤ)^h := by
  have ht : RingHom.ker f≠0 := by
    intro he
    have hr : (r:A) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
    rw [he] at hr
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (r:A)≠0) hr
  obtain ⟨x,hx⟩ := power_generator ht
  exact ⟨class_odd hd hδ hw,x,hx,generator_norm hd hδ hx⟩

end ReciprocalSums.Primary
