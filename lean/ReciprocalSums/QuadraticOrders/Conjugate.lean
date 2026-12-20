import ReciprocalSums.TameSymbols.Conjugation

/-! Separate the two prime ideals via the ramified generator.
    This gives primitivity at r without factoring the coordinates. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.TameSymbols ReciprocalSums.QuadraticOrders
variable {r n d : ℕ} [hp : Fact r.Prime]
    {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {δ x : A} {f : A →+* ZMod r}

theorem nonzero_two (hr : r%8=1) : (2:ZMod r) ≠ 0 := by
  have ht : ¬ r∣2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr (by omega)
  simpa using (ZMod.natCast_eq_zero_iff 2 r).not.mpr ht

omit [IsDomain A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A] in
theorem image_generator (hn : Odd n) (hx : (RingHom.ker f)^n=span {x}) : f x=0 := by
  apply RingHom.mem_ker.mp
  apply Ideal.pow_le_self (show n≠0 by obtain ⟨k,hk⟩ := hn;omega)
  rw [hx]
  exact mem_span_singleton_self _

theorem conjugate_nonzero (hd : d.Prime) (hδ : δ^2= -(d:A))
    (hr : r%8=1) (hs : ¬IsSquare (f δ))
    (hx : (RingHom.ker f)^n=span {x}) : f (bar A x)≠0 := by
  intro h
  let z := δ-((f δ).val:A)
  have hz : z ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,show z=δ-((f δ).val:A) by rfl,map_sub,map_natCast,
      ZMod.natCast_zmod_val,sub_self]
  have hh : z^n ∈ span {x} := hx ▸ Ideal.pow_mem_pow hz n
  obtain ⟨u,hu⟩ := mem_span_singleton.mp hh
  have e := congrArg (f.comp (bar A)) hu
  rw [map_pow,map_mul,RingHom.comp_apply,RingHom.comp_apply,h,zero_mul] at e
  have eq := eq_zero_of_pow_eq_zero e
  change f (bar A (δ-((f δ).val:A)))=0 at eq
  rw [map_sub,bar_root hd hδ,map_natCast,map_sub,map_neg,map_natCast,
    ZMod.natCast_zmod_val] at eq
  have he : f δ=0 := (mul_eq_zero.mp (show (2:ZMod r)*f δ=0 by
    linear_combination -eq)).resolve_left (nonzero_two hr)
  exact hs (by rw [he];exact ⟨0,by ring⟩)

end ReciprocalSums.Primary
