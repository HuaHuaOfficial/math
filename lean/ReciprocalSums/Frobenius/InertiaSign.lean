import ReciprocalSums.Frobenius.FrobAbsolute

/-! A square root of a rational prime can be negated. On the quadratic
    integer ring the two actions agree modulo every prime above p. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise
variable {p : ℕ} {r : ZI}

theorem square_divisor (hp : p.Prime) {a b : ℤ} (he : a^2=b*(p:ℤ)) : (p:ℤ) ∣ b := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  obtain ⟨t,ht⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he];exact dvd_mul_left _ _)
  refine ⟨t^2,?_⟩
  apply mul_right_cancel₀ hpr.ne_zero
  rw [← he,ht]
  ring

theorem int_of_fixed (x : ZI) (h : ∀ g : GI, g • x=x) : ∃ a : ℤ, (a:ZI)=x := by
  obtain ⟨a,ha⟩ := integer_invariant.isInvariant x h
  exact ⟨a,by simpa using ha⟩

theorem i_pow (g : GI) (x : ZI) (n : ℕ) : g • x^n=(g • x)^n :=
  map_pow (MulSemiringAction.toRingHom GI ZI g) x n

theorem i_nat (g : GI) (n : ℕ) : g • (n:ZI)=(n:ZI) :=
  map_natCast (MulSemiringAction.toRingHom GI ZI g) n

theorem i_mul (g : GI) (x y : ZI) : g • (x*y)=(g • x)*(g • y) :=
  map_mul (MulSemiringAction.toRingHom GI ZI g) x y

theorem root_sign (hr : r^2=(p:ZI)) (g : GI) : g • r=r ∨ g • r= -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← i_pow,hr,i_nat]

theorem root_flip (hp : p.Prime) (hr : r^2=(p:ZI)) : ∃ g : GI, g • r= -r := by
  by_contra! hn
  obtain ⟨a,ha⟩ := int_of_fixed r (fun g => (root_sign hr g).resolve_right (hn g))
  have he : a^2=(1:ℤ)*p := by
    rw [← ha] at hr
    rw [one_mul]
    exact_mod_cast hr
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (square_divisor hp he)

theorem coset_value {x : ZI} (hx : ∀ h : stabilizer GI r, h.val • x=x)
    (g h : GI) (he : g • r=h • r) : g • x=h • x := by
  have hf : h⁻¹*g ∈ stabilizer GI r := by rw [mem_stabilizer_iff,mul_smul,he,inv_smul_smul]
  have e := hx ⟨_,hf⟩
  change (h⁻¹*g) • x=x at e
  have hh := congrArg (fun t : ZI => h • t) e
  change h • ((h⁻¹*g) • x)=h • x at hh
  rwa [← mul_smul,mul_inv_cancel_left] at hh

end ReciprocalSums.Frobenius
