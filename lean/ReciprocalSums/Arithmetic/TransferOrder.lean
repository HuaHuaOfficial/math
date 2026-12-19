import ReciprocalSums.Arithmetic.TransferLink
import ReciprocalSums.SelmerCompanions.JWitness

/-! Propagation to 2-power torsion without using an isogeny API. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Transfer
open ReciprocalSums.EllipticCurves WeierstrassCurve
open ReciprocalSums.SelmerCompanions (J)
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] {m x y u v : k}

theorem linked_torsion (n : ℕ) (h : (E m).Nonsingular x y)
    (j : (J m (-1)).Nonsingular u v)
    (hx : x≠0) (hu : x*u=(x-1)*(x-m))
    (he : (2^n:ℕ) • Affine.Point.some x y h = 0) :
    (2^n:ℕ) • Affine.Point.some u v j = 0 := by
  induction n generalizing x y u v with
  | zero =>
    rw [pow_zero,one_smul] at he
    exact (Affine.Point.some_ne_zero h he).elim
  | succ n ih =>
    rw [pow_succ,← smul_smul,two_smul] at he ⊢
    by_cases hv : v=0
    · have hv' : v=(J m (-1)).negY u v := by rw [ReciprocalSums.SelmerCompanions.neg_y,hv,neg_zero]
      rw [Affine.Point.add_self_of_Y_eq hv',smul_zero]
    have hn : u≠0 := by
      intro e
      have hh := new_square j
      rw [e,zero_mul] at hh
      exact (pow_ne_zero 2 hv) hh
    have hy : y≠0 := by
      intro e
      have hh := old_square h hu
      rw [e,zero_pow (by decide : (2:ℕ)≠0)] at hh
      exact (mul_ne_zero (pow_ne_zero _ hx) hn) hh.symm
    have hv' : v≠(J m (-1)).negY u v := by
      rw [ReciprocalSums.SelmerCompanions.neg_y]
      exact fun e => hv (by linear_combination e/2)
    have hy' : y≠(E m).negY x y := by
      rw [neg_y]
      exact fun e => hy (by linear_combination e/2)
    rw [Affine.Point.add_self_of_Y_ne hy'] at he
    rw [Affine.Point.add_self_of_Y_ne hv']
    refine ih _ _ ?_ ?_ he
    · rw [old_duplicate h hy',link_horizontal h j hu hx hn]
      exact div_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ (mul_ne_zero (by norm_num) hn))
    · rw [old_duplicate h hy',link_horizontal h j hu hx hn,ReciprocalSums.SelmerCompanions.duplicate_x j hv']
      exact link_double j hn hv

end ReciprocalSums.Transfer
