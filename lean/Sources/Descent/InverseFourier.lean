import ReceiverFourier

/-! Finite Fourier inversion, compatibility under conductor-lowering
and support on units. These are characteristic-zero identities; they
do not assume a congruence between p-adic and complex logarithms. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical

abbrev M (n : ℕ) := ZMod (2^n)
variable {n k : ℕ} {K : Type*} [Field K] [CharZero K]
variable (ψ : AddChar (M n) K)

def integral (μ : M n → K) (j : M n) : K := ∑ x : M n, ψ (x*j)*μ x

def recover (F : M n → K) (x : M n) : K :=
  (∑ j : M n, ψ (-(x*j))*F j)/(Fintype.card (M n):K)

theorem recover_at (hp : ψ.IsPrimitive) (F : M n → K) (j : M n) :
    integral ψ (recover ψ F) j = F j := by
  unfold integral recover
  simp_rw [← mul_div_assoc, Finset.mul_sum,← mul_assoc,
    ← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [← Finset.sum_mul,AddChar.sum_mulShift _ hp,sub_eq_zero]
  have hc : (Fintype.card (M n):K)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [mul_div_cancel_left₀]

theorem recover_unique (hp : ψ.IsPrimitive) (μ : M n → K) :
    recover ψ (integral ψ μ) = μ := by
  funext y
  unfold recover integral
  simp_rw [Finset.mul_sum,← mul_assoc,← AddChar.map_add_eq_mul,
    add_comm (-(y*_)),← sub_eq_add_neg,← sub_mul,mul_comm (_ - _) (_:M n)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,AddChar.sum_mulShift _ hp,sub_eq_zero]
  have hc : (Fintype.card (M n):K)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [mul_div_cancel_left₀]

def push (r : M n → M k) (μ : M n → K) (z : M k) :=
  ∑ x : M n, if r x=z then μ x else 0

theorem push_at (r : M n → M k) (φ : AddChar (M k) K) (μ : M n → K) (j : M k) :
    integral φ (push r μ) j = ∑ x : M n, φ (r x * j) * μ x := by
  unfold integral push
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem lower_recover (hp : ψ.IsPrimitive) (φ : AddChar (M k) K)
    (hq : φ.IsPrimitive) (r : M n → M k) (t : M k → M n)
    (ht : ∀ x j, φ (r x*j) = ψ (x*t j))
    (F : M n → K) (G : M k → K) (h : ∀ j, F (t j) = G j) :
    push r (recover ψ F) = recover φ G := by
  have h' : integral φ (push r (recover ψ F)) = G := by
    funext j
    rw [push_at,← h]
    simp_rw [ht]
    exact recover_at ψ hp F _
  rw [← h',recover_unique φ hq]

theorem mass (hp : ψ.IsPrimitive) (F : M n → K) :
    (∑ x, recover ψ F x) = F 0 := by
  simpa [integral,AddChar.map_zero_eq_one] using recover_at ψ hp F 0

theorem vanishes (χ : AddChar (M (n+1)) K) (F : M (n+1) → K)
    (ht : ∀ j, F j+F (j+2^n)=0) {x : M (n+1)} (hx : ¬ IsUnit x) :
    recover χ F x = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k:M (n+1))=x := ⟨x.val,ZMod.natCast_zmod_val x⟩
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (show 0<n+1 by omega),
    not_not] at hx
  obtain ⟨a,rfl⟩ := hx
  have hz : (↑(2*a:ℕ):M (n+1))*2^n=0 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm,← pow_succ',
      show (2:M (n+1))^(n+1)=0 by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(n+1)),zero_mul]
  let g := fun j : M (n+1) => χ (-(↑(2*a:ℕ)*j))*F j
  have e : (∑ j, g j)+(∑ j, g j) = 0 := by
    nth_rw 2 [← Equiv.sum_comp (Equiv.addRight (2^n)) g]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    change g j + g (j+2^n) = _
    unfold g
    rw [mul_add,hz,add_zero,← mul_add,ht,mul_zero]
  rw [← two_mul] at e
  exact div_eq_zero_iff.mpr (.inl ((mul_eq_zero.mp e).resolve_left (by norm_num)))

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.recover_at
#print axioms DotsCurve.Center.Receiver.CM.Tate.lower_recover
#print axioms DotsCurve.Center.Receiver.CM.Tate.vanishes