import ReciprocalSums.DescentConditions.CrossDActual

/-! Size of the two-adic scale, without a rational change of curve. -/
namespace ReciprocalSums.CrossPrime.Triad.Packet
open ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 530000
local notation "F" => ℚ_[2]
variable {α β : ℚ} (M : Packet α β)

private theorem norm_odd {v:ℕ} (h:Odd v) : ‖(v:F)‖=1 :=
  Padic.norm_natCast_eq_one_iff.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun he =>
      Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr he)))

include M
theorem norm_first : ‖(α:F)‖=1/16 := by
  have hc : ((M.a.toNat:ℕ):ℤ)=M.a := Int.toNat_of_nonneg M.plan.apos.le
  have hi : ((M.a.toNat:ℕ):F)=(M.a:F) := by exact_mod_cast hc
  have ha := norm_odd (v:=M.a.toNat) (Nat.odd_iff.mpr (by have := M.plan.odd; omega))
  rw [hi] at ha
  have hs := norm_odd (v:=M.s) (Nat.odd_iff.mpr (by have := M.data.s8; omega))
  have ht := norm_odd (v:=M.t) (Nat.odd_iff.mpr (by have := M.data.t8; omega))
  have hv := values M.plan.Dpos M.data
  have hn : (M.s:ℚ) ≠ 0 := by exact_mod_cast (M.data.primes M.s (by simp)).ne_zero
  have hk : (M.t:ℚ) ≠ 0 := by exact_mod_cast (M.data.primes M.t (by simp)).ne_zero
  have hu : (M.a:ℚ) ≠ 0 := by exact_mod_cast M.plan.apos.ne'
  have eq : α*((M.a:ℚ)*M.s*M.t)^2=16*xTop M.l₁ M.l₂ M.r M.s M.t M.w := by
    conv_lhs => lhs; rw [M.first]
    unfold alpha xTop xKey
    rw [hv.Pval,hv.Tval]
    push_cast
    field_simp
    <;> ring
  have e := congrArg (fun x:ℚ => (x:F)) eq
  push_cast at e
  have h := congrArg norm e
  have h2 : ‖(2:F)‖ = 1/2 := by simpa using Padic.norm_p (p:=2)
  rw [norm_mul,norm_pow,norm_mul,norm_mul,ha,hs,ht,norm_mul,
    (Ball.dyad_square M.data.topEight).2,show (16:F)=(2:F)^4 by norm_num,norm_pow,h2] at h
  norm_num at h ⊢
  exact h

theorem norm_m : ‖1-((β/α:ℚ):F)‖ ≤ 1/4 := by
  push_cast
  exact M.stiff.small.trans (by norm_num)

end ReciprocalSums.CrossPrime.Triad.Packet
