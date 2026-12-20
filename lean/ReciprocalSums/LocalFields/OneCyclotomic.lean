import ReciprocalSums.LocalFields.OneDigits
import ReciprocalSums.Frobenius.InertiaCast

/-! The actual two-adic cyclotomic character on the fixed closure,
including the chosen switch at the eighth roots of unity. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

def cyc : GI →* ℤ_[2]ˣ :=
  (cyclotomicCharacter AA 2).comp (MulSemiringAction.toRingAut GI AA)

theorem cyc_cont : Continuous cyc := cyclotomicCharacter.continuous 2 ℚ AA

theorem power_of_cyc {n : ℕ} {v : ZI} (hv : v^(2^n:ℕ)=1) (g : GI) :
    g • v=v^(digits n (cyc g).val).val := by
  have h : (v:AA)^(2^n:ℕ)=1 := by
    change (algebraMap ZI AA v)^(2^n:ℕ)=1
    rw [←map_pow,hv,map_one]
  apply RingOfIntegers.ext
  change g (v:AA)=algebraMap ZI AA (v^(digits n (cyc g).val).val)
  rw [map_pow]
  exact cyclotomicCharacter.spec 2 (n:=n)
    (MulSemiringAction.toRingAut GI AA g) (v:AA) h

theorem cyc_at_unity {n k : ℕ} {v : ZI} (hv : IsPrimitiveRoot v (2^n))
    {g : GI} (hg : g • v=v^k) : digits n (cyc g).val=k := by
  have hh := (power_of_cyc hv.pow_eq_one g).symm.trans hg
  have he := (hv.isOfFinOrder (by positivity : 2^n≠0)).pow_eq_pow_iff_modEq.mp hh
  rw [←hv.eq_orderOf] at he
  exact (ZMod.natCast_zmod_val _).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he)

theorem cyc_trivial {p : ℕ} {g : GI} (ho : ¬p∣2) (hg : AtInertia p g) :
    cyc g=1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨v,hv⟩ := integral_unity (by positivity : 0<2^n)
  change digits n (cyc g).val=digits n 1
  rw [map_one]
  simpa using cyc_at_unity (k:=1) (g:=g) hv (by rw [pow_one,hg.cyclotomic ho n hv.pow_eq_one])

theorem OneSide.cyc_switch {δ ω : ZI} [hn : (base δ).Normal] (A : OneSide δ ω) :
    digits 3 (cyc A.g.val).val=5 := by
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) A.i
  have h4 : v^4= -1 := by rw [show 4=2*2 by rfl,pow_mul,hv,A.i_sq]
  have h8 : v^(2^3:ℕ)=1 := by
    rw [show (2^3:ℕ)=4*2 by rfl,pow_mul,h4]
    norm_num
  have ho : orderOf v=2^3 := by
    obtain ⟨n,hn',he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h8)
    rcases lt_or_eq_of_le hn' with h|h
    · have hd : orderOf v∣4 := by rw [he];exact pow_dvd_pow 2 (by omega : n≤2)
      have hf := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [h4] at hf
      norm_num at hf
    rw [he,h]
  have hp : IsPrimitiveRoot v (2^3:ℕ) := by rw [←ho];exact IsPrimitiveRoot.orderOf _
  have hs : (v*A.z)^2=(1+A.i)^2 := by
    rw [mul_pow,hv,A.z_sq]
    linear_combination -A.i_sq
  have he : A.g.val • (v*A.z)=v*A.z :=
    G5.RootChar.same_square_fixed hs _ (by rw [smul_add,smul_one,A.gi])
  rw [i_mul,A.gz,mul_neg,neg_eq_iff_eq_neg,←neg_mul] at he
  have hz : A.z≠0 := by
    intro e
    have h := A.z_sq
    rw [e] at h
    norm_num at h
  have hg : A.g.val • v=v^5 := by
    rw [mul_right_cancel₀ hz he,show (5:ℕ)=4+1 by decide,pow_succ,h4,neg_one_mul]
  simpa using cyc_at_unity hp hg

end ReciprocalSums.OnePlace
