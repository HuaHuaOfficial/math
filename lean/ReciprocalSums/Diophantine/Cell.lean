import ReciprocalSums.Diophantine.Plan
import ReciprocalSums.PrimeEstimates.PrimeLocal

/-! Normalized integral coordinates for the prime selection problem.
    The five required local valuations are checked after removing the
    fixed factors 2Md², 1, 1, 2M, 2MQ. -/
namespace ReciprocalSums.Diophantine.Cell
open ReciprocalSums.Diophantine.FiveTerm ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Parity
variable {K M k d r X Y Q z p q R : ℕ}

def scale (M d X : ℕ) := 2*M*d^2*X
def u (M d X Y : ℕ) : ℤ := (scale M d X:ℤ)-Y
def v (k d X Y : ℕ) : ℤ := (k:ℤ)*Y-(d:ℤ)^2*X
def phi (M k d X Y : ℕ) : ℤ := u M d X Y*v k d X Y-16*(d:ℤ)^2*X*Y

structure AtPrime (M k d Q X Y r : ℕ) : Prop where
  xunit : (X:ZMod r)≠0
  yunit : (Y:ZMod r)≠0
  uunit : (u M d X Y:ZMod r)≠0
  vunit : (v k d X Y:ZMod r)≠0
  old : ¬r∣Q → (phi M k d X Y:ZMod r)≠0
  probe : r∣Q → (phi M k d X Y:ZMod r)=0 ∧ (phi M k d X Y:ZMod (r^2))≠0

def Mark (M d X Y r : ℕ) : Prop :=
    (Y:ZMod r)=1 ∧ ∃ θ : ZMod r,
      2*M*(d:ZMod r)^2*X=θ*Y ∧ IsSquare (-(2:ZMod r)*M*θ)

theorem identities (he : K=2*M*k) :
    (K:ℤ)*Y-scale M d X=2*(M:ℤ)*v k d X Y ∧
    ((scale M d X:ℤ)-Y)*(K*(Y:ℤ)-scale M d X)-16*(scale M d X:ℤ)*Y=
      2*(M:ℤ)*phi M k d X Y := by
  subst K
  unfold phi u v scale
  push_cast
  constructor <;> ring

private theorem cast_lift {n : ℕ} (he : K=2*M*k)
    (hx : (scale M d X:ZMod n)=z) (hy : (Y:ZMod n)=1) :
    (u M d X Y:ZMod n)=(z:ZMod n)-1 ∧
    2*(M:ZMod n)*(v k d X Y:ZMod n)=(K:ZMod n)-z ∧
    2*(M:ZMod n)*(phi M k d X Y:ZMod n)=(integralProbeF K z:ZMod n) := by
  have hm := (identities (X:=X) (d:=d) (Y:=Y) he)
  have f := congrArg (fun a : ℤ => (a:ZMod n)) hm.1
  have g := congrArg (fun a : ℤ => (a:ZMod n)) hm.2
  unfold integralProbeF
  push_cast at f g ⊢
  rw [hx,hy,mul_one] at f
  rw [hx,hy,mul_one,mul_one] at g
  refine ⟨?_,f.symm,g.symm⟩
  unfold u
  push_cast
  rw [hx,hy]

theorem old_cell [Fact r.Prime] (h : Plan K R M k d p q Q)
    (hd : r∣2*d) (hx : (X:ZMod r)=1) (hy : (Y:ZMod r)≠0) : AtPrime M k d Q X Y r := by
  have hr : r.Prime := Fact.out
  have hQ : ¬r∣Q := by
    rcases hr.dvd_mul.mp hd with h2 | hd'
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2]; exact h.probes.odd
    · exact coprime_free hr h.probes.cop hd'
  have hx0 : (X:ZMod r)≠0 := hx ▸ one_ne_zero
  have h2d : (2:ZMod r)*d=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hu : (u M d X Y:ZMod r)≠0 := by
    have hz : (scale M d X:ZMod r)=0 := by
      unfold scale
      push_cast
      linear_combination (M*(d:ZMod r)*X)*h2d
    unfold u
    push_cast
    rw [hz,zero_sub]
    exact neg_ne_zero.mpr hy
  have hv : (v k d X Y:ZMod r)≠0 := by
    unfold v
    push_cast
    by_cases h₂ : r=2
    · subst r
      have hz : (k:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h.k2
      have hn : (d:ZMod 2)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h.dOdd
      rw [hz,zero_mul,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) hx0)
    · have hz : (d:ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        ((hr.dvd_mul.mp hd).resolve_left (fun h' => h₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h')))
      have hn : (k:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (h.k_not hr h₂)
      rw [hz,zero_pow (by decide : 2≠0),zero_mul,sub_zero]
      exact mul_ne_zero hn hy
  refine ⟨hx0,hy,hu,hv,fun _ => ?_,fun he => (hQ he).elim⟩
  have hz : 16*(d:ZMod r)^2*X*Y=0 := by linear_combination (8*(d:ZMod r)*X*Y)*h2d
  unfold phi
  push_cast
  rw [hz,sub_zero]
  exact mul_ne_zero hu hv

theorem safe_cell [Fact r.Prime] (he : K=2*M*k) (hQ : ¬r∣Q)
    (hx : scale M d X ≡ z [MOD r^2]) (hy : (Y:ZMod r)=1)
    (hz : (z:ZMod r)≠0) (h1 : (z:ZMod r)-1≠0) (hk : (K:ZMod r)-z≠0)
    (hf : (integralProbeF K z:ZMod r)≠0) : AtPrime M k d Q X Y r := by
  have hx' := (ZMod.natCast_eq_natCast_iff _ _ r).mpr (hx.of_dvd (dvd_pow_self _ (by decide : 2≠0)))
  obtain ⟨hu,hv,hw⟩ := cast_lift he hx' hy
  have hx0 : (X:ZMod r)≠0 := by
    intro hh
    unfold scale at hx'
    push_cast at hx'
    rw [hh,mul_zero] at hx'
    exact hz hx'.symm
  refine ⟨hx0,by rw [hy];exact one_ne_zero,by rwa [hu],?_,fun _ => ?_,
    fun hu => (hQ hu).elim⟩
  · exact right_ne_zero_of_mul (hv.symm ▸ hk)
  · exact right_ne_zero_of_mul (hw.symm ▸ hf)

theorem probe_cell [fp : Fact r.Prime] (h : Plan K R M k d p q Q) (hr : r∣Q)
    (hx : scale M d X ≡ z [MOD r^2]) (hy : Y ≡ 1 [MOD r^3])
    (hθ : (z:ZMod r)^2-((K:ZMod r)-15)*z+K=0)
    (hs : IsSquare (-(2:ZMod r)*M*z))
    (hd : (r:ℤ)∣integralProbeF K z) (hd' : ¬(r:ℤ)^2∣integralProbeF K z) :
    AtPrime M k d Q X Y r ∧ Mark M d X Y r := by
  have hr₂ : r≠2 := fun h₂ => h.probes.odd (h₂ ▸ hr)
  have h2 : (2:ZMod r)≠0 := by
    have hv : ¬r∣2 := fun hd => hr₂ ((Nat.prime_dvd_prime_iff_eq fp.out Nat.prime_two).mp hd)
    simpa using mt (ZMod.natCast_eq_zero_iff _ _).mp hv
  have hK : (K:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun h' => (h.probes.good _ fp.out hr).1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _))
  have hM : (M:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun h' => coprime_free fp.out h.probes.cop (dvd_trans h' h.mdiv) hr)
  have hz : (z:ZMod r)≠0 := by
    intro e
    rw [e] at hθ
    exact hK (by simpa using hθ)
  have h16 : (16:ZMod r)≠0 := by
    rw [show (16:ZMod r)=2^4 by ring]
    exact pow_ne_zero _ h2
  have h1 : (z:ZMod r)-1≠0 := by
    intro e
    apply h16
    rw [sub_eq_zero.mp e] at hθ
    linear_combination hθ
  have hk : (K:ZMod r)-z≠0 := by
    intro e
    apply mul_ne_zero h16 hz
    rw [sub_eq_zero.mp e] at hθ
    linear_combination hθ
  have hx' := (ZMod.natCast_eq_natCast_iff _ _ r).mpr (hx.of_dvd (dvd_pow_self _ (by decide : 2≠0)))
  have hy' : (Y:ZMod r)=1 := by simpa using reduce_cube hy
  have hy'' : (Y:ZMod (r^2))=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (hy.of_dvd (Nat.pow_dvd_pow r (by decide : 2≤3)))
  obtain ⟨hu,hv,hw⟩ := cast_lift h.weight hx' hy'
  have hx'' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  have hw' := (cast_lift h.weight hx'' hy'').2.2
  have hx0 : (X:ZMod r)≠0 := by
    intro hh
    unfold scale at hx'
    push_cast at hx'
    rw [hh,mul_zero] at hx'
    exact hz hx'.symm
  refine ⟨⟨hx0,by rw [hy'];exact one_ne_zero,by rwa [hu],
      right_ne_zero_of_mul (hv.symm ▸ hk),fun hh => (hh hr).elim,fun _ => ⟨?_,?_⟩⟩,
    hy',z,?_,hs⟩
  · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd] at hw
    exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero h2 hM)
  · apply right_ne_zero_of_mul (a:=2*(M:ZMod (r^2)))
    rw [hw',Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hd'
  · rw [hy',mul_one]
    unfold scale at hx'
    push_cast at hx'
    exact hx'

end ReciprocalSums.Diophantine.Cell
