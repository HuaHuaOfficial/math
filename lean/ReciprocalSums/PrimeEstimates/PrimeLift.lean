import ReciprocalSums.PrimeEstimates.PrimeGoodRoot

namespace ReciprocalSums.Diophantine.FiveTerm

def integralProbeF (K r : ℤ) : ℤ := (r-1)*(K-r)-16*r

/-- A simple good reduction root has a lift of exact order one. The lift
    uses at most the original representative and the representative shifted
    by q; the derivative prevents both from being roots modulo q². -/
theorem probe_lift_exactly_one (K q : ℕ) (hK : 32 ≤ K)
    [Fact q.Prime] (hD : ¬q∣uniformDelta K) (θ : ZMod q)
    (hθ : θ^2-((K:ZMod q)-15)*θ+(K:ZMod q)=0) :
    ∃ r : ℕ, (r:ZMod q)=θ ∧ (q:ℤ)∣integralProbeF K r ∧
        ¬(q:ℤ)^2∣integralProbeF K r := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨ne_of_gt hqpos⟩
  let a : ℕ := θ.val
  have ha : (a:ZMod q)=θ := ZMod.natCast_zmod_val θ
  have hzero : (q:ZMod q)=0 := (ZMod.natCast_eq_zero_iff q q).2 (dvd_refl _)
  have hz (r : ℕ) (hr : (r:ZMod q)=θ) : (q:ℤ)∣integralProbeF K r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    unfold integralProbeF
    push_cast
    rw [hr]
    linear_combination -hθ
  by_cases hb : (q:ℤ)^2∣integralProbeF K a
  · have haq : ((a+q:ℕ):ZMod q)=θ := by
      push_cast
      rw [ha,hzero,add_zero]
    refine ⟨a+q,haq,hz _ haq, ?_⟩
    intro hbq
    have hd := dvd_sub hbq hb
    have he :
        integralProbeF K ↑(a+q) - integralProbeF K a =
          (q:ℤ)*((K:ℤ)-15-2*(a:ℤ)-(q:ℤ)) := by
      unfold integralProbeF
      push_cast
      ring
    rw [he,pow_two] at hd
    have hqz : (q:ℤ)≠0 := by exact_mod_cast (ne_of_gt hqpos)
    have hd' := (mul_dvd_mul_iff_left hqz).1 hd
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd'
    push_cast at hu
    rw [ha,hzero,sub_zero] at hu
    have hder : (2:ZMod q)*θ-((K:ZMod q)-15)=0 := by
      linear_combination -hu
    have hs : ((K:ZMod q)-9)*((K:ZMod q)-25) =
        (2*θ-((K:ZMod q)-15))^2 := by
      linear_combination -4*hθ
    have hD0 : (uniformDelta K:ZMod q)=0 := by
      rw [uniformDelta_cast (by omega),hs,hder]
      simp
    exact hD ((ZMod.natCast_eq_zero_iff (uniformDelta K) q).1 hD0)
  · exact ⟨a,ha,hz _ ha,hb⟩

end ReciprocalSums.Diophantine.FiveTerm
