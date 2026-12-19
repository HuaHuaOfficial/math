import ReciprocalSums.Analysis.Nilmanifolds.Assembly
open ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Terminal
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Source ReciprocalSums.Analysis.Nilmanifolds
open scoped Classical
noncomputable section
namespace ReciprocalSums.RecurrenceGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K R M k d p q Q a b N E x y X Y U V W : ℕ} {ε m : ℚ}

/-- Extra congruences at arbitrarily high powers of good primes. -/
structure Patch (M k d Q N E x y : ℕ) : Prop where
  nonzero : E ≠ 0
  cop : N.Coprime E
  localData : ∀ r : ℕ, r.Prime → r ∣ E → AtPrime M k d Q x y r

theorem patch_transfer {r : ℕ} (hq : ¬ r ∣ Q)
    (hp : AtPrime M k d Q x y r) (hx : X ≡ x [MOD r]) (hy : Y ≡ y [MOD r]) :
    AtPrime M k d Q X Y r := by
  have ha := (ZMod.natCast_eq_natCast_iff X x r).mpr hx
  have hb := (ZMod.natCast_eq_natCast_iff Y y r).mpr hy
  have hu : (u M d X Y : ZMod r) = (u M d x y : ZMod r) := by
    unfold u scale
    push_cast
    rw [ha,hb]
  have hv : (v k d X Y : ZMod r) = (v k d x y : ZMod r) := by
    unfold v
    push_cast
    rw [ha,hb]
  have hf : (phi M k d X Y : ZMod r) = (phi M k d x y : ZMod r) := by
    unfold phi
    push_cast
    rw [ha,hb,hu,hv]
  exact ⟨ha.trans_ne hp.xunit,hb.trans_ne hp.yunit,hu.trans_ne hp.uunit,hv.trans_ne hp.vunit,
    fun h => hf.trans_ne (hp.old h),fun h => (hq h).elim⟩

theorem prime_patch (ha : Admissible K M k d Q N a b) (hq : Q ∣ N)
    (h : Patch M k d Q N E x y)
    (hs : PrimeSelectionScaled K) (he : 0 < ε) :
    ∃ X Y U V W : ℕ, Selected M k d Q N a b ε X Y U V W ∧
      X ≡ x [MOD E^3] ∧ Y ≡ y [MOD E^3] ∧ E.Coprime (X*Y*U*V*W) := by
  have hc : (N^3).Coprime (E^3) := (h.cop.pow_left 3).pow_right 3
  obtain ⟨a',ha₁,ha₂⟩ := Nat.chineseRemainder hc a x
  obtain ⟨b',hb₁,hb₂⟩ := Nat.chineseRemainder hc b y
  have hn : N^3 ∣ (N*E)^3 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  have he' : E^3 ∣ (N*E)^3 := pow_dvd_pow_of_dvd (dvd_mul_left _ _) _
  have ha' : Admissible K M k d Q (N*E) a' b' := by
    refine ⟨ha.low,ha.four,ha.weight,ha.d0,mul_ne_zero ha.N0 h.nonzero,ha.qfree,
      fun r hr hd => dvd_mul_of_dvd_left (ha.support r hr hd) _,?_⟩
    intro X Y hx hy r hr hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact ha.localData X Y ((hx.of_dvd hn).trans ha₁) ((hy.of_dvd hn).trans hb₁) _ hr hd
    have hnq : ¬ r ∣ Q := fun hh => hr.coprime_iff_not_dvd.mp (h.cop.of_dvd_left (hh.trans hq)) hd
    have hc' : r ∣ E^3 := hd.trans (dvd_pow_self _ (by decide))
    exact patch_transfer hnq (h.localData r hr hd)
      (((hx.of_dvd he').trans ha₂).of_dvd hc') (((hy.of_dvd he').trans hb₂).of_dvd hc')
  obtain ⟨X,Y,U,V,W,s⟩ := hs _ _ _ _ _ _ _ ha' ε he
  exact ⟨X,Y,U,V,W,⟨(s.xclass.of_dvd hn).trans ha₁,(s.yclass.of_dvd hn).trans hb₁,
    s.xp,s.yp,s.up,s.vp,s.wp,s.apart,s.outside.of_dvd_left (dvd_mul_right _ _),s.eu,s.ev,s.ew,s.lower,s.small⟩,
    (s.xclass.of_dvd he').trans ha₂,(s.yclass.of_dvd he').trans hb₂,s.outside.of_dvd_left (dvd_mul_left _ _)⟩

end ReciprocalSums.RecurrenceGap
