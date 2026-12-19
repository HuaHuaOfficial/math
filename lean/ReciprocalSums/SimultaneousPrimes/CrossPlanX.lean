import ReciprocalSums.SimultaneousPrimes.CrossPell
import ReciprocalSums.SimultaneousPrimes.CrossPaint
import ReciprocalSums.SimultaneousPrimes.CrossLabels

/-! the simultaneous-prime construction: a direct construction of a moving plan, for each
    A/D>25.  No irreducible-value or point-existence hypothesis enters
    this preliminary parameter choice. -/
namespace ReciprocalSums.CrossPrime
open Prepare
set_option autoImplicit false
set_option maxHeartbeats 1250000

private theorem rad_disc (A D a b : ℤ) :
    disc (moving A D a b) = amp a .rad * core A D a b .rad := by
  rw [moving_disc]
  simp only [amp,core,boxR,boxL,boxB,mB,mH]
  ring

private theorem not_square {A D a b : ℤ} {p : ℕ} (h : Dyed A D .rad p a b) :
    ¬ ∃ z : ℤ, disc (moving A D a b) = z^2 := by
  obtain ⟨hp,_,⟨hd,h₂⟩,_⟩ := h
  rintro ⟨z,hz⟩
  rw [rad_disc] at hz
  rw [hz] at hd h₂
  exact h₂ (pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd) 2)

private theorem centre (A D a b : ℤ) :
    mQ A D a b 1 4 = 3*a^4*(b^2-a^2)*(A-25*D) -
       4*D*(2*a^2+b^2)*(3*a^2-2*b^2)^2 := by
  unfold mQ mP mT mN mJ mI mB mC
  ring

theorem exists_moving_plan (A D : ℤ) (hD : 0 < D) (hK : 25*D < A) :
    ∃ (a b : ℤ) (pB pJ pI pH : ℕ), MovingPlan A D a b pB pJ pI pH := by
  have hA : 0 < A := by omega
  have h₁ : 0 < A-D := by omega
  have h₀ := base_ladder (show 105*A*D*(A-D) ≠ 0 by positivity)
  obtain ⟨pB,LB⟩ := h₀.step (S:=Dyed A D .B) (dye hD hK .B)
  obtain ⟨pJ,LJ⟩ := LB.step (S:=Dyed A D .J) (dye hD hK .J)
  obtain ⟨pI,LI⟩ := LJ.step (S:=Dyed A D .I) (dye hD hK .I)
  obtain ⟨pH,LH⟩ := LI.step (S:=Dyed A D .H) (dye hD hK .H)
  obtain ⟨pR,LR⟩ := LH.step (S:=Dyed A D .rad) (dye hD hK .rad)
  obtain ⟨a,b,⟨⟨⟨⟨⟨hbase,hB⟩,hJ⟩,hI⟩,hH⟩,hR⟩,ha,hab,hcop,hq⟩ :=
    LR.reach hD hK (fun _ _ h => h.1.1.1.1.1.1)
  rw [← centre] at hq
  obtain ⟨hg,hn,hpos⟩ := positive_labels hD hK ha hab hq (not_square hR)
  refine ⟨a,b,pB,pJ,pI,pH,hA,hD,hK,ha,hab,hcop,hbase.1,hbase.2.1,
    hbase.odd_prime,?_,hg,?_,?_,?_,?_,hn,single_rectangle (F:=moving A D a b) hpos⟩
  · obtain ⟨l,hl⟩ := hbase.2.2
    have hdiv : D ∣ 105*A*D*(A-D) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact ⟨l,hdiv.trans hl⟩
  · simpa only [mPrivate,ExactAt,pow_one,Dyed,amp,shield,core,one_mul,
      boxB,boxC,boxJ,boxI,boxH,mI,mJ,mH,mB,mC] using hB
  · simpa only [mPrivate,ExactAt,pow_one,Dyed,amp,shield,core,one_mul,
      boxB,boxC,boxJ,boxI,boxH,mI,mJ,mH,mB,mC] using hJ
  · simpa only [mPrivate,ExactAt,pow_one,Dyed,amp,shield,core,one_mul,
      boxB,boxC,boxJ,boxI,boxH,mI,mJ,mH,mB,mC] using hI
  · simpa only [mPrivate,ExactAt,pow_one,Dyed,amp,shield,core,one_mul,
      boxB,boxC,boxJ,boxI,boxH,mI,mJ,mH,mB,mC] using hH

end ReciprocalSums.CrossPrime
