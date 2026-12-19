import ReciprocalSums.PrimeSelection.CrossPPrize

/-! All three possible twists use the same prime.  Changing the
orientation or adding the first row changes only the cochain. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {a c:Mark} {h:Γ ℚ→Scalar} {T ℓ:ℕ} [hℓ:Fact ℓ.Prime]

theorem Positive.pair (ha:Positive a) (hc:Positive c) : Positive (a*c) := by
  obtain ⟨⟨x,hx,he⟩,⟨y,hy,hf⟩⟩ := ha
  obtain ⟨⟨w,hw,hr⟩,⟨z,hz,hs⟩⟩ := hc
  exact ⟨⟨x*w,mul_pos hx hw,he.mul hr⟩,⟨y*z,mul_pos hy hz,hf.mul hs⟩⟩

theorem Prize.quiet_prime (H:Prize a c h T ℓ) (g:Γ ℚ) (hg:AtInertia ℓ g) :
    h g=0 ∧ code a g=0 ∧ code c g=0 := by
  rcases H.good ℓ with hsq|hp
  · have hn : (ℓ:ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
    have hv : Padic.valuation (-(ℓ:ℚ_[ℓ]))=1 := by
      have hu := congrArg (fun z:ℚ_[ℓ]=>z.valuation) (show (-1:ℚ_[ℓ])^2=1 by ring)
      change Padic.valuation ((-1:ℚ_[ℓ])^2)=Padic.valuation (1:ℚ_[ℓ]) at hu
      rw [Padic.valuation_pow,Nat.cast_two,Padic.valuation_one] at hu
      rw [←neg_one_mul,Padic.valuation_mul (by norm_num) hn,Padic.valuation_p]
      omega
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hsq
    rw [hz,Padic.valuation_pow] at hv
    norm_num at hv
    omega
  exact hp.2 g hg

theorem Prize.swap_rows (H:Prize a c h T ℓ) : Prize c a (swap a c h) T ℓ := by
  refine ⟨H.law.swapped,H.active,H.posc,H.posa,?_,H.vc,H.va,?_,?_,?_⟩
  · intro t g
    rw [swap,H.real t g,H.posa.real_zero,H.posc.real_zero]
    simp [br]
  · intro t
    obtain ⟨g,hg⟩ := H.found t
    refine ⟨g,?_⟩
    rw [swap,hg,H.va t g,H.vc t g]
    simp [br]
  · intro g hg
    obtain ⟨hh,ha,hc⟩ := H.quiet_prime g hg
    rw [swap,hh,ha,hc]
    simp [br]
  intro q _
  apply (H.good q).imp_right
  rintro ⟨hq,he⟩
  refine ⟨hq,fun g hg => ?_⟩
  obtain ⟨hh,ha,hc⟩ := he g hg
  exact ⟨by rw [swap,hh,ha,hc];simp [br],hc,ha⟩

theorem Prize.sum_rows (H:Prize a c h T ℓ) : Prize a (a*c) (plus a h) T ℓ := by
  refine ⟨H.law.added,H.active,H.posa,H.posa.pair H.posc,?_,H.va,?_,?_,?_,?_⟩
  · intro t g
    rw [plus,H.real t g,H.posa.real_zero]
    simp
  · intro t g
    rw [mul_code,H.va t g,H.vc t g,zero_add]
  · intro t
    obtain ⟨g,hg⟩ := H.found t
    refine ⟨g,?_⟩
    rw [plus,hg,H.va t g]
    simp
  · intro g hg
    obtain ⟨hh,ha,_⟩ := H.quiet_prime g hg
    rw [plus,hh,ha]
    simp
  intro q _
  apply (H.good q).imp_right
  rintro ⟨hq,he⟩
  refine ⟨hq,fun g hg => ?_⟩
  obtain ⟨hh,ha,hc⟩ := he g hg
  exact ⟨by rw [plus,hh,ha];simp,ha,by rw [mul_code,ha,hc,add_zero]⟩

end ReciprocalSums.CrossPrime.Govern
