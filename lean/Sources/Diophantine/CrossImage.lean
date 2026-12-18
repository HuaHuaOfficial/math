import DotsCrossRoot

/-! Kummer coordinates at the point actually returned by descent.
All exceptional readings are included: infinity and the three branch
points of y²=z(z-α)(z-β). Their exclusion uses only the first class. -/
namespace DotsLift.CrossX
open DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Representatives before quotienting out the two nonzero squares. -/
def Image (α β z d : ℚ) : Prop :=
  (z=1 ∧ d=1) ∨
  (z=α*β ∧ d= -α) ∨
  (z=α ∧ d=α*(α-β)) ∨
  (z=β ∧ d= -(α-β)) ∨
  (z≠0 ∧ d≠0 ∧ d=z-α ∧ ∃ y : ℚ, y^2=z*(z-α)*(z-β))

private theorem unpack {x c : ℚ} (hx : x ≠ 0) (hc : c ≠ 0) (hs : IsSquare (x/c)) :
    ∃ z : ℚ, z ≠ 0 ∧ x=c*z^2 := by
  obtain ⟨z,hz⟩ := hs
  rw [← pow_two] at hz
  have he := (div_eq_iff hc).mp hz
  refine ⟨z,?_,he.trans (mul_comm _ _)⟩
  intro h₀
  exact hx (by simpa only [h₀,zero_pow (by decide : 2 ≠ 0),zero_mul] using he)

theorem image_reading {K a b r s z d : ℚ}
    (hp : r/s ≠ 0) (hY : -2*r*s*(s-r)*N a b r s ≠ 0)
    (off : ¬IsSquare (1/(r/s)) ∧
      ¬IsSquare ((alpha K a b r s*beta K a b r s)/(r/s)) ∧
      ¬IsSquare (alpha K a b r s/(r/s)) ∧ ¬IsSquare (beta K a b r s/(r/s)))
    (h : Image (alpha K a b r s) (beta K a b r s) z d)
    (hz : IsSquare (z/(r/s))) (hd : IsSquare (d/(-2*r*s*(s-r)*N a b r s))) :
    ∃ y u₀ w₀ : ℚ, Reading K a b r s z y u₀ w₀ := by
  rcases h with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨hz₀,hd₀,he,y,hy⟩
  · rw [he] at hz
    exact (off.1 hz).elim
  · rw [he] at hz
    exact (off.2.1 hz).elim
  · rw [he] at hz
    exact (off.2.2.1 hz).elim
  · rw [he] at hz
    exact (off.2.2.2 hz).elim
  · obtain ⟨u,hu,hu'⟩ := unpack hz₀ hp hz
    obtain ⟨w,hw,hw'⟩ := unpack hd₀ hY hd
    exact ⟨y,u,w,hu',he.symm.trans hw',hu,hw,hy⟩

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}

theorem sample_image (plan : MovingPlan A D a b pB pJ pI pH)
    (data : MovingData A D a b e l₁ l₂ r s u n t w q)
    {z d : ℚ}
    (h : Image (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) z d)
    (hz : IsSquare (z/((r:ℚ)/s)))
    (hd : IsSquare (d/(-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s))) :
    Anchored ((A:ℚ)/D) := by
  have hv := values plan.Dpos data
  have hr : 0 < (r:ℚ) := by exact_mod_cast (data.primes r (by simp)).pos
  have hs : 0 < (s:ℚ) := by exact_mod_cast (data.primes s (by simp)).pos
  have hu : 0 < (u:ℚ) := by exact_mod_cast (data.primes u (by simp)).pos
  have hn : 0 < (n:ℚ) := by exact_mod_cast (data.primes n (by simp)).pos
  have hY : -2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s ≠ 0 := by
    rw [hv.Uval,hv.Nval]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hr.ne') hs.ne') (by positivity)) hn.ne'
  obtain ⟨y,u₀,w₀,hpt⟩ := image_reading (div_ne_zero hr.ne' hs.ne') hY
    (data.real_off plan) h hz hd
  exact sample_anchor plan data hpt

#print axioms image_reading
#print axioms sample_image
end DotsLift.CrossX
