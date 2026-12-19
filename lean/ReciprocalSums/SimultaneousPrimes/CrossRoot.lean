import ReciprocalSums.SimultaneousPrimes.CrossEight
import ReciprocalSums.SimultaneousPrimes.CrossSampleX

/-! Actual first-class pivots, with the numerical identities of ReciprocalSums.SimultaneousPrimes.CrossSampleX.
    The two signs for the torsion columns are α(α−β) and −(α−β). -/

namespace ReciprocalSums.CrossPrime.MovingData

open ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem real_shape :
    PivotShape l₁ l₂ r s t w q (alpha ((A:ℚ)/D) a b r s)
      (beta ((A:ℚ)/D) a b r s) ((r:ℚ)/s) := by
  have hv := values hp.Dpos d
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast hp.apos.ne'
  have hs : (s:ℚ) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  have ht : (t:ℚ) ≠ 0 := by exact_mod_cast (d.primes t (by simp)).ne_zero
  refine ⟨⟨4/((a:ℚ)*s*t),?_⟩,⟨4/((a:ℚ)*s*t),?_⟩,⟨1/(s:ℚ),?_⟩⟩
  · unfold alpha
    rw [hv.Pval,hv.Tval]
    field_simp <;> ring
  · unfold beta
    rw [hv.Qval,hv.Tval]
    field_simp <;> ring
  · field_simp <;> ring

theorem real_order :
    0 < beta ((A:ℚ)/D) a b r s ∧
    beta ((A:ℚ)/D) a b r s < alpha ((A:ℚ)/D) a b r s ∧
    alpha ((A:ℚ)/D) a b r s < (r:ℚ)/s ∧ (r:ℚ)/s < 1 ∧
    -2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s < 0 := by
  have hv := values hp.Dpos d
  have ha : 0 < (a:ℚ) := by exact_mod_cast hp.apos
  have hab : (a:ℚ) < b := by exact_mod_cast hp.alt
  have hb := B_pos ha hab
  have hc : 0 < C a b := by unfold C; positivity
  have hr : 0 < (r:ℚ) := by exact_mod_cast (d.primes r (by simp)).pos
  have hs : 0 < (s:ℚ) := by exact_mod_cast (d.primes s (by simp)).pos
  have hu : 0 < (u:ℚ) := by exact_mod_cast (d.primes u (by simp)).pos
  have hrs : 0 < (s:ℚ)-r := by rw [hv.Uval]; positivity
  have hn : 0 < N a b r s := by rw [hv.Nval]; exact_mod_cast (d.primes n (by simp)).pos
  have ht : 0 < T ((A:ℚ)/D) a b r s := by
    rw [hv.Tval]; exact_mod_cast (d.primes t (by simp)).pos
  have hq : 0 < Q ((A:ℚ)/D) a b r s := by
    rw [hv.Qval]
    have hq0 : 0 < (q:ℚ) := by exact_mod_cast (d.primes q (by simp)).pos
    positivity
  have den : 0 < (a:ℚ)^2*s*T ((A:ℚ)/D) a b r s := by positivity
  refine ⟨div_pos hq den,?_,?_,(div_lt_one hs).mpr (sub_pos.mp hrs),?_⟩
  · unfold beta alpha
    apply (div_lt_div_iff_of_pos_right den).mpr
    unfold Q
    exact sub_lt_self _ (by positivity)
  · unfold alpha
    rw [div_lt_div_iff₀ den hs]
    unfold P
    have h : 0 < (r:ℚ)*s*B a b*C a b*N a b r s := by positivity
    linear_combination h
  · have h : 0 < 2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s := by positivity
    linear_combination h

theorem real_off :
    ¬IsSquare (1/((r:ℚ)/s)) ∧
    ¬IsSquare ((alpha ((A:ℚ)/D) a b r s * beta ((A:ℚ)/D) a b r s)/((r:ℚ)/s)) ∧
    ¬IsSquare (alpha ((A:ℚ)/D) a b r s/((r:ℚ)/s)) ∧
    ¬IsSquare (beta ((A:ℚ)/D) a b r s/((r:ℚ)/s)) := by
  obtain ⟨hb,hba,hap,_⟩ := d.real_order hp
  exact d.off_roots (d.real_shape hp) (hb.trans hba).ne' hb.ne' ((hb.trans hba).trans hap).ne'

/-- Conditional only on the paired local model and its square-class
    quotient. The actual coefficients here are those of the moving sample. -/
theorem real_eight {F : ℚ → ℚ → Prop}
    (laws : BlockLaws F l₁ l₂ r s u n t w q (alpha ((A:ℚ)/D) a b r s)
      (beta ((A:ℚ)/D) a b r s) ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s))
    (h₀ : F 1 1)
    {Z : Type*} (π : ∀ x y, F x y → Z)
    (hsur : ∀ z, ∃ (x y : ℚ) (h : F x y), π x y h = z)
    (hker : ∀ x y x' y' (h : F x y) (h' : F x' y'),
      π x y h = π x' y' h' ↔ IsSquare (x/x') ∧ IsSquare (y/y')) :
    Nat.card Z = 8 := by
  obtain ⟨hb,hba,hap,_,hy⟩ := d.real_order hp
  exact d.eight_classes hp (d.real_shape hp) laws (hb.trans hba).ne' hb.ne' hba.ne'
    ((hb.trans hba).trans hap).ne' hy.ne h₀ π hsur hker

end ReciprocalSums.CrossPrime.MovingData
