import ReciprocalSums.SimultaneousPrimes.CrossBranches
import ReciprocalSums.SimultaneousPrimes.CrossFrame
import Mathlib.Analysis.Real.Sqrt

/-!
The same coefficients, primes, and two readings are retained from the
moving parameter through the local charts and the square-class quotient.
No global splitting, point-existence or Selmer-rank premise is used here.
-/
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 560000

namespace EveryChart
variable {α β x y : ℚ}

theorem stretch (h : EveryChart α β x y) (v : ℚ) :
    EveryChart (v^2*α) (v^2*β) x y := by
  refine ⟨h.nx,h.ny,?_,?_⟩
  · simpa only [Rat.cast_mul,Rat.cast_pow] using h.real.stretch (v:ℝ)
  · intro j hj
    simpa only [Rat.cast_mul,Rat.cast_pow] using (h.finite j).stretch (v:ℚ_[j])

theorem real_component (ha : 0 < α) (hb : 0 < β) (hx : 0 < x) (hy : y < 0) :
    SplitChart (α:ℝ) (β:ℝ) (x:ℝ) (y:ℝ) := by
  have h₁ : 0 < (α:ℝ) := by exact_mod_cast ha
  have h₂ : 0 < (β:ℝ) := by exact_mod_cast hb
  have h₃ : 0 < (x:ℝ) := by exact_mod_cast hx
  have h₄ : (y:ℝ) < 0 := by exact_mod_cast hy
  refine SplitChart.at_point (z:=0) h₃.ne' h₄.ne ?_ ?_ ?_
  · rw [zero_div]; exact IsSquare.zero
  · exact Real.isSquare_iff.mpr
      (div_nonneg_of_nonpos (sub_nonpos.mpr h₁.le) h₄.le)
  · exact Real.isSquare_iff.mpr
      (div_nonneg_of_nonpos (sub_nonpos.mpr h₂.le) (mul_neg_of_pos_of_neg h₃ h₄).le)

theorem from_words {X Y top low v : ℚ}
    (ha : 0 < α) (hb : 0 < β) (hx : 0 < x) (hy : y < 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hv : v ≠ 0)
    (htop : v^2*α = top) (hlow : v^2*β = low)
    (hs : IsSquare (x/X)) (ht : IsSquare (y/Y))
    (h : ∀ j : ℕ, ∀ [Fact j.Prime],
      SplitChart (top:ℚ_[j]) (low:ℚ_[j]) (X:ℚ_[j]) (Y:ℚ_[j])) :
    EveryChart α β x y := by
  refine ⟨hx.ne',hy.ne,real_component ha hb hx hy,?_⟩
  intro j hj
  have hv' : (v:ℚ_[j]) ≠ 0 := by exact_mod_cast hv
  apply (SplitChart.stretch_iff hv').mp
  have h' := h j
  rw [← htop,← hlow,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow] at h'
  refine h'.retag (by exact_mod_cast hX) (by exact_mod_cast hY)
    (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne) ?_ ?_
  · rw [← Rat.cast_div]
    exact IsSquare.map (Rat.castHom ℚ_[j]) hs
  · rw [← Rat.cast_div]
    exact IsSquare.map (Rat.castHom ℚ_[j]) ht

end EveryChart

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem cross_live (hns : NonSplitB a b r s) :
    EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s) := by
  obtain ⟨hb,hba,hap,_,hy⟩ := d.real_order hp
  obtain ⟨v,hv,ha',hb'⟩ := d.natural_roots hp
  have hX : (wordX r s:ℚ) ≠ 0 := by exact_mod_cast d.words_pos.1.ne'
  have hY : (wordY r s u n:ℚ) ≠ 0 := by exact_mod_cast d.words_pos.2.ne
  have hs : (s:ℚ) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  refine EveryChart.from_words (hb.trans hba) hb ((hb.trans hba).trans hap) hy
    hX hY hv ha' hb' ?_ ?_ ?_
  · apply SplitChart.ratio (t:=1/(s:ℚ)) hX
    unfold wordX
    push_cast
    field_simp
  · obtain ⟨z,hz⟩ := d.eeven
    have h := values hp.Dpos d
    apply SplitChart.ratio (t:=(2:ℚ)^z) hY
    rw [h.Nval,h.Uval,hz,pow_add]
    unfold wordY wordX
    push_cast
    ring
  · intro j hj
    simpa only [Rat.cast_natCast,Rat.cast_intCast] using d.words_all hp hns j

theorem cross_laws (hns : NonSplitB a b r s) :
    BlockLaws (EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s))
      l₁ l₂ r s u n t w q (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s) := by
  obtain ⟨hb,hba,_⟩ := d.real_order hp
  have ha := hb.trans hba
  have hA := EveryChart.torsionA ha.ne' hb.ne' hba.ne'
  have hB := EveryChart.torsionB ha.ne' hb.ne' hba.ne'
  have h := d.cross_live hp hns
  obtain ⟨v,_,ha',hb'⟩ := d.natural_roots hp
  have shift : ∀ {x y : ℚ},
      EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) x y →
      EveryChart (xTop l₁ l₂ r s t w) (xLow s t q) x y := by
    intro x y f
    simpa only [ha',hb'] using f.stretch v
  obtain ⟨h₁,h₂⟩ := d.natural_order hp
  have h1 : 0 < (xLow s t q:ℚ) := by exact_mod_cast h₁
  have h2 : (xLow s t q:ℚ) < xTop l₁ l₂ r s t w := by exact_mod_cast h₂
  have localData := d.local_laws (h1.trans h2) h1 h2.ne' (d.natural_pattern hp hns) (shift h)
  apply d.laws_of_local
  exact ⟨hA.moves ha.ne' hb.ne' hba.ne',hB.moves ha.ne' hb.ne' hba.ne',
    h.moves ha.ne' hb.ne' hba.ne',fun x y f => localData.first x y (shift f),
    fun x y f => localData.second x y (shift f)⟩

theorem cross_eight (hns : NonSplitB a b r s) (Z : Type*)
    (π : ∀ x y, EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) x y → Z)
    (hsur : ∀ z, ∃ (x y : ℚ)
      (h : EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) x y), π x y h = z)
    (hker : ∀ x y x' y'
      (h : EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) x y)
      (h' : EveryChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) x' y'),
      π x y h = π x' y' h' ↔ IsSquare (x/x') ∧ IsSquare (y/y')) :
    Nat.card Z = 8 :=
  d.real_eight hp (d.cross_laws hp hns) (EveryChart.unit _ _) π hsur hker

end MovingData
end ReciprocalSums.CrossPrime
