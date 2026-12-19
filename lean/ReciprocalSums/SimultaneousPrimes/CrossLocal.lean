import ReciprocalSums.SimultaneousPrimes.CrossEvery
import ReciprocalSums.SimultaneousPrimes.CrossKernel

/-!
A uniform passage from the local shape of the roots to LocalLaws.
The input records root norms, signs and local unit characters, not
predictions for the Kummer image. The prescribed *pair* must still
be realised everywhere on this very curve.
-/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 380000

section Individual
variable {p : ℕ} [Fact p.Prime]

structure ClosePlace (α β : ℚ_[p]) : Prop where
  square : IsSquare α
  close : ‖α-β‖ < Ball.rad p * (Ball.rad p * ‖α‖)

structure OrdinaryPlace (α β : ℚ_[p]) : Prop where
  valuation : Even α.valuation
  norm : ‖α‖ = ‖β‖
  separate : ‖α‖ ≤ ‖α-β‖ ∨ ¬ IsSquare α

structure SimplePlace (α β : ℚ_[p]) : Prop where
  left : ¬ Even α.valuation
  right : Even β.valuation
  smaller : ‖α‖ < ‖β‖

structure PolePlace (α β : ℚ_[p]) : Prop where
  left : ¬ Even α.valuation
  norm : ‖α‖ = ‖β‖
  nonsquare : ¬ IsSquare (α*β)

end Individual

structure LocalPattern (α β : ℚ) (l₁ l₂ r s u n t w q : ℕ) : Prop where
  close : ∀ j : ℕ, ∀ [Fact j.Prime], j ∈ [2,u,n] →
    ClosePlace (α:ℚ_[j]) (β:ℚ_[j])
  old : ∀ j : ℕ, ∀ [Fact j.Prime], j ∉ [2,l₁,l₂,r,s,u,n,t,w,q] →
    OrdinaryPlace (α:ℚ_[j]) (β:ℚ_[j])
  simple : ∀ j : ℕ, ∀ [Fact j.Prime], j ∈ [r,l₁,l₂,w] →
    SimplePlace (α:ℚ_[j]) (β:ℚ_[j])
  other : ∀ [Fact q.Prime], SimplePlace (β:ℚ_[q]) (α:ℚ_[q])
  poles : ∀ j : ℕ, ∀ [Fact j.Prime], j ∈ [s,t] →
    PolePlace (α:ℚ_[j]) (β:ℚ_[j])

namespace LocalPattern
variable {α β x y : ℚ} {l₁ l₂ r s u n t w q : ℕ}
variable (h : LocalPattern α β l₁ l₂ r s u n t w q)
include h

theorem near_first (v : EveryChart α β x y) {j : ℕ} (hj : j ∈ [2,u,n]) :
    AtSquare j x := by
  intro hp
  haveI : Fact j.Prime := ⟨hp⟩
  have hc := h.close j hj
  exact Ball.first_near (v.finite j) hc.square hc.close

theorem away_first (ha : α ≠ 0) (v : EveryChart α β x y) :
    EvenAway [q,w,l₂,l₁,t,s,r] x := by
  intro j hj hj'
  haveI : Fact j.Prime := ⟨hj⟩
  rw [← Padic.valuation_ratCast]
  by_cases hc : j ∈ [2,u,n]
  · exact Ball.even_sq (p:=j) (x:=(x:ℚ_[j])) (h.near_first v hc hj)
  have h0 : j ∉ [2,l₁,l₂,r,s,u,n,t,w,q] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj' hc ⊢
    exact ⟨hc.1,hj'.2.2.2.1,hj'.2.2.1,hj'.2.2.2.2.2.2,hj'.2.2.2.2.2.1,
      hc.2.1,hc.2.2,hj'.2.2.2.2.1,hj'.2.1,hj'.1⟩
  have hr := h.old j h0
  exact Ball.first_even (v.finite j) (by exact_mod_cast ha) hr.valuation hr.norm

theorem second_special (ha : α ≠ 0) (hb : β ≠ 0) (v : EveryChart α β x y)
    (hx : IsSquare x) {j : ℕ} (hp2 : j ≠ 2)
    (hj : j ∈ [q,w,l₂,l₁,t,s,r]) : AtSquare j y := by
  intro hp
  haveI : Fact j.Prime := ⟨hp⟩
  have hk := (v.finite j).fibre (IsSquare.map (Rat.castHom ℚ_[j]) hx)
  have ha' : (α:ℚ_[j]) ≠ 0 := by exact_mod_cast ha
  have hb' : (β:ℚ_[j]) ≠ 0 := by exact_mod_cast hb
  by_cases hq : j = q
  · subst j
    have ht := h.other
    exact hk.flip.thin hp2 hb' ha' ht.left ht.right ht.smaller
  by_cases hs : j ∈ [s,t]
  · have ht := h.poles j hs
    exact hk.poles hp2 ha' hb' ht.left ht.norm ht.nonsquare
  have hs' : j ∈ [r,l₁,l₂,w] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj hs ⊢
    rcases hj with e|e|e|e|e|e|e
    · exact (hq e).elim
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl e)
    · exact (hs (Or.inr e)).elim
    · exact (hs (Or.inl e)).elim
    · exact Or.inl e
  have ht := h.simple j hs'
  exact hk.thin hp2 ha' hb' ht.left ht.right ht.smaller

theorem away_second (ha : α ≠ 0) (hb : β ≠ 0) (v : EveryChart α β x y)
    (hx : IsSquare x) : EvenAway [n,u,2] y := by
  intro j hj hj'
  haveI : Fact j.Prime := ⟨hj⟩
  rw [← Padic.valuation_ratCast]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj'
  have hp2 := hj'.2.2
  by_cases hc : j ∈ [q,w,l₂,l₁,t,s,r]
  · exact Ball.even_sq (p:=j) (x:=(y:ℚ_[j])) (h.second_special ha hb v hx hp2 hc hj)
  have h0 : j ∉ [2,l₁,l₂,r,s,u,n,t,w,q] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hc ⊢
    exact ⟨hp2,hc.2.2.2.1,hc.2.2.1,hc.2.2.2.2.2.2,hc.2.2.2.2.2.1,
      hj'.2.1,hj'.1,hc.2.2.2.2.1,hc.2.1,hc.1⟩
  have hr := h.old j h0
  have hk := (v.finite j).fibre (IsSquare.map (Rat.castHom ℚ_[j]) hx)
  exact hk.even hp2 (by exact_mod_cast ha) (by exact_mod_cast hb)
    hr.valuation hr.norm hr.separate

end LocalPattern

namespace MovingData
variable {A D a b : ℤ} {e l₁ l₂ r s u n t w q : ℕ}
variable {α β p Y : ℚ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
include d

theorem local_laws (ha : 0 < α) (hb : 0 < β) (hab : α ≠ β)
    (h : LocalPattern α β l₁ l₂ r s u n t w q) (v : EveryChart α β p Y) :
    LocalLaws (EveryChart α β) l₁ l₂ r s u n t w q α β p Y := by
  have hA := EveryChart.torsionA ha.ne' hb.ne' hab
  have hB := EveryChart.torsionB ha.ne' hb.ne' hab
  refine ⟨hA.moves ha.ne' hb.ne' hab,hB.moves ha.ne' hb.ne' hab,
    v.moves ha.ne' hb.ne' hab,?_,?_⟩
  · intro x y f
    exact ⟨f.positive ha hb,h.away_first ha.ne' f,h.near_first f (by simp),
      h.near_first f (by simp),h.near_first f (by simp)⟩
  · intro x y f hx
    have h1 := d.l₁8
    have h2 := d.l₂8
    have h3 := d.r8
    have h4 := d.t8
    exact ⟨f.ny,h.away_second ha.ne' hb.ne' f hx,
      h.second_special ha.ne' hb.ne' f hx (j:=r) (by omega) (by simp),
      h.second_special ha.ne' hb.ne' f hx (j:=l₁) (by omega) (by simp),
      h.second_special ha.ne' hb.ne' f hx (j:=l₂) (by omega) (by simp),
      h.second_special ha.ne' hb.ne' f hx (j:=t) (by omega) (by simp)⟩

end MovingData
end ReciprocalSums.CrossPrime
