import DotsCrossBall
import Mathlib.Tactic.ByContra

/-!
Second projection on the square fibre. Close roots need not be
separated by good reduction: when their common unit class is nonsquare,
the square fibre cannot approach either of the two roots.
-/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 380000

def SquareFibre {k : Type*} [Field k] (α β y : k) : Prop :=
  IsSquare y ∨ ∃ z j l : k, IsSquare z ∧ z-α = y*j^2 ∧ z-β = y*l^2

theorem SplitChart.fibre {k : Type*} [Field k] {α β x y : k}
    (h : SplitChart α β x y) (hx : IsSquare x) : SquareFibre α β y := by
  rcases h with ⟨_,hy⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact Or.inl hy
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hx
  refine Or.inr ⟨z,j,v*l,by rw [hi]; exact hx.mul (IsSquare.sq i),hj,?_⟩
  rw [hl,hv]
  ring

theorem SquareFibre.flip {k : Type*} [Field k] {α β y : k}
    (h : SquareFibre α β y) : SquareFibre β α y := by
  rcases h with hs|⟨z,j,l,hz,hj,hl⟩
  · exact Or.inl hs
  · exact Or.inr ⟨z,l,j,hz,hl,hj⟩

namespace SquareFibre
open Ball
variable {p : ℕ} [Fact p.Prime]
variable {α β y z j l : ℚ_[p]}

/-- Any even valuation of a nonzero root traps an odd second
    coordinate strictly inside that root's residue ball. -/
theorem trapped (h : z-α = y*j^2) (hz : IsSquare z)
    (ha : α ≠ 0) (he : Even α.valuation) (hy : ¬Even y.valuation) :
    ‖z-α‖ < ‖α‖ := by
  by_contra! hh
  rcases hh.eq_or_lt with heq|hlt
  · exact hy ((even_eq (x:=y) ha (i:=j) (by rw [← h,heq])).mpr he)
  have hv : ‖z‖ = ‖z-α‖ := Padic.norm_eq_of_norm_sub_lt_right
    (by rwa [sub_sub_cancel])
  have h0 : z ≠ 0 := norm_pos_iff.mp (by rw [hv]; exact (norm_nonneg _).trans_lt hlt)
  exact hy ((even_eq (x:=y) h0 (i:=j) (by rw [← h,hv])).mpr (even_sq hz))

/-- Regular places and splitness exceptions share one proof. -/
theorem even (h : SquareFibre α β y) (hp2 : p ≠ 2)
    (ha : α ≠ 0) (hb : β ≠ 0) (hea : Even α.valuation) (he : ‖α‖ = ‖β‖)
    (hg : ‖α‖ ≤ ‖α-β‖ ∨ ¬ IsSquare α) : Even y.valuation := by
  rcases h with hs|⟨z,j,l,hz,hj,hl⟩
  · exact even_sq hs
  by_contra hy
  have h1 := trapped hj hz ha hea hy
  rcases hg with hsep|hns
  · have heb : Even β.valuation := by rwa [← val_eq hb he]
    have h2 := trapped hl hz hb heb hy
    rw [← he] at h2
    have h3 : ‖α-β‖ < ‖α‖ := by
      rw [show α-β = (z-β)+ -(z-α) by ring]
      apply lt_of_le_of_lt (Padic.nonarchimedean _ _)
      rw [norm_neg]
      exact max_lt h2 h1
    exact hsep.not_gt h3
  · obtain ⟨hz0,_,hs⟩ := odd_near hp2 h1
    exact hns (by
      have hh := hz.div hs
      rw [show z/(z/α) = α by field_simp] at hh
      exact hh)

/-- A nonsquare second class forces a square coordinate z to be
    no larger than either of the two roots. Equality is impossible
    at a root of odd order. -/
theorem smaller (hp2 : p ≠ 2) (h : z-α = y*j^2) (hz : IsSquare z)
    (ha : α ≠ 0) (he : ¬ Even α.valuation) (hy : ¬ IsSquare y) :
    ‖z‖ < ‖α‖ := by
  by_contra! hh
  rcases hh.eq_or_lt with heq|hlt
  · exact he (by rw [← val_eq ha heq.symm]; exact even_sq hz)
  have hv : ‖(z-α)-z‖ < ‖z‖ := by simpa using hlt
  obtain ⟨h1,h2,hq⟩ := odd_near hp2 hv
  exact hy (SplitChart.drop_square h1 h (by simpa only [div_mul_cancel₀ _ h2] using hq.mul hz))

/-- A single root of odd order lying inside the other root's ball. -/
theorem thin (h : SquareFibre α β y) (hp2 : p ≠ 2)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hea : ¬ Even α.valuation) (heb : Even β.valuation) (he : ‖α‖ < ‖β‖) :
    IsSquare y := by
  rcases h with hs|⟨z,j,l,hz,hj,hl⟩
  · exact hs
  by_contra hy
  have h1 := smaller hp2 hj hz ha hea hy
  have h2 := h1.trans he
  have h3 : Even y.valuation := (even_eq (x:=y) hb (i:=l)
    (by rw [← hl,sub_max h2.ne,max_eq_right h2.le])).mpr heb
  exact hea ((even_eq (x:=y) ha (i:=j)
    (by rw [← hj,sub_max h1.ne,max_eq_right h1.le])).mp h3)

/-- Two roots of the same odd order, in distinct unit classes. -/
theorem poles (h : SquareFibre α β y) (hp2 : p ≠ 2)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hea : ¬ Even α.valuation) (he : ‖α‖ = ‖β‖)
    (hn : ¬ IsSquare (α*β)) : IsSquare y := by
  rcases h with hs|⟨z,j,l,hz,hj,hl⟩
  · exact hs
  by_contra hy
  have h1 := smaller hp2 hj hz ha hea hy
  have h2 := h1.trans_eq he
  obtain ⟨h3,_,h5⟩ := odd_near (x:=z-α) (y:=-α) hp2 (by simpa using h1)
  obtain ⟨h4,_,h6⟩ := odd_near (x:=z-β) (y:=-β) hp2 (by simpa using h2)
  have hs : IsSquare ((z-α)*(z-β)) := by
    rw [hj,hl]
    exact (isSquare_iff_exists_sq _).mpr ⟨y*j*l,by ring⟩
  have ht := hs.div (h5.mul h6)
  rw [show (z-α)*(z-β) / ((z-α)/(-α) * ((z-β)/(-β))) = α*β by
    field_simp <;> ring] at ht
  exact hn ht

#print axioms even
#print axioms thin
#print axioms poles
end SquareFibre
end DotsLift.CrossPrime
