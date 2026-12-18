import DotsCrossProduct
import DotsCrossResidues

/-! Root permutations, retagging and the two independent unit columns.
The handedness of the second coordinate is fixed: it always reads z-α. -/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 370000

namespace SplitChart
variable {F : Type*} [Field F] {α β x y X Y v : F}

theorem retag (h : SplitChart α β x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hs : IsSquare (X/x)) (ht : IsSquare (Y/y)) :
    SplitChart α β X Y := by
  have hg := h.scale (div_ne_zero hX hx) (div_ne_zero hY hy) hs ht
  rwa [mul_div_cancel₀ _ hx,mul_div_cancel₀ _ hy] at hg

theorem exchange (h : SplitChart α β x y) (hx : x ≠ 0) :
    SplitChart β α x (x*y) := by
  rcases h with ⟨h₁,h₂⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact Or.inl ⟨h₁,h₁.mul h₂⟩
  refine Or.inr ⟨z,i,l,j/x,hi,hl,?_⟩
  rw [hj]
  field_simp

theorem shift (h : SplitChart α β x y) : SplitChart (-α) (β-α) y x := by
  rcases h with ⟨h₁,h₂⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact Or.inl ⟨h₂,h₁⟩
  refine Or.inr ⟨z-α,j,i,l,hj,?_,?_⟩
  · rw [sub_neg_eq_add,sub_add_cancel,hi]
  · rw [sub_sub_sub_cancel_right,hl,mul_comm x y]

theorem stretch (h : SplitChart α β x y) (v : F) :
    SplitChart (v^2*α) (v^2*β) x y := by
  rcases h with ⟨h₁,h₂⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact Or.inl ⟨h₁,h₂⟩
  refine Or.inr ⟨v^2*z,v*i,v*j,v*l,?_,?_,?_⟩
  · rw [hi]; ring
  · rw [← mul_sub,hj]; ring
  · rw [← mul_sub,hl]; ring

theorem stretch_iff (hv : v ≠ 0) :
    SplitChart (v^2*α) (v^2*β) x y ↔ SplitChart α β x y := by
  refine ⟨fun h => ?_, fun h => h.stretch v⟩
  have g := h.stretch v⁻¹
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 hv),
      inv_mul_cancel_left₀ (pow_ne_zero 2 hv)] at g

theorem at_zero (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    SplitChart α β (α*β) (-α) :=
  of_reading (z:=α*β) (d:= -α) (mul_ne_zero ha hb) (neg_ne_zero.mpr ha) ha hb hab
    (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by rw [div_self (mul_ne_zero ha hb)]; exact IsSquare.one)
    (by rw [div_self (neg_ne_zero.mpr ha)]; exact IsSquare.one)

end SplitChart

namespace Residue
variable {p : ℕ} [Fact p.Prime] {α β x y : ℚ_[p]}

theorem nonzero (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

theorem product_neg (h2 : p ≠ 2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ¬ IsSquare x) (k : ¬ IsSquare y) : IsSquare (x*y) := by
  have hs := (pair h2 hx hy h k).mul (IsSquare.sq y)
  have he : x/y*y^2 = x*y := by have := nonzero hy; field_simp
  rwa [he] at hs

def Witness (α β : ℚ_[p]) : Prop :=
  ∃ x y : ℚ_[p], ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ SplitChart α β x y ∧ ¬ IsSquare x

theorem line (h2 : p ≠ 2) (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h1 : Witness α β) (h3 : Witness (-β) (α-β)) (hx : ‖x‖ = 1) :
    SplitChart α β x 1 := by
  by_cases hs : IsSquare x
  · exact Or.inl ⟨hs,IsSquare.one⟩
  obtain ⟨u,v,hu,hv,h,su⟩ := h1
  by_cases sv : IsSquare v
  · exact h.retag (nonzero hu) (nonzero hv) (nonzero hx) one_ne_zero
      (pair h2 hx hu hs su) (IsSquare.one.div sv)
  obtain ⟨U,V,hU,hV,h',sU⟩ := h3
  have hw : SplitChart β α V U := by
    have hz := h'.shift
    rwa [neg_neg,sub_neg_eq_add,sub_add_cancel] at hz
  have g := hw.exchange (nonzero hV)
  have hUV : ‖V*U‖ = 1 := by rw [norm_mul,hU,hV,one_mul]
  by_cases sV : IsSquare V
  · have g' := SplitChart.mul ha hb hab (nonzero hu) (nonzero hv)
      (nonzero hV) (nonzero hUV) h g
    have hns : ¬ IsSquare (u*V) :=
      fun hh => su (by simpa only [mul_div_cancel_right₀ _ (nonzero hV)] using hh.div sV)
    have hux : ‖u*V‖ = 1 := by rw [norm_mul,hu,hV,one_mul]
    have hsy : IsSquare (v*(V*U)) := by
      rw [mul_comm V U,← mul_assoc]
      exact (product_neg h2 hv hU sv sU).mul sV
    exact g'.retag (nonzero hux) (mul_ne_zero (nonzero hv) (nonzero hUV))
      (nonzero hx) one_ne_zero (pair h2 hx hux hs hns) (IsSquare.one.div hsy)
  exact g.retag (nonzero hV) (nonzero hUV) (nonzero hx) one_ne_zero
    (pair h2 hx hV hs sV) (IsSquare.one.div (product_neg h2 hV hU sV sU))

#print axioms SplitChart.retag
#print axioms SplitChart.stretch_iff
#print axioms line
end Residue
end DotsLift.CrossPrime