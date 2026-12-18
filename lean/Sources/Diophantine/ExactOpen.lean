import DotsMobPositive
import DotsDyadicLift
import DotsExactGoal

/-! Exact five-variable assembly. Any positive product presentation
suffices. A rational point on the untruncated open real component of
a four-corner receiver is one sufficient input, not a premise of Full. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace DotsExact
open Reciprocal DotsDyadic.Mobile

def ProductInput : Prop :=
  ∀ N : ℕ, 3≤N → ∃ f : Fin 5 → ℚ, (∀ i, 0<f i) ∧
    (∑ i, f i)*(∑ i, 1/f i)=4*((N:ℚ)+5)

theorem product_iff_full : ProductInput ↔ Full := by
  rw [←original_iff_full,original_iff]
  constructor
  · intro h N hN
    induction N,hN using Nat.le_induction with
    | base => exact solves_two 5 le_rfl
    | succ N _ _ => exact (positive_iff (N+1)).mpr (h _ (by omega))
  · intro h N hN
    exact (positive_iff N).mp (h _ (by omega))

def OpenPoint (K : ℚ) : Prop :=
  ∃ t m x y : ℚ, 1<t ∧ t<K ∧
    (1-m)*(t-1)*(K-t)=16*t ∧ x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)

theorem written_positive {N : ℕ} {a b c d e : ℚ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hs : a+b+c+d+e=4) (ht : 1/a+1/b+1/c+1/d+1/e=(N:ℚ)+5) :
    Solves 5 N := by
  let v : Fin 5 → ℚ := ![a,b,c,d,e]
  apply positive_normal v
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
  · simp only [Fin.sum_univ_succ]
    norm_num [v]
    linarith
  · simp only [Fin.sum_univ_succ]
    norm_num [v]
    simp only [one_div] at ht
    linarith

lemma corner_pos {d m w z : ℚ} (hd : 0<1-d) (hw : w^2≤m)
    (hz : z^2≤m) (hm : m<1) : 0<corner d w z := by
  have h₁ : 0<1+w := by nlinarith [sq_nonneg (w+1)]
  have h₂ : 0<1+z := by nlinarith [sq_nonneg (z+1)]
  exact mul_pos (mul_pos hd h₁) h₂

theorem open_five {N : ℕ} (src : OpenPoint (4*((N:ℚ)+5))) : Solves 5 N := by
  obtain ⟨t,m,x,y,ht,ht',hF,hx,hxy⟩ := src
  let d := 1/t
  have ht₀ : 0<t := by linarith
  have hd : 0<d := by unfold d;positivity
  have hlow : 0<1-d := sub_pos.mpr ((div_lt_one ht₀).mpr ht)
  have hm1 : m<1 := by
    have hp := mul_pos (sub_pos.mpr ht) (sub_pos.mpr ht')
    by_contra! he
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 1-m≤0 by linarith) hp.le]
  obtain ⟨w,z,hw,hz,hr⟩ := negative_to_rectangle m x y hm1 hx hxy
  have h₁ := corner_pos hlow hw hz hm1
  have h₂ := corner_pos hlow hw (z:=-z) (by rwa [neg_sq]) hm1
  have h₃ := corner_pos hlow (w:=-w) (by rwa [neg_sq]) hz hm1
  have h₄ := corner_pos hlow (w:=-w) (z:=-z) (by rwa [neg_sq]) (by rwa [neg_sq]) hm1
  refine written_positive h₁ h₂ h₃ h₄ (by positivity : 0<4*d) ?_ ?_
  · unfold corner
    ring
  · rw [corner_sum d w z hlow (hw.trans_lt hm1) (hz.trans_lt hm1),hr]
    have hpu : 0 < 1-m := by linarith
    have hF' : (1-d)*(1-m)*(4*((N:ℚ)+5)-t)=16 := by
      unfold d
      field_simp
      linear_combination hF
    rw [show 4/((1-d)*(1-m)) = (4*((N:ℚ)+5)-t)/4 by
      apply (div_eq_iff (mul_pos hlow hpu).ne').mpr
      linear_combination -hF'/4]
    unfold d
    field_simp
    ring


theorem full_of_open (src : ∀ N : ℕ, 3≤N → OpenPoint (4*((N:ℚ)+5))) : Full := by
  apply product_iff_full.mp
  exact fun N hN => (positive_iff N).mp (open_five (src N hN))

end DotsExact
#print DotsExact.ProductInput
#print DotsExact.OpenPoint
#check DotsExact.full_of_open
#print axioms DotsExact.product_iff_full
#print axioms DotsExact.full_of_open
