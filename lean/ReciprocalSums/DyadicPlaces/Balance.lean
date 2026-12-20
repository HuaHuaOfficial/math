import ReciprocalSums.DyadicPlaces.Tail
import ReciprocalSums.DyadicPlaces.Lift

/-! The cap z<1 for each denominator is a conclusion, not a
hypothesis. Taking one near-minimizer suffices for all five entries. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
open Reciprocal
variable {H a b c d e : ℚ}

lemma balance (m : FiveMark H a b c d e) :
    ∃ u v w x y : ℚ, FiveMark H u v w x y ∧ u<1 ∧ v<1 ∧ w<1 ∧ x<1 ∧ y<1 := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast m.bounds.1
  let r := 1/(16*(H:ℝ))
  let C := 128*(H:ℝ)^2
  have hr : 0<r := by unfold r;positivity
  have hC : 0<C := by unfold C;positivity
  have he := lt_add_of_pos_right (floorC H) (show 0 < min r (r^2/C) by positivity)
  have hne : (values H).Nonempty := ⟨_,a,b,c,d,e,m,rfl⟩
  obtain ⟨_,⟨u,v,w,x,y,hm,rfl⟩,hnear⟩ := exists_lt_of_csInf_lt hne he
  have hnear' : (w:ℝ)-floorC H < min r (r^2/C) := by linarith
  have hl : cost H w < r^2 := by
    change C*((w:ℝ)-floorC H) < _
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hnear').2
  have h₁ := hm.pair.trans_lt hl
  have h₂ := hm.tail.trans_lt hl
  have h₃ := hm.swap.tail.trans_lt hl
  have hlw : 16*r < (w:ℝ) := by
    have hHw : 1 < (H:ℝ)*w := by exact_mod_cast hm.bounds.2.1
    unfold r
    field_simp
    linarith
  have close (a : ℝ) (h : (a-v)^2 < r^2) : -r < a-v ∧ a-v < r := by
    constructor
    · by_contra! h'
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h')]
    · by_contra! h'
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h')]
  obtain ⟨h₄,h₅⟩ := close _ h₁
  obtain ⟨h₆,h₇⟩ := close _ h₂
  obtain ⟨h₈,h₉⟩ := close _ h₃
  have hsum : (u:ℝ)+v+w+x+y=4 := by exact_mod_cast hm.hs
  have hwu : (w:ℝ)<u+r := by linarith [(lt_min_iff.mp hnear').1,hm.first]
  refine ⟨u,v,w,x,y,hm,?_⟩
  have hcap : (u:ℝ)<1 ∧ (v:ℝ)<1 ∧ (w:ℝ)<1 ∧ (x:ℝ)<1 ∧ (y:ℝ)<1 := by
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  exact_mod_cast hcap

theorem solves_of_mark {N : ℕ} (m : FiveMark ((N:ℚ)+5) a b c d e) : Solves 5 N := by
  obtain ⟨u,v,w,x,y,h,hu,hv,hw,hx,hy⟩ := balance m
  have hn : Normal N [u,v,w,x,y] := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact ⟨h.tag.ha,hu⟩
      · exact ⟨h.tag.hb,hv⟩
      · exact ⟨h.tag.hc,hw⟩
      · exact ⟨h.hd,hx⟩
      · exact ⟨h.he,hy⟩
    · simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one]
      linarith [h.hs]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
      linarith [h.hi]
  exact solves_of_normal N [u,v,w,x,y] hn

end ReciprocalSums.Diophantine.Dyadic
