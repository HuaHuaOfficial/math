import G5Boundary

/-! A single small rectangle lifts to all higher dimensions simultaneously.
The dilation is independent of the desired number of terms. -/
set_option autoImplicit false

namespace DotsExact
open Reciprocal

def Zone (d a : ℚ) : Prop := (1-d)*(1-d/3) < a ∧ a < 1

structure Seed (N : ℕ) (d a b c e : ℚ) : Prop where
  hd : 0 < d
  hd' : d < 1/14
  ha : Zone d a
  hb : Zone d b
  hc : Zone d c
  he : Zone d e
  sum : a+b+c+e = 4*(1-d)
  lower : 4/(1-d) ≤ 1/a+1/b+1/c+1/e
  invsum : 1/a+1/b+1/c+1/e+1/(4*d) = (N:ℚ)+5

variable {N : ℕ} {d a b c e : ℚ}

lemma Zone.bounds (ha : Zone d a) (hd : d < 1/14) : 0 < a ∧ a < 1 ∧ 1/a ≤ 4/3 := by
  have h : 3/4 < a := by nlinarith [ha.1,sq_nonneg d]
  have h0 : 0 < a := by linarith
  exact ⟨h0,ha.2,(div_le_iff₀ h0).mpr (by linarith)⟩

/-- Append k copies of 1 and invert the four corners and the new coordinates
with one common multiplier. Both sums increase by k, with strict positivity.
The real inequalities here are simultaneous on the entire rational range 1 ≤ k ≤ 2. -/
theorem Seed.reflect (h : Seed N d a b c e) (k : ℚ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    ∃ r : ℚ, 1/2 ≤ r ∧ r < 1 ∧
    (∀ y : ℚ, Zone d y → 0 < r/y ∧ r/y < 1) ∧
    r/a + r/b + r/c + r/e + k*r + 4*d = 4+k ∧
    1/(r/a)+1/(r/b)+1/(r/c)+1/(r/e)+k/r+1/(4*d)=(N:ℚ)+5+k := by
  let v := 1/a+1/b+1/c+1/e
  have hu : v ≤ 16/3 := by
    unfold v
    linarith [(h.ha.bounds h.hd').2.2,(h.hb.bounds h.hd').2.2,
      (h.hc.bounds h.hd').2.2,(h.he.bounds h.hd').2.2]
  have hd := h.hd
  have hd' := h.hd'
  have hd1 : 0 < 1-d := by linarith
  have hv : 4 ≤ (1-d)*v := by
    rw [mul_comm]
    exact (div_le_iff₀ hd1).mp h.lower
  have hvk : 0 < v+k := by
    have : 0 < v := (div_pos (by norm_num : (0:ℚ)<4) hd1).trans_le h.lower
    linarith
  let r := (4*(1-d)+k)/(v+k)
  have hhalf : 1/2 ≤ r := by
    unfold r
    exact (le_div_iff₀ hvk).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  have hr : r ≤ (1-d)*(1-d/3) := by
    apply (div_le_iff₀ hvk).mpr
    have h₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-d/3 by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hk') hd.le
    have h₃ := mul_nonneg (show 0 ≤ k by linarith) (sq_nonneg d)
    linarith
  have hid : r*(v+k) = 4*(1-d)+k := div_mul_cancel₀ _ hvk.ne'
  refine ⟨r,hhalf,lt_trans (hr.trans_lt h.ha.1) h.ha.2,?_,?_,?_⟩
  · intro y hy
    have hy0 := (hy.bounds hd').1
    exact ⟨div_pos hr0 hy0, (div_lt_one hy0).mpr (hr.trans_lt hy.1)⟩
  · unfold v at hid
    simp only [mul_add,mul_one_div] at hid
    linarith
  · have h' : (a+b+c+e+k)/r = v+k := by
      rw [div_eq_iff hr0.ne',h.sum,mul_comm (v+k),hid]
    rw [add_div,add_div,add_div,add_div] at h'
    simp only [one_div,inv_div]
    simp only [v,one_div] at h'
    have hi := h.invsum
    simp only [one_div] at hi
    linarith

theorem Seed.family (h : Seed N d a b c e) :
    ∀ n : ℕ, 5 ≤ n → Solves n N := by
  have h4 : 0 < 4*d ∧ 4*d < 1 := by constructor <;> linarith [h.hd,h.hd']
  have h5 : Solves 5 N := by
    apply solves_of_normal N [a,b,c,e,4*d]
    refine ⟨?_,?_,?_⟩
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      have hb : ∀ x : ℚ, Zone d x → 0 < x ∧ x < 1 :=
        fun x hx => ⟨(hx.bounds h.hd').1,hx.2⟩
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · exact hb _ h.ha
      · exact hb _ h.hb
      · exact hb _ h.hc
      · exact hb _ h.he
      · exact h4
    · norm_num [List.sum_cons]; linarith [h.sum]
    · have hi := h.invsum
      norm_num [List.sum_cons] at hi ⊢; linarith
  have h6 : Solves 6 N := by
    obtain ⟨r,hl,hu,hpos,hs,hi⟩ := h.reflect 1 le_rfl (by norm_num)
    apply solves_of_normal N [r,r/a,r/b,r/c,r/e,4*d]
    refine ⟨?_,?_,?_⟩
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by linarith,hu⟩
      · exact hpos _ h.ha
      · exact hpos _ h.hb
      · exact hpos _ h.hc
      · exact hpos _ h.he
      · exact h4
    · norm_num [List.sum_cons]; linarith
    · norm_num [List.sum_cons] at hi ⊢; linarith
  have h7 : ∀ m : ℕ, Solves (7+m) N := by
    intro m
    obtain ⟨r,hl,hu,hpos,hs,hi⟩ := h.reflect 2 (by norm_num) le_rfl
    apply solves_lift N m r r (1-r) [r/a,r/b,r/c,r/e,4*d]
    · refine ⟨?_,?_,?_⟩
      · intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact ⟨by linarith,hu⟩
        · exact ⟨by linarith,hu⟩
        · exact hpos _ h.ha
        · exact hpos _ h.hb
        · exact hpos _ h.hc
        · exact hpos _ h.he
        · exact h4
      · norm_num [List.sum_cons]; linarith
      · norm_num [List.sum_cons] at hi ⊢
        rw [show 2/r = r⁻¹ + r⁻¹ by ring] at hi
        linarith
    · refine ⟨sub_pos.mpr hu,hl,hl,by linarith,by linarith,?_⟩
      rw [sub_self,abs_zero,zero_mul]
      linarith
  have hall : ∀ m : ℕ, Solves (5+m) N ∧ Solves (6+m) N := by
    intro m
    induction m with
    | zero => exact ⟨h5,h6⟩
    | succ m ih =>
      rw [show 5+(m+1)=6+m by omega,show 6+(m+1)=7+m by omega]
      exact ⟨ih.2,h7 m⟩
  intro n hn
  simpa only [show 5+(n-5)=n by omega] using (hall (n-5)).1

end DotsExact
#print axioms DotsExact.Seed.reflect
#print axioms DotsExact.Seed.family

