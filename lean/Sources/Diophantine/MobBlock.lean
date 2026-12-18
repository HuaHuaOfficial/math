import DotsDyadicDirect
/-! No subdivision by N or height: all arguments use the same two sums. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace DotsDyadic.Mobile
open Reciprocal
local notation "d₂" => padicNorm 2
variable {N : ℕ} {a b c d e : ℚ}

structure Bad (N : ℕ) (a b c d e : ℚ) : Prop where
  no : ¬ Solves 5 N
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  total : a+b+c+d+e=4
  inv : 1/a+1/b+1/c+1/d+1/e=(N:ℚ)+5

theorem Bad.separate (h : Bad N a b c d e) (hn : a≠b) :
    d₂ a ≠ d₂ b := by
  intro he
  let f : Fin 5 → ℚ := ![a,b,c,d,e]
  have hp : ∀ i, 0 < f i := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h.ha,h.hb,h.hc,h.hd,h.he,fun i => Fin.elim0 i⟩
  have hs : ∑ i, f i = 4 := by
    simpa [f,Fin.sum_univ_succ,add_assoc] using h.total
  have ht : ∑ i, 1 / f i = (N:ℚ)+5 := by
    simpa [f,Fin.sum_univ_succ,add_assoc] using h.inv
  exact h.no (of_collision f hp hs ht (i:=0) (j:=1) hn he)

theorem Bad.swap (h : Bad N a b c d e) : Bad N b a c d e :=
  ⟨h.no,h.hb,h.ha,h.hc,h.hd,h.he,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.roll (h : Bad N a b c d e) : Bad N b c a d e :=
  ⟨h.no,h.hb,h.hc,h.ha,h.hd,h.he,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.wheel (h : Bad N a b c d e) : Bad N b c d e a :=
  ⟨h.no,h.hb,h.hc,h.hd,h.he,h.ha,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.push (h : Bad N a b c d e) : Bad N a b d e c :=
  ⟨h.no,h.ha,h.hb,h.hd,h.he,h.hc,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.next (h : Bad N a b c d e) : Bad N a c b d e :=
  ⟨h.no,h.ha,h.hc,h.hb,h.hd,h.he,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.outer (h : Bad N a b c d e) : Bad N a b c e d :=
  ⟨h.no,h.ha,h.hb,h.hc,h.he,h.hd,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.free (h : Bad N a b c d e) : Bad N a c d e b :=
  ⟨h.no,h.ha,h.hc,h.hd,h.he,h.hb,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.swap4 (h : Bad N a b c d e) : Bad N d b c a e :=
  ⟨h.no,h.hd,h.hb,h.hc,h.ha,h.he,by linarith [h.total],by linarith [h.inv]⟩

theorem Bad.swap5 (h : Bad N a b c d e) : Bad N e b c d a :=
  ⟨h.no,h.he,h.hb,h.hc,h.hd,h.ha,by linarith [h.total],by linarith [h.inv]⟩

def scale (a b c : ℚ) : ℚ := (a+b+c)/(1/a+1/b+1/c)

theorem Bad.scale_pos (h : Bad N a b c d e) : 0 < scale a b c := by
  have ⟨ha,hb,hc⟩ : 0<a ∧ 0<b ∧ 0<c := ⟨h.ha,h.hb,h.hc⟩
  unfold scale
  positivity

theorem Bad.invert (h : Bad N a b c d e) :
    Bad N (scale a b c / a) (scale a b c / b) (scale a b c / c) d e := by
  have hs := h.scale_pos
  refine ⟨h.no,div_pos hs h.ha,div_pos hs h.hb,div_pos hs h.hc, h.hd,h.he,?_,?_⟩
  · have hp := h.ha
    have hq := h.hb
    have hr := h.hc
    have hx : scale a b c * (1/a+1/b+1/c) = a+b+c :=
      div_mul_cancel₀ _ (by positivity)
    rw [mul_add,mul_add,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,mul_one] at hx
    linarith [h.total]
  · have ho := h.ha
    have hp := h.hb
    have hq := h.hc
    have hx : (a+b+c)/scale a b c=1/a+1/b+1/c := by
      unfold scale
      rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    rw [add_div,add_div] at hx
    rw [div_div_eq_mul_div,div_div_eq_mul_div,div_div_eq_mul_div,one_mul,one_mul,one_mul]
    linarith [h.inv]

end DotsDyadic.Mobile
#print axioms DotsDyadic.Mobile.Bad.invert
#print axioms DotsDyadic.Mobile.Bad.separate