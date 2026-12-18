import DotsMobNorm
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace DotsDyadic.Mobile
open Reciprocal
local notation "d₂" => padicNorm 2
variable {N : ℕ} {a b c d e : ℚ}


theorem no_cycle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbc : b ≠ c) (hcd : c ≠ d)
    (bc : b^2 = a*c) (bd : Rel a b d) (cd : Rel a c d) : False := by
  have db : d^2 = a*b := bd.resolve_left (fun e => hcd (mul_left_cancel₀ ha.ne' (bc.symm.trans e)))
  have dc : c^2 = a*d := cd.resolve_right (fun e => hbc (mul_left_cancel₀ ha.ne' (db.symm.trans e)))
  have hz : (b-c)^2*(a+2*(b+c)) + (c-d)^2*(a+2*(c+d)) + (d-b)^2*(a+2*(d+b))=0 := by
    linear_combination 2*(2*b-c-d)*bc + 2*(2*c-b-d)*dc + 2*(2*d-b-c)*db
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hbc)
  exact (show 0 < (b-c)^2*(a+2*(b+c)) + (c-d)^2*(a+2*(c+d)) + (d-b)^2*(a+2*(d+b))
    by positivity).ne hz.symm

theorem Bad.four (h : Bad N a a b c d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have bd := h.outer.fork hab had hbd hbc hcd.symm
  have cd := h.push.fork hac had hcd hbc.symm hbd.symm
  rcases h.fork hab hac hbc hbd hcd with h'|h'
  · exact no_cycle h.ha h.hc h.hd h.he hbc hcd h' bd cd
  · exact no_cycle h.ha h.hd h.hc h.he hbc.symm hbd h' cd bd

def Triple (a b c : ℚ) : Prop := a^2=b*c ∨ b^2=a*c ∨ c^2=a*b

theorem mid (ha : a≠b) (hb : b≠c) (hc : a≠c) :
    ((b<a ∧ a<c) ∨ (c<a ∧ a<b)) ∨
    ((a<b ∧ b<c) ∨ (c<b ∧ b<a)) ∨
    ((a<c ∧ c<b) ∨ (b<c ∧ c<a)) := by
  grind

theorem Bad.pair_gp (h : Bad N a a b b c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Triple a b c := by
  have hr := h.wheel.push
  have h1 := hr.separate hab
  have h2 := hr.roll.separate hbc
  have h3 := hr.next.separate hac
  rcases mid h1 h2 h3 with h'|h'|h'
  · exact Or.inl (h.roll.outer.wheel.geo h')
  · exact Or.inr (Or.inl (hr.geo h'))
  · exact Or.inr (Or.inr (hr.next.geo h'))

end DotsDyadic.Mobile
#print axioms DotsDyadic.Mobile.Bad.four
#print axioms DotsDyadic.Mobile.Bad.pair_gp
