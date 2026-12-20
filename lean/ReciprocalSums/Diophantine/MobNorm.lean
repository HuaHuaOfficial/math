import ReciprocalSums.Diophantine.MobBlock

/-! Inverting three positive entries and retaining a fourth equal
to an extreme forces a genuine multiplicative midpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.Diophantine.Dyadic.Mobile
open Reciprocal
local notation "d₂" => padicNorm 2
variable {N : ℕ} {a b c d e : ℚ}

theorem norm_sum (hab : d₂ a ≠ d₂ b) (hac : d₂ a ≠ d₂ c) (hbc : d₂ b ≠ d₂ c) :
    d₂ (a+b+c) = max (max (d₂ a) (d₂ b)) (d₂ c) := by
  have h : d₂ (a+b) ≠ d₂ c := by
    rw [padicNorm.add_eq_max_of_ne hab]
    rcases max_choice (d₂ a) (d₂ b) with h|h
    · rwa [h]
    · rwa [h]
  rw [padicNorm.add_eq_max_of_ne h,padicNorm.add_eq_max_of_ne hab]

theorem dual_norm (hab : d₂ a ≠ d₂ b) : d₂ (1/a) ≠ d₂ (1/b) := by
  rw [padicNorm.div,padicNorm.div,padicNorm.one]
  simpa only [one_div,ne_eq,inv_inj] using hab

theorem dpos (ha : 0 < a) : 0 < d₂ a :=
  lt_of_le_of_ne (padicNorm.nonneg a) (padicNorm.ne_zero ha.ne').symm

theorem scale_max (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hab : d₂ a < d₂ b) (hbc : d₂ b < d₂ c) :
    d₂ (scale a b c) = d₂ a * d₂ c := by
  have hi := hab.trans hbc
  have hx : d₂ (1/b) < d₂ (1/a) := by
    rw [padicNorm.div,padicNorm.div,padicNorm.one]
    exact one_div_lt_one_div_of_lt (dpos ha) hab
  have hy : d₂ (1/c) < d₂ (1/b) := by
    rw [padicNorm.div,padicNorm.div,padicNorm.one]
    exact one_div_lt_one_div_of_lt (dpos hb) hbc
  unfold scale
  rw [padicNorm.div,norm_sum hab.ne hi.ne hbc.ne,max_eq_right hab.le,max_eq_right hbc.le,
    norm_sum hx.ne' (hy.trans hx).ne' hy.ne',max_eq_left hx.le,max_eq_left (hy.trans hx).le,
    padicNorm.div,padicNorm.one,div_div_eq_mul_div,div_one,mul_comm]

theorem Bad.geo (h : Bad N a b c a d)
    (hb : (d₂ a < d₂ b ∧ d₂ b < d₂ c) ∨ (d₂ c < d₂ b ∧ d₂ b < d₂ a)) :
    b^2 = a*c := by
  have hx : d₂ (scale a b c) = d₂ a * d₂ c := by
    rcases hb with ⟨hab,hbc⟩|⟨hcb,hba⟩
    · exact scale_max h.ha h.hb h.hc hab hbc
    · rw [show scale a b c=scale c b a by unfold scale;congr 1 <;> ring,
         scale_max h.hc h.hb h.ha hcb hba,mul_comm]
  have hd : d₂ (scale a b c / c)=d₂ a := by
    rw [padicNorm.div,hx,mul_div_cancel_right₀ _ (dpos h.hc).ne']
  have hc : scale a b c / c = a := by
    by_contra h'
    exact h.invert.wheel.wheel.separate h' hd
  have he := (div_eq_iff h.hc.ne').mp hc
  have ⟨pa,pb,pc⟩ : 0<a ∧ 0<b ∧ 0<c := ⟨h.ha,h.hb,h.hc⟩
  unfold scale at he
  have hu := (div_eq_iff (by positivity)).mp he
  have hv : a+b+c = c + a*c/b + a := hu.trans (by field_simp)
  have hi : b = a*c/b := by linarith
  rw [sq]
  exact (eq_div_iff pb.ne').mp hi

theorem ceiling {t : ℚ} (ht : d₂ t ≤ 1) (he : a+a+b+c+d=t)
    (hbc : d₂ b ≠ d₂ c) (hbd : d₂ b ≠ d₂ d) (hcd : d₂ c ≠ d₂ d) (ha : 1 ≤ d₂ a) :
    d₂ b ≤ d₂ a ∧ d₂ c ≤ d₂ a ∧ d₂ d ≤ d₂ a := by
  have h : d₂ (b+c+d) ≤ d₂ a := by
    rw [show b+c+d=t+ -(a+a) by linarith]
    refine (padicNorm.nonarchimedean (p:=2)).trans (max_le (ht.trans ha) ?_)
    rw [padicNorm.neg]
    exact (padicNorm.nonarchimedean (p:=2)).trans (max_le le_rfl le_rfl)
  rw [norm_sum hbc hbd hcd,max_le_iff,max_le_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def Rel (a b c : ℚ) : Prop := b^2=a*c ∨ c^2=a*b

theorem Bad.fork (h : Bad N a a b c d)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) : Rel a b c := by
  have u := h.roll.separate hab
  have v := h.wheel.next.separate hac
  have w := h.wheel.roll.separate hbc
  have r := h.roll.swap5.swap.separate hbd
  have s := h.wheel.wheel.roll.separate hcd
  have he : (d₂ a < d₂ b ∧ d₂ a < d₂ c) ∨ (d₂ b < d₂ a ∧ d₂ c < d₂ a) := by
    rcases le_total 1 (d₂ a) with ha|ha
    · obtain ⟨p,q,-⟩ := ceiling (by exact_mod_cast padicNorm.of_nat (p:=2) 4) h.total w r s ha
      exact Or.inr ⟨lt_of_le_of_ne p u.symm,lt_of_le_of_ne q v.symm⟩
    · have ht : d₂ ((N:ℚ)+5) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p:=2) (N+5)
      have hl : 1 ≤ d₂ (1/a) := by
        rw [padicNorm.div,padicNorm.one,le_div_iff₀ (dpos h.ha),one_mul]
        exact ha
      obtain ⟨p,q,-⟩ := ceiling ht h.inv (dual_norm w) (dual_norm r) (dual_norm s) hl
      rw [padicNorm.div,padicNorm.div,padicNorm.one] at p q
      rw [one_div_le_one_div (dpos h.hc) (dpos h.ha)] at p
      rw [one_div_le_one_div (dpos h.hd) (dpos h.ha)] at q
      exact Or.inl ⟨lt_of_le_of_ne p u,lt_of_le_of_ne q v⟩
  have hm : ((d₂ a < d₂ b ∧ d₂ b < d₂ c) ∨ (d₂ c < d₂ b ∧ d₂ b < d₂ a)) ∨
       ((d₂ a < d₂ c ∧ d₂ c < d₂ b) ∨ (d₂ b < d₂ c ∧ d₂ c < d₂ a)) := by
    rcases lt_or_gt_of_ne w with hw|hw <;> rcases he with he|he <;> tauto
  exact hm.imp h.wheel.outer.geo h.wheel.outer.next.geo

end ReciprocalSums.Diophantine.Dyadic.Mobile
