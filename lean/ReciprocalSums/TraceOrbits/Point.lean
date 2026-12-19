import ReciprocalSums.TraceOrbits.Principal

/-! The residual vertical line and its signed root. Tangencies require no exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

structure Residue (m : k) (f B P Q L u w : k[X]) (x b : k) : Prop where
  hu : P-B*Q=f*u
  hw : cubic m-B^2=f*w
  h₀ : L ∣ P-C b*Q
  h₁ : L ∣ (C b+B)*u-w*Q
  h₂ : L ∣ cubic m-(C b)^2
  he : P^2-cubic m*Q^2=f*L
  hn : f*L ≠ 0
  hl : L.natDegree = 1
  ht : L.eval x = 0
  hb : b ≠ 0
  hpt : b^2 = x*(x-1)*(x-m)

theorem incidence (hf : f.natDegree = 2*r+2) (hd : f ∣ B^2 - cubic m)
    (hp : P.natDegree ≤ r+1) (hq : Q.natDegree = r) (hq0 : Q ≠ 0)
    (hc : f ∣ B*Q-P) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0)
    (hm : P.eval m ≠ 0) :
    ∃ (L u w : k[X]) (x b : k), Residue m f B P Q L u w x b := by
  obtain ⟨L,hl,hL⟩ := reduced_line hf hd hp hq hq0 hc
  obtain ⟨x,hx⟩ := L.exists_root_of_natDegree_eq_one hl
  change L.eval x = 0 at hx
  have he := congrArg (eval x) hL
  simp only [eval_sub,eval_pow,eval_mul,cubic_eval,hx,mul_zero,sub_eq_zero] at he
  have hxp : x*(x-1)*(x-m) ≠ 0 := by
    intro ht
    rw [ht,zero_mul] at he
    have hp0 : P.eval x = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h he
    rcases mul_eq_zero.mp ht with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact h₀ (h ▸ hp0)
      · exact h₁ ((sub_eq_zero.mp h) ▸ hp0)
    exact hm ((sub_eq_zero.mp h) ▸ hp0)
  have hn : f*L≠0 := hL.symm.trans_ne (norm_nonzero m P hq0)
  obtain ⟨u,hu⟩ := show f ∣ P-B*Q by simpa only [neg_sub] using dvd_neg.mpr hc
  obtain ⟨w,hw⟩ := show f ∣ cubic m-B^2 by simpa only [neg_sub] using dvd_neg.mpr hd
  have hf₁ : (P+B*Q)*u-w*Q^2=L := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    linear_combination hL - (P+B*Q)*hu + Q^2*hw
  suffices ∃ b : k, b^2=x*(x-1)*(x-m) ∧
      P.eval x=b*Q.eval x ∧ (b+B.eval x)*u.eval x=w.eval x*Q.eval x by
    obtain ⟨b,hb,hc₀,hc₁⟩ := this
    refine ⟨L,u,w,x,b,hu,hw,linear_dvd hl hx ?_,linear_dvd hl hx ?_,linear_dvd hl hx ?_,
      hL,hn,hl,hx,fun h => hxp (by rw [←hb,h];simp),hb⟩
    · simp [hc₀]
    · simp [hc₁]
    · simp [hb]
  by_cases hq' : Q.eval x = 0
  · have hp' : P.eval x = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h (by simpa [hq'] using he)
    obtain ⟨a,ha,c,hb⟩ := natDegree_eq_one.mp hl
    have hz := congrArg (eval x) (congrArg derivative hL)
    have hder : (derivative L).eval x = a := by rw [←hb];simp
    rw [derivative_sub, derivative_mul, derivative_mul] at hz
    simp only [pow_two,derivative_mul,eval_sub,eval_mul,hx,eval_add,hder,
      hq',hp',mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hz
    have hfx : f.eval x = 0 := (mul_eq_zero.mp hz.symm).resolve_right ha
    refine ⟨-B.eval x,?_,by rw [hp',hq',mul_zero],by simp [hq']⟩
    rw [neg_sq]
    exact (sub_eq_zero.mp (by simpa [hfx] using congrArg (eval x) hw :
      x*(x-1)*(x-m) - B.eval x^2 = 0)).symm
  let b := P.eval x/Q.eval x
  have hb : b*Q.eval x=P.eval x := div_mul_cancel₀ _ hq'
  refine ⟨b,by dsimp [b];rw [div_pow,div_eq_iff (pow_ne_zero 2 hq')]; exact he,hb.symm,?_⟩
  apply mul_left_cancel₀ hq'
  have hz := congrArg (eval x) hf₁
  simp only [eval_sub,eval_mul,eval_pow,eval_add,hx,←hb] at hz
  linear_combination hz

theorem residue (hc : Cert m r f B) :
    ∃ (P Q L u w : k[X]) (x b : k), Residue m f B P Q L u w x b := by
  obtain ⟨hu,h₀,h₁,hm⟩ := hc.dets
  obtain ⟨v,ht,hv⟩ := choose_top hu
  obtain ⟨hq,hq0⟩ := front_degree (ht.trans_ne one_ne_zero)
  exact ⟨_,_,incidence hc.degree_eq hc.congruence (transfer_trim hc.degree_eq hc.monic v hv)
    hq hq0 (transfer_congr f B v) (avoid h₀ ht hv) (avoid h₁ ht hv) (avoid hm ht hv)⟩

end ReciprocalSums.TraceOrbits
