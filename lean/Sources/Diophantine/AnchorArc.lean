import DotsAnchorMove

namespace DotsLift.Chord
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section

def recsum (P : Tri ℝ) := P.1⁻¹ + P.2.1⁻¹ + P.2.2⁻¹
def disc (a b z : ℝ) := (a-z)^2 - 4*(a-z)/(b-z⁻¹)
def arc (a b e z : ℝ) : Tri ℝ :=
  (((a-z) + e*Real.sqrt (disc a b z))/2, ((a-z) - e*Real.sqrt (disc a b z))/2, z)
def live (a b z : ℝ) : Prop := 0<z ∧ 0<a-z ∧ 0<b-z⁻¹ ∧ 0<disc a b z
def Bright (P : Tri ℝ) : Prop := 0<P.1 ∧ 0<P.2.1 ∧ 0<P.2.2

variable {P : Tri ℝ} {a b e z : ℝ}

theorem recsum_form (hp : Bright P) (ha : sum P = a) (hb : recsum P = b) :
    form (a*b) P = 0 := by
  obtain ⟨hx,hy,hz⟩ := hp
  rw [form,ha,← hb]
  unfold dual recsum
  field_simp
  ring

theorem form_recsum (hp : Bright P) (ha : sum P = a) (hf : form (a*b) P = 0) :
    recsum P = b := by
  obtain ⟨hx,hy,hz⟩ := hp
  have hs : 0 < a := by rw [← ha];unfold sum;positivity
  rw [form,ha] at hf
  unfold dual at hf
  unfold recsum
  field_simp
  apply mul_left_cancel₀ hs.ne'
  linear_combination hf

theorem disc_eq (hp : Bright P) (ha : sum P = a) (hb : recsum P = b) :
    disc a b P.2.2 = (P.1-P.2.1)^2 := by
  obtain ⟨hx,hy,_⟩ := hp
  rw [disc,←ha,←hb]
  unfold sum recsum
  rw [add_sub_cancel_right,add_sub_cancel_right]
  field_simp
  ring

theorem at_live (hp : Bright P) (ha : sum P = a) (hb : recsum P = b)
    (hne : P.1 ≠ P.2.1) : live a b P.2.2 := by
  have hd := disc_eq hp ha hb
  obtain ⟨hx,hy,hz⟩ := hp
  refine ⟨hz,?_,?_,by rw [hd]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  · rw [←ha,sum,add_sub_cancel_right];positivity
  · rw [←hb,recsum,add_sub_cancel_right];positivity

theorem arc_sep (hp : Bright P) (ha : sum P = a) (hb : recsum P = b)
    (he : e^2=1) (he' : 0 < e*(P.1-P.2.1)) : arc a b e P.2.2 = P := by
  have hr : e * Real.sqrt (disc a b P.2.2) = P.1-P.2.1 := by
    have hd : disc a b P.2.2 = (e*(P.1-P.2.1))^2 := by
      rw [disc_eq hp ha hb,mul_pow,he,one_mul]
    rw [hd,Real.sqrt_sq he'.le,←mul_assoc,←sq,he,one_mul]
  unfold arc
  rw [hr,←ha,sum,add_sub_cancel_right]
  apply Prod.ext
  · dsimp;ring
  · apply Prod.ext
    · dsimp;ring
    · rfl

theorem arc_sum : sum (arc a b e z) = a := by
  simp only [sum,arc];ring

theorem arc_on (hz : live a b z) (he : e^2 = 1) : form (a*b) (arc a b e z) = 0 := by
  obtain ⟨hz,_,hr,hd⟩ := hz
  have hp : (arc a b e z).1 * (arc a b e z).2.1 = (a-z)/(b-z⁻¹) := by
    have H : (e*Real.sqrt (disc a b z))^2 = (a-z)^2 - 4*(a-z)/(b-z⁻¹) := by
      rw [mul_pow,he,one_mul,Real.sq_sqrt hd.le];rfl
    simp only [arc]
    linear_combination -H / 4
  have hs : (arc a b e z).1 + (arc a b e z).2.1 = a-z := by simp only [arc];ring
  rw [form,arc_sum,dual,hp]
  rw [mul_comm (arc a b e z).2.2 (arc a b e z).1, add_assoc,
    ←add_mul,add_comm (arc a b e z).2.1, hs]
  change a*((a-z)/(b-z⁻¹)+(a-z)*z)-a*b*((a-z)/(b-z⁻¹)*z)=0
  have hs' := div_mul_cancel₀ (a-z) hr.ne'
  have hz' := mul_inv_cancel₀ hz.ne'
  linear_combination -a*z*hs' - a*((a-z)/(b-z⁻¹))*hz'

theorem continuous_disc (hl : live a b z) : ContinuousAt (disc a b) z := by
  have hz := hl.1.ne'
  have hr := hl.2.2.1.ne'
  unfold disc
  fun_prop (disch:=assumption)

theorem live_around (hl : live a b z) : ∀ᶠ t in 𝓝 z, live a b t := by
  have hz := hl.1.ne'
  have hc : ContinuousAt (fun t : ℝ => a-t) z := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => b-t⁻¹) z := by fun_prop (disch:=assumption)
  exact (eventually_gt_nhds hl.1).and
    ((hc.eventually (lt_mem_nhds hl.2.1)).and
      ((hd.eventually (lt_mem_nhds hl.2.2.1)).and
        ((continuous_disc hl).eventually (lt_mem_nhds hl.2.2.2))))

theorem continuous_arc (hl : live a b z) : ContinuousAt (arc a b e) z := by
  have hd := continuous_disc hl
  unfold arc
  fun_prop

theorem bright_around (hp : Bright P) : ∀ᶠ U in 𝓝 P, Bright U := by
  have X : ContinuousAt (fun T : Tri ℝ => T.1) P := by fun_prop
  have Y : ContinuousAt (fun T : Tri ℝ => T.2.1) P := by fun_prop
  have Z : ContinuousAt (fun T : Tri ℝ => T.2.2) P := by fun_prop
  exact (X.eventually (lt_mem_nhds hp.1)).and
    ((Y.eventually (lt_mem_nhds hp.2.1)).and (Z.eventually (lt_mem_nhds hp.2.2)))

theorem local_section (hp : Bright P) (he : e^2=1) (he' : 0 < e*(P.1-P.2.1)) :
    ∀ᶠ U in 𝓝 P, sum U = a → form (a*b) U = 0 → arc a b e U.2.2 = U := by
  have hc : ContinuousAt (fun T : Tri ℝ => e*(T.1-T.2.1)) P := by fun_prop
  filter_upwards [bright_around hp,hc.eventually (lt_mem_nhds he')] with U hU hu hA hF
  exact arc_sep hU hA (form_recsum hU hA hF) he hu

#print axioms recsum_form
#print axioms form_recsum
#print axioms disc_eq
#print axioms at_live
#print axioms arc_sep
#print axioms arc_on
#print axioms continuous_arc
#print axioms local_section
end
end DotsLift.Chord