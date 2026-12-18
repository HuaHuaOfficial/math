import DotsOrbitSpan

/-! The score derivative is recovered from exact finite differences on two sides.
No differentiability of a chosen inverse is needed. -/
namespace DotsLift.Cloud
open DotsLift.Chord DotsLift.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


theorem root_of_balance {W : ℝ → ℝ} {z : ℝ} (hc : ContinuousAt W z)
    (h : ∀ᶠ t in 𝓝 z, 0 ≤ W t * (t-z)) : W z = 0 := by
  rcases lt_trichotomy (W z) 0 with h₁|h₁|h₁
  · have p : ∀ᶠ t in 𝓝[>] z, (0 ≤ W t * (t-z) ∧ W t < 0) ∧ z<t :=
      ((h.and (hc.eventually (gt_mem_nhds h₁))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
    obtain ⟨t,⟨ht,hw⟩,hz⟩ := p.exists
    exact False.elim ((mul_neg_of_neg_of_pos hw (sub_pos.mpr hz)).not_ge ht)
  · exact h₁
  have p : ∀ᶠ t in 𝓝[<] z, (0 ≤ W t * (t-z) ∧ 0 < W t) ∧ t<z :=
    ((h.and (hc.eventually (lt_mem_nhds h₁))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨t,⟨ht,hw⟩,hz⟩ := p.exists
  exact False.elim ((mul_neg_of_pos_of_neg hw (sub_neg.mpr hz)).not_ge ht)

theorem inverse_swing {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    (u*v)⁻¹ * (v-u) = u⁻¹ - v⁻¹ := by
  field_simp

theorem exact_slope {p q r P Q R : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hu : 0<P) (hv : 0<Q) (hw : 0<R)
    (hs : P+Q+R=p+q+r) (ht : P⁻¹+Q⁻¹+R⁻¹=p⁻¹+q⁻¹+r⁻¹) (l m n : ℝ) :
    ((n-l)*((q*Q)⁻¹-(p*P)⁻¹) - (m-l)*((r*R)⁻¹-(p*P)⁻¹))*(R-r) =
      ((q*Q)⁻¹-(p*P)⁻¹)*(l*(P-p)+m*(Q-q)+n*(R-r)) := by
  have h₁ : (p*P)⁻¹*(P-p)+(q*Q)⁻¹*(Q-q)+(r*R)⁻¹*(R-r)=0 := by
    rw [inverse_swing hp hu,inverse_swing hq hv,inverse_swing hr hw]
    linear_combination -ht
  linear_combination -(m-l)*h₁ + (m*(p*P)⁻¹-l*(q*Q)⁻¹)*hs


theorem tri_slope_local {p q r l m n : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hpq : q<p) (U : ℝ → Tri ℝ) (he : U r = (p,q,r)) (hc : ContinuousAt U r)
    (h : ∀ᶠ t in 𝓝 r, 0<(U t).1 ∧ 0<(U t).2.1 ∧ 0<t ∧
      (U t).1+(U t).2.1+t=p+q+r ∧ (U t).1⁻¹+(U t).2.1⁻¹+t⁻¹=p⁻¹+q⁻¹+r⁻¹ ∧
      0 ≤ l*((U t).1-p)+m*((U t).2.1-q)+n*(t-r)) :
    (n-l)*((q*q)⁻¹-(p*p)⁻¹) - (m-l)*((r*r)⁻¹-(p*p)⁻¹)=0 := by
  let D : ℝ → ℝ := fun t => (q*(U t).2.1)⁻¹-(p*(U t).1)⁻¹
  let W : ℝ → ℝ := fun t => (n-l)*D t-(m-l)*((r*t)⁻¹-(p*(U t).1)⁻¹)
  have h₁ : ContinuousAt (fun t => (p*(U t).1)⁻¹) r :=
    (continuousAt_const.mul hc.fst).inv₀ (by change p*(U r).1 ≠ 0; rw [he];exact (mul_pos hp hp).ne')
  have h₂ : ContinuousAt (fun t => (q*(U t).2.1)⁻¹) r :=
    (continuousAt_const.mul hc.snd.fst).inv₀ (by change q*(U r).2.1 ≠ 0; rw [he];exact (mul_pos hq hq).ne')
  have h₃ : ContinuousAt (fun t => (r*t)⁻¹) r :=
    (continuousAt_const.mul continuousAt_id).inv₀ (mul_pos hr hr).ne'
  have hd : ContinuousAt D r := h₂.sub h₁
  have hw : ContinuousAt W r := (continuousAt_const.mul hd).sub
    (continuousAt_const.mul (h₃.sub h₁))
  have dd : 0<D r := by
    unfold D
    rw [he]
    apply sub_pos.mpr
    simpa only [one_div] using one_div_lt_one_div_of_lt (mul_pos hq hq) (mul_lt_mul hpq hpq.le hq hp.le)
  have hh : ∀ᶠ t in 𝓝 r, 0 ≤ W t*(t-r) := by
    filter_upwards [h,hd.eventually (lt_mem_nhds dd)] with t ht hdt
    obtain ⟨hp',hq',ht',ha,hb,hc⟩ := ht
    have e := exact_slope (P:=(U t).1) (Q:=(U t).2.1) (R:=t) hp hq hr hp' hq' ht' ha hb l m n
    exact (mul_nonneg (show 0 ≤ D t from hdt.le) hc).trans_eq e.symm
  have E : W r = 0 := root_of_balance hw hh
  unfold W D at E
  rw [he] at E
  exact E

theorem tri_slope {p q r l m n : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r) (hpq : q<p)
    (h : ∀ U : Tri ℝ, Bright U → U.1 ≠ U.2.1 → sum U=p+q+r → recsum U=p⁻¹+q⁻¹+r⁻¹ →
      0 ≤ l*(U.1-p)+m*(U.2.1-q)+n*(U.2.2-r)) :
    (n-l)*((q*q)⁻¹-(p*p)⁻¹) - (m-l)*((r*r)⁻¹-(p*p)⁻¹)=0 := by
  let A := p+q+r
  let B := p⁻¹+q⁻¹+r⁻¹
  let U := arc A B 1
  have hp' : Bright (p,q,r) := ⟨hp,hq,hr⟩
  have hz : live A B r := at_live (P:=(p,q,r)) (a:=A) (b:=B) hp' rfl rfl hpq.ne'
  have he : U r = (p,q,r) := arc_sep (P:=(p,q,r)) (a:=A) (b:=B) hp' rfl rfl
    (one_pow 2 : (1:ℝ)^2=1) (by simpa only [one_mul] using sub_pos.mpr hpq)
  apply tri_slope_local hp hq hr hpq U he (continuous_arc (e:=1) hz)
  filter_upwards [live_around hz] with t ht
  have ha : sum (U t) = A := arc_sum (a:=A) (b:=B) (e:=1) (z:=t)
  obtain ⟨b,s⟩ := arc_bright (a:=A) (b:=B) (z:=t) ht (one_pow 2 : (1:ℝ)^2=1)
  have ne : (U t).1 ≠ (U t).2.1 := sub_ne_zero.mp (right_ne_zero_of_mul s.ne')
  have rs : recsum (U t) = B := form_recsum (P:=U t) (a:=A) (b:=B) b ha
    (arc_on ht (one_pow 2 : (1:ℝ)^2=1))
  exact ⟨b.1,b.2.1,ht.1,ha,rs,h (U t) b ne ha rs⟩

#print axioms root_of_balance
#print axioms exact_slope
#print axioms tri_slope_local
#print axioms tri_slope
end
end DotsLift.Cloud
