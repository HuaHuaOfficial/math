import ReciprocalSums.GaloisActions.CrossGGood
import ReciprocalSums.LevelStructures.CrossKReduction
import ReciprocalSums.LevelStructures.CrossKAction

/-! Frobenius at every odd prime of good reduction. A rational
rescaling is used only on this fibre, and the minimal Euler coefficient
is compared through the very same integral model. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Clean
open ReciprocalSums.Selmer (Γ ι)
open ReciprocalSums.EllipticCurves.Good (Sp)
open ReciprocalSums.EllipticCurves.TateImage (Residual muBar)
open ReciprocalSums.EllipticCurves.Inert (subfield)
open ReciprocalSums.Frobenius
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open scoped Classical
variable {α β r m b:ℚ} {p ℓ:ℕ} {γ:Γ ℚ}

theorem same_pair (ha : α≠0) (hb : β≠0) (hab : α≠β) (hr:r≠0) (p:ℕ) [Fact p.Prime] :
    Series.pairAt (E α β) p=Series.pairAt (E (r^2*α) (r^2*β)) p := by
  have hh: r^2≠0:=pow_ne_zero 2 hr
  have h' : r^2*α≠r^2*β:=fun e=>hab (mul_left_cancel₀ hh e)
  have : (E α β).IsElliptic:=elliptic ha hb hab
  have : (E (r^2*α) (r^2*β)).IsElliptic:=elliptic (mul_ne_zero hh ha) (mul_ne_zero hh hb) h'
  let W:WeierstrassCurve ℚ_[p]:=(E α β).baseChange ℚ_[p]
  let W':WeierstrassCurve ℚ_[p]:=(E (r^2*α) (r^2*β)).baseChange ℚ_[p]
  have : W'.IsElliptic := by
    change ((E (r^2*α) (r^2*β)).map (algebraMap ℚ ℚ_[p])).IsElliptic
    infer_instance
  have hr' : (algebraMap ℚ ℚ_[p] r)≠0:=
    (map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr hr
  let u:VariableChange ℚ_[p]:=⟨(Units.mk0 _ hr')⁻¹,0,0,0⟩
  have hu:u • W=W':=by
    ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,E,W,W',u,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      inv_inv,Units.val_mk0,map_zero,map_neg,map_mul,map_add,map_pow] <;> ring
  have h:IsModel W' (model ℤ_[p] W'):=isModel _ _
  have h₁:IsModel W (model ℤ_[p] W'):=by
    obtain ⟨v,hv⟩:=h.iso
    exact ⟨⟨v*u,by rw [mul_smul,hu,hv]⟩,h.eco⟩
  exact (Series.reduced (W:=E α β) h₁).trans
    (Series.reduced (W:=E (r^2*α) (r^2*β)) h).symm

private theorem rat_away {k : Type} [Field k] [Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (h : ¬p∣m.den) :
    Sp ρ (ι ℚ m) (subfield k (muBar m p)) := by
  have hd : (m.den:k)≠0 := mt (CharP.cast_eq_zero_iff k p _).mp h
  refine ⟨(m.num:ZI),(m.den:ZI),by rw [map_natCast]; exact hd,?_,?_⟩
  · have he : ι ℚ m=(m.num:AA)/(m.den:AA) := by
      simpa only [map_div₀,map_intCast,map_natCast] using (congrArg (ι ℚ) m.num_div_den).symm
    rw [map_intCast,map_natCast,he]
    exact (mul_div_cancel₀ _ (by exact_mod_cast m.den_ne_zero : (m.den:AA)≠0)).symm
  rw [map_intCast,map_natCast,muBar,map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ hd]


section
variable [hpℓ:Fact ℓ.Prime]

theorem reduce_away {k:Type} [Field k] [CharP k ℓ] {ρ: ZI →+* k} (ha:α≠0) (hb:β≠0) (hab:α≠β) (hα:¬ℓ∣α.den) (hβ:¬ℓ∣β.den)
    (h : (E (muBar α ℓ) (muBar β ℓ)).Δ≠0) (hg:Residual ℓ γ ρ) :
    ∃ f:Geom α β →+ fiber α β ℓ k, Reduction α β ℓ ρ γ f := by
  have hx := rat_away ρ hα
  have hy := rat_away ρ hβ
  have he := good_fiber k h
  have hu := (map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr ha
  have hv := (map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hb
  have hw : ι ℚ α≠ι ℚ β := fun h => hab ((ι ℚ).injective h)
  have hc := delta_ne hu hv hw
  obtain ⟨f,hf⟩ := specialization (ℓ:=ℓ) hx hy hc he (halve hu hv hw)
  exact ⟨f,hg,hf,exact_two hx hy hc he hf,frob_eq hf hg,fun _ hi => inertia_eq hf hi⟩

variable (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
include ha hb hab in
theorem on_cover (hf : AbsoluteFrob ℓ γ) (h₂ : 2<ℓ)
    (hn:¬ℓ∣Series.cover α β)
    (n : ℕ) (x : Geom α β) (hx : (2^n:ℕ) • x=0) :
    rho α β γ (rho α β γ x)+(ℓ:ℤ) • x=
      Series.pointTrace (E α β) ℓ • rho α β γ x := by
  obtain ⟨hd,ht⟩ := Series.away ha hb hab hn
  have ht' : Series.pointTrace (E α β) ℓ = Series.trace (muBar α ℓ) (muBar β ℓ) :=
    congrArg Prod.fst ht
  obtain ⟨k,hk,hchar,halg,ρ,hr⟩ := ReciprocalSums.EllipticCurves.Good.choose_place hf
  simp only [Series.cover,hpℓ.out.dvd_mul,not_or] at hn
  obtain ⟨⟨⟨⟨_,hα⟩,hβ⟩,_⟩,_⟩:=hn
  obtain ⟨F,hF⟩ := reduce_away ha hb hab hα hβ hd hr
  rw [ht',←sub_eq_zero]
  apply hF.special.inj_tors n
  · have h₁ : (2^n:ℕ) • rho α β γ x=0 := by rw [←map_nsmul,hx,map_zero]
    have h₂' : (2^n:ℕ) • rho α β γ (rho α β γ x)=0 := by rw [←map_nsmul,h₁,map_zero]
    rw [smul_sub,smul_add,h₂',smul_comm (2^n:ℕ) (ℓ:ℤ),hx,smul_zero,
        smul_comm (2^n:ℕ) (Series.trace (muBar α ℓ) (muBar β ℓ)),h₁,smul_zero,add_zero,sub_zero]
  change F (G5.CTSk.act (stable α β) γ (G5.CTSk.act (stable α β) γ x)+(ℓ:ℤ) • x-
    Series.trace (muBar α ℓ) (muBar β ℓ) • G5.CTSk.act (stable α β) γ x)=0
  rw [map_sub,map_add,map_zsmul,map_zsmul,hF.frobenius,hF.frobenius,sub_eq_zero,
    natCast_zsmul]
  exact Series.counted_power h₂ hd (F x)


include ha hb hab in
theorem true_frob (hf:AbsoluteFrob ℓ γ) (h₂:2<ℓ) (ho:¬ℓ∣Geometry.bad α β)
    (n:ℕ) (x:Geom α β) (hx:(2^n:ℕ) • x=0) :
    G5.CTSk.act (stable α β) γ (G5.CTSk.act (stable α β) γ x)+(ℓ:ℤ) • x=
      Series.pointTrace (E α β) ℓ • G5.CTSk.act (stable α β) γ x := by
  obtain ⟨r,hr,hr'⟩ := Series.clean_scale ha hb hab h₂.ne'
    (mt ((Series.supports ha hb hab).2 ℓ h₂.ne').mp ho)
  obtain ⟨f,hf',hact⟩ := rational_scale (α:=α) (β:=β) hr
  have h₀:r^2≠0:=pow_ne_zero 2 hr
  have hd:r^2*α≠r^2*β:=fun e=>hab (mul_left_cancel₀ h₀ e)
  have ht:Series.pointTrace (E α β) ℓ=Series.pointTrace (E (r^2*α) (r^2*β)) ℓ:=
    congrArg Prod.fst (same_pair ha hb hab hr ℓ)
  apply hf'
  rw [map_add,map_zsmul,map_zsmul,hact,hact,ht]
  exact on_cover (mul_ne_zero h₀ ha) (mul_ne_zero h₀ hb) hd hf h₂ hr' n (f x)
    (by rw [←map_nsmul,hx,map_zero])

end
end ReciprocalSums.CrossPrime.Triad.Clean
end
