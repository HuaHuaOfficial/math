import ReciprocalSums.LevelStructures.CrossKReduction
import ReciprocalSums.LevelStructures.CrossKFrob
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.LevelStructures.CrossKAction
import ReciprocalSums.Descent.SplitPrimes.FrobTrace

/-! The integral trace limit for the original three-root curve.
No comparison with an auxiliary two-isogenous model is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.TrueTrace
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Center.Receiver.TraceLift (matrix_eq discrepancy)
open Filter
open scoped Classical Topology
variable {α β : ℚ} {ℓ : ℕ} {γ : Γ ℚ} (V : Axes (Geom α β))
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

section Prime
variable [hpℓ : Fact ℓ.Prime]

include ha hb hab in
theorem geometric (hf : AbsoluteFrob ℓ γ) (h₂ : 2<ℓ)
    (hα : α.den<ℓ) (hβ : β.den<ℓ) (hc : Series.cover α β<ℓ)
    (n : ℕ) (x : Geom α β) (hx : (2^n:ℕ) • x=0) :
    rho α β γ (rho α β γ x)+(ℓ:ℤ) • x=
      Series.pointTrace (E α β) ℓ • rho α β γ x := by
  have hn : ¬ ℓ ∣ Series.cover α β :=
    fun h => hc.not_ge (Nat.le_of_dvd (Series.cover_pos ha hb hab) h)
  obtain ⟨hd,ht⟩ := Series.away ha hb hab hn
  have ht' : Series.pointTrace (E α β) ℓ = Series.trace (muBar α ℓ) (muBar β ℓ) :=
    congrArg Prod.fst ht
  obtain ⟨k,hk,hchar,halg,ρ,hr⟩ := ReciprocalSums.EllipticCurves.Good.choose_place hf
  obtain ⟨F,hF⟩ := Triad.reduce ha hb hab hα hβ hd hr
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
theorem good_trace (hf : AbsoluteFrob ℓ γ) (h₂ : 2<ℓ)
    (hα : α.den<ℓ) (hβ : β.den<ℓ) (hc : Series.cover α β<ℓ) :
    ‖(Series.pointTrace (E α β) ℓ:ℤ_[2])-(action V γ).trace‖ ≤
      ‖(ℓ:ℤ_[2])-(action V γ).det‖ := by
  have hh := matrix_eq V (matrix_spec V (rho α β) γ) ℓ (Series.pointTrace (E α β) ℓ)
    (geometric ha hb hab hf h₂ hα hβ hc)
  rw [Int.cast_natCast] at hh
  exact discrepancy hh (B:=action V γ⁻¹) (by rw [←map_mul,mul_inv_cancel,map_one])

end Prime

include ha hb hab in
theorem limit {I : Type} {L : Filter I} {p : I → ℕ} [∀i,Fact (p i).Prime]
    {g : I → Γ ℚ} {τ : Γ ℚ} (hp : Tendsto p L atTop)
    (hr : ∀ n,∀ᶠ i in L,p i ≡ 1 [MOD (2^n)])
    (hf : ∀ᶠ i in L,AbsoluteFrob (p i) (g i))
    (hg : Tendsto (fun i=>action V (g i)) L (𝓝 (action V τ)))
    (hd : (action V τ).det=1) :
    Tendsto (fun i=>(Series.pointTrace (E α β) (p i):ℤ_[2])) L (𝓝 (action V τ).trace) := by
  have ht : Tendsto (fun i=>(action V (g i)).trace) L (𝓝 (action V τ).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp hg
  have hv : Tendsto (fun i=>(action V (g i)).det) L (𝓝 1) := by
    rw [←hd]
    exact (continuous_id.matrix_det.tendsto _).comp hg
  have hm := ((ReciprocalSums.DescentCohomology.Turn.prime hr).sub hv).norm
  rw [sub_self,norm_zero] at hm
  have he : Tendsto (fun i=>(Series.pointTrace (E α β) (p i):ℤ_[2])-
      (action V (g i)).trace) L (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hm
    filter_upwards [hf,hp.eventually (eventually_gt_atTop 2),
      hp.eventually (eventually_gt_atTop α.den),hp.eventually (eventually_gt_atTop β.den),
      hp.eventually (eventually_gt_atTop (Series.cover α β))] with i hhi hi hα hβ hc
    exact good_trace V ha hb hab hhi hi hα hβ hc
  simpa only [sub_add_cancel,zero_add] using he.add ht

end ReciprocalSums.CrossPrime.Triad.TrueTrace
