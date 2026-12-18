import DotsModelDescent
import DotsCMCuspDiff

/-! Red50. The actual Landing three-coordinate model in two j-invariants.
The remaining assumptions here are periods and translated cusp growth,
not a projective parametrization or even prior algebraicity of the germ. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace DotsCurve.Center.Receiver.CM.Return.Landing
open DotsMod QSeries Velu UpperHalfPlane PeriodPair Filter Topology
open scoped MatrixGroups Classical

def finite_cusps (F : ℂ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ),
    (∀ᶠ z : ℍ in atImInfty, AnalyticAt ℂ (fun w : ℂ => F ↑(γ • ofComplex w)) ↑z) ∧
      ∃ n : ℕ, IsBoundedAtImInfty (fun z : ℍ => ModularForm.discriminant z ^ n * F ↑(γ • z))

variable {N : ℕ} {m δ : ℚ} {b : ℕ → ℤ} {L : PeriodPair} {a d : ℂ}

theorem jet_source (hN : 1<N) (F : ℂ → ℂ) (k : ℕ)
    (hm : MeromorphicOn F {z : ℂ | 0<z.im})
    (hi : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, F ↑(γ • z) = F ↑z)
    (ht : finite_cusps F)
    (hj : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty, (qt ↑z)^k * F ↑z = A (qt ↑z)) :
    ∃ p q : DotsMod.Pair ℤ, ∀ᶠ z : ℍ in atImInfty, iev (second hN) z q ≠ 0 ∧
      iev (second hN) z p = iev (second hN) z q * F ↑z := by
  let f : ℍ → ℂ := fun z => F ↑z
  have hf (z : ℍ) : Mer f z := by
    have h : F =ᶠ[𝓝 (z:ℂ)] (f ∘ ofComplex) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (hm z z.im_pos).congr (h.filter_mono nhdsWithin_le_nhds)
  have hr : Rep (second hN) f := by
    apply level_rep hN (fun γ hγ => hi γ (mem_level.mp hγ))
    exact fun γ => ⟨fun z => Mer.act γ (hf (γ • z)), (ht γ).1, (ht γ).2⟩
  obtain ⟨A,hA,ha,he⟩ := hj
  have e (z : ℍ) : qq z = qt z := by simp [qq,qt,Function.Periodic.qParam]
  have h : RationalGerm f := RationalGerm.of_mask k hA ha (by simpa only [e,f] using he)
  exact integer_rep (rational_second hN) h hr

theorem model_germ (hN : 1<N) (X Y : ℂ → ℂ)
    (mx : MeromorphicOn X {z : ℂ | 0<z.im})
    (ix : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, X ↑(γ • z) = X ↑z)
    (tx : finite_cusps X)
    (jx : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty, (qt ↑z)^2 * X ↑z = A (qt ↑z))
    (my : MeromorphicOn Y {z : ℂ | 0<z.im})
    (iy : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, Y ↑(γ • z) = Y ↑z)
    (ty : finite_cusps Y)
    (jy : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty, (qt ↑z)^3 * Y ↑z = A (qt ↑z)) :
    ∃ M : Model, ∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0 ∧
      chart M N ↑z 0 = chart M N ↑z 2 * X ↑z ∧ chart M N ↑z 1 = chart M N ↑z 2 * Y ↑z := by
  obtain ⟨p,q,hx⟩ := jet_source hN X 2 mx ix tx jx
  obtain ⟨r,s,hy⟩ := jet_source hN Y 3 my iy ty jy
  let M : Model := ![p*s,q*r,q*s]
  refine ⟨M,?_⟩
  filter_upwards [hx,hy] with z hz₁ hz₂
  rw [chart_val M hN]
  let e := iev (second hN) z
  change e (q*s) ≠ 0 ∧ e (p*s) = e (q*s) * X ↑z ∧ e (q*r) = e (q*s) * Y ↑z
  change e q ≠ 0 ∧ e p = e q * X ↑z at hz₁
  change e s ≠ 0 ∧ e r = e s * Y ↑z at hz₂
  rw [map_mul,map_mul,map_mul,hz₁.2,hz₂.2]
  exact ⟨mul_ne_zero hz₁.1 hz₂.1,by ring,by ring⟩

theorem param_from_cusps (D : DotsCM.Analytic.Mark L a d)
    (hm : WP.lam L a d=(m:ℂ)) (hN : 1<N) (hb : Allow N b) (hd : δ ≠ 0)
    (hp : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ,
      arg m N b ((δ:ℂ)/D.r) ↑(γ • z) - arg m N b ((δ:ℂ)/D.r) ↑z ∈ L.lattice)
    (tx : finite_cusps (fun z => WP.x L a d (arg m N b ((δ:ℂ)/D.r) z)))
    (ty : finite_cusps (fun z => D.y (arg m N b ((δ:ℂ)/D.r) z))) :
    ∃ M : Model, Param M m hN b (periodMap D hm) ((δ:ℂ)/D.r) ∧
      (∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0 ∧
        periodMap D hm (arg m N b ((δ:ℂ)/D.r) z) ≠ 0) := by
  obtain ⟨M,hM⟩ := model_germ hN _ _ (x_mero m hb ((δ:ℂ)/D.r) L a d)
    (fun γ hγ z => (period_coordinates D (hp γ hγ z)).1) tx (x_at_infty D hm hb hd)
    (y_mero m hb ((δ:ℂ)/D.r) D)
    (fun γ hγ z => (period_coordinates D (hp γ hγ z)).2) ty (y_at_infty D hm hb hd)
  exact ⟨M,param_at_infty D hm hN hb hd hM⟩

end DotsCurve.Center.Receiver.CM.Return.Landing
set_option format.width 180
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.model_germ
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.param_from_cusps
