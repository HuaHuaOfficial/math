import DotsCrossKTarget

/-! Propagation of the actual chart on the connected half plane,
including the polar case, for the given three-root model. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace DotsLift.CrossPrime.Triad.ComplexFrame
open WeierstrassCurve PeriodPair UpperHalfPlane Filter Topology
open DotsCurve.Center.Receiver.CM.Return.Landing (Model chart chart_holo chart_val)
open DotsCurve.Center.Receiver.CM.QSeries (Allow)
open scoped Classical

variable {α β:ℚ} (D:ComplexFrame α β) {N:ℕ} {b:ℕ→ℤ}
    {z z₀ c:ℂ} {M:Model}

private theorem half_conn : IsPreconnected {z : ℂ | 0<z.im} :=
  (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected

private theorem spread {f g : ℂ → ℂ}
    (hf : MeromorphicOn f {z : ℂ | 0<z.im}) (hg : MeromorphicOn g {z : ℂ | 0<z.im})
    (hz₀ : 0<z₀.im) (he : f =ᶠ[𝓝 z₀] g) (hz : 0<z.im) : f =ᶠ[𝓝[≠] z] g := by
  have h := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected half_conn
    (x:=z₀) (y:=z) hz₀ hz (meromorphicOrderAt_eq_top_iff.mpr
      ((he.filter_mono nhdsWithin_le_nhds).mono fun _ he => sub_eq_zero.mpr he))
  exact (meromorphicOrderAt_eq_top_iff.mp h).mono fun _ he => sub_eq_zero.mp he

private theorem by_limit {f g : ℂ → ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z=g z :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

private theorem pole {X Z G : ℂ → ℂ}
    (hX : ContinuousAt X z) (hZ : ContinuousAt Z z)
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0<z.im}) (hz : 0<z.im)
    (hz₀ : 0<z₀.im) (h₀ : G z₀∉D.L.lattice) (hh : G z∈D.L.lattice)
    (h : ∀ᶠ t in 𝓝[≠] z, X t = Z t * D.x (G t)) :
    Z z=0 := by
  have hu := (hG z hz).continuousAt
  have hn : ∀ᶠ t in 𝓝[≠] z, G t ≠ G z := by
    refine ((hG z hz).eventually_eq_or_eventually_ne (analyticAt_const (v:=G z))).resolve_left ?_
    intro he
    have hx := hG.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v:=G z)) half_conn (z₀:=z) hz he (show z₀∈_ from hz₀)
    exact h₀ (by rw [hx]; exact hh)
  let v := fun t => (G t-G z)^2
  have hv : ContinuousAt v z := (hu.sub continuousAt_const).pow 2
  have hp : ContinuousAt (fun t => D.L.weierstrassPExcept (G z) (G t)) z :=
    (D.L.analyticAt_weierstrassPExcept (G z)).continuousAt.comp hu
  have ha : ContinuousAt (fun t => v t * (D.r^2*X t + Z t*℘[D.L] D.a)) z :=
    hv.mul ((continuousAt_const.mul hX).add (hZ.mul continuousAt_const))
  have hb : ContinuousAt (fun t => Z t * (v t * D.L.weierstrassPExcept (G z) (G t)+1-
      v t / G z ^ 2)) z :=
    hZ.mul (((hv.mul hp).add continuousAt_const).sub (hv.div_const _))
  suffices he : v z * (D.r^2*X z + Z z*℘[D.L] D.a) =
      Z z * (v z * D.L.weierstrassPExcept (G z) (G z)+1-v z / G z^2) by
    simpa [v] using he.symm
  refine by_limit ha hb ?_
  filter_upwards [h,hn] with t he hne
  have hh' := D.L.ite_eq_one_sub_sq_mul_weierstrassP _ hh (G t)
  rw [ite_eq_right hne] at hh'
  dsimp only [v]
  rw [←hh',he,x]
  have hr : D.r ≠ 0 := D.rne
  field_simp
  ring

theorem arg_holo (α β : ℚ) (hb : Allow N b) (c : ℂ) :
    AnalyticOnNhd ℂ (arg α β N b c) {z : ℂ | 0<z.im} :=
  fun _ hz => analyticAt_const.mul (Series.eichler_analytic (E α β) hb hz)

theorem x_mero (hb : Allow N b) (c : ℂ) :
    MeromorphicOn (fun z => D.x (arg α β N b c z)) {z : ℂ | 0<z.im} := by
  intro z hz
  exact (((D.L.meromorphic_weierstrassP _).comp_analyticAt (arg_holo α β hb c z hz)).sub
    (.const _ _)).div (.const _ _)

theorem y_mero (hb : Allow N b) (c : ℂ) :
    MeromorphicOn (fun z => D.y (arg α β N b c z)) {z : ℂ | 0<z.im} := by
  intro z hz
  exact ((D.L.meromorphic_derivWeierstrassP _).comp_analyticAt
    (arg_holo α β hb c z hz)).div (.const _ _)

private def defect (u v : ℂ) (p : Fin 3 → ℂ) :=
  p 1 ^ 2 * p 2 - (p 0 ^ 3 + (-(u+v)) * p 0 ^ 2 * p 2 + u*v * p 0 * p 2 ^ 2)

private theorem defect_iff (u v : ℂ) (p : Fin 3 → ℂ) :
    (leg u v).Equation p ↔ defect u v p = 0 := by
  rw [Projective.equation_iff]
  simp only [leg,zero_mul,add_zero]
  rfl

private theorem defect_of_match {p : Fin 3 → ℂ} {u : ℂ} (hu : u∉D.L.lattice)
    (hX : p 0=p 2*D.x u) (hY : p 1=p 2*D.y u) :
    defect (α:ℂ) (β:ℂ) p = 0 := by
  have h := equation.mp (D.regular hu).1
  rw [defect,hX,hY]
  linear_combination (p 2)^3 * h

private theorem affine_of_match {p : Fin 3 → ℂ} {u : ℂ} (hu : u∉D.L.lattice)
    (hr : (leg (α:ℂ) (β:ℂ)).Nonsingular p)
    (hX : p 0=p 2*D.x u) (hY : p 1=p 2*D.y u) :
    toPoint (u:=(α:ℂ)) (v:=(β:ℂ)) p = D.periodMap u := by
  have hn : p 2 ≠ 0 := by
    intro hn
    exact Projective.Y_ne_zero_of_Z_eq_zero hr hn (by simpa only [hn,zero_mul] using hY)
  refine (Projective.Point.toAffine_of_Z_ne_zero hr hn).trans ?_
  rw [D.off hu]
  erw [Affine.Point.some.injEq]
  exact ⟨(div_eq_iff hn).mpr (hX.trans (mul_comm ..)),(div_eq_iff hn).mpr
    (hY.trans (mul_comm ..))⟩

/-- Propagation on the connected upper half-plane. If a period is met, the
normalized denominator of every regular chart vanishes there; if not, the
point really is the affine pair, including both signs. -/
theorem param_of_germ (hN : 1<N) (hb : Allow N b)
    (hz₀ : 0<z₀.im) (h₀ : arg α β N b c z₀∉D.L.lattice)
    (he : ∀ᶠ z in 𝓝 z₀,
       chart M N z 0 = chart M N z 2 * D.x (arg α β N b c z) ∧
       chart M N z 1 = chart M N z 2 * D.y (arg α β N b c z)) :
    D.Param M hN b c := by
  let G := arg α β N b c
  let X := fun z => chart M N z 0
  let Y := fun z => chart M N z 1
  let Z := fun z => chart M N z 2
  have hx := chart_holo M hN 0
  have hy := chart_holo M hN 1
  have hz := chart_holo M hN 2
  have hg := arg_holo α β hb c
  have hpol : AnalyticOnNhd ℂ (fun z => defect (α:ℂ) (β:ℂ) (chart M N z)) {z:ℂ | 0<z.im} := by
    intro z hu
    have i := hx z hu
    have j := hy z hu
    have k := hz z hu
    exact ((j.pow 2).mul k).sub (((i.pow 3).add
      ((analyticAt_const.mul (i.pow 2)).mul k)).add ((analyticAt_const.mul i).mul (k.pow 2)))
  have hn : (fun z => defect (α:ℂ) (β:ℂ) (chart M N z)) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [he,(hg _ hz₀).continuousAt.preimage_mem_nhds
      (D.L.isClosed_lattice.isOpen_compl.mem_nhds h₀)] with z h hh
    exact defect_of_match D hh h.1 h.2
  intro u
  let z : ℂ := u
  have hu : 0<z.im := u.im_pos
  rw [←chart_val M hN u]
  refine ⟨(defect_iff _ _ _).mpr
    (hpol.eqOn_zero_of_preconnected_of_eventuallyEq_zero half_conn hz₀ hn hu),fun hr => ?_⟩
  have hX : ∀ᶠ t in 𝓝[≠] z, X t = Z t * D.x (G t) :=
    spread (f:=X) (g:=fun t => Z t * D.x (G t))
      (fun t hp => (hx t hp).meromorphicAt)
      (fun t hp => (hz t hp).meromorphicAt.mul (x_mero D hb c t hp))
      hz₀ (he.mono fun _ h => h.1) hu
  by_cases hp : G z∈D.L.lattice
  · have h0 : Z z=0 := pole D (hx z hu).continuousAt (hz z hu).continuousAt hg hu hz₀ h₀ hp hX
    exact (Projective.Point.toAffine_of_Z_eq_zero (W:=leg (α:ℂ) (β:ℂ)) h0).trans
      ((D.kernel _).mpr hp).symm
  have hY : ∀ᶠ t in 𝓝[≠] z, Y t = Z t * D.y (G t) :=
    spread (f:=Y) (g:=fun t => Z t * D.y (G t))
      (fun t hp => (hy t hp).meromorphicAt)
      (fun t hp => (hz t hp).meromorphicAt.mul (y_mero D hb c t hp))
      hz₀ (he.mono fun _ h => h.2) hu
  have h₁ : ContinuousAt (fun t => D.x (G t)) z :=
    (((D.L.analyticOnNhd_weierstrassP _ hp).continuousAt.comp
      (hg z hu).continuousAt).sub continuousAt_const).div_const _
  have h₂ : ContinuousAt (fun t => D.y (G t)) z :=
    ((D.L.analyticOnNhd_derivWeierstrassP _ hp).continuousAt.comp
      (hg z hu).continuousAt).div_const _
  exact affine_of_match D hp hr
    (by_limit (hx z hu).continuousAt ((hz z hu).continuousAt.mul h₁) hX)
    (by_limit (hy z hu).continuousAt ((hz z hu).continuousAt.mul h₂) hY)

end DotsLift.CrossPrime.Triad.ComplexFrame
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.x_mero
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.y_mero
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.param_of_germ
