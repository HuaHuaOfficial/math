import ReciprocalSums.LevelStructures.CrossKOuter
import ReciprocalSums.LevelStructures.CrossKJets
import ReciprocalSums.ModularForms.CrossHInfinity

/-! Rational cusp expansion and projective model of the three-root period map. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (qt Allow)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart finite_cusps qt_zero model_germ)
open UpperHalfPlane Filter Topology PeriodPair
open ReciprocalSums.ModularForms.Cusp (Periods)
open scoped Classical MatrixGroups
variable {α β δ:ℚ} (D:ComplexFrame α β) {N:ℕ} {b:ℕ→ℤ}

theorem x_at_infty (hb : Allow N b) (hd : δ ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty,
        (qt ↑z)^2 * D.x (arg α β N b ((δ:ℂ)/D.r) z) = A (qt ↑z) := by
  refine ⟨Xreg D (actual_disk α β hb) δ,D.X_analytic (actual_disk α β hb) hd,
    fun n => (D.cusp_jets (actual_disk α β hb) (Series.rational (E α β) hb) hd n).1,?_⟩
  filter_upwards [qt_zero.eventually (D.punctured (actual_disk α β hb) hd)] with z hz
  exact (D.lens_x (f:=actual_disk α β hb) hz).symm

theorem y_at_infty (hb : Allow N b) (hd : δ ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty,
        (qt ↑z)^3 * D.y (arg α β N b ((δ:ℂ)/D.r) z) = A (qt ↑z) := by
  refine ⟨Yreg D (actual_disk α β hb) δ,D.Y_analytic (actual_disk α β hb) hd,
    fun n => (D.cusp_jets (actual_disk α β hb) (Series.rational (E α β) hb) hd n).2,?_⟩
  filter_upwards [qt_zero.eventually (D.punctured (actual_disk α β hb) hd)] with z hz
  exact (D.lens_y (f:=actual_disk α β hb) hz).symm

theorem period_coordinates {z w : ℂ} (hp : z - w ∈ D.L.lattice) :
    D.x z = D.x w ∧ D.y z = D.y w := by
  have hx := D.L.weierstrassP_add_coe w ⟨z - w,hp⟩
  have hy := D.L.derivWeierstrassP_add_coe w ⟨z - w,hp⟩
  change D.L.weierstrassP (w+(z-w)) = _ at hx
  change D.L.derivWeierstrassP (w+(z-w)) = _ at hy
  rw [show w+(z-w)=z by ring] at hx hy
  simp only [x,y,hx,hy,and_self]


private theorem period_law (hp:D.Modular N b δ) :
    Periods N D.L (fun z => arg α β N b ((δ:ℂ)/D.r) ↑z) :=
  fun γ hγ z => hp γ hγ z

private theorem outer_x (hN : 1<N) (hb : Allow N b) (hp:D.Modular N b δ) :
    finite_cusps (fun z => D.x (arg α β N b ((δ:ℂ)/D.r) z)) := by
  refine finite_outer (L:=D.L) (α:=α) (β:=β) (c:=(δ:ℂ)/D.r)
    (U:=D.x) hN hb (D.period_law hp) ?_
  intro t
  unfold x
  exact ((D.L.meromorphic_weierstrassP t).sub (.const _ _)).div (.const _ _)

private theorem outer_y (hN : 1<N) (hb : Allow N b) (hp:D.Modular N b δ) :
    finite_cusps (fun z => D.y (arg α β N b ((δ:ℂ)/D.r) z)) := by
  refine finite_outer (L:=D.L) (α:=α) (β:=β) (c:=(δ:ℂ)/D.r)
    (U:=D.y) hN hb (D.period_law hp) ?_
  intro t
  unfold y
  exact (D.L.meromorphic_derivWeierstrassP t).div (.const _ _)

private theorem exchange (hp:D.Modular N b δ)
    (γ:SL(2,ℤ)) (hγ:(N:ℤ) ∣ γ 1 0) (z:ℍ) :
    D.x (arg α β N b ((δ:ℂ)/D.r) ↑(γ•z))=D.x (arg α β N b ((δ:ℂ)/D.r) ↑z) ∧
    D.y (arg α β N b ((δ:ℂ)/D.r) ↑(γ•z))=D.y (arg α β N b ((δ:ℂ)/D.r) ↑z) :=
  D.period_coordinates (z:=arg α β N b ((δ:ℂ)/D.r) ↑(γ•z))
    (w:=arg α β N b ((δ:ℂ)/D.r) ↑z) (hp γ hγ z)

theorem match_period (hN:1<N) (hb:Allow N b) (hd:δ≠0)
    (hp:D.Modular N b δ) : ∃ M:Model, D.Match M N b δ := by
  obtain ⟨M,hM⟩:=model_germ hN
    (fun z => D.x (arg α β N b ((δ:ℂ)/D.r) z))
    (fun z => D.y (arg α β N b ((δ:ℂ)/D.r) z))
    (D.x_mero hb ((δ:ℂ)/D.r)) (fun γ hγ z => (D.exchange hp γ hγ z).1)
    (D.outer_x hN hb hp) (D.x_at_infty hb hd)
    (D.y_mero hb ((δ:ℂ)/D.r)) (fun γ hγ z => (D.exchange hp γ hγ z).2)
    (D.outer_y hN hb hp) (D.y_at_infty hb hd)
  exact ⟨M,hM⟩

theorem at_any (hN:1<N) (hd:δ≠0) (hb:Allow N b) (hp:D.Modular N b δ) :
    ∃ M:Model, D.Param M hN b ((δ:ℂ)/D.r) ∧
      ∀ᶠ z:ℍ in atImInfty, chart M N z 2≠0 := by
  obtain ⟨M,hM⟩:= D.match_period hN hb hd hp
  exact ⟨M,D.param_at_infty hN hb hd hM⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
