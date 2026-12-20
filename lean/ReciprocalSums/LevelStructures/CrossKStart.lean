import ReciprocalSums.Descent.Norms.Landing
import ReciprocalSums.LevelStructures.CrossKShadow

/-! The synchronized pair of charts reduces to a rational analytic
germ over the original integral lattice, on the split cubic itself. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open UpperHalfPlane Filter Function
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (qt allow_zero deprived)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
  (room dark atChart regular Tail scalar rational_germ descend)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart qt_zero)
open scoped Topology Classical
variable {α β δ:ℚ} (D:ComplexFrame α β) {M:Model} {N:ℕ}

theorem deflate_frame (hd:δ≠0) (h:D.Match M N 0 δ) :
    (∀ᶠ z:ℍ in atImInfty, chart M N z 1≠0) ∧
    (∀ᶠ z:ℍ in atImInfty, scalar M N δ z=reading D (actual_disk α β (allow_zero N)) δ (qt z)) := by
  have hδ : (δ:ℂ)≠0 := Rat.cast_ne_zero.mpr hd
  have ht : ∀ᶠ z:ℍ in atImInfty, Yreg D (actual_disk α β (allow_zero N)) δ (qt z)≠0 :=
    (qt_zero.mono_right nhdsWithin_le_nhds).eventually
      ((Y_analytic D (actual_disk α β (allow_zero N)) hd).continuousAt.eventually_ne
      (by rw [Y_zero D (actual_disk α β (allow_zero N)),div_ne_zero_iff]; exact ⟨neg_ne_zero.mpr one_ne_zero,
          pow_ne_zero _ hδ⟩))
  apply eventually_and.mp
  filter_upwards [h,ht,qt_zero.eventually (punctured D (actual_disk α β (allow_zero N)) hd)]
    with z h he hδz
  rw [lens_y D (f:=(actual_disk α β (allow_zero N))) hδz] at he
  have hv : D.y (arg α β N 0 ((δ:ℂ)/D.r) z)≠0 := right_ne_zero_of_mul he
  refine ⟨by rw [h.2.2];exact mul_ne_zero h.1 hv,?_⟩
  rw [scalar,h.2.1,h.2.2,reading_chart D (actual_disk α β (allow_zero N)) hδz]
  change (-(chart M N z 2 * D.x (arg α β N 0 ((δ:ℂ)/D.r) z)) /
    (chart M N z 2 * D.y (arg α β N 0 ((δ:ℂ)/D.r) z))) / (δ:ℂ) =
    -D.x (arg α β N 0 ((δ:ℂ)/D.r) z) / ((δ:ℂ)*D.y (arg α β N 0 ((δ:ℂ)/D.r) z))
  have hz := h.1
  field_simp

theorem start (hN:1<N) (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β) (hd:δ≠0)
    (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:D.Match M N 0 δ) :
    ∃(x y:room N) (W:PowerSeries ℤ_[2]), y≠0 ∧ dark N x=dark N y*W ∧
      PowerSeries.map PadicInt.toZMod W=deprived N ∧
      (∀ᶠ z:ℍ in atImInfty, chart M N z 1≠0) ∧
      ∀(z:ℍ) (hz:ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay.regular N z), chart M N z 1 ≠ 0 →
        atChart (show N≠0 by omega) hz x =
          atChart (show N≠0 by omega) hz y*scalar M N δ z := by
  have hz : N≠0 := by omega
  obtain ⟨Q,W,hQ,hw,hc⟩ := D.true_shadow ha hb hab hz support hd hm hδ
  obtain ⟨hn,ht⟩ := deflate_frame D hd h
  have ha := Tail.analytic (p:=PowerSeries.map (algebraMap ℚ ℂ) Q)
    (reading_analytic D (actual_disk α β (allow_zero N)) hd)
    (fun j => by rw [PowerSeries.coeff_map]; exact (hQ j).1.symm)
  have htail : Tail (scalar M N δ) (PowerSeries.map (algebraMap ℚ ℂ) Q) := by
    filter_upwards [ha,ht] with z ha ht
    have hqt : qt z = Periodic.qParam 1 z := by
      simp only [qt,Periodic.qParam,Complex.ofReal_one,div_one]
    rw [ht,hqt]
    exact ha
  obtain ⟨x,y,hy,heq,hg⟩ := rational_germ hN hd htail hn
  exact ⟨x,y,W,hy,descend heq hw,hc,hn,hg⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
end
