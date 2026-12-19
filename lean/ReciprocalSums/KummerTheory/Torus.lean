import ReciprocalSums.KummerTheory.Complex
import ReciprocalSums.CMForms.CMFrame
import Mathlib.Analysis.Complex.Liouville
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A marked analytic lattice parametrizes *all* the complex points.
The equivalence is one of additive groups induced by the given parity of r.
No map from a modular curve, let alone over the rationals, is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section

namespace ReciprocalSums.EllipticCurves.Center.Receiver.WP
open PeriodPair Filter
open scoped Topology Classical

theorem all_values (L : PeriodPair) (c : ℂ) : ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f (z : ℂ) := if z ∈ L.lattice then (0:ℂ) else (℘[L] z - c)⁻¹
  have per (z t : ℂ) (ht : t ∈ L.lattice) : f (z+t) = f z := by
    have hm : z+t ∈ L.lattice ↔ z ∈ L.lattice := by
      simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y:=z) ht
    have he : ℘[L] (z+t) = ℘[L] z := L.weierstrassP_add_coe z ⟨t,ht⟩
    simp only [f,hm,he]
  have ha : AnalyticAt ℂ f 0 := by
    have hg : AnalyticAt ℂ (fun z : ℂ => z^2 / az L c z) 0 :=
      ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).pow 2).div (az_a L c) (by rw [az_zero]; norm_num)
    apply hg.congr
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases he : z=0
    · simp [f,he]
    have hn : z∉L.lattice := by simpa [he] using hz
    simp only [f,ite_eq_right hn,az,pol_nb L he]
    rw [show z^2*℘[L] z-c*z^2=z^2*(℘[L] z-c) by ring,
      div_eq_mul_inv,mul_inv,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 he),one_mul]
  have all (z : ℂ) : AnalyticAt ℂ f z := by
    by_cases hz : z ∈ L.lattice
    · have h₀ : AnalyticAt ℂ f (z-z) := by rwa [sub_self]
      have ht : (fun w : ℂ => f (w-z)) = f := by
        funext w
        simpa only [sub_add_cancel] using (per (w-z) z hz).symm
      rw [←ht]
      exact h₀.comp (f:=(· - z)) (by fun_prop)
    · have hz' : AnalyticAt ℂ (fun w => (℘[L] w-c)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP _ hz).sub analyticAt_const).inv (sub_ne_zero.mpr (h z hz))
      apply hz'.congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact (ite_eq_right (show w∉L.lattice from hw)).symm
  have d : Differentiable ℂ f := fun z => (all z).differentiableAt
  let a := L.ω₁/2
  have h₁ : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have he := d.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic
    L.lattice _ d.continuous per).isBounded a 0
  simp only [f, ite_eq_right h₁, ite_eq_left L.lattice.zero_mem] at he
  exact inv_ne_zero (sub_ne_zero.mpr (h a h₁)) he

end ReciprocalSums.EllipticCurves.Center.Receiver.WP

namespace ReciprocalSums.ComplexMultiplication.Analytic.Mark
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver.WP PeriodPair WeierstrassCurve
open scoped Classical
variable {L : PeriodPair} {a b : ℂ}

theorem hits (H : Mark L a b) : Function.Surjective H.map := by
  rintro (_ | ⟨u,v,hv⟩)
  · exact ⟨0, map_zero H.map⟩
  obtain ⟨z,hz,he⟩ := all_values L (u * (℘[L] b-℘[L] a) + ℘[L] a)
  have hx : x L a b z = u := by
    rw [x, div_eq_iff (sub_ne_zero.mpr H.hd), he, add_sub_cancel_right]
  rcases (Affine.Point.X_eq_iff (h₁:=H.regular hz) (h₂:=hv)).mp hx with hi|hi
  · exact ⟨z,(H.off hz).trans hi⟩
  · refine ⟨-z,?_⟩
    change H.point (-z) = _
    rw [H.negative,H.off hz,hi,neg_neg]

theorem torus (H : Mark L a b) :
    ∃ e : (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ Points (lam L a b),
      ∀ z : ℂ, e (QuotientAddGroup.mk z) = H.map z := by
  rw [←H.kernel]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective H.map H.hits,fun _ => rfl⟩

end ReciprocalSums.ComplexMultiplication.Analytic.Mark

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open scoped Classical

theorem complex_uniform (F : ℂ) (h₀ : F ≠ 0) (h₁ : F ≠ 1) :
    ∃ L : PeriodPair, Nonempty ((ℂ ⧸ L.lattice.toAddSubgroup) ≃+ Points F) := by
  obtain ⟨L,a,b,m,rfl⟩ := complex_target F h₀ h₁
  obtain ⟨H⟩ := ReciprocalSums.ComplexMultiplication.Analytic.Mark.exists_of_periods m.na m.nb m.ta m.tb m.ba
  exact ⟨L,⟨H.torus.choose⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
