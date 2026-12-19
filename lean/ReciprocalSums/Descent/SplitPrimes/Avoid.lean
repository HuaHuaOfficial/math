import ReciprocalSums.Descent.SplitPrimes.Shape
import ReciprocalSums.Descent.Norms.Landing

/-! Exclude the four coordinate divisors at once. The exceptional bound is
chosen before p and before any lattice or auxiliary prime is specified. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
open Velu UpperHalfPlane Filter Return Return.Landing QSeries
open scoped Classical

variable {M:Model} {N:ℕ} {L:PeriodPair} {a d:ℂ} {D:ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d}
    {δ m:ℚ}

def AwayXYZ (M:Model) (N p:ℕ) : Prop :=
  ∀ {A:Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {H:AddSubgroup A} {z:ℍ}, Wide H → Shape o H z →
      Landing.chart M N z 0 ≠ 0 ∧ Landing.chart M N z 1 ≠ 0 ∧
      Landing.chart M N z 2 ≠ 0 ∧ Landing.chart M N z 0 ≠ Landing.chart M N z 2

private theorem away_of_y {w:ℂ} (hw:w∉L.lattice) (hy:D.y w≠0) :
    WP.x L a d w ≠ 0 ∧ WP.x L a d w ≠ 1 := by
  have hx := (smooth D.valid.1 D.valid.2).mp (D.regular hw)
  constructor <;> intro h <;> rw [h] at hx <;>
    exact (pow_ne_zero 2 hy) (by simpa using hx)

private theorem delta_chart (M:Model) (N:ℕ) (z:ℍ) :
    Landing.chart (fun _ => M 0-M 2) N z 2 =
      Landing.chart M N z 0-Landing.chart M N z 2 := by
  simp only [Landing.chart,Landing.coords,map_sub]

theorem avoid (hN:1<N) (hδ:δ≠0) (h:Quay.Match D M m δ N) :
    ∃B:ℕ,∀p>B,p.Prime→AwayXYZ M N p := by
  have hY := (Quay.deflate D hδ h).1
  have hX : ∀ᶠ z:ℍ in atImInfty,
      Landing.chart M N z 0≠0 ∧ Landing.chart M N z 0≠Landing.chart M N z 2 := by
    filter_upwards [h,hY,qt_zero.eventually (punctured D m (allow_zero N) hδ)]
      with z hz hy hw
    rw [hz.2.2] at hy
    have hy' : D.y (arg m N 0 ((δ:ℂ)/D.r) z)≠0 := right_ne_zero_of_mul hy
    obtain ⟨h₀,h₁⟩ := away_of_y (D:=D) (w:=arg m N 0 ((δ:ℂ)/D.r) z) hw hy'
    rw [hz.2.1]
    exact ⟨mul_ne_zero hz.1 h₀,fun he=>h₁ (mul_left_cancel₀ hz.1 (he.trans (mul_one _).symm))⟩
  obtain ⟨A,hA⟩ := clean_at_all (fun _=>M 0) hN (hX.mono fun _ h=>h.1)
  obtain ⟨B,hB⟩ := clean_at_all (fun _=>M 1) hN hY
  obtain ⟨C,hC⟩ := clean_at_all M hN (h.mono fun _ h=>h.1)
  obtain ⟨E,hE⟩ := clean_at_all (fun _=>M 0-M 2) hN
    (hX.mono fun z h=>by rw [delta_chart]; exact sub_ne_zero.mpr h.2)
  refine ⟨A+B+C+E,?_⟩
  intro p hp hpr F _ f o H z hw hz
  have he := hE p (by omega) hpr hw hz
  rw [delta_chart] at he
  exact ⟨hA p (by omega) hpr hw hz,hB p (by omega) hpr hw hz,
    hC p (by omega) hpr hw hz,sub_ne_zero.mp he⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
