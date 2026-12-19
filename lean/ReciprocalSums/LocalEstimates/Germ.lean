import ReciprocalSums.Descent.SplitPrimes.Shape
/-! Recover the original nonvanishing cusp germ from a single
nonempty CM chart on the same oriented order. No change of model. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
open Tate PeriodPair Velu UpperHalfPlane Filter Return Return.Landing ReciprocalSums.ModularForms
open scoped Classical MatrixGroups Manifold Topology

theorem high_of_clear {N p:ℕ} [NeZero N] [Fact p.Prime]
    {A:Type} [CommRing A] {f:Form p N} {M:Model}
    (o:Oriented A f) (π:A→+*ZMod N) (hN:1<N) (h:ClearAt M N p) :
    ∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 2 ≠ 0 := by
  have hw:Wide (⊤:AddSubgroup A) := ⟨1,by decide,fun _=>by simp⟩
  have hc:covered π (⊤:AddSubgroup A) := by
    intro u
    obtain ⟨a,ha⟩:=ZMod.intCast_surjective u
    exact ⟨(a:A),by simp,by rw [map_intCast,ha]⟩
  obtain ⟨y,w,z,_,_,hr,hw',hz⟩:=hw.basis o hN hc
  let F (z:ℍ):= Landing.chart M N z 2
  have ne:∃z,F z≠0:=⟨z,h hw (hr.shape hw' hz)⟩
  have ev (z : ℍ) : F z = iev (second hN) z (M 2) := by
    dsimp only [F];rw [chart_val M hN]; rfl
  obtain ⟨P,hP,mask⟩:=orbit_mask (f:=F) hN
    (by intro γ hγ z;rw [ev,ev,iev,iev,jv_fixed γ z,fixed_second hN γ hγ])
    (by intro γ;simp_rw [ev];exact iev_regular (M 2) hN γ)
    (by
      intro z
      have ha : ReciprocalSums.ModularForms.A F z := by
        apply (chart_holo M hN 2 _ z.im_pos).congr
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
        simp only [Function.comp_apply,F,ofComplex_apply_of_im_pos hw]
      exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ha)) ne
  filter_upwards [jv_nonzero hP] with z hn
  exact fun h₀=>hn (mask z h₀)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
