import ReciprocalSums.PrimeSelection.CrossPLanding

/-! The Hecke relation comes from the same chart on both CM tables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1140000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (js raised)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model coords coords_map bothJ legacy matched)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow branch)
open WeierstrassCurve UpperHalfPlane
open scoped Classical
variable {α β:ℚ} {ιc:AA→+*ℂ} {N q:ℕ} {T:Tables ιc N}

theorem plain_injective (ιc:AA→+*ℂ) (α β:ℚ) : Function.Injective (plain ιc α β) := by
  change Function.Injective (G5.CTSk.onPoints ιc (model_map ιc
    (show ιc (ι ℚ α)=(α:ℂ) from map_ratCast ιc α)
    (show ιc (ι ℚ β)=(β:ℂ) from map_ratCast ιc β)))
  rintro (_ | ⟨x,y,hx⟩) (_ | ⟨u,v,hu⟩) he
  · rfl
  · cases he
  · cases he
  simp only [G5.CTSk.onPoints_some,Affine.Point.some.injEq] at he ⊢
  exact ⟨ιc.injective he.1,ιc.injective he.2⟩

namespace ComplexFrame
variable {M:Model} {D:ComplexFrame α β} {b:ℕ→ℤ} {c:ℂ}

theorem param_eq {hN:1<N} (h:D.Param M hN b c) (T:Tables ιc N) :
    (leg (ι ℚ α) (ι ℚ β)).Equation (coords M (js T)) := by
  obtain ⟨z,hz⟩ := legacy hN T
  rw [←Projective.map_equation _ (f:=ιc) ιc.injective,
    leg_map ιc _ _ (show ιc (ι ℚ α)=(α:ℂ) from map_ratCast ιc α)
      (show ιc (ι ℚ β)=(β:ℂ) from map_ratCast ιc β),coords_map,hz]
  exact (h z).1

theorem param_image {hN:1<N} {z:ℍ}
    (h:D.Param M hN b c) (hz:ιc ∘ js T=bothJ hN z) (hr:Regular M α β T) :
    plain ιc α β (image M α β T)=D.periodMap (arg α β N b c z) := by
  obtain ⟨hr',he⟩ := project_map ιc (show ιc (ι ℚ α)=(α:ℂ) from map_ratCast ιc α)
    (show ιc (ι ℚ β)=(β:ℂ) from map_ratCast ιc β) hr
  rw [coords_map,hz] at hr' he
  exact he.symm.trans ((h z).2 hr')

theorem geometric {hN:1<N} [Fact q.Prime] (hq:2<q) (hn:¬q∣N)
    (h:D.Param M hN b c) (hb:Allow N b)
    (hr:Regular M α β T) (hs:∀l,Regular M α β (raised T hq hn l)) :
    (∑ l, image M α β (raised T hq hn l)) = Series.pointTrace (E α β) q • image M α β T := by
  obtain ⟨z,e,hz,he⟩ := matched hN hq hn T
  apply plain_injective ιc α β
  rw [map_sum,map_zsmul]
  refine (Finset.sum_congr rfl (fun l _ => param_image h (he l) (hs l))).trans ?_
  rw [param_image h hz hr]
  exact (e.sum_comp (fun i => D.periodMap (arg α β N b c (branch q z i)))).trans
    (Series.hecke_image D.periodMap c (E α β) hb hn z)

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
