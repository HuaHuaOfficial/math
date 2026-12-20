import ReciprocalSums.PrincipalSeries.Bridge
import ReciprocalSums.PrincipalSeries.Affine
import ReciprocalSums.Modularity.Rows
import ReciprocalSums.Modularity.QJ
import ReciprocalSums.Descent.FreyCurves.Route

/-! # From the good Euler primitive to a genuine map for the same mark. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open ReciprocalSums.ModularForms.Projector Metric PeriodPair Filter UpperHalfPlane
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.Modularity.Auxiliary
open scoped Classical Topology Real
variable {K M N:ℕ} {m ε:ℚ} {L:PeriodPair} {α β:ℂ}
    (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)

theorem actual_algebraicity (hm:WP.lam L α β=(m:ℂ)) (hN:0<N) (hs:QSeries.supports m N)
    (hM:0<M) (hf:form m N∈mild) (h:AdditiveLaw M (form m N)) :
    AlgebraicX L (fun z=>((amp m N:ℂ)/P.r)*form m N z):=by
  obtain ⟨U,hI,hU,hj⟩:=qj_exists
  have hu:MeromorphicOn U (ball 0 1) :=fun q hq=>(hU q (mem_ball_zero_iff.mp hq)).meromorphicAt
  have hv:IntegralSeries (V P m N):=V_integral P hm hN hs
  obtain ⟨ζ,hζ,a,b,ha,he⟩:=cusp_return P (U:=U) hM hf h hj
  exact from_germ P (m:=m) (U:=U) hN hU hj (ReciprocalSums.Diophantine.Shield.polynomial_near hu (V_meromorphic P m N)
    hI.1 hv.1 hζ ha (show ReciprocalSums.Diophantine.Shield.Echo U (V P m N) ζ a b from he)
    (high_order hI hv) polynomial_witness (slope_ne P.hd m hN) (-(slope L α β m N)*(℘[L] α)))

theorem recovered (hm:WP.lam L α β=(m:ℂ)) (hN:0<N) (hs:QSeries.supports m N)
    (hM:0<M) (hf:form m N∈mild) (h:AdditiveLaw M (form m N)) :
    Arrives P M :=actual_arrival P hN hf h (actual_algebraicity P hm hN hs hM hf h)

theorem high_from_form (s:Sample K ε m) (hm:WP.lam L α β=(m:ℂ)) (hN:0<N)
    (hs:QSeries.supports m N) (hM:1<M) (hf:form m N∈mild) (h:AdditiveLaw M (form m N)) :
    High m P hm :=arrival s P hm hM
      (recovered P hm hN hs (lt_trans zero_lt_one hM) hf h)

/-- Source form: no period, integrality or geometric map hypothesized. -/
theorem high_from_euler (s:Sample K ε m) (hm:WP.lam L α β=(m:ℂ))
    (hgood:∃N:ℕ,1<N ∧ QSeries.supports m N ∧
      let F:=fun z:ℍ=>QSeries.eichler m N 0 z
      F∈mild ∧ AdditiveLaw (N^2) F) : High m P hm:=by
  obtain ⟨N,hN,hs,hf,h⟩:=hgood
  exact high_from_form P s hm (lt_trans zero_lt_one hN) hs
    (one_lt_pow₀ hN (by decide:2≠0)) hf h

theorem for_same_sample (s:Sample K ε m)
    (hgood:∃N:ℕ,1<N ∧ QSeries.supports m N ∧
      let F:=fun z:ℍ=>QSeries.eichler m N 0 z
      F∈mild ∧ AdditiveLaw (N^2) F) :
    ∃(L:PeriodPair) (α β:ℂ) (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (hm:WP.lam L α β=(m:ℂ)),
      High m P hm:=by
  obtain ⟨L,α,β,⟨P⟩,hm⟩:=target s
  exact ⟨L,α,β,P,hm,high_from_euler P s hm hgood⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
end
