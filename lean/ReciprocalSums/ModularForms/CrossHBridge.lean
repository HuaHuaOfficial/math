import ReciprocalSums.LevelStructures.CrossKV
import ReciprocalSums.LevelStructures.CrossKStream
import ReciprocalSums.PrincipalSeries.Bridge
import ReciprocalSums.PrincipalSeries.Affine
import ReciprocalSums.Modularity.Rows
import ReciprocalSums.Modularity.QJ

/-! The cusp-return argument on the actual complex uniformization of
Y²=X(X-α)(X-β), keeping the same primitive and both periods throughout.
The only Taylor hypothesis is for the fully depleted series. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector Metric PeriodPair Filter UpperHalfPlane
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom (AdditiveLaw AlgebraicX
  cuspQ cuspQ_ne cuspQ_small turn apex apex_norm rechart return_zero global_identity)
open ReciprocalSums.Modularity.Auxiliary
open scoped Classical Topology Real
variable {M N:ℕ} {α β:ℚ} (D:ComplexFrame α β) {U:ℂ→ℂ}

lemma uAt_eq (N:ℕ) (z:ℍ) :
    D.uAt N (cuspQ z) =
      ((amp α β N:ℂ)/D.r)*Series.stream (E α β) N 0 z := rfl

theorem cusp_return (hM:0<M) (hf:Series.stream (E α β) N 0∈mild)
    (h:AdditiveLaw M (Series.stream (E α β) N 0))
    (hU:∀z:ℍ, U (cuspQ z)/cuspQ z=jv z) :
    ∃ ζ:ℂ, ‖ζ‖=1 ∧ ∃ a b:ℝ,0<a ∧ ∀ q:ℂ, ‖q‖<1 → b < a*((ζ+q)/(ζ-q)).re →
       ∃w:ℂ,w≠0 ∧ ‖w‖≤Real.exp (b-a*((ζ+q)/(ζ-q)).re) ∧
         U q/q=U w/w ∧ D.V N q/q^2=D.V N w/w^2:=by
  have ha:0<ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.rate M:=by unfold ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.rate; positivity
  refine ⟨apex M,apex_norm M,ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.rate M,ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.rate M*4,ha,?_⟩
  intro q hq hP
  obtain ⟨z,rfl,hz⟩:=rechart hM hq ((mul_lt_mul_iff_right₀ ha).mp hP)
  refine ⟨cuspQ (turn M • z:ℍ),cuspQ_ne _,hz.trans (Real.exp_le_exp.mpr ?_),?_,?_⟩
  · rw [neg_mul];linarith
  · rw [hU,hU,jv_fixed]
  · rw [D.V_eval N (cuspQ_ne z),D.V_eval N (cuspQ_ne (turn M • z)),
      uAt_eq,uAt_eq,return_zero hf h]

open Polynomial

def slope (N:ℕ) : ℂ := (amp α β N:ℂ)^2/D.r^2

theorem slope_ne (hN:0<N) : D.slope N≠0 :=
  div_ne_zero (pow_ne_zero _ (by exact_mod_cast amp_ne α β hN)) (pow_ne_zero _ D.rne)

lemma unscale (hN:0<N) (z:ℍ) :
    (D.V N (cuspQ z)/(cuspQ z)^2 - (-(D.slope N)*(℘[D.L] D.a)))/
      D.slope N = ℘[D.L] (((amp α β N:ℂ)/D.r)*Series.stream (E α β) N 0 z):=by
  rw [D.V_eval N (cuspQ_ne z),uAt_eq,div_eq_iff (D.slope_ne hN)]
  unfold scaled slope x
  ring

theorem from_germ (hN:0<N) (hU:∀q:ℂ,‖q‖<1→AnalyticAt ℂ U q)
    (hj:∀z:ℍ, U (cuspQ z)/cuspQ z=jv z)
    (hr:∃Q:Polynomial (Polynomial ℂ),Q≠0 ∧ ∀ᶠ q in 𝓝[≠] (0:ℂ),
      (Q.map (evalRingHom (U q/q))).eval
        ((D.V N q/q^2 - (-(D.slope N)*(℘[D.L] D.a)))/D.slope N)=0) :
    AlgebraicX D.L (fun z=>((amp α β N:ℂ)/D.r)*Series.stream (E α β) N 0 z):=by
  obtain ⟨Q,hQ,h⟩:=hr
  let u:ℂ→ℂ:=fun q=>U q/q
  let A:=D.slope N
  let B:= -A*℘[D.L] D.a
  let v:ℂ→ℂ:=fun q=>(D.V N q/q^2-B)/A
  have hu:MeromorphicOn u (ball 0 1):=fun q hq=>
    (hU q (mem_ball_zero_iff.mp hq)).meromorphicAt.div analyticAt_id.meromorphicAt
  have hv:MeromorphicOn v (ball 0 1):=fun q hq=>
    (((D.V_meromorphic N q hq).div (analyticAt_id.pow 2).meromorphicAt).sub
      (MeromorphicAt.const B q)).div (MeromorphicAt.const A q)
  refine ⟨Q,hQ,fun z hz=>?_⟩
  have hq:=cuspQ_small z
  have hx:=cuspQ_ne z
  have ha:=D.V_analytic_at (N:=N) hq hx (by rw [uAt_eq];exact hz)
  have he:=global_identity Q hu hv h hq
    ((hU _ hq).continuousAt.div continuousAt_id hx)
    ((ha.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hx)).sub
      (continuousAt_const (y:=B)) |>.div_const A)
  unfold u v B A at he
  rw [hj,D.unscale hN] at he
  exact he

theorem actual_algebraicity (hN:0<N) (hv:IntegralSeries (D.V N))
    (hM:0<M) (hf:Series.stream (E α β) N 0∈mild)
    (h:AdditiveLaw M (Series.stream (E α β) N 0)) :
    AlgebraicX D.L (fun z=>((amp α β N:ℂ)/D.r)*Series.stream (E α β) N 0 z):=by
  obtain ⟨U,hI,hU,hj⟩:=qj_exists
  have hu:MeromorphicOn U (ball 0 1) :=fun q hq=>(hU q (mem_ball_zero_iff.mp hq)).meromorphicAt
  obtain ⟨ζ,hζ,a,b,ha,he⟩:=D.cusp_return (U:=U) hM hf h hj
  exact D.from_germ (U:=U) hN hU hj (ReciprocalSums.Diophantine.Shield.polynomial_near hu (D.V_meromorphic N)
    hI.1 hv.1 hζ ha (show ReciprocalSums.Diophantine.Shield.Echo U (D.V N) ζ a b from he)
    (high_order hI hv) polynomial_witness (D.slope_ne hN) (-(D.slope N)*(℘[D.L] D.a)))

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
