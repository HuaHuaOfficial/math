import ReciprocalSums.DescentConditions.CrossDSingular
import ReciprocalSums.DescentConditions.CrossDNest
import ReciprocalSums.DescentConditions.CrossDGoodReader

/-! The same local equation supplies both the sign of the nodal factor
and the action of Frobenius on the inertia line. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.EllipticCurves.Tower OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace Filter MulAction
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise

open ReciprocalSums.WeilPairing.FixedOdd.Node
open ReciprocalSums.Selmer (emb_zero)
variable {p:ℕ} [hp:Fact p.Prime] {α β:ℚ}

theorem nested (s:RadicalFrame α β) (h₂:2<p) (hd:p∣Geometry.bad α β)
    {m:ℚ_[p]} (hm:(α:ℚ_[p])*m=(β:ℚ_[p])) (N:Nest m): Readable α β p:=by
  have ho:p≠2:=h₂.ne'
  obtain ⟨hα,hβ,hab⟩:=sample_at (p:=p) s
  have h₀:m≠0:=fun h=>hβ (by rw [←hm,h,mul_zero])
  have h₁:m≠1:=fun h=>hab (by rw [←hm,h,mul_one])
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] (α:ℚ_[p])) (show 0<(2:ℕ) by decide)
  have hn:u≠0:=by
    intro he
    rw [he,zero_pow (by decide:2≠0)] at hu
    exact emb_zero hα hu.symm
  have hb:ι ℚ_[p] (α:ℚ_[p])*ι ℚ_[p] m=ι ℚ_[p] (β:ℚ_[p]):=by rw [←map_mul,hm]
  obtain ⟨n,k,hk,hv⟩:=N.order
  obtain ⟨U,hp',hq,hU⟩:=N.axes ho h₀ h₁
  let V:=imageAxes (Disk.turn hn hu hb) U
  refine ⟨n+2+(n+2),?_⟩
  intro b Q hQ hc i f t y e B rB R H hf ht hy hy' w hF hi
  obtain ⟨pos,neg⟩:=true_axis hn hu hb N U hα ho H ht hy hy' hp' hU
  by_cases he:Even ((α:ℚ_[p])*N.scale).valuation
  · rw [Nodal.local_factor (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' ho hm N he hd]
    have ha:(localSign (-((α:ℚ_[p])*N.scale)):ℤ)=1 ∨
        (localSign (-((α:ℚ_[p])*N.scale)):ℤ)= -1:=by
      rcases Int.units_eq_one_or (localSign (-((α:ℚ_[p])*N.scale))) with h|h
      · exact Or.inl (by rw [h] <;> rfl)
      exact Or.inr (by rw [h] <;> rfl)
    exact nodal_reader V hα hβ hab ho H.stable hf ht (pos he)
      (true_bend hn hu hb N U ho H ht hy hy' hq hk hv)
      (true_quarter hn hu hb N U hα ho H hf hp' hU he)
      ha (sign_relation ho H hf (mul_ne_zero hα N.chart.scale) he) w hF hi
  exact zero_reader V hα hβ hab ho hf ht (neg (Int.not_even_iff_odd.mp he))
    (n+2+n) (Pulse.localEuler α β p w) hi

end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
