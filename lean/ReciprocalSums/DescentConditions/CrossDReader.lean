import ReciprocalSums.DescentConditions.CrossDPureInertia
import ReciprocalSums.DescentConditions.CrossDNestReader

/-! For every odd prime the scaled equation is either a smooth
quadratic twist, or has a pair of roots sharing an open residue ball. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.EllipticCurves.Tower OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace Filter MulAction
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise

open ReciprocalSums.WeilPairing.FixedOdd.Node
open ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.Selmer (emb_zero sign sign_neg_one)
variable {p:ℕ} [hp:Fact p.Prime] {α β:ℚ}

theorem three_routes {m:ℚ_[p]} (hm:m≠0) (hl:m≠1) :
    Nonempty (Nest m) ∨ ‖m‖=1 ∧ ‖1-m‖=1:=by
  by_cases h:‖m‖<1
  · left
    exact ⟨⟨0,1,m,⟨one_ne_zero,by ring,by ring,by ring⟩,h,norm_pos_iff.mpr hm⟩⟩
  by_cases h':‖1-m‖<1
  · left
    exact ⟨⟨1,-1,1-m,⟨neg_ne_zero.mpr one_ne_zero,by ring,by ring,by ring⟩,
      h',norm_pos_iff.mpr (sub_ne_zero.mpr hl.symm)⟩⟩
  by_cases h'':1<‖m‖
  · left
    have hh:‖m⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_of_one_lt₀ h''
    refine ⟨⟨0,m,m⁻¹,?_,hh,norm_pos_iff.mpr (inv_ne_zero hm)⟩⟩
    exact ⟨hm,by ring,by field_simp; ring,by field_simp; ring⟩
  have hn:‖m‖=1:=le_antisymm (not_lt.mp h'') (not_lt.mp h)
  refine Or.inr ⟨hn,le_antisymm ?_ (not_lt.mp h')⟩
  rw [sub_eq_add_neg]
  simpa only [norm_one,norm_neg,hn,max_self] using Padic.nonarchimedean 1 (-m)

theorem smooth_twist (s:RadicalFrame α β) (ho:p≠2) (hd:p∣Geometry.bad α β)
    {m:ℚ} (hm:(α:ℚ_[p])*(m:ℚ_[p])=(β:ℚ_[p]))
    (h₀:‖(m:ℚ_[p])‖=1) (h₁:‖1-(m:ℚ_[p])‖=1) : Readable α β p:=by
  obtain ⟨hα,hβ,hab⟩:=sample_at (p:=p) s
  have hM:m≠0:=by intro he;rw [he,Rat.cast_zero,norm_zero] at h₀;exact zero_ne_one h₀
  have hN:(1:ℚ)≠m:=by
    intro he
    rw [←he,Rat.cast_one,sub_self,norm_zero] at h₁
    exact zero_ne_one h₁
  have hcov:¬p∣Series.cover 1 m:=Clean.cover_fit ho (by rw [Rat.cast_one,norm_one])
    h₀ (by rw [Rat.cast_one];exact h₁)
  have hw:=Clean.cannot_be_even s ho hd hm h₀ h₁
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] (α:ℚ_[p])) (show 0<(2:ℕ) by decide)
  have hn:u≠0:=by
    intro he
    rw [he,zero_pow (by decide:2≠0)] at hu
    exact emb_zero hα hu.symm
  have hA:ι ℚ_[p] (α:ℚ_[p])=u^2*ι ℚ_[p] ((1:ℚ):ℚ_[p]):=by rw [hu,Rat.cast_one,map_one,mul_one]
  have hB:ι ℚ_[p] (β:ℚ_[p])=u^2*ι ℚ_[p] (m:ℚ_[p]):=by rw [hu,←map_mul,hm]
  let φ:=AddEquiv.ofBijective (reframe hn hA hB) (reframe_bijective hn hA hB)
  obtain ⟨U⟩:=bare_axes (Rat.cast_ne_zero.mpr one_ne_zero:((1:ℚ):ℚ_[p])≠0)
    (Rat.cast_ne_zero.mpr hM) (Rat.cast_injective.ne hN)
  let V:=imageAxes φ U
  refine ⟨0+2,?_⟩
  intro b Q hQ hc i f t y e B rB R H hf ht hy hy' w _ hi
  have htU:t u=sign (Ω ℚ_[p]) (-1)*u:=by
    rw [sign_neg_one,neg_one_mul]
    exact moved_odd ho (fun _ h=>H.inertia ht h) hy hy' hα hu hw
  have hneg:∀n,G5.CTSk.act (stable (α:ℚ_[p]) (β:ℚ_[p])) t (V.P.point n)= -V.P.point n:=by
    intro n
    have hfix:=Geometry.pure_local (a:=n) one_ne_zero hM hN hcov b t
      ⟨Q,hQ,hc,ht⟩ (U.P.point n) (by
        rw [←Nat.cast_smul_eq_nsmul ℤ]
        simpa using kill U.P n)
    have hh:=conjugate_scale hn hA hB t (-1) htU (U.P.point n)
    rw [System.twistOp,ite_eq_right (by decide : (-1:ℤˣ)≠1)] at hh
    change reframe hn hA hB (-G5.CTSk.act (stable ((1:ℚ):ℚ_[p]) (m:ℚ_[p])) t
      (U.P.point n))= _ at hh
    rw [hfix,map_neg] at hh
    exact hh.symm
  exact zero_reader V hα hβ hab ho hf ht hneg 0 (Pulse.localEuler α β p w) hi

theorem all_reader (s:RadicalFrame α β) (h₂:2<p) : Readable α β p:=by
  by_cases hd:p∣Geometry.bad α β
  · obtain ⟨hα,hβ,hab⟩:=sample_at (p:=p) s
    let m:ℚ:=β/α
    have hm:(α:ℚ_[p])*(m:ℚ_[p])=(β:ℚ_[p]):=by
      unfold m
      rw [Rat.cast_div,mul_div_cancel₀ _ hα]
    have h₀:(m:ℚ_[p])≠0:=fun h=>hβ (by rw [←hm,h,mul_zero])
    have h₁:(m:ℚ_[p])≠1:=fun h=>hab (by rw [←hm,h,mul_one])
    rcases three_routes h₀ h₁ with hNest|⟨ha,hb⟩
    · exact nested s h₂ hd hm (Classical.choice hNest)
    exact smooth_twist s h₂.ne' hd (m:=m) hm ha hb
  exact good_all s h₂ hd

end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
