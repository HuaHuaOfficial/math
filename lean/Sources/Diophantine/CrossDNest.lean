import DotsCrossDTransport
import DotsWeilQuarterAt

/-! The sign and transverse estimates for an arbitrary local node
on the three-root curve, including a nonsquare scaling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad.FixedOdd
open DotsCurve G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open AstraSelmer (Γ Ω ι)
open DotsCurve.Tower OddBound DotsCurve.Center.Receiver.CM.Dyadic DotsCurve.Inert DotsCurve.TateImage
open G5.AstraOnePlace Filter MulAction
open DotsWeil.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise

open DotsWeil.FixedOdd.Node
open AstraSelmer (emb_zero sign sign_one sign_neg_one)
variable {p:ℕ} [hp:Fact p.Prime] {α β m:ℚ_[p]}
    {u:PadicAlgCl p} (hu:u≠0) (ha:u^2=ι ℚ_[p] α)
    (hb:ι ℚ_[p] α*ι ℚ_[p] m=ι ℚ_[p] β)
    (N:Nest m)
    {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
    {i:AA→+*PadicAlgCl p} {t f:Γ ℚ_[p]} {y:PadicAlgCl p}
    (U:Axes (AstraSelmer.Geom m))

include hQ hc in
theorem true_bend (ho:p≠2) (H:Branch p b Q i) (ht:InQ Q (atVertex p b t))
    (hy:y^2=(p:PadicAlgCl p)) (hy':t y= -y)
    (hz:N.readX (U.Q.point 1)=0) {n k:ℕ} (hk:Odd k)
    (hv:‖ι ℚ_[p] N.gap‖=‖(p:PadicAlgCl p)‖^(2^n*k:ℕ)) :
    G5.CTSk.act (stable α β) t (Disk.turn hu ha hb (U.Q.point (n+2)))≠
      Disk.turn hu ha hb (U.Q.point (n+2)):=by
  have hp₀:0<‖(p:PadicAlgCl p)‖:=norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨j,hj,hj'⟩:=N.above.transverse_size (Q:=U.Q) U.span.qn hz N.positive N.bound
    (odd_four ho) hk hp₀ hv
  intro he
  apply norm_odd_flip ho (g:=t) (fun _ hx=>H.inertia ht hx) hy hy' hj hj'
  rw [DotsWeil.FixedOdd.Node.projected,map_div₀,map_sub,t.commutes N.left,t.commutes N.scale,
    Odd.turn_raw hu ha hb t _ he]

include hQ hc in
theorem true_axis (hα:α≠0) (ho:p≠2) (H:Branch p b Q i) (ht:InQ Q (atVertex p b t))
    (hy:y^2=(p:PadicAlgCl p)) (hy':t y= -y)
    (hz:N.readX (U.P.point 1)=1) (hw:∀n,‖N.readX (U.P.point (n+1))‖=1) :
    (Even (α*N.scale).valuation → ∀n,G5.CTSk.act (stable α β) t
      (Disk.turn hu ha hb (U.P.point n))=Disk.turn hu ha hb (U.P.point n)) ∧
    (Odd (α*N.scale).valuation → ∀n,G5.CTSk.act (stable α β) t
      (Disk.turn hu ha hb (U.P.point n))= -Disk.turn hu ha hb (U.P.point n)):=by
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] N.scale) (by decide : 0<2)
  have hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖t z-z‖<1:=fun _ h=>H.inertia ht h
  have hxx:(u*x)^2=ι ℚ_[p] (α*N.scale):=by rw [mul_pow,ha,hx,map_mul]
  have hd:=mul_ne_zero hα N.chart.scale
  have action (s:ℤˣ) (hs:t (u*x)=sign (PadicAlgCl p) s*(u*x)) (n:ℕ) :=
    turn_axis hu ha hb N.chart.scale hx hs (P:=U.P.point n) fun ε he =>
      N.above.all_axis (U:=U.P) N.bound (odd_two ho) (odd_four ho)
        (t.commutes N.left) (t.commutes N.scale) (t.commutes N.gap)
        hi U.span.pn hz hw hx he n
  constructor
  · intro he n
    simpa only [Units.val_one,one_smul] using action 1
      (by rw [sign_one,one_mul];exact fixed_even ho hi hd hxx he) n
  intro he n
  simpa only [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul] using action (-1)
    (by rw [sign_neg_one,neg_one_mul];exact moved_odd ho hi hy hy' hd hxx he) n

include hQ hc in
theorem true_quarter (hα:α≠0) (ho:p≠2) (H:Branch p b Q i) (hf:Chosen p b Q f)
    (hz:N.readX (U.P.point 1)=1) (hw:∀n,‖N.readX (U.P.point (n+1))‖=1)
    (he:Even (α*N.scale).valuation) :
    G5.CTSk.act (stable α β) f (Disk.turn hu ha hb (U.P.point 2))=
      (localSign (α*N.scale):ℤ) • Disk.turn hu ha hb (U.P.point 2):=by
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] N.scale) (by decide : 0<2)
  have hxx:(u*x)^2=ι ℚ_[p] (α*N.scale):=by rw [mul_pow,ha,hx,map_mul]
  apply turn_axis hu ha hb N.chart.scale hx (chosen_sign ho H hf (mul_ne_zero hα N.chart.scale) hxx he)
  intro ε hε
  exact N.above.quarter_axis (U:=U.P) N.bound (f.commutes N.left) (f.commutes N.scale)
    (f.commutes N.gap) U.span.pn hz (hw 1) hx hε

#print axioms true_bend
#print axioms true_axis
#print axioms true_quarter
end DotsLift.CrossPrime.Triad.FixedOdd
end
