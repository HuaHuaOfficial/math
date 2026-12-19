import ReciprocalSums.HeckeOperators.Nest
import ReciprocalSums.Arithmetic.Coboundary
import ReciprocalSums.WeilPairing.GoodWall
import ReciprocalSums.WeilPairing.PureClock
import ReciprocalSums.WeilPairing.Quarter

/-! Ordered local assembly for the fixed-prime readout; adapted from WeilNestWall, WeilPlaceEuler, WeilEnsemble, ReciprocalSums.WeilPairing.QuarterAt. -/

/-! A local arrangement over the original rational prime, with scale and
normalization in the base field. Its witness stores no Galois matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd.Node
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

structure Nest (m:ℚ_[p]) where
  left:ℚ_[p]
  scale:ℚ_[p]
  gap:ℚ_[p]
  chart:Chart m left scale gap
  small:‖gap‖<1
  pos:0<‖gap‖

variable (N:Nest m)

theorem Nest.above : Chart (ι ℚ_[p] m) (ι ℚ_[p] N.left) (ι ℚ_[p] N.scale) (ι ℚ_[p] N.gap):=by
  have hd:=N.chart
  refine ⟨emb_zero hd.scale,?_,?_,?_⟩
  · simpa only [map_mul,map_sub,map_one,map_zero] using congrArg (ι ℚ_[p]) hd.root
  · simpa only [map_add,map_mul,map_one,map_ofNat] using congrArg (ι ℚ_[p]) hd.sum
  simpa only [map_add,map_mul,map_one,map_ofNat,map_pow] using congrArg (ι ℚ_[p]) hd.cross

theorem Nest.bound : ‖ι ℚ_[p] N.gap‖<1:=
  (PadicAlgCl.norm_extends p N.gap).trans_lt N.small

theorem Nest.positive : 0<‖ι ℚ_[p] N.gap‖:=
  N.pos.trans_eq (PadicAlgCl.norm_extends p N.gap).symm

theorem Nest.order :
    ∃(n k:ℕ),Odd k ∧ ‖ι ℚ_[p] N.gap‖=‖(p:PadicAlgCl p)‖^(2^n*k:ℕ):=by
  have h₀:N.gap≠0:=norm_pos_iff.mp N.pos
  have h₁:0<N.gap.valuation:=by
    by_contra! he
    have hn:=Padic.norm_eq_zpow_neg_valuation h₀
    have hp':1≤(p:ℝ):=by exact_mod_cast hp.out.one_lt.le
    exact N.small.not_ge ((one_le_zpow₀ hp' (neg_nonneg.mpr he)).trans_eq hn.symm)
  obtain ⟨n,k,hk,hv⟩:=Nat.exists_eq_two_pow_mul_odd
    (show N.gap.valuation.toNat≠0 by omega)
  refine ⟨n,k,hk,?_⟩
  rw [rational_norm h₀,←hv,←zpow_natCast,Int.toNat_of_nonneg h₁.le]

def Nest.readX (P:Geom m):PadicAlgCl p:=projected (ι ℚ_[p] N.left) (ι ℚ_[p] N.scale) P

theorem Nest.act_x (g:Γ ℚ_[p]) (P:Geom m) : N.readX (act m g P)=g (N.readX P):=
  apply_projected (g.commutes N.left) (g.commutes N.scale) P

theorem Nest.axes (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    ∃U:Axes (Geom m),N.readX (U.P.point 1)=1 ∧ N.readX (U.Q.point 1)=0 ∧
      ∀n:ℕ,‖N.readX (U.P.point (n+1))‖=1:=
  N.above.axes (emb_zero hm) (emb_one hl) (geometric_half hm hl)
    N.positive N.bound (odd_four ho)

end ReciprocalSums.WeilPairing.FixedOdd.Node
end

/-! The same chosen inertial element produces both the required bend
at finite depth in the transverse axis and the action on the other axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd.Node
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (N:Nest m)

theorem Nest.bend (ho:p≠2) (H:Branch p b Q i) (ht:InQ Q (atVertex p b t))
    (hy:y^2=(p:PadicAlgCl p)) (hy':t y= -y) (U:Axes (Geom m))
    (hz:N.readX (U.Q.point 1)=0) {n k:ℕ} (hk:Odd k)
    (hv:‖ι ℚ_[p] N.gap‖=‖(p:PadicAlgCl p)‖^(2^n*k:ℕ)) :
    act m t (U.Q.point (n+2))≠U.Q.point (n+2):=by
  have hp₀:0<‖(p:PadicAlgCl p)‖:=norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨j,hj,hj'⟩:=N.above.transverse_size (Q:=U.Q) U.span.qn hz N.positive N.bound
    (odd_four ho) hk hp₀ hv
  intro he
  apply norm_odd_flip ho (g:=t) (fun _ hx=>H.inertia ht hx) hy hy' hj hj'
  exact (N.act_x t (U.Q.point (n+2))).symm.trans (congrArg N.readX he)

theorem Nest.tame (ho:p≠2) (H:Branch p b Q i) (ht:InQ Q (atVertex p b t))
    (hy:y^2=(p:PadicAlgCl p)) (hy':t y= -y) (U:Axes (Geom m))
    (hz:N.readX (U.P.point 1)=1) (hu:∀n,‖N.readX (U.P.point (n+1))‖=1) :
    (Even N.scale.valuation → ∀n,act m t (U.P.point n)=U.P.point n) ∧
    (Odd N.scale.valuation → ∀n,act m t (U.P.point n)= -U.P.point n):=by
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] N.scale) (by decide : 0<2)
  have hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖t z-z‖<1:=fun _ h=>H.inertia ht h
  have all (s:ℤˣ) (hs:t x=ReciprocalSums.Selmer.sign (PadicAlgCl p) s*x) :=
    N.above.all_axis (U:=U.P) N.bound (odd_two ho) (odd_four ho) (t.commutes N.left)
      (t.commutes N.scale) (t.commutes N.gap) hi U.span.pn hz hu hx hs
  constructor
  · intro he n
    simpa only [Units.val_one,one_smul] using all 1
      (by rw [ReciprocalSums.Selmer.sign_one,one_mul];exact fixed_even ho hi N.chart.scale hx he) n
  intro he n
  simpa only [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul] using all (-1)
    (by rw [ReciprocalSums.Selmer.sign_neg_one,neg_one_mul];exact moved_odd ho hi hy hy' N.chart.scale hx he) n

theorem Nest.frobenius (ho:p≠2) (H:Branch p b Q i) (hf:Chosen p b Q f)
    (U:Axes (Geom m)) (hz:N.readX (U.P.point 1)=1) (hu:∀n,‖N.readX (U.P.point (n+1))‖=1)
    (he:Even N.scale.valuation) :
    act m f (U.P.point 2)=(localSign N.scale:ℤ) • U.P.point 2:=by
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] N.scale) (by decide : 0<2)
  exact N.above.quarter_axis (U:=U.P) N.bound (f.commutes N.left) (f.commutes N.scale)
    (f.commutes N.gap) U.span.pn hz (hu 1) hx (chosen_sign ho H hf N.chart.scale hx he)

end ReciprocalSums.WeilPairing.FixedOdd.Node
end

/-! Uniform singular Euler relation over the original coefficient module.
The finite loss is chosen before all labels, rings, representations and depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd.Node
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (N:Nest m)

def Nest.factor {B:Type} [CommRing B] (w:B) : B :=
  if Even N.scale.valuation then (p:B)-((localSign (-N.scale):ℤ):B)*w else 1

theorem Nest.wall (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f t:Γ ℚ_[p]} {y:PadicAlgCl p}
      {e:ℕ} {B:Type} [CommRing B]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect m e)} {z:Γ ℚ_[p]→(B→+Vect m e)},
      Branch p b Q i → Chosen p b Q f → Law R z → Seen b Q R z f t →
      y^2=(p:PadicAlgCl p) → t y= -y →
      ∀ w:B, (∀v a,R f v a=vectors m e f (v (w*a))) →
        (∀v a,R t v a=vectors m e t (v a)) →
        ∃u:B→+Vect m e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
          R g u-u=(2:ℕ)^c • pre (N.factor w) (z g):=by
  obtain ⟨n,k,hk,hv⟩:=N.order
  obtain ⟨U,hp',hq,hu⟩:=N.axes ho hm hl
  refine ⟨n+2,?_⟩
  intro b Q hQ hc i f t y e B rB R z H hf hz h hy hy' w hF hi
  obtain ⟨pos,neg⟩:=N.tame ho H h.ramified hy hy' U hp' hu
  unfold Nest.factor
  by_cases he:Even N.scale.valuation
  · rw [if_pos he]
    have ha:(localSign (-N.scale):ℤ)=1 ∨ (localSign (-N.scale):ℤ)= -1:=by
      rcases Int.units_eq_one_or (localSign (-N.scale)) with ha|ha
      · exact Or.inl (by rw [ha] <;> rfl)
      exact Or.inr (by rw [ha] <;> rfl)
    exact multiplicative_wall U hm hl hz h ho H.stable hf (pos he)
      (N.bend ho H h.ramified hy hy' U hq hk hv)
      (N.frobenius ho H hf U hp' hu he) ha (sign_relation ho H hf N.chart.scale he) w hF hi
  rw [if_neg he]
  obtain ⟨u,hu'⟩:=additive_wall U hm hl h ho hf (neg (Int.not_even_iff_odd.mp he)) hi
  refine ⟨(2:ℕ)^n • u,fun g hg=>?_⟩
  have hpre:pre (1:B) (z g)=z g:=by apply AddMonoidHom.ext;intro x;rw [pre_apply,one_mul]
  rw [map_nsmul,←nsmul_sub,hu' g hg,hpre,pow_add,mul_smul] <;> rfl

end ReciprocalSums.WeilPairing.FixedOdd.Node
end

/-! The scale in the bad Euler polynomial is obtained directly from
the original rational Legendre parameter, not from a choice of a split place. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem sample_at (s:Sample K ε m) : (m:ℚ_[p])≠0 ∧ (m:ℚ_[p])≠1:=by
  constructor
  · exact_mod_cast s.gates.1.ne'
  exact_mod_cast s.gates.2.1.ne

theorem least_branch (s:Sample K ε m) (hd:p∣bad m)
    (h:¬ ‖(m:ℚ_[p])‖<1) (h':¬ ‖(m:ℚ_[p])-1‖<1) : 1<‖(m:ℚ_[p])‖:=by
  by_contra! he
  have hx:‖(m:ℚ_[p])‖=1:=le_antisymm he (le_of_not_gt h)
  have h₀:(m.den:ℚ_[p])*(m:ℚ_[p])=m.num.natAbs:=by
    have hy:(m.num.natAbs:ℤ)=m.num:=by
      rw [Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr s.gates.1)]
    have hy':(m.num.natAbs:ℚ)=m.num:=by
      simpa only [Int.cast_natCast] using congrArg (fun u:ℤ=>(u:ℚ)) hy
    exact_mod_cast (Rat.den_mul_eq_num m).trans hy'.symm
  have same:‖(m.den:ℚ_[p])‖=‖(m.num.natAbs:ℚ_[p])‖:=by rw [←h₀,norm_mul,hx,mul_one]
  have hn:¬p∣m.den:=by
    intro hr
    have hs:p∣m.num.natAbs:=(Padic.norm_natCast_lt_one_iff).mp
      (same.symm.trans_lt (Padic.norm_natCast_lt_one_iff.mpr hr))
    have hdv:=Nat.dvd_gcd hs hr
    rw [m.reduced.gcd_eq_one] at hdv
    exact hp.out.not_dvd_one hdv
  have hu:‖(m.den:ℚ_[p])‖=1:=Padic.norm_natCast_eq_one_iff.mpr
    (hp.out.coprime_iff_not_dvd.mpr hn)
  have hv:¬p∣m.num.natAbs:=hp.out.coprime_iff_not_dvd.mp
    (Padic.norm_natCast_eq_one_iff.mp (same.symm.trans hu))
  rw [bad,hp.out.dvd_mul,hp.out.dvd_mul] at hd
  have he':p∣m.den-m.num.natAbs:=hd.resolve_left (not_or.mpr ⟨hn,hv⟩)
  apply h'
  have hdiff:=Padic.norm_natCast_lt_one_iff.mpr he'
  rw [Nat.cast_sub (numerator s).2.1.le,←h₀,show (m.den:ℚ_[p])-(m.den:ℚ_[p])*(m:ℚ_[p]) =
      (m.den:ℚ_[p])*(1-(m:ℚ_[p])) by ring,norm_mul,hu,one_mul,norm_sub_rev] at hdiff
  exact hdiff

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! All three degenerations use the same integral Legendre equation,
by a change of variable with the base-field scale specified by scaleAt. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem actual_nest (s:Sample K ε m) (hd:p∣bad m) :
    ∃N:Nest (m:ℚ_[p]),N.scale=scaleAt m p:=by
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  unfold scaleAt
  split
  next h=>
    refine ⟨⟨0,1,m,?_,h,norm_pos_iff.mpr hm⟩,rfl⟩
    exact ⟨one_ne_zero,by ring,by ring,by ring⟩
  next h=>
    split
    next h' =>
      have hh:‖1-(m:ℚ_[p])‖<1:=by rw [norm_sub_rev];exact h'
      refine ⟨⟨1,-1,1-(m:ℚ_[p]),?_,hh,norm_pos_iff.mpr (sub_ne_zero.mpr hl.symm)⟩,rfl⟩
      exact ⟨neg_ne_zero.mpr one_ne_zero,by ring,by ring,by ring⟩
    next h'=>
      have hh:‖(m:ℚ_[p])⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (least_branch s hd h h')
      refine ⟨⟨0,m,(m:ℚ_[p])⁻¹,?_,hh,norm_pos_iff.mpr (inv_ne_zero hm)⟩,rfl⟩
      exact ⟨hm,by ring,by field_simp <;> ring,by field_simp <;> ring⟩

variable {B:Type} [CommRing B]

theorem factor_actual {N:Nest (m:ℚ_[p])} (h:N.scale=scaleAt m p) (w:B) :
    N.factor w=badEuler m p w:=by
  unfold Nest.factor badEuler badTrace
  rw [h]
  by_cases he:Even (scaleAt m p).valuation
  · rw [if_pos he,if_pos he,if_neg (Units.ne_zero _)]
  rw [if_neg he,if_neg he,if_pos rfl]

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! A uniform annihilator on the restriction to inertia, for the actual
sample and the specified branch of arithmetic Frobenius. No epsilon, label,
coefficient precision or rank is used for choosing the loss. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem place_euler (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f:Γ ℚ_[p]}
      {e a:ℕ} {B:Type} [CommRing B] [Finite (B→+Vect (m:ℚ_[p]) e)]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}
      {z:Γ ℚ_[p]→(B→+Vect (m:ℚ_[p]) e)},
      Branch p b Q i → Chosen p b Q f → Law R z → Loc z →
      (∀v,Loc (fun g=>R g v)) → (∀g v,R (g^(2^a:ℕ)) v=v) →
      ∀ w:B,(∀v x,R f v x=vectors _ e f (v (w*x))) →
        (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→∀v x,R g v x=vectors _ e g (v x)) →
        ∃u:B→+Vect (m:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
          R g u-u=(2:ℕ)^c • pre (localEuler m p w) (z g):=by
  have ho:p≠2:=h₂.ne'
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  by_cases hd:p∣bad m
  · obtain ⟨N,hN⟩:=actual_nest s hd
    obtain ⟨c,hc⟩:=N.wall ho hm hl
    refine ⟨c,?_⟩
    intro b Q hQ hchar i f e a B rB fin R z H hf hz hlz hR ha w hF hi
    have he (v:B→+Vect (m:ℚ_[p]) e) : (2:ℕ)^e • v=0:=by
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
      exact Subtype.ext (v x).property
    obtain ⟨t,y,h,hy,hy'⟩:=see_joint ho b Q H.stable f hf hz hlz hR he ha
    rw [localEuler,if_pos hd,←factor_actual hN]
    exact hc H hf hz h hy hy' w hF (hi t h.ramified)
  refine ⟨0,?_⟩
  intro b Q hQ hchar i f e a B rB fin R z H hf hz hlz hR ha w hF hi
  have he (v:B→+Vect (m:ℚ_[p]) e) : (2:ℕ)^e • v=0:=by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
    exact Subtype.ext (v x).property
  obtain ⟨t,y,h,hy,hy'⟩:=see_joint ho b Q H.stable f hf hz hlz hR he ha
  refine ⟨0,fun g hg=>?_⟩
  rw [map_zero,sub_zero,pow_zero,one_smul,localEuler,if_neg hd]
  symm
  exact AddMonoidHom.ext (fun x=>good_wall s hz h ⟨Q,hQ,hchar,hf⟩ h₂ hd w hF (hi t h.ramified) g hg x)

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! Transverse scalar readout on the actual nodal representation.
A fixed loss is allowed both for reading and for the inverse, but it
does not depend on the precision or on the length of the test ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]
variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}

open scoped Pointwise
include hQ hC in
theorem nodal_reader (U:Axes (Geom (m:ℚ_[p]))) (hm:(m:ℚ_[p])≠0) (hl:(m:ℚ_[p])≠1)
    (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    (hp':∀n,act _ t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc':act _ t (U.Q.point c)≠U.Q.point c)
    {s a:ℤ} (htop:act _ f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a)
    (w:B) (hF:∀v y,R f v y=vectors _ e f (v (w*y)))
    (hi:∀v y,R t v y=vectors _ e t (v y)) :
    Nonempty (Reader R f t (c+c) ((p:B)-(a:B)*w)):=by
  have hchar:=positive_action U hm hl ho hs hf ht hp' hc' htop ha he e
  have hT:=positive_column U t (both_det U hm hl ho hf ht).2 hp'
  have hd:=measured_off U hT hc'
  obtain ⟨J,hJ⟩:=shear_section U hT hd e
  refine ⟨⟨(2:ℕ)^c • probe U e 0 1,?_,?_⟩⟩
  · intro v hv x
    have hx:=multiplicative_factor hF hi hchar hv
    obtain ⟨y,hy⟩:=(skewImage_mem R t).mp hx
    have hz:=DFunLike.congr_fun hy x
    rw [AddMonoidHom.sub_apply,hi,AddMonoidHom.nsmul_apply,pre_apply] at hz
    rw [AddMonoidHom.nsmul_apply,←map_nsmul,←hz]
    exact shear_constant U hT e _
  intro v _ hv
  refine (skewImage_mem R t).mpr ⟨J.comp ((2:ℕ)^c • v),?_⟩
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.sub_apply,hi,AddMonoidHom.comp_apply,AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply,pow_add,mul_smul]
  apply hJ
  rw [map_nsmul]
  exact hv x

include hQ hC in
theorem zero_reader (U:Axes (Geom (m:ℚ_[p]))) (hm:(m:ℚ_[p])≠0) (hl:(m:ℚ_[p])≠1)
    (ho:p≠2) (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    (hp':∀n,act _ t (U.P.point n)= -U.P.point n) (c:ℕ) (d:B)
    (hi:∀v y,R t v y=vectors _ e t (v y)) :
    Nonempty (Reader R f t (c+2) d):=by
  have hchar:=factor_negative U t (both_det U hm hl ho hf ht).2 hp' e
  refine ⟨⟨0,fun _ _ _=>rfl,fun v _ _=>?_⟩⟩
  rw [pow_add,mul_smul]
  exact (skewImage R t).nsmul_mem (additive_factor (x:=v) hi hchar) _

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! A single scalar functional reads every tame residue cocycle in
the same representation. Its price precedes the residue place and depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]

open Node WeierstrassCurve

theorem bare_axes {l:ℚ_[p]} (hm:l≠0) (hl:l≠1) : Nonempty (Axes (Geom l)):=by
  have h₀:=emb_zero hm
  have h₁:=emb_one hl
  have he:Chart (ι ℚ_[p] l) 0 1 (ι ℚ_[p] l):=⟨one_ne_zero,by ring,by ring,by ring⟩
  let P:=Node.root h₀ h₁ he.root_one
  let Q:=Node.root h₀ h₁ he.root
  have hP:rawX P=0+1:=rfl
  have hQ:rawX Q=0:=rfl
  have fr:ReciprocalSums.Shear.Frame P Q:=two_frame h₀ h₁ (geometric_half hm hl)
    (root_twice _ _ _) (root_twice _ _ _) (Affine.Point.some_ne_zero _)
    (Affine.Point.some_ne_zero _) (by intro h;rw [h,hQ,zero_add] at hP;exact zero_ne_one hP)
  exact axes_of_frame fr

theorem all_reader (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f t:Γ ℚ_[p]} {y:PadicAlgCl p}
      {e:ℕ} {B:Type} [CommRing B]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)},
      Branch p b Q i → Chosen p b Q f → InQ Q (atVertex p b t) →
      y^2=(p:PadicAlgCl p) → t y= -y →
      ∀ w:B, (∀v x,R f v x=vectors _ e f (v (w*x))) →
        (∀v x,R t v x=vectors _ e t (v x)) →
        Nonempty (Reader R f t c (localEuler m p w)):=by
  have ho:p≠2:=h₂.ne'
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  by_cases hd:p∣bad m
  · obtain ⟨N,hN⟩:=actual_nest s hd
    obtain ⟨n,k,hk,hv⟩:=N.order
    obtain ⟨U,hp',hq,hu⟩:=N.axes ho hm hl
    refine ⟨n+2+(n+2),?_⟩
    intro b Q hQ hc i f t y e B rB R H hf ht hy hy' w hF hi
    obtain ⟨pos,neg⟩:=N.tame ho H ht hy hy' U hp' hu
    rw [localEuler,if_pos hd,←factor_actual hN,Nest.factor]
    by_cases he:Even N.scale.valuation
    · rw [if_pos he]
      have ha:(localSign (-N.scale):ℤ)=1 ∨ (localSign (-N.scale):ℤ)= -1:=by
        rcases Int.units_eq_one_or (localSign (-N.scale)) with ha|ha
        · exact Or.inl (by rw [ha] <;> rfl)
        exact Or.inr (by rw [ha] <;> rfl)
      exact nodal_reader U hm hl ho H.stable hf ht (pos he)
        (N.bend ho H ht hy hy' U hq hk hv)
        (N.frobenius ho H hf U hp' hu he) ha (sign_relation ho H hf N.chart.scale he) w hF hi
    rw [if_neg he]
    exact zero_reader U hm hl ho hf ht (neg (Int.not_even_iff_odd.mp he)) (n+2+n) 1 hi
  obtain ⟨c,hc⟩:=discriminant_depth hp.out ho (pointTrace m p)
  obtain ⟨U⟩:=bare_axes hm hl
  refine ⟨c,?_⟩
  intro b Q hQ hc' i f t y e B rB R H hf ht _ _ w hF hi
  rw [localEuler,if_neg hd]
  exact good_reader s h₂ hd hf ht hc U w hF hi

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! A fixed tame observation of all the classes at once. The choice of
a tame generator is not allowed to depend on the class index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {V:Type} [AddCommGroup V] [Finite V] {J:Type} [Finite J]
variable {R:Γ ℚ_[p]→*AddMonoid.End V} {z:J→Γ ℚ_[p]→V}

def together (J:Type) (R:Γ ℚ_[p]→*AddMonoid.End V) :
    Γ ℚ_[p]→*AddMonoid.End (J→V) where
  toFun g:=AddMonoidHom.mk' (fun (v:J→V) (j:J)=>R g (v j)) (fun u v=>funext fun _=>map_add _ _ _)
  map_one':=by apply AddMonoidHom.ext;intro v;funext j;change R 1 (v j)=v j;rw [map_one];rfl
  map_mul' g h:=by
    apply AddMonoidHom.ext;intro v;funext j;exact mul_run R g h (v j)

def bundle (z:J→Γ ℚ_[p]→V) (g:Γ ℚ_[p]) (j:J):V:=z j g

theorem bundle_law (hz:∀j,Law R (z j)) : Law (together J R) (bundle z):=
  fun g h=>funext fun j=>hz j g h

theorem bundle_loc (hz:∀j,Loc (z j)) : Loc (bundle z):=by
  intro g
  filter_upwards [eventually_all.mpr fun j:J=>hz j g] with u hu
  exact funext hu

theorem together_loc (ht:∀x:V,Loc (fun g=>R g x)) (x:J→V) :
    Loc (fun g=>together J R g x):=by
  intro g
  filter_upwards [eventually_all.mpr fun j:J=>ht (x j) g] with u hu
  exact funext hu

theorem bundle_singular (h:Seen b Q (together J R) (bundle z) f t) (j:J) :
    R f (z j t)-p • z j t∈skewImage R t:=by
  obtain ⟨u,hu⟩:=(skewImage_mem _ _).mp h.singular_class
  exact (skewImage_mem _ _).mpr ⟨u j,congrFun hu j⟩

theorem bundle_diff (h:Seen b Q (together J R) (bundle z) f t)
    (hz:∀j,Law R (z j)) (j k:J) (c:ℕ)
    (hp':(2:ℕ)^c • (z j t-z k t)∈skewImage R t) :
    ∃x:V,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→R g x-x=(2:ℕ)^c • (z j g-z k g):=by
  let d:Γ ℚ_[p]→V:=fun g=>z j g-z k g
  have hd:Law R d:=by
    intro g g'
    unfold d
    rw [hz j,hz k,map_sub]
    abel
  have hr (g:Γ ℚ_[p]) (hg:InQ Q (atVertex p b g)) :
      ∃i:ℕ,d g=d (t^i) ∧ R g=R (t^i):=by
    obtain ⟨i,hi,hR⟩:=h.ray g hg
    refine ⟨i,congrArg₂ (· - ·) (congrFun hi j) (congrFun hi k),?_⟩
    apply AddMonoidHom.ext
    intro v
    exact congrFun (DFunLike.congr_fun hR (fun _:J=>v)) j
  exact (singular_iff hd {g:Γ ℚ_[p]|InQ Q (atVertex p b g)} h.ramified hr _).mp hp'

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! Uniform singular Euler relation on arbitrary actual finite clocks.
Order of choice: price, labels, arithmetic Frobenius, all finite rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem clock_place (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ b:GI,∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      ∃f:Γ ℚ_[p],Chosen p b Q f ∧
        ∀ {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J],
        Module.Basis J ℤ_[2] V →
        ∀ {I:Type} [AddCommGroup I] {e:ℕ} {a:I→V} {r:Γ ℚ_[p]→I}
          (ha:Wave e a) (hr:Hand r),
          (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→ r g=0) →
          ∀z:Γ ℚ_[p]→Tangent V (m:ℚ_[p]) e,Law (rotary (m:ℚ_[p]) ha hr) z → Loc z →
            ∃u:Tangent V (m:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
              rotary (m:ℚ_[p]) ha hr g u-u=(2:ℕ)^c • pre (localEuler m p (a (r f))) (z g):=by
  obtain ⟨c,hc⟩:=place_euler s h₂
  refine ⟨c,fun b=>?_⟩
  obtain ⟨Q,hQ,hchar,i,H⟩:=branch (r:=p) b
  letI:=hQ
  letI:=hchar
  obtain ⟨f,hf⟩:=H.source
  refine ⟨Q,hQ,hchar,f,hf,?_⟩
  intro V rV aV J fin bas I aI e a r ha hr hI z hz hloc
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  letI:=finite_tangent bas hm hl e
  obtain ⟨d,hd⟩:=rotary_power hm hl ha hr
  refine hc (a:=d) H (f:=f) hf hz hloc (rotary_near hm hl ha hr) hd
    (a (r f)) (fun v x=>rotary_at ha hr f v x) ?_
  intro g hg v x
  rw [rotary_at,hI g hg,ha.origin,one_mul]

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! An explicit scalar tag. Equality of tags pays one inertial boundary
for the original difference, not a separate loss for each test vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]
variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}

variable {J:Type} [Finite J] {z:J→Γ ℚ_[p]→(B→+Vect (m:ℚ_[p]) e)}

theorem tag_bundle [Finite (B→+Vect (m:ℚ_[p]) e)] {c:ℕ} {d:B}
    (L:Reader R f t c d) (h:Seen b Q (together J R) (bundle z) f t)
    (hz:∀j,Law R (z j)) :
    ∃u:J→B→+ZMod (2^e),(∀j x,u j (d*x)=0) ∧
      ∀j k,u j=u k → ∃v:B→+Vect (m:ℚ_[p]) e,
        ∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→R g v-v=(2:ℕ)^c • (z j g-z k g):=by
  refine ⟨fun j=>L.read.comp (z j t),fun j=>L.vanish _ (bundle_singular h j),?_⟩
  intro j k hjk
  refine bundle_diff h hz j k c (L.price _ ?_ ?_)
  · rw [map_sub,nsmul_sub,sub_sub_sub_comm]
    exact (skewImage R t).sub_mem (bundle_singular h j) (bundle_singular h k)
  intro x
  rw [AddMonoidHom.sub_apply,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun hjk x

theorem uniform_read (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f:Γ ℚ_[p]}
      {e a:ℕ} {B:Type} [CommRing B] [Finite (B→+Vect (m:ℚ_[p]) e)]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}
      {J:Type} [Finite J] {z:J→Γ ℚ_[p]→(B→+Vect (m:ℚ_[p]) e)},
      Branch p b Q i → Chosen p b Q f → (∀j,Law R (z j)) → (∀j,Loc (z j)) →
      (∀v,Loc (fun g=>R g v)) → (∀g v,R (g^(2^a:ℕ)) v=v) →
      ∀w:B,(∀v x,R f v x=vectors _ e f (v (w*x))) →
        (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→∀v x,R g v x=vectors _ e g (v x)) →
        ∃u:J→B→+ZMod (2^e),(∀j x,u j (localEuler m p w*x)=0) ∧
          ∀j k,u j=u k → ∃v:B→+Vect (m:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
            R g v-v=(2:ℕ)^c • (z j g-z k g):=by
  obtain ⟨c,hc⟩:=all_reader s h₂
  refine ⟨c,?_⟩
  intro b Q hQ hchar i f e a B rB fin R J fJ z H hf hz hlz hR ha w hF hi
  have he (v:J→B→+Vect (m:ℚ_[p]) e) : (2:ℕ)^e • v=0:=by
    funext j
    change (2:ℕ)^e • v j=0
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
    exact Subtype.ext (v j x).property
  have hA (g:Γ ℚ_[p]) (v:J→B→+Vect (m:ℚ_[p]) e) :
      together J R (g^(2^a:ℕ)) v=v:=funext (fun j=>ha g (v j))
  obtain ⟨t,y,h,hy,hy'⟩:=see_joint h₂.ne' b Q H.stable f hf (bundle_law hz)
    (bundle_loc hlz) (together_loc hR) he hA
  obtain ⟨L⟩:=hc H hf h.ramified hy hy' w hF (hi t h.ramified)
  exact tag_bundle L h hz

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! One scalar depth in a finite family of arbitrary additive elliptic rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem clock_read (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ b:GI,∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      ∃f:Γ ℚ_[p],Chosen p b Q f ∧
        ∀ {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J],
        Module.Basis J ℤ_[2] V →
        ∀ {I:Type} [AddCommGroup I] {e:ℕ} {a:I→V} {r:Γ ℚ_[p]→I}
          (ha:Wave e a) (hr:Hand r),
          (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→ r g=0) →
          ∀ {J':Type} [Finite J'] (z:J'→Γ ℚ_[p]→Tangent V (m:ℚ_[p]) e),
            (∀j,Law (rotary (m:ℚ_[p]) ha hr) (z j)) → (∀j,Loc (z j)) →
            ∃u:J'→V→+ZMod (2^e),(∀j x,u j (localEuler m p (a (r f))*x)=0) ∧
              ∀j k,u j=u k → ∃v:Tangent V (m:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
                rotary (m:ℚ_[p]) ha hr g v-v=(2:ℕ)^c • (z j g-z k g):=by
  obtain ⟨c,hc⟩:=uniform_read s h₂
  refine ⟨c,fun b=>?_⟩
  obtain ⟨Q,hQ,hchar,i,H⟩:=branch (r:=p) b
  letI:=hQ
  letI:=hchar
  obtain ⟨f,hf⟩:=H.source
  refine ⟨Q,hQ,hchar,f,hf,?_⟩
  intro V rV aV J fin bas I aI e a r ha hr hI J' fJ z hz hloc
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  letI:=finite_tangent bas hm hl e
  obtain ⟨d,hd⟩:=rotary_power hm hl ha hr
  refine hc (a:=d) H (f:=f) hf hz hloc (rotary_near hm hl ha hr) hd
    (a (r f)) (fun v x=>rotary_at ha hr f v x) ?_
  intro g hg v x
  rw [rotary_at,hI g hg,ha.origin,one_mul]

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! The fixed-prime readout with all residue data explicit, so that
the very same normalized place can be used for local reciprocity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.OnePlace Filter MulAction Node
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

theorem clock_read_at (s:Sample K ε m) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hchar:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f:Γ ℚ_[p]}, Branch p b Q i → Chosen p b Q f →
        ∀ {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J],
        Module.Basis J ℤ_[2] V →
        ∀ {I:Type} [AddCommGroup I] {e:ℕ} {a:I→V} {r:Γ ℚ_[p]→I}
          (ha:Wave e a) (hr:Hand r),
          (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→ r g=0) →
          ∀ {J':Type} [Finite J'] (z:J'→Γ ℚ_[p]→Tangent V (m:ℚ_[p]) e),
            (∀j,Law (rotary (m:ℚ_[p]) ha hr) (z j)) → (∀j,Loc (z j)) →
            ∃u:J'→V→+ZMod (2^e),(∀j x,u j (localEuler m p (a (r f))*x)=0) ∧
              ∀j k,u j=u k → ∃v:Tangent V (m:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
                rotary (m:ℚ_[p]) ha hr g v-v=(2:ℕ)^c • (z j g-z k g):=by
  obtain ⟨c,hc⟩:=uniform_read s h₂
  refine ⟨c,?_⟩
  intro b Q hQ hchar i f H hf V rV aV J fin bas I aI e a r ha hr hI J' fJ z hz hloc
  obtain ⟨hm,hl⟩:=sample_at (p:=p) s
  letI:=finite_tangent bas hm hl e
  obtain ⟨d,hd⟩:=rotary_power hm hl ha hr
  refine hc (a:=d) H (f:=f) hf hz hloc (rotary_near hm hl ha hr) hd
    (a (r f)) (fun v x=>rotary_at ha hr f v x) ?_
  intro g hg v x
  rw [rotary_at,hI g hg,ha.origin,one_mul]

end ReciprocalSums.WeilPairing.FixedOdd
end
