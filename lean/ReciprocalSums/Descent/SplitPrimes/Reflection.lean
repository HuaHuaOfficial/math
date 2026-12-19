import ReciprocalSums.Descent.SplitPrimes.Joint
import ReciprocalSums.CMForms.CMReversal
import ReciprocalSums.CMForms.CMSquare
import ReciprocalSums.RayClassGroups.Unique

/-! Reflection of the conductor-r ray. Only the first j is used; the
prime-to-r marking is never identified with its reflection. The same
geometric displacement on all rows therefore has the anticyclotomic sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical ComplexConjugate nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N q r h:ℕ} [Fact r.Prime] {f:Form p N} {o:Oriented A f}
   {χ:Quad ℚ} {π:A→+*ZMod N} {P:Split A r} {R:Reps A N q}
   {ιc:AA→+*ℂ} {τ:Γ ℚ} {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))}
   {a:ClassGroup A→ZMod (2^h)} {I:Ideal A}

theorem lg_inv (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (t:(ZMod r)ˣ) :
    lg L t⁻¹= -lg L t := by unfold lg;rw [map_inv];rfl

omit [IsDedekindDomain A] in
theorem Ratio.flip (o:Oriented A f) {x:A} {t:(ZMod r)ˣ}
    (h:Ratio P x t) : Ratio P (o.twin x) t⁻¹ := by
  unfold Ratio
  have hl:P.l (o.twin x)=P.r x:=DFunLike.congr_fun (o.interchange P).1 x
  have hr:P.r (o.twin x)=P.l x:=DFunLike.congr_fun (o.interchange P).2 x
  rw [hl,hr,h.1,←mul_assoc,Units.inv_mul,one_mul]
  exact ⟨rfl,mul_ne_zero t.ne_zero h.2⟩

omit [IsDedekindDomain A] in
theorem reflect_slice (o:Oriented A f) (P:Split A r) (I:Ideal A) (t:(ZMod r)ˣ) (z:ℂ) :
    z∈(Hilbert.slice P I.toAddSubgroup (some t.val)).map o.i.toAddMonoidHom ↔
    conj z∈(Hilbert.slice P (I.map o.twin).toAddSubgroup (some (t⁻¹).val)).map
      o.i.toAddMonoidHom := by
  have hr (x:A) : o.twin x ∈ Hilbert.slice P (I.map o.twin).toAddSubgroup (some (t⁻¹).val)
      ↔ x ∈ Hilbert.slice P I.toAddSubgroup (some t.val) := by
    rw [Hilbert.slice_mem,Hilbert.slice_mem,Hilbert.form_some,Hilbert.form_some,
        sub_eq_zero,sub_eq_zero]
    change (o.twin x∈I.map o.twin ∧ _) ↔ (x∈I ∧ _)
    rw [Ray.reflect_ideal,show P.l (o.twin x)=P.r x from
      DFunLike.congr_fun (o.interchange P).1 x,show P.r (o.twin x)=P.l x from
      DFunLike.congr_fun (o.interchange P).2 x]
    apply and_congr_right
    intro _
    constructor
    · intro he
      rw [he,←mul_assoc,Units.mul_inv,one_mul]
    · intro he
      rw [he,←mul_assoc,Units.inv_mul,one_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨o.twin x,(hr x).mpr hx,Ray.reflect_embed o x⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨o.twin x,(hr _).mp (by rw [o.twin_twin];exact hx),?_⟩
    change o.i x=conj z at he
    change o.i (o.twin x)=z
    rw [Ray.reflect_embed,he,starRingEnd_self_apply]

variable [Fintype (ClassGroup A)]

theorem HasAngle.flip (o:Oriented A f) {t:ZMod (2^h)} (ha:HasAngle P L I t) :
    HasAngle P L (I.map o.twin) (-t) := by
  obtain ⟨x,hx,u,hu,ht⟩:=ha
  refine ⟨o.twin x,?_,u⁻¹,hu.flip o,?_⟩
  · rw [←Ideal.map_pow,hx,Ideal.map_span,Set.image_singleton]
  rw [mul_neg,ht,lg_inv]

omit [Fintype (ClassGroup A)] in
theorem wide [Ring.HasFiniteQuotients A] (P:Split A r) (I:(Ideal A)⁰) (t:(ZMod r)ˣ) :
    Hilbert.Wide (Hilbert.slice P I.val.toAddSubgroup (some t.val)) := by
  have hw:Hilbert.Wide I.val.toAddSubgroup:=
    ⟨_,Ideal.absNorm_pos_of_nonZeroDivisors I,
      fun x=>I.val.mul_mem_right x (Ideal.absNorm_mem _)⟩
  exact hw.slice P _

variable [Fact p.Prime] [NeZero N] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem mirror (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (he:Odd (Fintype.card (ClassGroup A)))
    (ha:Based P R L a) (hc:∀x:AA,ιc (τ x)=conj (ιc x)) (d:Pair A r) :
    ∃v:Pair A r,address L a v= -address L a d ∧
       τ (fibres o π R P ιc d 0)=fibres o π R P ιc v 0 := by
  obtain ⟨i,t⟩:=d
  let I:=(R.rep i).val
  let J:=I.map o.twin
  have hj : Clean J N:=Ray.reflect_clean o (R.hN i)
  have hjr : Clean J r := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have hv:=congrArg (Ideal.map o.twin) (hr i).sup_eq
    simpa only [J,I,Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_natCast,
      Ideal.map_top] using hv
  let J₀:(Ideal A)⁰:=⟨J,mem_nonZeroDivisors_of_ne_zero (by
    obtain ⟨x,hx,h₁⟩:=hj.residue π
    intro he'
    rw [he'] at hx
    have hx':x=0:=hx
    rw [hx',map_zero] at h₁
    have hN:N∣1:=(ZMod.natCast_eq_zero_iff 1 N).mp (by rw [Nat.cast_one,h₁])
    exact Nat.prime_two.not_dvd_one (hd.trans hN))⟩
  let j:=ClassGroup.mk0 J₀
  obtain ⟨D⟩:=fibre_exists o S.e hd 0
  obtain ⟨x,y,_,_,_,_,hx₁,hx₂,hy₁,hy₂,hxy⟩:=PrincipalTest.clear_joint P D
    (I:=J₀) (J:=R.rep j) (hj.smaller hd) ((R.hN j).smaller hd)
    hjr (hr j) (R.at_class j).symm
  let w:=hx₁.unit/hx₂.unit
  have hw:Ratio P x w:=Ratio.ofUnits hx₁ hx₂
  have hy:Ratio P y 1:=⟨by rw [hy₁,hy₂,Units.val_one,mul_one],by rw [hy₂];exact one_ne_zero⟩
  refine ⟨(j,w*t⁻¹),?_,?_⟩
  · have hh:HasAngle P L (Ideal.span {x}*J₀.val) (lg L w + -a i):=
      (HasAngle.span L hw).mul ((ha i).flip o)
    rw [hxy] at hh
    have ne:=HasAngle.unique he hu hh ((HasAngle.span L hy).mul (ha j))
    have ho':lg L 1=0:=by unfold lg;rw [map_one];rfl
    rw [ho',zero_add] at ne
    change a j-lg L (w*t⁻¹)= -(a i-lg L t)
    rw [lg_mul,lg_inv,←ne]
    abel
  have hx:x≠0:=fun h=>hx₁.ne_zero (by rw [h,map_zero])
  have hy':y≠0:=fun h=>zero_ne_one (by rw [←hy₁,h,map_zero])
  have ee:=PrincipalTest.scale_slice P hx₁ hw.1 hy₁ hy₂
      (PrincipalTest.scaled_ideal hxy) (t⁻¹).val
  have hv:=PrincipalTest.invJ_eq o hx hy' ee
  have hj₀ (v:Pair A r) :
      ιc (fibres o π R P ιc v 0)=PrincipalTest.invJ o (layer R P v) := by
    obtain ⟨k,hk,hi⟩:=wide P (R.rep v.1) v.2
    exact congrFun (Hilbert.algebraic o S ho hχ ιc hk hi) 0
  apply ιc.injective
  rw [hc,hj₀,hj₀]
  refine Eq.trans ?_ hv
  obtain ⟨k,hk,hi⟩:=wide P (R.rep i) t
  obtain ⟨k',hk',hi'⟩:=wide P J₀ t⁻¹
  obtain ⟨B,hB⟩:=Distinguish.chart_subgroup o _ hk hi
  obtain ⟨C,hC⟩:=Distinguish.chart_subgroup o _ hk' hi'
  unfold PrincipalTest.invJ layer
  rw [map_inv₀]
  apply congrArg Inv.inv
  change conj (cusp ((Hilbert.slice P I.toAddSubgroup (some t.val)).map o.i.toAddMonoidHom)) =
    cusp ((Hilbert.slice P J₀.val.toAddSubgroup (some (t⁻¹).val)).map o.i.toAddMonoidHom)
  dsimp only [I]
  rw [←hB,←hC]
  apply Ray.reflect_period
  intro z
  change z∈B.lattice.toAddSubgroup ↔ conj z∈C.lattice.toAddSubgroup
  rw [hB,hC]
  exact reflect_slice o P I t z

theorem anti (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (he:Odd (Fintype.card (ClassGroup A)))
    (ha:Based P R L a) (hc:∀x:AA,ιc (τ x)=conj (ιc x))
    {ρ:cutGroup χ→*Multiplicative (ZMod (2^h))}
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (g t:cutGroup χ) (ht:t.val=τ*g.val*τ) : ρ t=(ρ g)⁻¹ := by
  let d:Pair A r:=(1,1)
  obtain ⟨v,hv,hv'⟩:=mirror o S ho hχ hd hu hr he ha hc d
  obtain ⟨u,hu'⟩:=hρ g
  obtain ⟨w,hw,hw'⟩:=mirror o S ho hχ hd hu hr he ha hc (u v)
  obtain ⟨s,hs⟩:=hρ t
  have hh:fibres o π R P ιc (s d) 0=fibres o π R P ιc w 0 := by
    have hx:g.val (fibres o π R P ιc v 0)=fibres o π R P ιc (u v) 0:=
      congrFun (hu' v).2 0
    calc
      _ = t.val (fibres o π R P ιc d 0) := (congrFun (hs d).2 0).symm
      _ = _ := by rw [ht,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hv',hx,hw']
  have hi:=congrArg (address L a) (separated o S ho hχ hu hr P ιc hh)
  rw [(hs d).1,hw,(hu' v).1,hv] at hi
  refine congrArg Multiplicative.ofAdd (show (ρ t).toAdd= -(ρ g).toAdd from ?_)
  linear_combination hi

open ReciprocalSums.OnePlace in
theorem outer (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (he:Odd (Fintype.card (ClassGroup A)))
    (ha:Based P R L a) {ρ:cutGroup χ→*Multiplicative (ZMod (2^h))}
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) :
    ∀u:Γ ℚ,u∉cutGroup χ→∀x y:cutGroup χ,y.val=u*x.val*u⁻¹→ρ y=(ρ x)⁻¹ := by
  obtain ⟨c,ht,hc⟩:=Ray.real_at ιc
  have h₀:=ht.outside (Fact.out:p.Prime).pos hχ
  intro u hu' x y hy
  have h₁ : χ u= -1 := (Int.units_eq_one_or _).resolve_left hu'
  let v:cutGroup χ:=⟨u*c⁻¹,by
    change χ (u*c⁻¹)=1
    rw [map_mul,map_inv,h₁,h₀,mul_inv_cancel]⟩
  let t:=ReciprocalSums.RayClassGroups.adj (cutGroup χ) c x
  have ht':ρ t=(ρ x)⁻¹:=anti o S ho hχ hd hu hr he ha hc hρ x t (by
    change c*x.val*c⁻¹=c*x.val*c
    rw [inv_eq_of_mul_eq_one_right ((sq c).symm.trans ht.order)])
  have hy':y=v*t*v⁻¹ := by
    apply Subtype.ext
    change y.val=u*c⁻¹*(c*x.val*c⁻¹)*(u*c⁻¹)⁻¹
    rw [hy]
    group
  rw [hy',map_mul,map_inv,map_mul,ht',mul_comm (ρ v),mul_assoc,mul_inv_cancel,mul_one]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
