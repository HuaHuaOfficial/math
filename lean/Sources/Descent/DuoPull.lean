import ReceiverDuoPeak

/-! The product over all index-r sublattices.  We need the exact power
of r, not merely an upper bound on the degree of an integral equation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

local notation "D₁" => (CuspForm.discriminant:ModularForm 𝒮ℒ 12)

theorem phases (ho:2<r) : (∏i:ZMod r, ξ r^i.val)=1:=by
  rw [Finset.prod_pow_eq_pow_sum]
  apply (primitive.pow_eq_one_iff_dvd _).mpr
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]
  have h:(∑i:ZMod r,-i)=∑i:ZMod r,i:=Equiv.sum_comp (Equiv.neg _) id
  rw [sum_neg_distrib] at h
  have hn:(2:ZMod r)≠0:=by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 r).mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  apply (mul_eq_zero.mp (show (2:ZMod r)*(∑i:ZMod r,i)=0 by
    linear_combination -h)).resolve_left hn

def head (r:ℕ) [Fact r.Prime]:ℂ:=(r:ℂ)^12*∏i:ZMod r,ξ r^i.val

theorem roots_ne (r:ℕ) [hr:Fact r.Prime] : (∏i:ZMod r,ξ r^i.val)≠0:=
  prod_ne_zero_iff.mpr fun _ _=>pow_ne_zero _ (Complex.exp_ne_zero _)

theorem head_ne (r:ℕ) [hr:Fact r.Prime] : head r ≠ 0:=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.out.ne_zero)) (roots_ne r)

def ratio (r:ℕ) [Fact r.Prime] (z:ℍ):ℂ:=Wheel.orbit r D₁ z / Δ z^(r+1)

theorem ratio_pure : Pure (r+1) (ratio r):=by
  refine ⟨Wheel.norm r D₁,fun z=>
    (mul_div_cancel₀ (Wheel.orbit r D₁ z) (pow_ne_zero (r+1) (discriminant_ne_zero z))).symm⟩

theorem ratio_chart (r:ℕ) [Fact r.Prime] :
    ratio r ∘ tile r none=(fun _=>head r) * ((rawD ∘ tile r none) ∘ tile r none) *
    (∏i:ZMod r,rawD ∘ shift i) * (rawE ∘ tile r none)^(r+1):=by
  funext z
  have he: ∏i:ZMod r,x (shift i z)=(∏i:ZMod r,ξ r^i.val)*x z^r:=by
    simp only [x_shift,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      ZMod.card]
  have hd : Wheel.orbit r D₁ (tile r none z)=(r:ℂ)^12*Δ (tile r none (tile r none z))*
      ∏i:ZMod r,Δ (shift i z):=by
    rw [Wheel.orbit,Fintype.prod_option]
    simp only [strand_some]
    rfl
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Finset.prod_apply,ratio,hd,rawD,
    rawE,Finset.prod_div_distrib,he,x_south]
  rw [div_pow,pow_succ (x z^r)]
  unfold head
  field_simp [discriminant_ne_zero,x_ne,roots_ne]

theorem orbit_head (r:ℕ) [Fact r.Prime] (z:ℍ) :
    Wheel.orbit r D₁ z=head r*Δ z^(r+1):=by
  have h:=(((Over.const (head r)).mul ((dOver.south (r:=r)).south (r:=r))).mul
    (Over.product univ _ _ (fun i:ZMod r=>dOver.spin i))).mul
      ((eOver.south (r:=r)).pow (r+1))
  rw [←ratio_chart r] at h
  have he:=congrFun (ratio_pure.constant h) z
  have hc (i:ZMod r):PowerSeries.constantCoeff (PowerSeries.rescale (ξ r^i.val) (cx dSeries))=1:=by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [cx,cx_head,dSeries_one]
  rw [←div_eq_iff (pow_ne_zero _ (discriminant_ne_zero _))]
  change ratio r z=_
  rw [map_mul,map_mul,map_mul,map_prod] at he
  simp only [hc] at he
  simpa [cx,cx_head,dSeries_one,eSeries_one] using he

theorem orbit_delta (ho:2<r) (z:ℍ) :
    Wheel.orbit r D₁ z=(r:ℂ)^12*Δ z^(r+1):=by
  rw [orbit_head,head,phases ho,mul_one]

theorem strand_ne (i:Option (ZMod r)) (z:ℍ) : strand D₁ i z≠0:=by
  unfold strand
  apply mul_ne_zero _ (discriminant_ne_zero (tile r i z))
  split
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  · exact one_ne_zero

theorem jump_ne (i:Option (ZMod r)) (z:ℍ) : jump r i z≠0:=
  mul_ne_zero (div_ne_zero (discriminant_ne_zero _) (strand_ne _ _))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.out.ne_zero))

theorem jumps (ho:2<r) (z:ℍ) :
    (∏i:Option (ZMod r),jump r i z)=((r:ℂ)^12)^r:=by
  simp only [jump,Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_option,ZMod.card]
  rw [show (∏i:Option (ZMod r),strand D₁ i z)=Wheel.orbit r D₁ z from rfl,orbit_delta ho,
    pow_succ ((r:ℂ)^12)]
  field_simp [discriminant_ne_zero,show (r:ℂ)≠0 from Nat.cast_ne_zero.mpr hr.out.ne_zero]

#print axioms orbit_head
#print axioms orbit_delta
#print axioms jump_ne
#print axioms jumps
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! Clear a single denominator by the product of the other strands.
The resulting section has a controlled full-level weight for *every*
power k.  No valuation bound is assumed on any neighboring j-value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

open scoped Manifold
open SlashInvariantForm
local notation "D₁" => (CuspForm.discriminant:ModularForm 𝒮ℒ 12)
local notation "E₁" => (mon 1:ModularForm 𝒮ℒ 12)

def other (i:Option (ZMod r)) (z:ℍ):ℂ:=
  ∏ j∈univ.erase i,strand D₁ j z

theorem other_eq (i:Option (ZMod r)) (z:ℍ):other i z=Wheel.orbit r D₁ z/strand D₁ i z:=
  (eq_div_iff (strand_ne i z)).mpr (Finset.prod_erase_mul _ (fun j=>strand D₁ j z) (mem_univ i))

theorem otherS (i:Option (ZMod r)) (z:ℍ):
    other i (ModularGroup.S • z)=((z:ℂ)^12)^r*other (sp i) z:=by
  rw [other_eq,orbitS,strandS,other_eq,pow_mul,pow_succ]
  field_simp [UpperHalfPlane.ne_zero,strand_ne]

theorem otherT (i:Option (ZMod r)) (z:ℍ):
    other i (ModularGroup.T • z)=other (tp i) z:=by
  rw [other_eq,orbitT,strandT,other_eq]

def twig (k a:ℕ) (i:Option (ZMod r)) (z:ℍ):ℂ:=
  (((r:ℂ)^12)^k / head r^(k+a)) * strand E₁ i z^a * other i z^(k+a)

def wind (r k a:ℕ) [Fact r.Prime] (z:ℍ):ℂ:=∑i:Option (ZMod r),twig k a i z

def weight (r k a:ℕ):ℕ:=a+r*(k+a)

theorem windS (k a:ℕ):
    (wind r k a ∣[((12*weight r k a:ℕ):ℤ)] ModularGroup.S)=wind r k a:=by
  funext z
  have he(i:Option (ZMod r)):twig k a i (ModularGroup.S • z)=
      (z:ℂ)^(12*weight r k a)*twig k a (sp i) z:=by
    simp only [twig,strandS,otherS,weight,mul_pow,pow_mul,pow_add]
    ring
  rw [SL_slash_apply]
  simp only [wind,he,←mul_sum]
  rw [Equiv.sum_comp sp (fun i=>twig k a i z),
    show denom ModularGroup.S z=(z:ℂ) by simp [denom],_root_.zpow_neg,zpow_natCast]
  field_simp [UpperHalfPlane.ne_zero]

theorem windT (k a:ℕ):
    (wind r k a ∣[((12*weight r k a:ℕ):ℤ)] ModularGroup.T)=wind r k a:=by
  funext z
  have he(i:Option (ZMod r)):twig k a i (ModularGroup.T • z)=twig k a (tp i) z:=by
    rw [twig,twig,strandT,otherT]
  rw [SL_slash_apply]
  simp only [wind,he]
  rw [Equiv.sum_comp tp (fun i=>twig k a i z)]
  simp [denom]

theorem twig_holo (k a:ℕ) (i:Option (ZMod r)):MDiff (twig k a i):=by
  have h(s:Finset (Option (ZMod r))):MDiff (fun z:ℍ=>∏j∈s,strand D₁ j z):=by
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty];exact mdifferentiable_const
    | @insert j s hj ih =>
      simp only [prod_insert hj]
      exact (strand_holo D₁ j).mul ih
  exact (mdifferentiable_const.mul ((strand_holo E₁ i).pow a)).mul ((h (univ.erase i)).pow _)

theorem wind_holo (k a:ℕ):MDiff (wind r k a):=by
  have h(s:Finset (Option (ZMod r))):MDiff (fun z:ℍ=>∑j∈s,twig k a j z):=by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty];exact mdifferentiable_const
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (twig_holo k a j).add ih
  exact h univ

theorem wind_bdd (k a:ℕ):IsBoundedAtImInfty (wind r k a):=by
  let v (f:ModularForm 𝒮ℒ 12) (i:Option (ZMod r)):=
    (if i=none then (r:ℂ)^12 else 1)*(qExpansion 1 f).coeff 0
  have ht(f:ModularForm 𝒮ℒ 12)(i:Option (ZMod r)):
      Tendsto (strand f i) atImInfty (𝓝 (v f i)):=
    tendsto_const_nhds.mul
      ((ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL).comp
        (tile_tendsto i))
  let value (i:Option (ZMod r)):=(((r:ℂ)^12)^k / head r^(k+a))*v E₁ i^a*
    (∏j∈univ.erase i,v D₁ j)^(k+a)
  have tl(i:Option (ZMod r)):Tendsto (twig k a i) atImInfty (𝓝 (value i)):=
    (tendsto_const_nhds.mul ((ht E₁ i).pow a)).mul
      ((tendsto_finsetProd (f:=strand D₁) (a:=v D₁) (univ.erase i)
        (fun j _=>ht D₁ j)).pow (k+a))
  exact (tendsto_finsetSum (f:=twig k a) (a:=value) univ (fun i _=>tl i)).isBigO_one ℝ

def sheet (r k a:ℕ) [Fact r.Prime] :
    ModularForm 𝒮ℒ ((12*weight r k a:ℕ):ℤ) where
  toFun:=wind r k a
  slash_action_eq' A hA:=by
    obtain ⟨A,rfl⟩:=hA
    exact slash_action_generators_SL2Z (windS k a) (windT k a) A
  holo':=wind_holo _ _
  bdd_at_cusps' hc:=by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (windS k a) (windT k a)]
    exact wind_bdd _ _

theorem strand_ratio (i:Option (ZMod r)) (z:ℍ) :
    strand E₁ i z=J (tile r i z)*strand D₁ i z:=by
  let w:ℂ:=if i=none then (r:ℂ)^12 else 1
  change w * mon 1 (tile r i z)=J (tile r i z)*(w*Δ (tile r i z))
  rw [mon_apply,pow_one,J,mul_left_comm _ w,div_mul_cancel₀ _ (discriminant_ne_zero (tile r i z))]

theorem twig_eq (k a:ℕ) (i:Option (ZMod r)) (z:ℍ):
    twig k a i z=Δ z^weight r k a*column r k a i z:=by
  have hn:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.out.ne_zero
  rw [twig,other_eq,orbit_head,strand_ratio,column,jump,weight]
  simp only [pow_mul,pow_add,mul_pow,div_pow,pow_one]
  field_simp [strand_ne,head_ne]
  <;>ring

theorem pure_trace (r:ℕ) [Fact r.Prime] (k a:ℕ):Pure (weight r k a) (trace r k a):=by
  refine ⟨sheet r k a,fun z=>?_⟩
  change wind r k a z=_
  simp only [wind,twig_eq,trace,Finset.sum_apply,Finset.mul_sum]

#print axioms sheet
#print axioms pure_trace
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! Integral polynomials which interpolate every power moment and its
Frobenius-corrected neighbor.  The correction is coefficientwise divisible
by the fixed prime already at the polynomial level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

open Polynomial

theorem frobenius_series (A:IP) : ∃Y:IP,stretch r A-A^r=(r:IP)*Y:=by
  let p:=algebraMap ℤ (ZMod r)
  have hz:PowerSeries.map p (stretch r A-A^r)=0:=by
    rw [map_sub,map_pow,sub_eq_zero]
    change PowerSeries.map p (PowerSeries.expand r hr.out.ne_zero A)=_
    rw [PowerSeries.map_expand]
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (PowerSeries.map p A)
  have hd(n:ℕ):(r:ℤ)∣(stretch r A-A^r).coeff n:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he:=congrArg (PowerSeries.coeff n) hz
    rw [PowerSeries.coeff_map,map_zero] at he
    simpa [p] using he
  choose c hc using hd
  refine ⟨PowerSeries.mk c,?_⟩
  ext n
  rw [hc,show (r:IP)=PowerSeries.C (r:ℤ) by simp,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]

theorem padded {d m l:ℕ} {A:IP} {f:ℍ→ℂ} (h:Pure d f) (hm:m≤d)
    (ha:Over (x^(r*m)*(f ∘ tile r none)) (cx ((l:IP)*A))) :
    ∃p:ℤ[X],∀z:ℍ,f z=(l:ℂ)*p.eval₂ (algebraMap ℤ ℂ) (J z):=by
  have he:=((Over.power_x.pow (r*(d-m))).mul ha)
  rw [←mul_assoc,←pow_add,←mul_add,Nat.sub_add_cancel hm] at he
  have hq:PowerSeries.X^(r*(d-m))*cx ((l:IP)*A)=
      cx (PowerSeries.C (l:ℤ)*(PowerSeries.X^(r*(d-m))*A)):=by
    rw [map_mul _ (PowerSeries.C (l:ℤ)),map_mul _ (PowerSeries.X^_),map_pow,
      show cx PowerSeries.X=PowerSeries.X from PowerSeries.map_X _,map_mul]
    simp [cx,mul_left_comm]
  rw [hq] at he
  simpa only [Int.cast_natCast] using h.pull he

theorem all_moments (_ho:2<r) (k:ℕ) (hk:0<k):
    ∃p:ℤ[X],∀z:ℍ,(∑i:Option (ZMod r),jump r i z^k)=p.eval₂ (algebraMap ℤ ℂ) (J z):=by
  obtain ⟨A,hA⟩:=trace_series (r:=r) k 0 hk (by decide)
  have hb:pole r k 0≤weight r k 0:=by
    simpa [pole,weight] using Nat.mul_le_mul_right k (Nat.sub_le r 1)
  have hp:=padded (l:=1) (A:=stretch r (signal r k 0)+(r:IP)*A)
    (pure_trace r k 0) hb (by simpa only [Nat.cast_one,one_mul] using hA)
  simpa only [Nat.cast_one,one_mul,trace,Finset.sum_apply,column,pow_zero,mul_one] using hp

def discrepancy (r k:ℕ) [Fact r.Prime] : ℍ→ℂ:=trace r k 1 - J^r*trace r k 0

theorem pure_corrected (_ho:2<r) (k:ℕ):Pure (weight r k 1) (discrepancy r k):=by
  have h:1+(r+weight r k 0)=weight r k 1:=by unfold weight;ring
  have hp:=(pure_one 1).mul ((pure_J r).mul (pure_trace r k 0))
  rw [h,one_mul] at hp
  exact (pure_trace r k 1).sub hp

theorem correction_series (k:ℕ) (hk:0<k) :
    ∃A:IP,Over (x^(r*pole r k 1)*(discrepancy r k ∘ tile r none)) (cx ((r:IP)*A)):=by
  obtain ⟨A,hA⟩:=trace_series (r:=r) k 0 hk (by decide)
  obtain ⟨B,hB⟩:=trace_series (r:=r) k 1 hk le_rfl
  obtain ⟨Y,hY⟩:=frobenius_series (r:=r) jSeries
  let L:=stretch r jSeries
  let E:=stretch r (signal r k 0)
  have hs:stretch r (signal r k 1)=E*stretch r L:=by
    simp [L,E,signal]
  have hr':stretch r L - L^r=(r:IP)*stretch r Y:=by
    simpa only [L,map_sub,map_pow,map_mul,map_natCast] using congrArg (stretch r) hY
  have hc:=hB.sub (((jOver.raise (r:=r)).pow r).mul hA)
  refine ⟨E*stretch r Y+B-L^r*A,?_⟩
  have hm:cx ((r:IP)*(E*stretch r Y+B-L^r*A))=
      cx (stretch r (signal r k 1)+(r:IP)*B) -
      cx (stretch r jSeries)^r * cx (stretch r (signal r k 0)+(r:IP)*A):=by
    rw [←map_pow cx (stretch r jSeries) r,←map_mul cx,←map_sub cx,hs,sub_eq_iff_eq_add.mp hr']
    apply congrArg cx
    change (r:IP)*(E*stretch r Y+B-L^r*A)=E*((r:IP)*stretch r Y+L^r)+r*B-L^r*(E+r*A)
    ring
  rw [hm]
  convert hc using 1
  funext z
  simp only [discrepancy,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,
    x_south,pole,mul_one,mul_zero,add_zero,mul_add,pow_add,pow_mul]
  ring

theorem corrected (ho:2<r) (k:ℕ) (hk:0<k) :
    ∃p:ℤ[X],∀z:ℍ,(∑i:Option (ZMod r),jump r i z^k*J (tile r i z))-
      J z^r*(∑i:Option (ZMod r),jump r i z^k)=(r:ℂ)*p.eval₂ (algebraMap ℤ ℂ) (J z):=by
  obtain ⟨A,hA⟩:=correction_series (r:=r) k hk
  have hb:pole r k 1≤weight r k 1:=by
    have h:=Nat.mul_le_mul_right k (Nat.sub_le r 1)
    unfold pole weight
    rw [mul_add]
    omega
  simpa only [discrepancy,trace,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,
    column,pow_one,pow_zero,mul_one] using padded (pure_corrected ho k) hb hA

#print axioms frobenius_series
#print axioms all_moments
#print axioms corrected
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end
