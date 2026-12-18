import DotsRamHorizon
import ReceiverSplitLog
/-! The ratio -X/(δ Y) and offset Z/(X-Z) share the *same* integral
ordinary chart over the full set of levels. The latter may require
checking a bound at the centre, but no coefficient integrality. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open Polynomial
variable {N n j:ℕ} [NeZero N] {δ m:ℚ} {M:Model} {V:Type}

def ChartRow (F:V→(room N→+*K₂)) (τ:V→(ℂ→+*K₂)) (z:V→ℍ) :=
  ∀v,∃h:regular N (z v), F v=(τ v).comp (atChart (NeZero.ne N) h)

def offset (M:Model) (N:ℕ) (z:ℍ) :=
  Landing.chart M N z 2 / (Landing.chart M N z 0 - Landing.chart M N z 2)

private theorem clear_offset (hN:1<N) (M:Model) :
    ∃ x y:room N, ∀(z:ℍ) (hz:regular N z),
      Landing.chart M N z 0≠Landing.chart M N z 2 →
        let f:=atChart (NeZero.ne N) hz
        f y≠0 ∧ f x=f y*offset M N z := by
  obtain ⟨a,x,hx⟩:=clearing hN (M 0)
  obtain ⟨b,y,hy⟩:=clearing hN (M 2)
  refine ⟨y*(apron N)^a,x*(apron N)^b-y*(apron N)^a,?_⟩
  intro z hz he
  dsimp only
  let f:=atChart (NeZero.ne N) hz
  have eq:f (x*(apron N)^b-y*(apron N)^a)=
      (f (apron N))^(a+b)*(Landing.chart M N z 0-Landing.chart M N z 2) := by
    unfold f
    rw [map_sub,map_mul,map_mul,map_pow,map_pow,hx,hy,chart_val M hN z,pow_add]
    unfold Landing.coords
    ring
  have hp:=sub_ne_zero.mpr he
  rw [eq]
  refine ⟨mul_ne_zero (pow_ne_zero _ (apron_ne _ hz)) hp,?_⟩
  rw [offset,mul_assoc,mul_div_cancel₀ _ hp]
  unfold f
  rw [map_mul,map_pow,hy,chart_val M hN z,pow_add]
  unfold Landing.coords
  ring

theorem on_ratio (hN:1<N) (support:supports m N)
    (hm:‖1-(m:ℚ_[2])‖<1) {L:PeriodPair} {α β:ℂ} (E:DotsCM.Analytic.Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:Match E M m δ N)
    (h₀:N=n*2^j) (hn:Odd n) :
    ∃P:ℤ[X],P.map (Int.castRingHom (ZMod 2))≠0 ∧
      ∀ {V:Type} (s:Grid V) (F:V→(room N→+*K₂)) (τ:V→(ℂ→+*K₂)) (z:V→ℍ),
      OnPacket s F → CleanAt n P (F s.base) → ChartRow F τ z →
      (∀v,Landing.chart M N (z v) 1≠0) →
      (fun v=>τ v (scalar M N δ (z v)))∈s.row := by
  obtain ⟨x,y,W,hy,hxy,_,_,ht⟩:=start E hN support hm he hd hδ h
  obtain ⟨a,b,hb,_,hh⟩:=remove h₀ hn x y hy hxy
  obtain ⟨P,hP,H⟩:=unit_target h₀ hn hb
  refine ⟨P,hP,?_⟩
  intro V s F τ z hf hg hτ hw
  have h₁:=H _ (hf.bound s.base) hg
  have h₂ (v:V) : F v b≠0 := norm_ne_zero_iff.mp
    ((packet_unit s.small (hf.all b) s.base h₁ v).trans_ne one_ne_zero)
  have h₃ (v:V) : F v a=F v b*τ v (scalar M N δ (z v)) := by
    apply hh
    obtain ⟨hz,eq⟩:=hτ v
    rw [eq,RingHom.comp_apply,RingHom.comp_apply,ht _ hz (hw v),map_mul]
  have hr:=s.row.mul_mem (packet_inv s.small (hf.all b) s.base h₁) (hf.all a)
  convert hr using 1
  funext v
  change τ v _=(F v b)⁻¹*F v a
  rw [h₃,inv_mul_cancel_left₀ (h₂ v)]

theorem on_offset (hN:1<N) (M:Model) (h₀:N=n*2^j) (hn:Odd n) :
    ∃P:ℤ[X],P.map (Int.castRingHom (ZMod 2))≠0 ∧
      ∀ {V:Type} (s:Grid V) (F:V→(room N→+*K₂)) (τ:V→(ℂ→+*K₂)) (z:V→ℍ),
      OnPacket s F → CleanAt n P (F s.base) → ChartRow F τ z →
      (∀v,Landing.chart M N (z v) 0≠Landing.chart M N (z v) 2) →
      ‖τ s.base (offset M N (z s.base))‖≤1 →
      (fun v=>τ v (offset M N (z v)))∈s.row := by
  obtain ⟨x,y,ht⟩:=clear_offset hN M
  by_cases hy:y=0
  · refine ⟨1,by simp,?_⟩
    intro V s F τ z _ _ hτ hw _
    obtain ⟨hz,_⟩:=hτ s.base
    exact ((ht _ hz (hw _)).1 (by rw [hy,map_zero])).elim
  obtain ⟨P,hP,H⟩:=ratio_target h₀ hn x y hy
  refine ⟨P,hP,?_⟩
  intro V s F τ z hf hg hτ hw hu
  apply H _ _ _ hf hg hu
  intro v
  obtain ⟨hz,eq⟩:=hτ v
  rw [eq,RingHom.comp_apply,RingHom.comp_apply,(ht _ hz (hw v)).2,map_mul]

end DotsCurve.Center.Receiver.CM.QSeries.Quay
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.on_ratio
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.on_offset

end

/-! Iterate on both canonical ordinary charts at the same time. No
division by an unbounded coordinate or by the content of the differential
is needed in passing to any finite normalized logarithmic truncation. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace DotsCurve.Center.Receiver.Tube.WireLog
open CM.Tate CM.Tate.Wire IsUltrametricDist WeierstrassCurve Filter
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {m x y d u l a X Y:K₂} {P:Points m}

def Thin (P:Points m) :=
  ball 1 P ∧ ∃(x y:K₂) (h:(E m).Nonsingular x y), P=.some x y h ∧ y≠0

def dist1 : Points m→K₂
  | .zero => 0
  | .some x _ _ => (x-1)⁻¹

def gap (d a:K₂) := 1-d*a^2
def nextA (d a:K₂) := (4*a*(1+a)*(1+d*a))/(gap d a)^2
def nextB (d a t:K₂) := -t*(1+d*a)

theorem Thin.of_size (hm:‖1-m‖≤1/4) (h:(E m).Nonsingular x y)
    (hy:y≠0) (ht:‖-x/y‖≤1) : Thin (.some x y h : Points m) :=
  ⟨tube_of_norm hm h hy ht,_,_,h,rfl,hy⟩

theorem Thin.bounds (hm:‖1-m‖≤1/4) (h:Thin P) :
    ‖dist1 P‖≤1 ∧ ‖ratio P‖≤1 := by
  rcases h with ⟨hb,x,y,hx,rfl,hy⟩
  obtain ⟨w,hc,hw⟩:=chart_of hb.1
  have h': y^2=(x-1+1)*(x-1)*((x-1)+(1-m)) := by
    linear_combination equation.mp hx.1
  have hn:=(chart_bounds hm hb.2 hw hc h').2.1
  have hs:=(shrink hm le_rfl hb).2
  refine ⟨hn,?_⟩
  rw [←(relative_step hm _ hb).1,norm_div,two_norm,div_le_iff₀ (by norm_num),one_mul]
  exact hs

theorem gap_unit (hd:‖d‖≤1/4) (ha:‖a‖≤1) : ‖gap d a‖=1 := by
  apply unit_half
  rw [gap,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ha)).trans (hd.trans (by norm_num))

private theorem nextA_value (hu:u≠0) (hy:y≠0) (hc:y^2=(u+1)*u*(u+d))
    (ht:2*y*l=kappaT d u) (hX:X=l^2-(1+d)-2*u)
    (he:gap d u⁻¹ ≠0) :
    X≠0 ∧ X⁻¹=nextA d u⁻¹ := by
  have hk : 4*y^2*X=(u^2-d)^2 := by
    rw [hX]
    unfold kappaT at ht
    linear_combination (2*y*l+(3*u^2+2*(1+d)*u+d))*ht - 4*(1+d+2*u)*hc
  have hx : gap d u⁻¹*u^2=u^2-d := by
    unfold gap
    field_simp
  rw [←hx,mul_pow] at hk
  have hn : X≠0 := right_ne_zero_of_mul (hk.trans_ne
    (mul_ne_zero (pow_ne_zero 2 he) (pow_ne_zero 2 (pow_ne_zero 2 hu))))
  refine ⟨hn,?_⟩
  rw [nextA,eq_div_iff (pow_ne_zero 2 he)]
  have h₁ : 4*(u⁻¹)*(1+u⁻¹)*(1+d*u⁻¹)*(u^2)^2 = 4*y^2 := by
    rw [hc]; field_simp
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hu))
  rw [h₁,mul_assoc,←hk]
  field_simp

theorem Thin.double (hm:‖1-m‖≤1/4) (h:Thin P) :
    let d:=1-m
    let a:=dist1 P
    let b:=nextB d a (ratio P)
    Thin (P+P) ∧ dist1 (P+P)=nextA d a ∧ ‖denom d a b‖=1 ∧
      spot (P+P)/2 * denom d a b= ratio P * num d a ∧
      ‖1-spot (P+P)‖=1 ∧
      ratio (P+P)= (1+dist1 (P+P))*spot (P+P)/(1-spot (P+P)) := by
  rcases h with ⟨hb,x,y,hx,rfl,hy⟩
  have hn : ¬ (x=x ∧ y=(E m).negY x y) := by
    intro h
    have h':=h.2
    rw [neg_y] at h'
    exact hy (by linear_combination h'/2)
  have h₂ := shrink hm le_rfl hb
  rw [Affine.Point.add_some hn] at h₂ ⊢
  obtain ⟨w,hc,hw⟩:=chart_of hb.1
  obtain ⟨_,hv,_⟩:=chart_of h₂.1
  have hc' : y^2=(x-1+1)*(x-1)*((x-1)+(1-m)) := by
    linear_combination equation.mp hx.1
  obtain ⟨hu,ha,hb'⟩:=chart_bounds hm hb.2 hw hc hc'
  let l:=(E m).slope x x y y
  let X:=(E m).addX x x l-1
  let Y:=(E m).addY x x y l
  let V:=Y-X
  have ht:2*y*l=kappaT (1-m) (x-1) := by
    dsimp only [kappaT,l]
    linear_combination (slope hx hx hn).2 rfl
  have hX : X=l^2-(1+(1-m))-2*(x-1) := by
    simp only [X,Affine.addX,E];ring
  have hV : V=l*((x-1)-X)-y-X := by
    dsimp only [V,Y,X]
    rw [Affine.addY,neg_y]
    unfold Affine.negAddY
    ring
  have hs:‖-X/V‖≤1/2:=h₂.2
  have hv' : V≠0:=hv.vne
  have h₁:‖1- -X/V‖=1:=by
    apply unit_half
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hs
  have h₃ : 1- -X/V ≠0:=norm_ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
  have hy':Y≠0:=by
    intro hz
    apply h₃
    rw [sub_eq_zero,eq_div_iff hv',one_mul]
    unfold V;rw [hz,zero_sub]
  have h4:=gap_unit hm ha
  obtain ⟨hx',hk⟩:=nextA_value hu hy hc' ht hX (norm_ne_zero_iff.mp (h4.trans_ne one_ne_zero))
  have hba : nextB (1-m) (x-1)⁻¹ (-x/y)=y/(x-1)^2 := by
    unfold nextB
    field_simp
    <;> linear_combination -hc'
  have hrel:=tangent_identity hu hy hc' ht hX hV hv.vne hv.sv
  rw [sub_add_cancel] at hrel
  refine ⟨⟨⟨h₂.1,h₂.2.trans (by norm_num)⟩,_,_,_,rfl,hy'⟩,hk,?_,?_,h₁,?_⟩
  · change ‖denom (1-m) (x-1)⁻¹ (nextB (1-m) (x-1)⁻¹ (-x/y))‖=1
    rw [hba]
    exact unit_half (units hm ha hb').2
  · change _ * denom (1-m) (x-1)⁻¹ (nextB (1-m) (x-1)⁻¹ (-x/y))=_
    rw [hba]
    exact hrel
  change -((E m).addX x x l)/Y=(1+X⁻¹)*(-X/V)/(1- -X/V)
  rw [show (E m).addX x x l=X+1 from (sub_add_cancel _ _).symm,eq_div_iff h₃]
  field_simp
  <;> unfold V
  <;> ring

end DotsCurve.Center.Receiver.Tube.WireLog
#print axioms DotsCurve.Center.Receiver.Tube.WireLog.Thin.bounds
#print axioms DotsCurve.Center.Receiver.Tube.WireLog.Thin.double

end

/-! Each truncated normalized logarithm is integral on the whole packet.
Closure then includes the true calibrated logarithm, without boundedness
of an independently postulated Amice transform. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace DotsCurve.Center.Receiver.Tube.WireLog
open CM.Tate CM.Tate.Wire IsUltrametricDist WeierstrassCurve Filter
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {m x y d u l a X Y:K₂} {P:Points m}

variable {V:Type} {s:Grid V}

theorem ring_constant (s:Grid V) (r:ℚ) (hr:‖(r:ℚ_[2])‖≤1) :
    (fun _:V=>(r:K₂))∈s.row := by
  let a:ℤ_[2]:=⟨r,hr⟩
  have hi:Continuous incl:=by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub,incl_norm]
  have hc:IsClosed (s.row:Set (V→K₂)) := (intPoly.map (draw s.clock s.arg)).isClosed_topologicalClosure
  let F:=fun t:ℤ_[2]=>fun _:V=>incl t
  have hf:Continuous F:=continuous_pi fun _=>hi
  have hh:F a∈s.row:=by
    refine PadicInt.denseRange_natCast.induction_on a (hc.preimage hf) ?_
    intro n
    change (fun _:V=>incl n)∈s.row
    simp only [map_natCast]
    exact natCast_mem s.row n
  have h:incl a=(r:K₂):=map_ratCast (algebraMap ℚ_[2] K₂) r
  simpa only [F,h] using hh

private theorem next_rows (hm:‖1-m‖≤1/4)
    (hd:(fun _:V=>1-m)∈s.row) {F:V→Points m}
    (h:∀v,Thin (F v)) (ha:(fun v=>dist1 (F v))∈s.row)
    (ht:(fun v=>ratio (F v))∈s.row) (δ:K₂)
    (hu:(fun v=>ratio (F v)/δ)∈s.row) :
    (fun v=>spot (F v+F v)/(2*δ))∈s.row ∧
    (fun v=>dist1 (F v+F v))∈s.row ∧
    (fun v=>ratio (F v+F v))∈s.row ∧
    (fun v=>ratio (F v+F v)/(2*δ))∈s.row := by
  let d:=1-m
  let a:=fun v=>dist1 (F v)
  let b:=fun v=>nextB d (a v) (ratio (F v))
  let S:=fun v=>spot (F v+F v)
  have H (v:V):=(h v).double hm
  have hgap:(fun v=>gap d (a v))∈s.row :=
    s.row.sub_mem s.row.one_mem (s.row.mul_mem hd (s.row.pow_mem ha 2))
  have hgi:=packet_inv s.small hgap s.base (gap_unit hm ((h s.base).bounds hm).1)
  have hA:=s.row.add_mem s.row.one_mem (s.row.mul_mem hd ha)
  have hb:b∈s.row:=s.row.mul_mem (s.row.neg_mem ht) hA
  have hn:(fun v=>num d (a v))∈s.row := s.row.mul_mem (s.row.neg_mem hA) hgap
  have he:(fun v=>denom d (a v) (b v))∈s.row := by
    have h₁:=s.row.add_mem (ofNat_mem s.row 3)
      (s.row.mul_mem (s.row.mul_mem (ofNat_mem s.row 2) (s.row.add_mem s.row.one_mem hd)) ha)
    have h₂:=s.row.add_mem (s.row.add_mem h₁ (s.row.mul_mem hd (s.row.pow_mem ha 2)))
      (s.row.mul_mem (ofNat_mem s.row 2) hb)
    exact s.row.sub_mem (s.row.mul_mem h₂ hgap)
      (s.row.mul_mem (s.row.mul_mem (ofNat_mem s.row 4) (s.row.add_mem s.row.one_mem ha)) hA)
  have hi:=packet_inv s.small he s.base (H s.base).2.2.1
  have rel (v:V) : S v / 2 = ratio (F v)*num d (a v) * (denom d (a v) (b v))⁻¹ := by
    have ne:denom d (a v) (b v)≠0:=norm_ne_zero_iff.mp ((H v).2.2.1.trans_ne one_ne_zero)
    rw [←div_eq_mul_inv,eq_div_iff ne]
    exact (H v).2.2.2.1
  have hS:S∈s.row:=by
    convert s.row.mul_mem (ofNat_mem s.row 2)
      (s.row.mul_mem (s.row.mul_mem ht hn) hi) using 1
    funext v
    change S v=2*(ratio (F v)*num d (a v)*(denom d (a v) (b v))⁻¹)
    rw [←rel]
    ring
  have hU:(fun v=>S v/(2*δ))∈s.row:=by
    convert s.row.mul_mem (s.row.mul_mem hu hn) hi using 1
    funext v
    change S v/(2*δ)=ratio (F v)/δ*num d (a v)*(denom d (a v) (b v))⁻¹
    rw [←div_div,rel]
    ring
  have hnew:(fun v=>dist1 (F v+F v))∈s.row:=by
    convert s.row.mul_mem (s.row.mul_mem (s.row.mul_mem (s.row.mul_mem (ofNat_mem s.row 4)
      ha) (s.row.add_mem s.row.one_mem ha)) hA) (s.row.pow_mem hgi 2) using 1
    funext v
    rw [(H v).2.1]
    change nextA d (a v) = 4*a v*(1+a v)*(1+d*a v)*(gap d (a v))⁻¹^2
    rw [nextA,div_eq_mul_inv,inv_pow]
  have hsmall:=packet_inv s.small (s.row.sub_mem s.row.one_mem hS) s.base (H s.base).2.2.2.2.1
  refine ⟨hU,hnew,?_,?_⟩
  · convert s.row.mul_mem (s.row.mul_mem (s.row.add_mem s.row.one_mem hnew) hS) hsmall using 1
    funext v
    rw [(H v).2.2.2.2.2,div_eq_mul_inv]; rfl
  convert s.row.mul_mem (s.row.mul_mem (s.row.add_mem s.row.one_mem hnew) hU) hsmall using 1
  funext v
  change ratio (F v+F v)/(2*δ)=(1+dist1 (F v+F v))*(S v/(2*δ))*(1-S v)⁻¹
  rw [(H v).2.2.2.2.2]
  unfold S
  ring

theorem logarithm (hm:‖1-m‖≤1/4)
    (hd:(fun _:V=>1-m)∈s.row) {F:V→Points m}
    (h:∀v,Thin (F v)) (ha:(fun v=>dist1 (F v))∈s.row)
    (ht:(fun v=>ratio (F v))∈s.row) (δ:K₂)
    (hu:(fun v=>ratio (F v)/δ)∈s.row) {f:V→K₂}
    (hf:∀v,Tendsto (fun n=>sectionAt (F v + F v) n/(2*δ)) atTop (𝓝 (f v))) :
    f∈s.row := by
  refine limit_packet ?_ hf
  clear hf
  intro n
  induction n generalizing F δ with
  | zero =>
    simpa only [Grid.row,sectionAt,pow_zero,one_smul,div_one] using
      (next_rows hm hd h ha ht δ hu).1
  | succ n ih =>
    obtain ⟨_,ha',ht',hu'⟩:=next_rows hm hd h ha ht δ hu
    have h':=fun v=>(h v).double hm |>.1
    have hi:=ih h' ha' ht' (2*δ) hu'
    convert hi using 1
    funext v
    simp only [sectionAt,pow_succ,mul_smul,two_smul]
    ring

end DotsCurve.Center.Receiver.Tube.WireLog
#print axioms DotsCurve.Center.Receiver.Tube.WireLog.ring_constant
#print axioms DotsCurve.Center.Receiver.Tube.WireLog.logarithm
