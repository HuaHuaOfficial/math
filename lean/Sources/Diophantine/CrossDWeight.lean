import DotsCmdRay
import DotsCrossDMatrix

/-! Tame Galois action on the full integral Tate module. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open DotsWeil.FixedOdd (shearM node_payment cusp_payment triangular_sign)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

theorem positive_column (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,G5.CTSk.act (stable α β) t (U.P.point n)=U.P.point n) :
    rho U t=shearM (rho U t 0 1):=by
  have h:Rep U (fun n=>G5.CTSk.act (stable α β) t (U.P.point n)) 1 0:=by
    intro n
    exact ⟨1,0,by simp,by simp,by simp [combine,ht]⟩
  have ha:rho U t 0 0=1 ∧ rho U t 1 0=0:=
    rep_unique U (matrix_spec U (fullAction α β) t).1 h
  rw [Matrix.det_fin_two,ha.1,ha.2,mul_zero,sub_zero,one_mul] at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shearM,ha.1,ha.2,hd]

theorem negative_column (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,G5.CTSk.act (stable α β) t (U.P.point n)= -U.P.point n) :
    rho U t = !![-1,rho U t 0 1;0,-1]:=by
  have h:Rep U (fun n=>G5.CTSk.act (stable α β) t (U.P.point n)) (-1) 0:=by
    intro n
    exact ⟨-1,0,by simp,by simp,by simp [combine,ht]⟩
  have ha:rho U t 0 0= -1 ∧ rho U t 1 0=0:=
    rep_unique U (matrix_spec U (fullAction α β) t).1 h
  rw [Matrix.det_fin_two,ha.1,ha.2,mul_zero,sub_zero,neg_one_mul] at hd
  have he:rho U t 1 1= -1:=by rw [←hd,neg_neg]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha.1,ha.2,he]

theorem measured_off {t:Γ K} (h:rho U t=shearM (rho U t 0 1)) {c:ℕ}
    (hc:G5.CTSk.act (stable α β) t (U.Q.point c)≠U.Q.point c) : digits c (rho U t 0 1)≠0:=by
  intro he
  have hx:rho U t 1 1=1:=congrArg (fun T:Mat=>T 1 1) h
  have hr:Rep U (fun n=>G5.CTSk.act (stable α β) t (U.Q.point n)) (rho U t 0 1) (rho U t 1 1):=
    (matrix_spec U (fullAction α β) t).2
  apply hc
  rw [←stage_rep U hr c,stage_eq U c 0 1 (by rw [he,Int.cast_zero]) (by rw [hx,map_one,Int.cast_one])]
  simp [combine]

theorem factor_negative (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,G5.CTSk.act (stable α β) t (U.P.point n)= -U.P.point n) (e:ℕ):
    ∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,vectors α β e t (j x)-j x=(4:ℕ) • x:=by
  obtain ⟨J,hJ⟩:=cusp_payment (rho U t 0 1)
  rw [←negative_column U t hd ht] at hJ
  obtain ⟨j,hj⟩:=implement_payment U e t _ _ _ hJ
  rw [map_one] at hj
  exact ⟨j,hj⟩

theorem factor_positive (t f:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,G5.CTSk.act (stable α β) t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc:G5.CTSk.act (stable α β) t (U.Q.point c)≠U.Q.point c) {p:ℕ} (hp:0<p)
    (hf:(rho U f).det=(p:O)) (hr:rho U f*rho U t=rho U t^p*rho U f):
    ∃r:ℤ,(r=1 ∨ r= -1) ∧ rho U f 0 0=(p:O)*r ∧
    ∀e:ℕ,∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,
      vectors α β e t (j x)-j x=(2:ℕ)^c • (vectors α β e f x-r • x):=by
  have hm:=positive_column U t hd ht
  have hb:=measured_off U hm hc
  rw [hm] at hr
  obtain ⟨hz,h₀,h₁⟩:=triangular_sign hp (fun h=>hb (by rw [h,map_zero])) hf hr
  have h:∃r:ℤ,(r=1 ∨ r= -1) ∧ rho U f 1 1=(r:O):=by
    rcases h₁ with ha|ha
    · exact ⟨1,Or.inl rfl,by rw [Int.cast_one,ha]⟩
    exact ⟨-1,Or.inr rfl,by rw [Int.cast_neg,Int.cast_one,ha]⟩
  obtain ⟨r,hs,hu⟩:=h
  refine ⟨r,hs,h₀.trans (congrArg ((p:O)*·) hu),fun e=>?_⟩
  obtain ⟨J,hJ⟩:=node_payment hp hb hf hr hu
  rw [←hm] at hJ
  exact implement_bad U e t f r J _ hJ

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.measured_off
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.factor_negative
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.factor_positive
end

/- Red 199 / DotsWeilSign: static source joined before first elaboration. -/
/-! The modulus-four tangent sign fixes the two possible Frobenius
characters on the line. No extension of scalars is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open DotsWeil.FixedOdd (shearM node_payment cusp_payment triangular_sign)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

theorem fourth_column {f:Γ K} {s:ℤ}
    (hs:G5.CTSk.act (stable α β) f (U.P.point 2)=s • U.P.point 2) :
    digits 2 (rho U f 0 0)=(s:ZMod (2^2)):=by
  have h:Rep U (fun n=>G5.CTSk.act (stable α β) f (U.P.point n)) (rho U f 0 0) (rho U f 1 0):=
    (matrix_spec U (fullAction α β) f).1
  have e:(stage U 2 (rho U f 0 0) (rho U f 1 0))=stage U 2 (s:O) 0:=by
    apply Subtype.ext
    rw [stage_rep U h,stage_eq U 2 s 0 (by rw [map_intCast]) (by simp),hs,
      combine,zero_smul,add_zero]
  rw [←map_intCast (digits 2) s]
  exact ((stage_iff U 2).mp e).1

theorem distinguish {r a:ℤ} {p:ℕ} (hp:Odd p) (hr:r=1 ∨ r= -1) (ha:a=1 ∨ a= -1)
    (he:(p:ZMod (2^2))*r=(p:ZMod (2^2))*a) : r=a:=by
  obtain ⟨k,hk⟩:=hp
  have hw:(p:ZMod (2^2))^2=1:=by
    rw [hk]
    push_cast
    have h₄:(4:ZMod (2^2))=0:=by decide
    linear_combination ((k:ZMod (2^2))^2+k)*h₄
  have e:(r:ZMod (2^2))=(a:ZMod (2^2)):=by
    have h:(p:ZMod (2^2))*((p:ZMod (2^2))*r)=(p:ZMod (2^2))*((p:ZMod (2^2))*a):=
      congrArg ((p:ZMod (2^2))*·) he
    rwa [←mul_assoc,←mul_assoc,←pow_two,hw,one_mul,one_mul] at h
  rcases hr with rfl|rfl <;> rcases ha with rfl|rfl
  · rfl
  · revert e;decide
  · revert e;decide
  · rfl

theorem factor_named (t f:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,G5.CTSk.act (stable α β) t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc:G5.CTSk.act (stable α β) t (U.Q.point c)≠U.Q.point c) {p:ℕ} (hp:Odd p)
    (hf:(rho U f).det=(p:O)) (hr:rho U f*rho U t=rho U t^p*rho U f)
    {s a:ℤ} (hs:G5.CTSk.act (stable α β) f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a) :
    ∀e:ℕ,∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,
      vectors α β e t (j x)-j x=(2:ℕ)^c • (vectors α β e f x-a • x):=by
  obtain ⟨r,hr',h₁,h₂⟩:=factor_positive U t f hd ht hc hp.pos hf hr
  have h:=fourth_column U hs
  rw [h₁,map_mul,map_natCast,map_intCast,he] at h
  rw [←distinguish hp hr' ha h]
  exact h₂

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.fourth_column
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.factor_named
end

/- Red 200 / DotsWeilTameAct: static source joined before first elaboration. -/
/-! The tame commutation relation holds simultaneously on the
entire geometric Tate module, for *every* inertia element. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraFrob G5.AstraOnePlace G5.AstraTate AstraRay
open AstraSelmer (Γ Ω ι)
open DotsCurve DotsCurve.Tower DotsCT.Tame OddBound MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open DotsCT.OddBound (Law affine affine_near affine_cut)
open DotsWeil.FixedOdd (Chosen prescribed_pair)
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {α β:ℚ_[p]} {b:GI} {Q:Ideal ZI}
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
include hα hm hl hQ hc in
theorem all_levels (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) (e:ℕ) :
    vectors α β e (f*t)=vectors α β e (t^p*f):=by
  letI:=finite_vectors hα hm hl e
  let R:=vectors α β e
  let z:Γ ℚ_[p]→Vect α β e:=fun _=>0
  have hz:Law R z:=fun _ _=>by simp [z]
  let q:=(affine hz).rangeRestrict
  have hq:Loc q:=affine_near hz (fun _=>Eventually.of_forall (fun _=>rfl)) vectors_near
  have he:∀x:(affine hz).range,x^(2^e:ℕ)=1:=by
    rintro ⟨x,g,rfl⟩
    apply Subtype.ext
    change (affine hz g)^(2^e:ℕ)=1
    rw [←map_pow]
    apply Equiv.ext
    intro v
    change 0+vectors α β e (g^(2^e:ℕ)) v=v
    rw [zero_add]
    exact square_vector hα hm hl g v e (show (2:ℕ)^e • v=0 from Subtype.ext v.property)
  obtain ⟨u,_,hu,_,hr⟩:=prescribed_pair ho b Q hs f hf q hq he
  obtain ⟨i,hi⟩:=hu t ht
  have h (j:ℕ):q f*q u^j=(q u^j)^p*q f:=by
    rw [←pow_mul,mul_comm j p]
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [pow_succ,Nat.mul_succ,←mul_assoc,ih,mul_assoc,hr,←mul_assoc,←pow_add]
  have hg:q (f*t)=q (t^p*f):=by rw [map_mul,map_mul,map_pow,hi,h]
  exact (affine_cut hz hg).2

include hα hm hl hQ hc in
theorem genuine_tame (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) :
    rho U f*rho U t=rho U t^p*rho U f:=by
  rw [←map_pow,←map_mul,←map_mul]
  have h (X:G5.AstraTate.Tower (Geom α β)) (e:ℕ):
      fullAction α β (f*t) (X.point e)=fullAction α β (t^p*f) (X.point e):=
    congrArg Subtype.val (DFunLike.congr_fun (all_levels hα hm hl ho hs hf ht e) (column X e))
  apply matrix_unique U (f:=fullAction α β (f*t)) (matrix_spec U (fullAction α β) (f*t))
  have H:=matrix_spec U (fullAction α β) (t^p*f)
  refine ⟨fun e=>?_,fun e=>?_⟩
  · obtain ⟨i,j,hi,hj,hij⟩:=H.1 e
    exact ⟨i,j,hi,hj,hij.trans (h U.P e).symm⟩
  · obtain ⟨i,j,hi,hj,hij⟩:=H.2 e
    exact ⟨i,j,hi,hj,hij.trans (h U.Q e).symm⟩

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.all_levels
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.genuine_tame
end

/- Red 201 / DotsWeilWeight: static source joined before first elaboration. -/
/-! Arithmetic determinant identities for geometric torsion. The square
root of p is never introduced in the Frobenius relation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraFrob G5.AstraOnePlace G5.AstraTate AstraRay
open AstraSelmer (Γ Ω ι)
open DotsCurve DotsCurve.Tower DotsCT.Tame OddBound MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open DotsCT.OddBound (Law affine affine_near affine_cut)
open DotsWeil.FixedOdd (Chosen prescribed_pair)
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {α β:ℚ_[p]} {b:GI} {Q:Ideal ZI}
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)

include hα hm hl in
theorem weight_det (g:Γ ℚ_[p]) (d:ℕ) (he:(unitsG ℚ_[p] g).val=(d:ℤ_[2])) :
    (rho U g).det=(d:ℤ_[2]):=by
  refine rho_det U hα hm hl g d fun e z hz=>?_
  have h:=cyclotomicCharacter.spec 2
    (MulSemiringAction.toRingAut (Γ ℚ_[p]) (Ω ℚ_[p]) g) z hz
  change g z=z^(digits e (unitsG ℚ_[p] g).val).val at h
  rw [h,he,map_natCast]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    (ZMod.natCast_zmod_val (d:ZMod (2^e)))) hz

include hα hm hl hQ hc in
theorem both_det (ho:p≠2) {f t:Γ ℚ_[p]}
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) :
    (rho U f).det=(p:ℤ_[2]) ∧ (rho U t).det=1:=by
  have h₂:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  constructor
  · refine weight_det U hα hm hl f p ?_
    rw [compare_units b,cyc_frob hp.out h₂
      (show AbsoluteFrob p (atVertex p b f) from ⟨Q,hQ,hc,hf⟩)]
  rw [←Nat.cast_one (R:=ℤ_[2])]
  refine weight_det U hα hm hl t 1 ?_
  rw [compare_units b,cyc_trivial h₂ (show AtInertia p (atVertex p b t) from ⟨Q,hQ,hc,ht⟩)]
  simp

include hα hm hl hQ hc in
theorem positive_action (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) 
    (hp':∀n,G5.CTSk.act (stable α β) t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc':G5.CTSk.act (stable α β) t (U.Q.point c)≠U.Q.point c)
    {s a:ℤ} (htop:G5.CTSk.act (stable α β) f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a) :
    ∀e:ℕ,∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,
      vectors α β e t (j x)-j x=(2:ℕ)^c • (vectors α β e f x-a • x):=by
  obtain ⟨hF,hT⟩:=both_det U hα hm hl ho hf ht
  exact factor_named U t f hT hp' hc' (hp.out.odd_of_ne_two ho) hF
    (genuine_tame U hα hm hl ho hs hf ht) htop ha he

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.both_det
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.positive_action
end
