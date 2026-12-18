import DotsWeilAct
import DotsWeilTame
import DotsWeilEuler
import DotsWeilGoodWall

/-! Ordered local assembly for the fixed-prime readout; adapted from DotsWeilSign, DotsWeilBanks, DotsWeilSingleRay. -/

/- Red 197 / DotsWeilTriangle: static source joined before first elaboration. -/
/-! The tame equation determines the Frobenius eigenvalue on inertia
coinvariants, not on invariants. Work integrally and pay only for the
depth of the off-diagonal entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem small_off {c:ℕ} {b:O} (hc:digits c b≠0) : b∣(2:O)^c:=by
  have hb:b≠0:=fun h=>hc (by rw [h,map_zero])
  have ht:b.valuation<c:=by
    by_contra! h
    apply hc
    change b∈RingHom.ker (PadicInt.toZModPow (p:=2) c)
    rw [PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation _ hb]
    exact h
  have hd:b∣(2:O)^b.valuation:=by
    refine ⟨↑((PadicInt.unitCoeff hb)⁻¹),?_⟩
    calc
      _ = (2:O)^b.valuation *((PadicInt.unitCoeff hb):O) * ↑((PadicInt.unitCoeff hb)⁻¹):=by
        rw [mul_assoc,Units.mul_inv, mul_one]
      _ = _:=by
        have hspec:b=(PadicInt.unitCoeff hb:O)*(2:O)^b.valuation:=by
          simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec hb
        rw [mul_comm ((2:O)^b.valuation),←hspec]
  exact dvd_trans hd (pow_dvd_pow _ ht.le)

def shearM (b:O) : Mat:=!![1,b;0,1]

theorem shearM_pow (b:O) (p:ℕ) : shearM b^p=shearM (p*b):=by
  induction p with
  | zero=>
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shearM,Matrix.one_apply]
  | succ p ih=>
    rw [pow_succ,ih]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shearM,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem triangular_sign {p:ℕ} {A:Mat} {b:O}
    (hp:0<p) (hb:b≠0) (hd:A.det=(p:O)) (hr:A*shearM b=shearM b^p*A) :
    A 1 0=0 ∧ A 0 0=(p:O)*A 1 1 ∧ (A 1 1=1 ∨ A 1 1= -1):=by
  rw [shearM_pow] at hr
  have e (i j:Fin 2):=(congrArg (fun C:Mat=>C i j) hr)
  have e₁:(A*shearM b) 1 1=(shearM ((p:O)*b)*A) 1 1:=e 1 1
  have e₂:(A*shearM b) 0 1=(shearM ((p:O)*b)*A) 0 1:=e 0 1
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at e₁ e₂
  change A 1 0*b+A 1 1*1=0*A 0 1+1*A 1 1 at e₁
  change A 0 0*b+A 0 1*1=1*A 0 1+((p:O)*b)*A 1 1 at e₂
  have h₁:A 1 0=0:=(mul_eq_zero.mp (show A 1 0*b=0 by linear_combination e₁)).resolve_right hb
  have h₂:A 0 0=(p:O)*A 1 1:=by
    apply mul_right_cancel₀ hb
    linear_combination e₂
  rw [Matrix.det_fin_two,h₁,h₂,mul_zero,sub_zero,mul_assoc] at hd
  have h₃:A 1 1*A 1 1=1:=mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p:O)≠0)
    (hd.trans (mul_one (p:O)).symm)
  have h₄:(A 1 1-1)*(A 1 1+1)=0:=by linear_combination h₃
  exact ⟨h₁,h₂,(mul_eq_zero.mp h₄).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left⟩

theorem node_payment {p c:ℕ} {A:Mat} {b:O}
    (hp:0<p) (hb:digits c b≠0) (hd:A.det=(p:O))
    (hr:A*shearM b=shearM b^p*A)
    {r:ℤ} (hs:A 1 1=(r:O)) :
    ∃J:Mat,(shearM b-1)*J=(2:ℕ)^c • (A-r • (1:Mat)):=by
  have hn:b≠0:=fun h=>hb (by rw [h,map_zero])
  have hz:=(triangular_sign hp hn hd hr).1
  obtain ⟨u,hu⟩:=small_off hb
  refine ⟨!![0,0;u*(A 0 0-(r:O)),u*A 0 1],?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hu,Matrix.sub_apply,
    Matrix.smul_apply,zsmul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,shearM,Matrix.one_apply,hs,hz] <;> ring

theorem cusp_payment (b:O) :
    ∃J:Mat,((!![-1,b;0,-1]:Mat)-1)*J=(4:ℕ) • (1:Mat):=by
  refine ⟨!![-2,-b;0,-2],?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,nsmul_eq_mul] <;> ring

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.triangular_sign
#print axioms DotsWeil.FixedOdd.node_payment
#print axioms DotsWeil.FixedOdd.cusp_payment
end

/- Red 198 / DotsWeilNode: static source joined before first elaboration. -/
/-! A primitive tower fixed up to sign by the local inertia operator.
The nontrivial action on a second column is observed only once. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem positive_column (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,act m t (U.P.point n)=U.P.point n) :
    rho U t=shearM (rho U t 0 1):=by
  have h:Rep U (fun n=>act m t (U.P.point n)) 1 0:=by
    intro n
    exact ⟨1,0,by simp,by simp,by simp [combine,ht]⟩
  have ha:rho U t 0 0=1 ∧ rho U t 1 0=0:=
    rep_unique U (matrix_spec U (fullAction m) t).1 h
  rw [Matrix.det_fin_two,ha.1,ha.2,mul_zero,sub_zero,one_mul] at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shearM,ha.1,ha.2,hd]

theorem negative_column (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,act m t (U.P.point n)= -U.P.point n) :
    rho U t = !![-1,rho U t 0 1;0,-1]:=by
  have h:Rep U (fun n=>act m t (U.P.point n)) (-1) 0:=by
    intro n
    exact ⟨-1,0,by simp,by simp,by simp [combine,ht]⟩
  have ha:rho U t 0 0= -1 ∧ rho U t 1 0=0:=
    rep_unique U (matrix_spec U (fullAction m) t).1 h
  rw [Matrix.det_fin_two,ha.1,ha.2,mul_zero,sub_zero,neg_one_mul] at hd
  have he:rho U t 1 1= -1:=by rw [←hd,neg_neg]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha.1,ha.2,he]

theorem measured_off {t:Γ K} (h:rho U t=shearM (rho U t 0 1)) {c:ℕ}
    (hc:act m t (U.Q.point c)≠U.Q.point c) : digits c (rho U t 0 1)≠0:=by
  intro he
  have hx:rho U t 1 1=1:=congrArg (fun T:Mat=>T 1 1) h
  have hr:Rep U (fun n=>act m t (U.Q.point n)) (rho U t 0 1) (rho U t 1 1):=
    (matrix_spec U (fullAction m) t).2
  apply hc
  rw [←stage_rep U hr c,stage_eq U c 0 1 (by rw [he,Int.cast_zero]) (by rw [hx,map_one,Int.cast_one])]
  simp [combine]

theorem factor_negative (t:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,act m t (U.P.point n)= -U.P.point n) (e:ℕ):
    ∃j:Vect m e→+Vect m e,∀x:Vect m e,vectors m e t (j x)-j x=(4:ℕ) • x:=by
  obtain ⟨J,hJ⟩:=cusp_payment (rho U t 0 1)
  rw [←negative_column U t hd ht] at hJ
  obtain ⟨j,hj⟩:=implement_payment U e t _ _ _ hJ
  rw [map_one] at hj
  exact ⟨j,hj⟩

theorem factor_positive (t f:Γ K) (hd:(rho U t).det=1)
    (ht:∀n,act m t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc:act m t (U.Q.point c)≠U.Q.point c) {p:ℕ} (hp:0<p)
    (hf:(rho U f).det=(p:O)) (hr:rho U f*rho U t=rho U t^p*rho U f):
    ∃r:ℤ,(r=1 ∨ r= -1) ∧ rho U f 0 0=(p:O)*r ∧
    ∀e:ℕ,∃j:Vect m e→+Vect m e,∀x:Vect m e,
      vectors m e t (j x)-j x=(2:ℕ)^c • (vectors m e f x-r • x):=by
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

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.measured_off
#print axioms DotsWeil.FixedOdd.factor_negative
#print axioms DotsWeil.FixedOdd.factor_positive
end

/- Red 199 / DotsWeilSign: static source joined before first elaboration. -/
/-! The modulus-four tangent sign fixes the two possible Frobenius
characters on the line. No extension of scalars is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem fourth_column {f:Γ K} {s:ℤ}
    (hs:act m f (U.P.point 2)=s • U.P.point 2) :
    digits 2 (rho U f 0 0)=(s:ZMod (2^2)):=by
  have h:Rep U (fun n=>act m f (U.P.point n)) (rho U f 0 0) (rho U f 1 0):=
    (matrix_spec U (fullAction m) f).1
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
    (ht:∀n,act m t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc:act m t (U.Q.point c)≠U.Q.point c) {p:ℕ} (hp:Odd p)
    (hf:(rho U f).det=(p:O)) (hr:rho U f*rho U t=rho U t^p*rho U f)
    {s a:ℤ} (hs:act m f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a) :
    ∀e:ℕ,∃j:Vect m e→+Vect m e,∀x:Vect m e,
      vectors m e t (j x)-j x=(2:ℕ)^c • (vectors m e f x-a • x):=by
  obtain ⟨r,hr',h₁,h₂⟩:=factor_positive U t f hd ht hc hp.pos hf hr
  have h:=fourth_column U hs
  rw [h₁,map_mul,map_natCast,map_intCast,he] at h
  rw [←distinguish hp hr' ha h]
  exact h₂

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.fourth_column
#print axioms DotsWeil.FixedOdd.factor_named
end

/- Red 200 / DotsWeilTameAct: static source joined before first elaboration. -/
/-! The tame commutation relation holds simultaneously on the
entire geometric Tate module, for *every* inertia element. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace G5.AstraTate AstraRay AstraSelmer
open DotsCurve DotsCurve.Tower DotsCT.Tame DotsCT.OddBound MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {b:GI} {Q:Ideal ZI}
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (U:Axes (Geom m)) (hm:m≠0) (hl:m≠1)

def Chosen (p:ℕ) [Fact p.Prime] (b:GI) (Q:Ideal ZI) (f:Γ ℚ_[p]) : Prop :=
   ∀x:ZI,Ideal.Quotient.mk Q (atVertex p b f • x)=Ideal.Quotient.mk Q x ^p

include hm hl hQ hc in
theorem all_levels (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) (e:ℕ) :
    vectors m e (f*t)=vectors m e (t^p*f):=by
  letI:=finite_vectors hm hl e
  let R:=vectors m e
  let z:Γ ℚ_[p]→Vect m e:=fun _=>0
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
    change 0+vectors m e (g^(2^e:ℕ)) v=v
    rw [zero_add]
    exact plain_pow (vectors_mod_two hm hl) g (show (2:ℕ)^e • v=0 from Subtype.ext v.property)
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

include hm hl hQ hc in
theorem genuine_tame (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) :
    rho U f*rho U t=rho U t^p*rho U f:=by
  rw [←map_pow,←map_mul,←map_mul]
  have h (X:G5.AstraTate.Tower (Geom m)) (e:ℕ):
      fullAction m (f*t) (X.point e)=fullAction m (t^p*f) (X.point e):=
    congrArg Subtype.val (DFunLike.congr_fun (all_levels hm hl ho hs hf ht e) (column X e))
  apply matrix_unique U (f:=fullAction m (f*t)) (matrix_spec U (fullAction m) (f*t))
  have H:=matrix_spec U (fullAction m) (t^p*f)
  refine ⟨fun e=>?_,fun e=>?_⟩
  · obtain ⟨i,j,hi,hj,hij⟩:=H.1 e
    exact ⟨i,j,hi,hj,hij.trans (h U.P e).symm⟩
  · obtain ⟨i,j,hi,hj,hij⟩:=H.2 e
    exact ⟨i,j,hi,hj,hij.trans (h U.Q e).symm⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.all_levels
#print axioms DotsWeil.FixedOdd.genuine_tame
end

/- Red 201 / DotsWeilWeight: static source joined before first elaboration. -/
/-! Arithmetic determinant identities for geometric torsion. The square
root of p is never introduced in the Frobenius relation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace G5.AstraTate AstraRay AstraSelmer
open DotsCurve DotsCurve.Tower DotsCT.Tame DotsCT.OddBound MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {b:GI} {Q:Ideal ZI}
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (U:Axes (Geom m)) (hm:m≠0) (hl:m≠1)

include hm hl in
theorem weight_det (g:Γ ℚ_[p]) (d:ℕ) (he:(unitsG ℚ_[p] g).val=(d:ℤ_[2])) :
    (rho U g).det=(d:ℤ_[2]):=by
  refine rho_det U hm hl g d fun e z hz=>?_
  have h:=cyclotomicCharacter.spec 2
    (MulSemiringAction.toRingAut (Γ ℚ_[p]) (Ω ℚ_[p]) g) z hz
  change g z=z^(digits e (unitsG ℚ_[p] g).val).val at h
  rw [h,he,map_natCast]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    (ZMod.natCast_zmod_val (d:ZMod (2^e)))) hz

include hm hl hQ hc in
theorem both_det (ho:p≠2) {f t:Γ ℚ_[p]}
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) :
    (rho U f).det=(p:ℤ_[2]) ∧ (rho U t).det=1:=by
  have h₂:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  constructor
  · refine weight_det U hm hl f p ?_
    rw [compare_units b,cyc_frob hp.out h₂
      (show AbsoluteFrob p (atVertex p b f) from ⟨Q,hQ,hc,hf⟩)]
  rw [←Nat.cast_one (R:=ℤ_[2])]
  refine weight_det U hm hl t 1 ?_
  rw [compare_units b,cyc_trivial h₂ (show AtInertia p (atVertex p b t) from ⟨Q,hQ,hc,ht⟩)]
  simp

include hm hl hQ hc in
theorem positive_action (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    {f t:Γ ℚ_[p]} (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t)) 
    (hp':∀n,act m t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc':act m t (U.Q.point c)≠U.Q.point c)
    {s a:ℤ} (htop:act m f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a) :
    ∀e:ℕ,∃j:Vect m e→+Vect m e,∀x:Vect m e,
      vectors m e t (j x)-j x=(2:ℕ)^c • (vectors m e f x-a • x):=by
  obtain ⟨hF,hT⟩:=both_det U hm hl ho hf ht
  exact factor_named U t f hT hp' hc' (hp.out.odd_of_ne_two ho) hF
    (genuine_tame U hm hl ho hs hf ht) htop ha he

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.both_det
#print axioms DotsWeil.FixedOdd.positive_action
end

/- Red 202 / DotsWeilBanks: static source joined before first elaboration. -/
/-! Annihilating the actual singular class on the first finite ray.
No bound here is imposed on the unramified part of H^1. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace G5.AstraTate AstraRay AstraSelmer
open DotsCurve DotsCurve.Tower DotsCT.Tame DotsCT.OddBound MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {b:GI} {Q:Ideal ZI}
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
variable (U:Axes (Geom m)) (hm:m≠0) (hl:m≠1)

variable {B:Type} [CommRing B]
  {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect m e)} {z:Γ ℚ_[p]→(B→+Vect m e)}
  {f t:Γ ℚ_[p]}

theorem pre_ray (hz:Law R z) (h:Seen b Q R z f t)
    (hi:∀v y,R t v y=vectors m e t (v y)) (w:B) (q:ℕ)
    (hs:q • pre w (z t)∈skewImage R t) :
    ∃u:B→+Vect m e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→R g u-u=q • pre w (z g):=by
  obtain ⟨u,hu⟩:=(skewImage_mem R t).mp hs
  have step (i:ℕ) : R (t^i) u-u=q • pre w (z (t^i)):=by
    induction i with
    | zero=>
      rw [pow_zero,map_one,hz.one]
      simp [pre]
    | succ i ih=>
      rw [pow_succ',mul_run,hz]
      have he:pre w (z t+R t (z (t^i)))=pre w (z t)+R t (pre w (z (t^i))):=by
        apply AddMonoidHom.ext
        intro y
        rw [pre_apply,AddMonoidHom.add_apply,AddMonoidHom.add_apply,hi,hi,pre_apply,pre_apply]
      rw [he,smul_add,←hu,←map_nsmul,←ih,map_sub]
      abel
  refine ⟨u,fun g hg=>?_⟩
  obtain ⟨i,hi,hr⟩:=h.ray g hg
  rw [hi,hr,step]

include hm hl hQ hc in
theorem multiplicative_wall (hz:Law R z) (h:Seen b Q R z f t)
    (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (hf:Chosen p b Q f)
    (hp':∀n,act m t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc':act m t (U.Q.point c)≠U.Q.point c)
    {s a:ℤ} (htop:act m f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a)
    (w:B) (hF:∀v y,R f v y=vectors m e f (v (w*y)))
    (hi:∀v y,R t v y=vectors m e t (v y)) :
    ∃u:B→+Vect m e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
      R g u-u=(2:ℕ)^c • pre ((p:B)-(a:B)*w) (z g):=by
  have hchar:=positive_action U hm hl ho hs hf h.ramified hp' hc' htop ha he e
  exact pre_ray hz h hi _ _ (multiplicative_factor hF hi hchar h.singular_class)

include hm hl hQ hc in
theorem additive_wall (h:Seen b Q R z f t) (ho:p≠2) (hf:Chosen p b Q f)
    (hp':∀n,act m t (U.P.point n)= -U.P.point n)
    (hi:∀v y,R t v y=vectors m e t (v y)) :
    ∃u:B→+Vect m e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→R g u-u=(4:ℕ) • z g:=by
  have hchar:=factor_negative U t (both_det U hm hl ho hf h.ramified).2 hp' e
  exact (h.exact_class 4).mp (additive_factor hi hchar)

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.pre_ray
#print axioms DotsWeil.FixedOdd.multiplicative_wall
#print axioms DotsWeil.FixedOdd.additive_wall
end

/- Red 233 / DotsWeilProbe: static source joined before first elaboration. -/
/-! Scalar coordinates on the actual two-primary Tate system. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem stage_zero (e:ℕ) : stage U e 0 0=0:=by
  have h:=stage_add U e 0 0 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem stage_mul (e n:ℕ) (a b:O) :
    stage U e (n*a) (n*b)=n • stage U e a b:=by
  induction n with
  | zero=>simp [stage_zero]
  | succ n ih=>rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,stage_add,ih,succ_nsmul]

theorem probe_exists (e:ℕ) (r s:O) :
    ∃L:Vect m e→+ZMod (2^e),∀a b:O,L (stage U e a b)=digits e (r*a+s*b):=by
  choose x y he using stage_onto U e
  let f (v:Vect m e):=digits e (r*x v+s*y v)
  have hf (a b:O):f (stage U e a b)=digits e (r*a+s*b):=by
    obtain ⟨hx,hy⟩:=(stage_iff U e).mp (he (stage U e a b))
    simp only [f,map_add,map_mul,hx,hy]
  refine ⟨AddMonoidHom.mk' f ?_,hf⟩
  intro u v
  obtain ⟨a,b,rfl⟩:=stage_onto U e u
  obtain ⟨c,d,rfl⟩:=stage_onto U e v
  rw [←stage_add,hf,hf,hf,←map_add]
  congr 1
  ring

def probe (e:ℕ) (r s:O) : Vect m e→+ZMod (2^e):=(probe_exists U e r s).choose

theorem probe_stage (e:ℕ) (r s a b:O) :
    probe U e r s (stage U e a b)=digits e (r*a+s*b):=(probe_exists U e r s).choose_spec a b

theorem probe_ker (e:ℕ) (x:Vect m e)
    (h₁:probe U e 1 0 x=0) (h₂:probe U e 0 1 x=0) : x=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  simp only [probe_stage,one_mul,zero_mul,zero_add,add_zero] at h₁ h₂
  rw [←stage_zero U e,stage_iff]
  exact ⟨h₁.trans (map_zero _).symm,h₂.trans (map_zero _).symm⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.stage_mul
#print axioms DotsWeil.FixedOdd.probe_stage
#print axioms DotsWeil.FixedOdd.probe_ker
end

/- Red 234 / DotsWeilRetain: static source joined before first elaboration. -/
/-! Retaining a single scalar probe on the kernel of the local equation:
a two-row determinant bound, not two independent Euler costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

def rotation (M:Mat) (r s:O) : O :=
  r*(r*M 0 1+s*M 1 1)-s*(r*M 0 0+s*M 1 0)

theorem rotation_retain (A:Mat) (e:ℕ) (r s a b:O)
    (h:digits e (r*a+s*b)=0)
    (h':digits e (r*(A 0 0*a+A 0 1*b)+s*(A 1 0*a+A 1 1*b))=0) :
    digits e (rotation A r s*a)=0 ∧ digits e (rotation A r s*b)=0:=by
  constructor
  · have he:rotation A r s*a=(r*A 0 1+s*A 1 1)*(r*a+s*b)-
        s*(r*(A 0 0*a+A 0 1*b)+s*(A 1 0*a+A 1 1*b)):=by unfold rotation;ring
    rw [he,map_sub,map_mul,map_mul,h,h',mul_zero,mul_zero,sub_zero]
  have he:rotation A r s*b=r*(r*(A 0 0*a+A 0 1*b)+s*(A 1 0*a+A 1 1*b))-
      (r*A 0 0+s*A 1 0)*(r*a+s*b):=by unfold rotation;ring
  rw [he,map_sub,map_mul,map_mul,h,h',mul_zero,mul_zero,sub_zero]

theorem rotation_separates {f:Γ K} {c:ℕ} {r s:O}
    (hd:digits c (rotation (rho U f) r s)≠0)
    {e:ℕ} (x:Vect m e) (h:probe U e r s x=0)
    (h':probe U e r s (vectors m e f x)=0) : (2:ℕ)^c • x=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  rw [probe_stage] at h
  rw [stage_act,probe_stage] at h'
  obtain ⟨ha,hb⟩:=rotation_retain (rho U f) e r s a b h h'
  obtain ⟨u,hu⟩:=small_off hd
  rw [←stage_mul,←stage_zero U e,stage_iff,Nat.cast_pow,Nat.cast_ofNat,hu]
  constructor
  · rw [mul_comm _ u,mul_assoc,map_mul,ha,mul_zero,map_zero]
  rw [mul_comm _ u,mul_assoc,map_mul,hb,mul_zero,map_zero]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.rotation_retain
#print axioms DotsWeil.FixedOdd.rotation_separates
end

/- Red 235 / DotsWeilDiscriminant: static source joined before first elaboration. -/
/-! The same discriminant depth is valid for all labels and for all
precision levels at the prime. Primality rules out a scalar eigenvalue. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem inert_discriminant {p:ℕ} (hp:p.Prime) (ho:p≠2) (a:ℤ) :
    (p:O)*((a:O)^2-4*(p:O))≠0:=by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (sub_ne_zero.mpr ?_)
  intro h
  have he:a^2=4*(p:ℤ):=by exact_mod_cast h
  have hu:a.natAbs*a.natAbs=4*p:=by
    simpa [sq,Int.natAbs_mul] using congrArg Int.natAbs he
  have ht:p∣a.natAbs:=(or_self_iff).mp (hp.dvd_mul.mp
    (show p∣a.natAbs*a.natAbs by rw [hu];exact dvd_mul_left _ _))
  obtain ⟨j,hj⟩:=ht
  have ha:p*(p*(j*j))=p*4:=by rw [hj] at hu;rw [mul_comm p 4,←hu];ring
  have hv:p∣2*2:=⟨j*j,(mul_left_cancel₀ hp.ne_zero ha).symm⟩
  exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (or_self_iff.mp (hp.dvd_mul.mp hv)))

theorem discriminant_depth {p:ℕ} (hp:p.Prime) (ho:p≠2) (a:ℤ) :
    ∃c:ℕ,digits c ((p:O)*((a:O)^2-4*(p:O)))≠0:=by
  by_contra! he
  apply inert_discriminant hp ho a
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact (he n).trans (map_zero (digits n)).symm

theorem angle_probe {p:ℕ} {a:ℤ} {c:ℕ} (M:Mat)
    (hc:digits c ((p:O)*((a:O)^2-4*(p:O)))≠0)
    (hd:M.det=(p:O))
    (ha:digits c (M 0 0*M 0 0+M 0 1*M 1 0)-(a:ZMod (2^c))*digits c (M 0 0)+p=0) :
    ∃r s:O,digits c (rotation M r s)≠0:=by
  by_contra! he
  have hq:digits c (M 0 1)=0:=by simpa [rotation] using he 1 0
  have hu:digits c (M 1 0)=0:=by simpa [rotation] using he 0 1
  have hd':digits c (M 1 1)=digits c (M 0 0):=by
    simpa [rotation,hq,hu,sub_eq_zero] using he 1 1
  have hg:=congrArg (digits c) hd
  rw [det_fin_two,map_sub,map_mul,map_mul,hq,zero_mul,sub_zero,hd',map_natCast] at hg
  rw [map_add,map_mul,map_mul,hq,zero_mul,add_zero,hg] at ha
  have hx:(a:ZMod (2^c))*digits c (M 0 0)=2*(p:ZMod (2^c)):=by
    linear_combination -ha
  apply hc
  rw [map_mul,map_sub,map_mul,map_pow,map_intCast,map_natCast,map_ofNat]
  calc
    _ = ((a:ZMod (2^c))*digits c (M 0 0))^2-(2*(p:ZMod (2^c)))^2 := by
      rw [mul_pow,sq (digits c _),hg]
      ring
    _ = 0:=by rw [hx,sub_self]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.discriminant_depth
#print axioms DotsWeil.FixedOdd.angle_probe
end

/- Red 236 / DotsWeilProbeGood: static source joined before first elaboration. -/
/-! One scalar covector, fixed across all finite precision levels, on
the actual ordinary or supersingular good representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open DotsCurve.Tower DotsCT.OddBound DotsCurve.Center.Receiver.CM.Dyadic DotsCurve.Inert DotsCurve.TateImage
open DotsCT.Geometry G5.AstraOnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

include hQ hC in
theorem good_probe (s:Sample K ε m) (h₂:2<p) (ho:¬p∣bad m)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    {c:ℕ} (hc:G5.AstraTate.digits c ((p:O)*((pointTrace m p:O)^2-4*(p:O)))≠0)
    (U:Axes (Geom (m:ℚ_[p]))) :
    ∃r u:O,digits c (rotation (rho U f) r u)≠0:=by
  have hm:(m:ℚ_[p])≠0:=by exact_mod_cast s.gates.1.ne'
  have hl:(m:ℚ_[p])≠1:=by exact_mod_cast s.gates.2.1.ne
  have hd:=(both_det U hm hl h₂.ne' hf ht).1
  apply angle_probe _ hc hd
  have hx:=exact_local s b f ⟨Q,hQ,hC,hf⟩ h₂ ho (stage U c 1 0)
  have he:=congrArg (probe U c 1 0) hx
  rw [map_add,map_sub,map_zsmul,map_nsmul,map_zero] at he
  simp only [stage_act,probe_stage,mul_one,mul_zero,zero_mul,one_mul,
    add_zero,map_one,zsmul_eq_mul,nsmul_eq_mul] at he
  exact he

theorem probe_test (U:Axes (Geom (m:ℚ_[p]))) (ho:Odd p)
    {c:ℕ} {r u:O} (hc:digits c (rotation (rho U f) r u)≠0)
    {B:Type} [CommRing B] {w:B} (v:B→+Vect (m:ℚ_[p]) e)
    (hs:∀x,vectors (m:ℚ_[p]) e f (v (w*x))=p • v x)
    (h:∀x,probe U e r u (v x)=0) : (2:ℕ)^c • v=0:=by
  apply AddMonoidHom.ext
  intro x
  have hv:(2:ℕ)^c • v (w*x)=0:=by
    apply rotation_separates U hc _ (h _)
    rw [hs,map_nsmul,h,smul_zero]
  have hh:p • ((2:ℕ)^c • v x)=0:=by rw [smul_comm,←hs,←map_nsmul,hv,map_zero]
  have hk:(2:ℕ)^e • ((2:ℕ)^c • v x)=0:=Subtype.ext ((2:ℕ)^c • v x).property
  have hd:=Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hh)
    (addOrderOf_dvd_of_nsmul_eq_zero hk)
  rw [((Nat.coprime_two_right.mpr ho).pow_right e).gcd_eq_one] at hd
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
  simpa only [one_smul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.good_probe
#print axioms DotsWeil.FixedOdd.probe_test
end

/- Red 237 / DotsWeilScalar: static source joined before first elaboration. -/
/-! A scalar readout of tame rays. Annihilation alone would not give
the desired single Euler factor in the length inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open DotsCurve.Tower DotsCT.OddBound DotsCurve.Center.Receiver.CM.Dyadic DotsCurve.Inert DotsCurve.TateImage
open DotsCT.Geometry G5.AstraOnePlace Filter MulAction
open scoped Classical Topology
variable {K p e:ℕ} [hp:Fact p.Prime] {m ε:ℚ}

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]

structure Reader (R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e))
    (f t:Γ ℚ_[p]) (c:ℕ) (A:B) where
  read:Vect (m:ℚ_[p]) e→+ZMod (2^e)
  vanish:∀v,R f v-p • v∈skewImage R t → ∀x, read (v (A*x))=0
  price:∀v,R f v-p • v∈skewImage R t → (∀x,read (v x)=0) →
    (2:ℕ)^c • v∈skewImage R t

variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}
include hQ hC in
theorem good_reader (s:Sample K ε m) (h₂:2<p) (ho:¬p∣bad m)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    {c:ℕ} (hc:G5.AstraTate.digits c ((p:O)*((pointTrace m p:O)^2-4*(p:O)))≠0)
    (U:Axes (Geom (m:ℚ_[p]))) (w:B)
    (ha:∀v y,R f v y=vectors _ e f (v (w*y)))
    (hi:∀v y,R t v y=vectors _ e t (v y)) :
    Nonempty (Reader R f t c (goodEuler m p w)):=by
  obtain ⟨r,u,hc'⟩:=good_probe s h₂ ho hf ht hc U
  have hT (v:B→+Vect (m:ℚ_[p]) e):R t v=v:=by
    apply AddMonoidHom.ext
    intro y
    rw [hi]
    exact exact_inertia s b t ⟨Q,hQ,hC,ht⟩ h₂ ho _
  have he (x:Vect (m:ℚ_[p]) e):(2:ℕ)^e • x=0:=Subtype.ext x.property
  have hodd:=hp.out.odd_of_ne_two h₂.ne'
  refine ⟨⟨probe U e r u,?_,?_⟩⟩
  · intro v hv x
    have h₀:=good_factor hodd he ha hT (exact_local s b f ⟨Q,hQ,hC,hf⟩ h₂ ho) hv
    have hx:v (goodEuler m p w*x)=0:=DFunLike.congr_fun h₀ x
    rw [hx,map_zero]
  intro v hv hzero
  obtain ⟨u',hu⟩:=(skewImage_mem R t).mp hv
  rw [hT,sub_self,eq_comm,sub_eq_zero] at hu
  have hs (x:B):vectors (m:ℚ_[p]) e f (v (w*x))=p • v x:=by
    rw [←ha v x,hu,AddMonoidHom.nsmul_apply]
  rw [probe_test U hodd hc' v hs hzero]
  exact (skewImage R t).zero_mem

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.good_reader
end

/- Red 238 / DotsWeilSingleRay: static source joined before first elaboration. -/
/-! The transverse scalar at a nodal place annihilates the whole
inertial difference subgroup. Readout price depends on the shear depth only. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraTate G5.AstraShear AstraSelmer DotsCT.OddBound Matrix
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {m:K}
variable (U:Axes (Geom m))
local notation "O" => ℤ_[2]

theorem shear_constant {t:Γ K} {d:O} (ht:rho U t=shearM d)
    (e:ℕ) (x:Vect m e) :
    probe U e 0 1 (vectors m e t x-x)=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  rw [map_sub,stage_act,ht,probe_stage,probe_stage]
  simp [shearM]

theorem shear_section {t:Γ K} {d:O} (ht:rho U t=shearM d)
    {c:ℕ} (hd:digits c d≠0) (e:ℕ) :
    ∃J:Vect m e→+Vect m e,∀x,probe U e 0 1 x=0 →
      vectors m e t (J x)-J x=(2:ℕ)^c • x:=by
  obtain ⟨u,hu⟩:=small_off hd
  obtain ⟨J,hJ⟩:=stage_endo U e !![0,0;u,0]
  refine ⟨J,fun x hx=>?_⟩
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  simp only [probe_stage,zero_mul,one_mul,zero_add] at hx
  have he:stage U e a b=stage U e a 0:=
    (stage_iff U e).mpr ⟨rfl,hx.trans (map_zero (digits e)).symm⟩
  rw [he,hJ,stage_act,ht,sub_eq_iff_eq_add,←stage_mul,←stage_add,
    Nat.cast_pow,Nat.cast_ofNat,hu]
  simp [shearM,mul_assoc]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.shear_constant
#print axioms DotsWeil.FixedOdd.shear_section
end
