import DotsRamTracks
import ReceiverSplitGauss

/- DotsRamAmice -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

open _root_.DotsCurve.Center.Receiver.CM.Dyadic

/-- Finite Amice polynomial in the coordinate 1+X. The frequencies,
coefficients and their dyadic logarithms are chosen before all heights. -/
structure Wave where
  S : Finset ℕ
  a : ℕ → D
  ok : ∀ j,a j∈coeffs

namespace Wave

def evalAt (W:Wave) (i:ℤ) (z:K₂) := ∑ j∈W.S, W.a j i * z^j

theorem exists_wave {P:Poly} (hp:P∈intPoly) :
    ∃ W:Wave,∀i:ℤ,∀z:K₂, W.evalAt i z=ev i (z-1) P := by
  let F : Poly →+* Poly := eval₂RingHom C (X-1)
  have hc (a:D) : F (C a)=C a := by
    change eval₂ _ _ (C a)=_
    rw [eval₂_C]
  have hx : F X=X-1 := by
    change eval₂ _ _ X=_
    rw [eval₂_X]
  have hq : F P∈intPoly := by
    rw [P.as_sum_range_C_mul_X_pow,map_sum]
    refine intPoly.sum_mem (fun i _=>?_ )
    rw [map_mul,hc,map_pow,hx]
    exact intPoly.mul_mem (C_int (mem_poly.mp hp i))
      (intPoly.pow_mem (intPoly.sub_mem X_int intPoly.one_mem) i)
  refine ⟨⟨Finset.range ((F P).natDegree+1),(F P).coeff,mem_poly.mp hq⟩,?_⟩
  intro i z
  have ee : (ev i z).comp F=ev i (z-1) := by
    apply Polynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply,hc,ev_C]
    simp only [RingHom.comp_apply,hx,map_sub,ev_X,map_one]
  have hv := DFunLike.congr_fun ee P
  rw [RingHom.comp_apply,(F P).as_sum_range_C_mul_X_pow,map_sum] at hv
  simp only [map_mul,map_pow,ev_C,ev_X] at hv
  exact hv

def angle (j:ℕ) : ℤ_[2] :=
  if h : IsUnit (j:ℤ_[2]) then log4 h.unit else 0

def odd (W:Wave) := W.S.filter (fun j=>¬ 2∣j)
def even (W:Wave) := W.S.filter (fun j=>2∣j)

variable {n:ℕ} (θ:AddChar (ZMod (2^n)) K₂) (ψ:AddChar (R n) K₂)

theorem inv_angle (j:ℕ) :
    invChar θ (j:R n) = if ¬ 2∣j then θ (red n (angle j)) else 0 := by
  have hu : IsUnit (j:R n) ↔ ¬2∣j :=
    ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (show 0<n+2 by omega)
  by_cases h:¬ 2∣j
  · have h' := hu.mpr h
    have hZ : IsUnit (j:ℤ_[2]) := unit_at_top (n:=n+2) (by omega) (by rw [map_natCast];exact h')
    have eq : h'.unit=redU (n+2) hZ.unit := by
      apply Units.ext
      change ((h'.unit):R n)=red (n+2) (hZ.unit:ℤ_[2])
      rw [IsUnit.unit_spec,IsUnit.unit_spec,map_natCast]
    rw [invChar,dite_eq_left h',angle,dite_eq_left hZ,ite_eq_left h,eq,digit_red]
  rw [invChar,dite_eq_right (mt hu.mp h),ite_eq_right h]

def readOdd (W:Wave) (i:ℤ) (θ:AddChar (ZMod (2^n)) K₂) :=
  ∑ j∈W.odd,W.a j i * θ (red n (angle j))

theorem angular (W:Wave) (i:ℤ) (hn:0<n) (ht:θ.IsPrimitive) :
    (∑ w:U n,Tate.char θ w * W.evalAt i (ψ (w:R n))) =
      Tate.kernel θ ψ 1 * W.readOdd i θ := by
  unfold evalAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold readOdd odd
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  have hv : (∑ w:U n,Tate.char θ w * (W.a j i * ψ (w:R n)^j)) =
      W.a j i * Tate.kernel θ ψ (j:R n) := by
    rw [Tate.kernel,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _=>?_)
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    ring
  rw [hv,Tate.support θ ψ hn ht,inv_angle]
  split <;> ring

theorem pair (W W':Wave) (i:ℤ) (hn:0<n) (ht:θ.IsPrimitive) (hz:ψ.IsPrimitive) :
    (∑ w:U n,Tate.char θ w * W.evalAt i (ψ (w:R n))) *
      (∑ w:U n,Tate.char θ⁻¹ w * W'.evalAt i (ψ (w:R n))) =
    (2:K₂)^(n+2)*(W.readOdd i θ*W'.readOdd i θ⁻¹) := by
  rw [angular θ ψ W i hn ht,angular θ⁻¹ ψ W' i hn (AxisPair.Ray.backwards ht),
    ←Tate.gauss_pair hn ht hz]
  ring

end Wave
end DotsCurve.Center.Receiver.CM.Tate.Wire

#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.exists_wave
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.angular
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.pair
end

/- DotsRamOddMass -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open _root_.DotsCurve.Center.Receiver.CM.Dyadic
namespace Wave

local notation "r" => ((1:ℝ)/2)

variable {n:ℕ}

theorem norm_addChar (ψ:AddChar (R n) K₂) (x:R n) : ‖ψ x‖=1 := by
  have he : (ψ x)^(2^(n+2):ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (2:R n)^(n+2)=0 from by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (R n) (2^(n+2))),
      zero_mul,AddChar.map_zero_eq_one]
  have h:=congrArg (fun z:K₂=>‖z‖) he
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^(n+2)≠0)).mp (h.trans (one_pow _).symm)

theorem small_sum {J:Type} {ε:ℝ} (he:0≤ε) (f:J→K₂) (s:Finset J) (h:∀j,‖f j‖≤ε) :
    ‖∑ j∈s,f j‖≤ε := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_norm_le (h j) ih

def bucket (W:Wave) (d a:ℕ) : D :=
   ∑ j∈W.S, if (j:ZMod (2^d))=(a:ZMod (2^d)) then W.a j else 0

theorem bucket_good (W:Wave) (d a:ℕ) : W.bucket d a∈coeffs := by
  refine coeffs.sum_mem (fun j _=>?_)
  split
  · exact W.ok _
  exact coeffs.zero_mem

private theorem split_cast (d a j:ℕ) :
    (j:ZMod (2^d))=(a:ZMod (2^d)) ↔
    (j:ZMod (2^(d+1)))=a ∨ (j:ZMod (2^(d+1)))=(↑(a+2^d:ℕ)) := by
  have hc (t b i:ℕ) : (i:ZMod (2^t))=b ↔ (2:ℤ)^t∣(i:ℤ)-b := by
    have h:=CharP.intCast_eq_zero_iff (ZMod (2^t)) (2^t) ((i:ℤ)-b)
    push_cast at h
    rwa [sub_eq_zero] at h
  rw [hc,hc,hc,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  constructor
  · rintro ⟨b,hb⟩
    rcases Int.even_or_odd b with ⟨c,hc'⟩|⟨c,hc'⟩
    · exact .inl ⟨c,by rw [hb,hc'];ring⟩
    · exact .inr ⟨c,by linear_combination hb+(2:ℤ)^d*hc'⟩
  rintro (⟨b,hb⟩|⟨b,hb⟩)
  · exact ⟨2*b,by rw [hb];ring⟩
  · exact ⟨2*b+1,by linear_combination hb⟩

theorem bucket_step (W:Wave) (d a:ℕ) :
    W.bucket d a=W.bucket (d+1) a+W.bucket (d+1) (a+2^d) := by
  have hn : (a:ZMod (2^(d+1)))≠(↑(a+2^d:ℕ)) := by
    intro e
    rw [Nat.cast_add,eq_comm,add_eq_left,ZMod.natCast_eq_zero_iff] at e
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega)) e
  unfold bucket
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _=>?_)
  simp only [split_cast d]
  by_cases h:(j:ZMod (2^(d+1)))=a
  · rw [ite_eq_left (Or.inl h),ite_eq_left h,ite_eq_right (fun e=>hn (h.symm.trans e)),add_zero]
  simp only [h,false_or,ite_false,zero_add]

theorem dft (W:Wave) (i:ℤ) {ψ:AddChar (R n) K₂} (hp:ψ.IsPrimitive) (a:ℕ) :
    (∑ x:R n, W.evalAt i (ψ x) * ψ (-(x*(a:R n)))) =
      (2:K₂)^(n+2)*W.bucket (n+2) a i := by
  unfold evalAt bucket
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  simp_rw [mul_assoc,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
    mul_comm (j:R n),←AddChar.map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
  rw [←Finset.mul_sum,AddChar.sum_mulShift _ hp]
  simp only [R,ZMod.card,sub_eq_zero]
  split <;> simp [mul_comm]


private theorem silent {x:R n} (h:¬IsUnit x) (a:ℕ) :
    x*(↑(a+2^(n+1):ℕ))=x*(a:R n) := by
  have h' := nonunit h
  have hf : (flip n:R n)=1+2^(n+1) := by
    change red (n+2) (1+2^(n+1))=_
    rw [map_add,map_pow,map_one,map_ofNat]
  rw [hf] at h'
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination h'

theorem bucket_difference (W:Wave) (i:ℤ) {ψ:AddChar (R n) K₂} (hp:ψ.IsPrimitive)
    {ε:ℝ} (he:0≤ε) (hv:∀u:U n, ‖W.evalAt i (ψ u)‖ ≤ r^(n+2)*ε) (a:ℕ) :
    ∀t:ℤ, ‖W.bucket (n+2) a t-W.bucket (n+2) (a+2^(n+1)) t‖≤ε := by
  intro t
  have h := all_norm (coeffs.sub_mem (W.bucket_good (n+2) a)
    (W.bucket_good (n+2) (a+2^(n+1)))) t i
  simp only [Pi.sub_apply] at h
  rw [h,←mul_le_mul_iff_right₀ (by positivity : 0<r^(n+2))]
  conv_lhs => rw [←two_norm,←norm_pow,←norm_mul,mul_sub,←W.dft i hp,←W.dft i hp,
    ←Finset.sum_sub_distrib]
  apply small_sum (by positivity)
  intro x
  by_cases hu:IsUnit x
  · have hx := hv hu.unit
    rw [IsUnit.unit_spec] at hx
    rw [←mul_sub,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hx
    rw [sub_eq_add_neg]
    exact add_norm_le (norm_addChar _ _).le (by rw [norm_neg,norm_addChar])
  rw [silent hu,sub_self,norm_zero]
  positivity

def Above (W:Wave) (n k:ℕ) : Prop :=
  ∃ (i:ℤ) (ψ:AddChar (R n) K₂), ψ.IsPrimitive ∧
    ∀ u:U n, ‖W.evalAt i (ψ u)‖ ≤ r^(n+2)*r^k

theorem shrink (W:Wave) (n k:ℕ) (h:∀d:ℕ,d<k→W.Above (n+d) k) (i:ℤ) (a:ℕ) :
    ‖W.bucket (n+1) a i‖ ≤ r^k := by
  induction k generalizing n with
  | zero => rw [pow_zero]; exact bound (W.bucket_good _ _) _
  | succ k ih =>
    obtain ⟨j,ψ,hp,hv⟩ := h 0 (by omega)
    have ht := W.bucket_difference j hp (by positivity) hv a i
    have hu : ‖W.bucket (n+1+1) a i‖ ≤ r^k := by
      apply ih (n+1)
      intro d hd
      rw [add_assoc,add_comm 1]
      obtain ⟨t,ψ',hp',h'⟩:=h (d+1) (by omega)
      exact ⟨t,ψ',hp',fun u=>(h' u).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) (by positivity))⟩
    rw [bucket_step,Pi.add_apply]
    rw [show ∀x y:K₂,x+y=2*x+ -(x-y) by intro x y;ring]
    apply add_norm_le
    · rw [norm_mul,two_norm,pow_succ']
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    rw [norm_neg]
    exact ht

theorem total (W:Wave) (n k:ℕ) (h:∀d:ℕ,d<k→W.Above (n+d) k) (i:ℤ) :
    ‖W.evalAt i 1‖ ≤ r^k := by
  have hh : W.evalAt i 1=∑ a:ZMod (2^(n+1)), W.bucket (n+1) a.val i := by
    unfold evalAt bucket
    simp only [Finset.sum_apply,ZMod.natCast_zmod_val,ite_apply,Pi.zero_apply]
    rw [Finset.sum_comm (s:=Finset.univ)]
    simp
  rw [hh]
  exact small_sum (by positivity) _ _ (fun a=>W.shrink n k h i a.val)


def twiceEven (W:Wave) : Wave where
  S:=W.S
  a j:=W.a j+W.a j * (-1:D)^j
  ok j:=coeffs.add_mem (W.ok j)
    (coeffs.mul_mem (W.ok j) (coeffs.pow_mem (coeffs.neg_mem coeffs.one_mem) j))

theorem twiceEven_eval (W:Wave) (i:ℤ) (z:K₂) :
    W.twiceEven.evalAt i z=W.evalAt i z+W.evalAt i (-z) := by
  unfold evalAt
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _=>?_)
  simp only [twiceEven,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
  rw [neg_eq_neg_one_mul z,mul_pow]
  ring

theorem flip_value {ψ:AddChar (R n) K₂} (hp:ψ.IsPrimitive) (u:U n) :
    ψ ((↑(flip n*u):R n))= -ψ u := by
  have h₀ : ψ ((2:R n)^(n+1))^2=1 := by
    rw [sq,←AddChar.map_add_eq_mul,←mul_two,←pow_succ,
      show (2:R n)^(n+2)=0 from by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (R n) (2^(n+2))),
      AddChar.map_zero_eq_one]
  have hn : (2:R n)^(n+1)≠0 := by
    have h : (↑(2^(n+1):ℕ):R n)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by positivity)
        (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  have h' := (sq_eq_one_iff.mp h₀).resolve_left
    (mt (AddChar.IsPrimitive.zmod_char_eq_one_iff _ hp _).mp hn)
  obtain ⟨w,rfl⟩:=redU_onto (by omega : 1≤n+2) u
  rw [flip_spec]
  change ψ (red (n+2) (w.val+2^(n+1)))= -ψ (red (n+2) w.val)
  rw [map_add,map_pow,map_ofNat,AddChar.map_add_eq_mul,h',mul_neg_one]

theorem mass (W:Wave) (i:ℤ) :
    W.twiceEven.evalAt i 1=2*(W.evalAt i 1-∑ j∈W.odd, W.a j i) := by
  unfold evalAt odd
  rw [Finset.sum_filter,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  simp only [twiceEven,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,one_pow]
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_pow,one_pow,ite_eq_right (not_not.mpr (even_iff_two_dvd.mp he))]
    ring
  rw [ho.neg_pow,one_pow,ite_eq_left (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr ho))]
  ring

theorem odd_center (W:Wave) (n k:ℕ)
    (h:∀d:ℕ,d<k+1 → ∃ (i:ℤ) (ψ:AddChar (R (n+d)) K₂), ψ.IsPrimitive ∧ ∀u:U (n+d),
      ‖W.evalAt i (ψ u)+W.evalAt i (ψ (↑(flip (n+d)*u):R (n+d)))‖ ≤ r^(n+d+2)*r^(k+1))
    (i:ℤ) : ‖W.evalAt i 1-∑ j∈W.odd, W.a j i‖ ≤ r^k := by
  have hu : ∀d:ℕ,d<k+1→W.twiceEven.Above (n+d) (k+1) := by
    intro d hd
    obtain ⟨j,ψ,hp,hv⟩:=h d hd
    refine ⟨j,ψ,hp,fun u=>?_⟩
    rw [twiceEven_eval,←flip_value hp u]
    exact hv _
  have hv:=W.twiceEven.total n (k+1) hu i
  rw [mass,norm_mul,two_norm,pow_succ',mul_le_mul_iff_right₀ (by norm_num : 0<r)] at hv
  exact hv

end Wave
end DotsCurve.Center.Receiver.CM.Tate.Wire

#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.dft
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.bucket_difference
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.total
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Wave.odd_center
end
