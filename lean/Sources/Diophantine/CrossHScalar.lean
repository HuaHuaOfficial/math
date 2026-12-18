import DotsCrossHCharges

/-! Integral row operations for both axes on the actual three-root curve. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Artin
open AstraSelmer (Γ resGal)
open DotsCT.Dual
open Matrix
open scoped Classical Matrix
open DotsCT.Nine PowerSeries
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n:ℕ} {J:Type} [Fintype J]
local notation "P" => Cell m D s v I F a b n

theorem digit_product (x:P) (z r:ℤ_[2]) :
    digitAct x (z*r)=(PadicInt.toZModPow a z).val • digitAct x r := by
  let : Module (ZMod (2^a)) P:=AddCommGroup.zmodModule killed
  change PadicInt.toZModPow a (z*r) • x =
    (PadicInt.toZModPow a z).val • (PadicInt.toZModPow a r • x)
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^a)),ZMod.natCast_zmod_val,map_mul,mul_smul]

theorem paired_scaled (l:DotsCT.Dual.Char P) (x:P) (z:ℤ_[2]) (w:Sheet) :
    paired l x (C (C z)*w)=(PadicInt.toZModPow a z).val • paired l x w := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C (C z)*w)))))=
      (PadicInt.toZModPow a z).val • (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i w))))
  simp only [coeff_C_mul,digit_product,map_nsmul,Finset.smul_sum]

theorem paired_null (l:DotsCT.Dual.Char P) (w:Sheet) : paired l (0:P) w=0 := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) (0:P))) (coeff j (coeff i w))))=0
  simp [digitAct_val]

theorem slide_commute (x:P) (i:ℕ) : (T^i) (U x)=U ((T^i) x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,commute]

theorem paired_slide (l:DotsCT.Dual.Char P) (x:P) (w:Sheet) :
    paired l x (C X*w)=paired l (U x) w := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C X*w)))))=
      ∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) (U x))) (coeff j (coeff i w)))
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=n),slide_commute]
  have hu:(U^n) (U ((T^i) x))=0:=by
    rw [←mul_apply_eq_comp,←pow_succ,u_zero];rfl
  simp only [coeff_C_mul,coeff_zero_X_mul,coeff_succ_X_mul,map_zero,hu,
    digitAct_val,smul_zero,add_zero,pow_succ,mul_apply_eq_comp]

theorem paired_high (l:DotsCT.Dual.Char P) (x:P) (w:Sheet) :
    paired l x ((C X)^(n+1)*w)=0 := by
  have h (d:ℕ) (y:P) : paired l y ((C X)^d*w)=paired l ((U^d) y) w:=by
    induction d generalizing y with
    | zero => rw [pow_zero,one_mul,pow_zero];rfl
    | succ d ih => rw [pow_succ',mul_assoc,paired_slide,ih,pow_succ,mul_apply_eq_comp]
  rw [h,u_zero]
  exact paired_null l w

variable {l:J→DotsCT.Dual.Char (Cell m D s v I F a b n)} {w:J→Sheet}

theorem IntegralRow.scalar (hw:IntegralRow l w) (d:Sheet) :
    IntegralRow l (fun j=>d*w j):=by
  have low (k:ℕ) (x:P) (hk:(U^k) x=0) (r:PowerSeries ℤ_[2]) :
      ∑j,paired (l j) x (C r*w j)=0:=by
    induction k generalizing x r with
    | zero =>
      have hx:x=0:=by simpa using hk
      simp only [hx,paired_null,Finset.sum_const_zero]
    | succ k ih =>
      have hi:(U^k) (U x)=0:=by rw [←mul_apply_eq_comp,←pow_succ]; exact hk
      rw [eq_X_mul_shift_add_const r]
      simp only [map_add,map_mul,add_mul,mul_assoc,paired_slide,paired_scaled,
        Finset.sum_add_distrib,←Finset.smul_sum]
      rw [ih (U x) hi,hw,smul_zero,add_zero]
  have high (k:ℕ) (x:P) (hk:(T^k) x=0) (r:Sheet) :
      ∑j,paired (l j) x (r*w j)=0:=by
    induction k generalizing x r with
    | zero =>
      have hx:x=0:=by simpa using hk
      simp only [hx,paired_null,Finset.sum_const_zero]
    | succ k ih =>
      have hi:(T^k) (T x)=0:=by rw [←mul_apply_eq_comp,←pow_succ]; exact hk
      rw [eq_X_mul_shift_add_const r]
      simp only [add_mul,mul_assoc,map_add,paired_step,Finset.sum_add_distrib]
      rw [ih (T x) hi,low (n+1) x (by rw [u_zero];rfl),add_zero]
  exact fun x=>high (b+1) x (by rw [t_zero];rfl) d

theorem IntegralRow.combine (A:Matrix J J Sheet) (ha:∀j,IntegralRow l (A j))
    (c:J→Sheet) : IntegralRow l (c ᵥ* A) := by
  intro x
  simp only [vecMul,dotProduct,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _=>(ha j).scalar (c j) x

theorem IntegralRow.decompose (hw:IntegralRow l w)
    {r q h:J→Sheet} (hq:IntegralRow l q)
    (he:∀j,w j=q j+r j+(C X)^(n+1)*h j) : IntegralRow l r:=by
  intro x
  have hg:=hw x
  simp only [he,map_add,paired_high,add_zero,Finset.sum_add_distrib,hq x,zero_add] at hg
  exact hg

end DotsLift.CrossPrime.Triad.Artin

#print axioms DotsLift.CrossPrime.Triad.Artin.paired_scaled
#print axioms DotsLift.CrossPrime.Triad.Artin.paired_slide
#print axioms DotsLift.CrossPrime.Triad.Artin.paired_high
#print axioms DotsLift.CrossPrime.Triad.Artin.IntegralRow.scalar
#print axioms DotsLift.CrossPrime.Triad.Artin.IntegralRow.combine
#print axioms DotsLift.CrossPrime.Triad.Artin.IntegralRow.decompose
end
