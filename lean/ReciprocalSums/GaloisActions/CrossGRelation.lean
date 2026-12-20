import ReciprocalSums.GaloisActions.CrossGFitting
import ReciprocalSums.DescentCohomology.CTRelation

/-!
# Evaluating a full integral two-variable row

Here t and u act by the actual two shifts on geometric cochains. This
pairing reduces the (possibly infinite) two-variable series against a
finite precision, but does not reduce its coefficients modulo two first.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.Selmer (Γ)
open Residual ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.CrossPrime.Triad.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]

section Eval


def digitAct (x : (Cell m D s v I F a b n)) : ℤ_[2] →+ (Cell m D s v I F a b n) := by
  letI : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  exact {
    toFun w := PadicInt.toZModPow a w • x
    map_zero' := by rw [map_zero,zero_smul]
    map_add' y z := by rw [map_add,add_smul] }

theorem digitAct_nat (x : (Cell m D s v I F a b n)) (k : ℕ) : digitAct x k=k • x := by
  let : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  change PadicInt.toZModPow a (k:ℤ_[2]) • x=_
  rw [map_natCast,Nat.cast_smul_eq_nsmul]

theorem digitAct_val (x : (Cell m D s v I F a b n)) (w : ℤ_[2]) :
    digitAct x w=(PadicInt.toZModPow a w).val • x := by
  let : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^a)), ZMod.natCast_zmod_val]
  rfl

theorem digitAct_soc (x : (Cell m D s v I F a b n)) (w : ℤ_[2]) (hx : (2:ℕ) • x=0) :
    digitAct x w=(PadicInt.toZMod w).val • x := by
  have hv : ((2:ℕ):ℤ_[2]) ∣ w-(PadicInt.toZMod w).val := by
    rw [←PadicInt.norm_lt_one_iff_dvd,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
      ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨z,hz⟩ := hv
  norm_num only [Nat.cast_ofNat] at hz
  rw [←digitAct_nat,←sub_eq_zero,←map_sub,hz,two_mul,map_add,←two_smul ℕ,
    digitAct_val,smul_comm,hx,smul_zero]

def paired (l : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (x : (Cell m D s v I F a b n)) : Sheet →+ ReciprocalSums.DescentCohomology.Dual.Circle where
  toFun w := ∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i w)))
  map_zero' := by simp
  map_add' y z := by simp only [map_add,Finset.sum_add_distrib]

variable (l : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (x : (Cell m D s v I F a b n))

theorem paired_step (w : Sheet) : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x (X*w) = paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l (T x) w := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (X*w))))) =
      ∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) (T x))) (coeff j (coeff i w)))
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=b)]
  simp only [coeff_zero_X_mul,
    coeff_succ_X_mul,map_zero,Finset.sum_const_zero]
  have ht : (T^b) (T x)=0 := by rw [←mul_apply_eq_comp,←pow_succ,t_zero];rfl
  simp only [ht,map_zero,digitAct_val,smul_zero,Finset.sum_const_zero,add_zero,
    pow_succ,mul_apply_eq_comp]

theorem paired_pow (w : Sheet) (i : ℕ) :
    paired l x (X^i*w)=paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l ((T^i) x) w := by
  induction i generalizing x with
  | zero => rw [pow_zero,one_mul,pow_zero];rfl
  | succ i ih =>
    rw [pow_succ',mul_assoc,paired_step,ih,pow_succ,mul_apply_eq_comp]

theorem paired_const (w : PowerSeries ℤ_[2]) :
    paired l x (C w)= ∑ j ∈ Finset.range (n+1), l (digitAct ((U^j) x) (coeff j w)) := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C w)))))=_
  rw [Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero];rfl
  · intro i _ hi
    simp [coeff_C,hi]
  simp

theorem paired_nat (k : ℕ) : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x k=k • l x := by
  rw [←map_natCast (C : PowerSeries ℤ_[2] →+* Sheet),paired_const,
    ←map_natCast (C : ℤ_[2] →+* PowerSeries ℤ_[2]),Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero,digitAct_nat,map_nsmul];rfl
  · intro j _ hj
    rw [coeff_C,ite_eq_right hj,map_zero,map_zero]
  simp

theorem paired_U : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x (C X)=l (U x) := by
  rw [paired_const]
  by_cases hn : 1≤n
  · rw [Finset.sum_eq_single 1]
    · rw [coeff_X,ite_eq_left rfl,pow_one]
      simpa using congrArg l (digitAct_nat (U x) 1)
    · intro j _ hj
      simp [coeff_X,hj]
    simp; omega
  have hzero : n=0 := by omega
  subst n
  have hu : U x=0 := by
    have h : (U : Module.End ℤ (Cell m D s v I F a b 0))=0 := by
      simpa using (u_zero (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=0))
    rw [h];rfl
  rw [hu,map_zero,Finset.sum_range_one,coeff_X,ite_eq_right (by decide : (0:ℕ)≠1),map_zero,map_zero]

omit [Fintype J] [DecidableEq J] in
theorem paired_row (w : J × Fin (b+1) → ℕ) (j : J) :
    paired l x (rowSeries w j)=∑ p : Fin (b+1), w (j,p) • l ((T^p.val) x) := by
  rw [rowSeries,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm,paired_pow,paired_nat]

end Eval
end ReciprocalSums.CrossPrime.Triad.Artin

end

/-!
# Integral rows and all maximal minors

An integral row is required to annihilate the genuine geometric
cochains before reducing coefficients. The characteristic order at
(2,t) is the minimum over these rows, attained by the constructed lift.
This is not a comparison with a separate global H² determinant.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.Selmer (Γ)
open Residual ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.CrossPrime.Triad.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]


variable (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n))

def IntegralRow (w : J → Sheet) : Prop :=
  ∀ x : (Cell m D s v I F a b n), ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x (w j) = 0

theorem paired_soc (f : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (x : Soc m D s v I F a b n) (w : Sheet) :
    paired f x.val w=∑ j ∈ Finset.range (n+1),
      (coeff j (ReciprocalSums.DescentCohomology.Nine.residual w)).val • f ((U^j) x.val) := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    f (digitAct ((U^j) ((T^i) x.val)) (coeff j (coeff i w))))=_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos b))]
  · rw [pow_zero,coeff_zero_eq_constantCoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₂ : (2:ℕ) • ((U^j) x.val)=0 := by rw [←map_nsmul,x.property.1,map_zero]
    change f (digitAct ((U^j) x.val) _) = _
    rw [digitAct_soc _ _ h₂,map_nsmul,ReciprocalSums.DescentCohomology.Nine.residual,RingHom.comp_apply,coeff_map]
  · intro i _ hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [pow_succ,mul_apply_eq_comp,x.property.2,map_zero,digitAct_val,
      smul_zero,Finset.sum_const_zero]

omit [DecidableEq J] in
theorem reduce_integral (w : J → Sheet) (h : IntegralRow l w) :
    IsRow l (fun j => ReciprocalSums.DescentCohomology.Nine.residual (w j)) := by
  apply (row_iff l _).mpr
  intro x
  have hx := h x.val
  simp only [paired_soc] at hx
  exact hx

omit [DecidableEq J] in
theorem eval_read (d : J × Fin (b+1) → ℕ) (x : (Cell m D s v I F a b n)) :
    ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x (rowSeries d j)=ReciprocalSums.DescentCohomology.Dual.read T l (b+1) d x := by
  simp only [paired_row,ReciprocalSums.DescentCohomology.Dual.read,Fintype.sum_prod_type]

theorem sheet_relation {A : Matrix J J (ZMod 2)}
    {g k : J → J × Fin (b+1) → ℕ} (hr : Resolves A g k l) (i : J) :
    IntegralRow l (sheet A g k i) := by
  intro x
  have hδ : ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x ((C X:Sheet)*(1:Matrix J J Sheet) i j)=l i (U x) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.one_apply_eq,mul_one,paired_U]
    intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),mul_zero,map_zero]
  simp only [sheet,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    map_sub,Finset.sum_sub_distrib,map_add,paired_nat,two_mul,paired_step,
    Finset.sum_add_distrib,hδ,eval_read]
  rw [sub_eq_zero,hr.2.2 i x,two_smul]

theorem order_integral {d : ℕ}
    (hf : Ideal.span (maximal l)=Ideal.span {(X:PS)^d})
    (B : Matrix J J Sheet) (hB : ∀ i, IntegralRow l (B i)) :
    (X:PS)^d ∣ ReciprocalSums.DescentCohomology.Nine.residual B.det := by
  apply Ideal.mem_span_singleton.mp
  rw [←hf]
  exact Ideal.subset_span ⟨B.map ReciprocalSums.DescentCohomology.Nine.residual,fun i => reduce_integral l (B i) (hB i),
    by rw [RingHom.map_det,RingHom.mapMatrix_apply]⟩

def minors (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) : Set PS :=
  { f | ∃ B : Matrix J J Sheet, (∀ i, IntegralRow l (B i)) ∧ f=ReciprocalSums.DescentCohomology.Nine.residual B.det }

theorem integral_fitting {A : Matrix J J (ZMod 2)} {d : ℕ}
    {g k : J → J × Fin (b+1) → ℕ}
    (hr : Resolves A g k l) (hδ : ReciprocalSums.DescentCohomology.Nine.residual (sheet A g k).det = X^d)
    (hf : Ideal.span (maximal l)=Ideal.span {(X:PS)^d}) :
    Ideal.span (minors l)=Ideal.span {(X:PS)^d} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨B,hB,rfl⟩
    exact Ideal.mem_span_singleton.mpr (order_integral l hf B hB)
  apply Ideal.span_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst f
  exact Ideal.subset_span ⟨sheet A g k,sheet_relation l hr,hδ.symm⟩

end ReciprocalSums.CrossPrime.Triad.Artin
end
