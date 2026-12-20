import ReciprocalSums.DescentCohomology.CTReflect
import ReciprocalSums.DescentCohomology.CTCargo
import ReciprocalSums.DescentCohomology.CTAttach

/-!
# Opposite characters without identifying the two CM parametrizations

The same integral involution reflects both variables.  We transport
divisibility through each finite-character quotient *before* passing to
the global ring.  No eigenvalue, sign convention or Atkin-Lehner action
on the geometric parametrization is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal PowerSeries Finset IsLocalRing
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open scoped Classical
local notation "O" => ℤ_[2]
local notation "Book" => Sheet O

theorem turn_turn (f:Tape) : turn (turn f)=f := by
  have hh:(1+X:Tape)*turn (1+X)=1:=by rw [turn_unit];exact Units.mul_inv knot
  have ht:=congrArg turn hh
  rw [map_mul,map_one] at ht
  have ha:turn (turn (1+X))=1+X:=by
    calc
      _= (1+X)*(turn (1+X)*turn (turn (1+X))) := by
        rw [←mul_assoc,hh,one_mul]
      _= _ := by rw [ht,mul_one]
  have hm:turn mirror=X:=by
    rw [map_add,map_one,map_add,map_one,turn_X] at ha
    exact add_left_cancel ha
  have hs:∀a:Tape,turn a=subst (R:=O) mirror a:=
    fun a=>congrFun (coe_substAlgHom mirror_subst) a
  rw [hs,hs,subst_comp_subst_apply mirror_subst mirror_subst,←hs,hm,X_subst]

theorem turn_bound (f:Tape) : edgeOrder f ≤ edgeOrder (turn f) := by
  apply le_order
  intro i hi
  rw [coeff_map,turn_low,map_sum]
  refine sum_eq_zero fun j hj=>?_
  have hl : (j:ℕ∞)<edgeOrder f :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))) hi
  have hz : residue O (coeff j f)=0 :=
    coeff_of_lt_order _ hl
  rw [map_mul,hz,zero_mul]

theorem turn_order (f:Tape) : edgeOrder (turn f)=edgeOrder f :=
  le_antisymm ((turn_bound (turn f)).trans_eq (congrArg edgeOrder (turn_turn f))) (turn_bound f)

def reverseCoeff : Book→+*Book := PowerSeries.map turn.toRingHom

theorem reverseCoeff_head (F:Book) : constantCoeff (reverseCoeff F)=turn (constantCoeff F) :=
  constant_map _ _

theorem reverseCoeff_edge (F:Book) : edge (reverseCoeff F)=edge F := by
  apply PowerSeries.ext
  intro i
  exact turn_head (coeff i F)

theorem swap_head (F:Book) : constantCoeff (swapVars O F)=edge F := by
  apply PowerSeries.ext
  intro i
  rw [←coeff_zero_eq_constantCoeff_apply]
  exact (coeff_flip F 0 i).trans (coeff_zero_eq_constantCoeff_apply _)

theorem swap_edge (F:Book) : edge (swapVars O F)=constantCoeff F := by
  rw [←swap_head]
  exact congrArg constantCoeff (flip_flip F)

theorem swap_C (f:Tape) : swapVars O (C f)=PowerSeries.map C f := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  change coeff j (coeff i (ReciprocalSums.EllipticCurves.Horizontal.flip (C f)))=_
  rw [coeff_flip,coeff_map,coeff_C,coeff_C]
  by_cases hj:j=0 <;> simp [hj]

def skew : Book→+*Book :=
  (swapVars O).toRingHom.comp (reverseCoeff.comp
    ((swapVars O).toRingHom.comp reverseCoeff))

theorem skew_formula (F:Book) :
    skew F=swapVars O (reverseCoeff (swapVars O (reverseCoeff F))) := rfl

theorem skew_head (F:Book) : constantCoeff (skew F)=turn (constantCoeff F) := by
  rw [skew_formula,swap_head,reverseCoeff_edge,swap_edge,reverseCoeff_head]

theorem skew_edge (F:Book) : edge (skew F)=turn (edge F) := by
  rw [skew_formula,swap_edge,reverseCoeff_head,swap_head,reverseCoeff_edge]

theorem skew_C (f:Tape) : skew (C f)=C (turn f) := by
  have hu:reverseCoeff (C f)=C (turn f):=map_C _ _
  rw [skew_formula,hu,swap_C]
  have hx:reverseCoeff (PowerSeries.map C (turn f))=PowerSeries.map C (turn f):=by
    apply PowerSeries.ext
    intro i
    simp only [reverseCoeff,coeff_map]
    exact turn_const _
  rw [hx,←swap_C]
  exact ReciprocalSums.EllipticCurves.Horizontal.flip_flip (C (turn f))

theorem skew_X : (1+X:Book)*skew (1+X)=1 := by
  have hm:reverseCoeff (1+X)=1+X:=by simp [reverseCoeff]
  have hw:swapVars O (1+X)=C (1+X):=by rw [map_add,map_one,swap_X,map_add,map_one]
  have hx:reverseCoeff (swapVars O (1+X))=C (turn (1+X)):=by
    rw [hw]
    exact map_C _ _
  have he:(1+X:Tape)*turn (1+X)=1:=by rw [turn_unit];exact Units.mul_inv knot
  rw [skew_formula,hm,hx]
  apply (swapVars O).injective
  rw [map_mul,show swapVars O (swapVars O (C (turn (1+X))))=C (turn (1+X)) from ReciprocalSums.EllipticCurves.Horizontal.flip_flip (C (turn (1+X))),
    hw,map_one,←map_mul,he,map_one]

theorem skew_test (n:ℕ) : test (X:Book) n ∣ skew (test X n) := by
  refine ⟨skew (1+X)^(2^n:ℕ),?_⟩
  unfold test
  rw [map_add,map_pow,map_one,add_mul,←mul_pow,skew_X,one_pow,one_mul,add_comm]

theorem skew_divides {n:ℕ} {A B:Book}
    (h:testMap (test X n) A ∣ testMap (test X n) B) :
    testMap (test X n) (skew A) ∣ testMap (test X n) (skew B) := by
  obtain ⟨d,u,v,h⟩:=clear_test h
  obtain ⟨w,hw⟩:=skew_test n
  apply test_of_clear (k:=d)
  refine ⟨w*skew u,skew v,?_⟩
  have ht:=congrArg skew h
  rw [map_mul,map_pow,map_ofNat,map_add,map_mul,map_mul,hw,mul_assoc] at ht
  exact ht

theorem test_vanish (n:ℕ) : testMap (test (X:Book) n) (test X n)=0 := by
  change algebraMap (testRing (test (X:Book) n)) (testRational (test (X:Book) n))
    (Ideal.Quotient.mk _ (test X n))=0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),map_zero]

theorem skew_stamp {n:ℕ} (p:I (n+1)→Tape) :
    testMap (test X n) (skew (stamp p)) =
    testMap (test X n) (stamp (fun i=>turn (p (-i)))) := by
  let A:=testMap (test (X:Book) n)
  let y:=A (1+X)
  let w:=A (skew (1+X))
  have hv:y^(2^n:ℕ)+1=0:=by
    have h:=test_vanish n
    unfold test at h
    rw [map_add,map_pow,map_one] at h
    exact h
  have hy:y^(2^(n+1):ℕ)=1:=by
    rw [pow_succ, pow_mul,add_eq_zero_iff_eq_neg.mp hv, neg_sq,one_pow]
  have hw:y*w=1:=by rw [show y*w=A ((1+X)*skew (1+X)) from (map_mul A _ _).symm,skew_X,map_one]
  have hb (i:I (n+1)) : y^(-i).val=w^i.val := by
    calc
      _ = y^(-i).val*(y^i.val*w^i.val) := by rw [←mul_pow,hw,one_pow,mul_one]
      _ = w^i.val := by rw [←mul_assoc,←power_add hy,neg_add_cancel,ZMod.val_zero,pow_zero,one_mul]
  unfold stamp
  conv_rhs => rw [←Equiv.sum_comp (Equiv.neg (I (n+1)))]
  simp only [map_sum,map_mul,map_pow,skew_C,Equiv.neg_apply,neg_neg]
  refine sum_congr rfl fun i _=>?_
  exact congrArg (fun z=>A (C (turn (p i)))*z) (hb i).symm

end ReciprocalSums.DescentCohomology.Ink
end
