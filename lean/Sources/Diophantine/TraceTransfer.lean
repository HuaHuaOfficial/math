import DotsTraceSquare
import DotsTraceNorm

/-! Norm descent in the displayed quadratic family works over arbitrary
fields. The extension need not be simple, Galois or separable. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace DotsTrace.Square
open Polynomial Module IntermediateField
open scoped IntermediateField
variable {F : Type*} [Field F] {p f b : F[X]}

theorem descend (hp : p.leadingCoeff=1) (hd : p.natDegree=2)
    {r:F} (hr : r≠0) (he : p.eval 0=r^2)
    (hf : tag f≠0) (hv : f ∣ X*p+b^2) : Witness p (tag f) := by
  generalize hn : f.natDegree=n
  induction n using Nat.strong_induction_on generalizing f b with
  | ind n ih =>
    have hl := leadingCoeff_ne_zero.mpr (tag_ne hf)
    by_cases hn₀ : f.natDegree=0
    · left
      exact ⟨f.eval 0, by rw [tag,leadingCoeff,hn₀,coeff_zero_eq_eval_zero]⟩
    by_cases hn₁ : f.natDegree=1
    · have hshape : f=C f.leadingCoeff * X + C (f.eval 0) := by
        rw [leadingCoeff,hn₁,← coeff_zero_eq_eval_zero]
        exact eq_X_add_C_of_natDegree_le_one hn₁.le
      let u := tag f * (f.leadingCoeff⁻¹)^2
      have hu : f.eval (-u)=0 := by
        conv_lhs => rhs;rw [hshape]
        simp only [eval_add,eval_mul,eval_C,eval_X,u,tag]
        field_simp
        ring
      obtain ⟨a,ha⟩ := hv
      have hh := congrArg (Polynomial.eval (-u)) ha
      rw [eval_add,eval_mul,eval_pow,eval_X,eval_mul,hu,zero_mul] at hh
      right
      refine ⟨f.leadingCoeff⁻¹,b.eval (-u),inv_ne_zero hl,?_⟩
      change b.eval (-u)^2=u*p.eval (-u)
      linear_combination hh
    have h₂ : 2≤n := by omega
    obtain ⟨g,z,hz,hz',hg,hD⟩ := pair hp hd hr he hf (mod_class hv)
    have hsmall : (b%f).natDegree < f.natDegree := natDegree_mod_lt b (by omega)
    have hp₀ : p≠0 := leadingCoeff_ne_zero.mp (by rw [hp];exact one_ne_zero)
    have hdeg : (X*p+(b%f)^2).natDegree < 2*n := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_pow,natDegree_mul X_ne_zero hp₀,natDegree_X,hd]
      omega
    rw [tag_mul] at hz'
    have hg' : tag g≠0 := (mul_ne_zero_iff.mp (hz'.trans_ne (pow_ne_zero 2 hz))).2
    apply scale (ih g.natDegree (by omega) hg' hg rfl) (div_ne_zero hz hf)
    rw [div_pow,←hz']
    field_simp

theorem tag_power {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
    (pb : PowerBasis F L) :
    tag (minpoly F pb.gen)=Algebra.norm F (-pb.gen) := by
  have hm := minpoly.monic (IsIntegral.of_finite F pb.gen)
  have e : -pb.gen = (algebraMap F L (-1)) * pb.gen := by simp
  rw [tag,hm.leadingCoeff,mul_one,← coeff_zero_eq_eval_zero,e,map_mul,
    Algebra.norm_algebraMap,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,pb.finrank,
    ← mul_assoc,← mul_pow]
  simp

theorem transfer {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
    (hp : p.leadingCoeff=1) (hd : p.natDegree=2)
    {r:F} (hr : r≠0) (he : p.eval 0=r^2)
    {u y : E} (hy : y^2= -u*aeval u p) :
    Witness p (Algebra.norm F (-u)) := by
  let L := F⟮u⟯
  let pb : PowerBasis F L := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F u)
  let n := finrank L E
  let a := Algebra.norm F (-pb.gen)
  have hg : algebraMap L E pb.gen = u := by
    change algebraMap F⟮u⟯ E (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F u)).gen = u
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hnn : a^n=Algebra.norm F (-u) := by
    unfold a n
    rw [←map_pow,←Algebra.norm_algebraMap (S:=E),Algebra.norm_norm,map_neg,hg]
  rw [←hnn]
  rcases Nat.even_or_odd n with ho|ho
  · left
    obtain ⟨k,hk⟩ := ho
    exact ⟨a^k,by rw [hk,pow_add]⟩
  by_cases ha : a=0
  · left
    have hne : n≠0 := by obtain ⟨_,e⟩ := ho;omega
    rw [ha,zero_pow hne]
    exact ⟨0,by simp⟩
  have hv : (Algebra.norm L y)^2=(-pb.gen*aeval pb.gen p)^n := by
    rw [←map_pow,hy]
    unfold n
    have heval : algebraMap L E (aeval pb.gen p) = aeval u p := by
      have eq : aeval (algebraMap L E pb.gen) p = algebraMap L E (aeval pb.gen p) :=
        aeval_algHom_apply (IsScalarTower.toAlgHom F L E) pb.gen p
      rw [hg] at eq
      exact eq.symm
    rw [←Algebra.norm_algebraMap (S:=E),map_mul (algebraMap L E),map_neg (algebraMap L E),hg,heval]
  obtain ⟨v,hw⟩ := root_of_odd ho hv
  obtain ⟨b,hb⟩ := pb.exists_eq_aeval' v
  have wd : Witness p a := by
    unfold a
    rw [←tag_power pb]
    apply descend (b:=b) hp hd hr he (by rw [tag_power pb];exact ha)
    apply minpoly.dvd F pb.gen
    rw [map_add,map_pow,map_mul,aeval_X,←hb,hw]
    ring
  obtain ⟨k,hk⟩ := ho
  apply scale wd (inv_ne_zero (pow_ne_zero k ha))
  rw [hk,pow_succ,mul_comm 2 k,pow_mul]
  field_simp

end DotsTrace.Square
#check DotsTrace.Square.transfer
#print axioms DotsTrace.Square.descend
#print axioms DotsTrace.Square.transfer
