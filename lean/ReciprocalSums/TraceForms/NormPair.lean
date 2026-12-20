import ReciprocalSums.TraceForms.Projective

/-! The two simultaneous coordinates of a genuine Legendre covering
push down by field norm. No common denominator or normal extension is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.Diophantine.Trace.Pair
open Polynomial Module IntermediateField ReciprocalSums.Diophantine.Cover
open scoped IntermediateField Classical
variable {F : Type*} [Field F] {m a b : F}
variable {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]

lemma power (ha : a≠0) (hb : b≠0) {n : ℕ}
    (h : Odd n → Cover m a b) : Cover m (a^n) (b^n) := by
  rcases Nat.even_or_odd n with he|ho
  · apply rescale one_ne_zero one_ne_zero (pow_ne_zero n ha) (pow_ne_zero n hb) _ _ unit
    · obtain ⟨k,rfl⟩ := he
      rw [one_div,pow_add,←sq]
      exact (IsSquare.sq _).inv
    obtain ⟨k,rfl⟩ := he
    rw [one_div,pow_add,←sq]
    exact (IsSquare.sq _).inv
  have hi := h ho
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ,pow_succ,mul_comm 2 k,pow_mul,pow_mul]
  apply rescale ha hb (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha)) ha) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hb)) hb) _ _ hi
  · rw [show a/((a^k)^2*a)=((a^k)^2)⁻¹ by field_simp]
    exact (IsSquare.sq _).inv
  · rw [show b/((b^k)^2*b)=((b^k)^2)⁻¹ by field_simp]
    exact (IsSquare.sq _).inv

lemma powers_back (ha : a≠0) (hb : b≠0) {n : ℕ}
    (ho : Odd n) (h : Cover m (a^n) (b^n)) : Cover m a b := by
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ,pow_succ,mul_comm 2 k,pow_mul,pow_mul] at h
  exact rescale (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha)) ha) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hb)) hb) ha hb
    (by rw [mul_div_cancel_right₀ _ ha]; exact IsSquare.sq _)
    (by rw [mul_div_cancel_right₀ _ hb]; exact IsSquare.sq _) h

theorem norm_x (hm : m≠0) (hl : m≠1)
    {x y : E} (hx : x≠0) (hx' : x≠1)
    (hy : y^2=x*(x-1)*(x-algebraMap F E m)) :
    Cover m (Algebra.norm F x) (Algebra.norm F (x-1)) := by
  let L₀ := F⟮-x⟯
  let pb : PowerBasis F L₀ := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F (-x))
  let n := finrank L₀ E
  let u := -pb.gen
  have hg : algebraMap L₀ E u = x := by
    unfold u
    rw [map_neg]
    change -algebraMap F⟮-x⟯ E (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F (-x))).gen = x
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact neg_neg _
  have h₁ : Algebra.norm F u ^ n = Algebra.norm F x := by
    unfold n
    rw [←map_pow,←Algebra.norm_algebraMap (S:=E),Algebra.norm_norm,hg]
  have h₂ : Algebra.norm F (u-1) ^ n = Algebra.norm F (x-1) := by
    unfold n
    rw [←map_pow,←Algebra.norm_algebraMap (S:=E),Algebra.norm_norm,map_sub,hg,map_one]
  have hu : u≠0 := fun he => hx (by rw [←hg,he,map_zero])
  have hu' : u≠1 := fun he => hx' (by rw [←hg,he,map_one])
  rw [←h₁,←h₂]
  have h₃ := (Algebra.norm_ne_zero_iff (R:=F)).mpr hu
  have h₄ := (Algebra.norm_ne_zero_iff (R:=F)).mpr (sub_ne_zero.mpr hu')
  apply power h₃ h₄
  intro ho
  have hv : (Algebra.norm L₀ y)^2=(u*(u-1)*(u-algebraMap F L₀ m))^n := by
    rw [←map_pow,hy]
    unfold n
    rw [←Algebra.norm_algebraMap (S:=E),map_mul (algebraMap L₀ E),map_mul (algebraMap L₀ E),
      map_sub (algebraMap L₀ E),map_sub (algebraMap L₀ E),map_one,hg,
      ←IsScalarTower.algebraMap_apply]
  obtain ⟨v,hw⟩ := root_of_odd ho hv
  obtain ⟨b,hb⟩ := pb.exists_eq_aeval' v
  let f := minpoly F pb.gen
  have hf : f.leadingCoeff=1 := (minpoly.monic pb.isIntegral_gen).leadingCoeff
  have hL : L m f=Algebra.norm F u := by
    have ev : f.eval 0=Algebra.norm F u := by rw [eval_gen pb,map_zero,zero_sub]
    rw [L,atRoot,ev,hf,ite_eq_right h₃,mul_one]
  have hR : R m f=Algebra.norm F (u-1) := by
    have ev : f.eval (-1)=Algebra.norm F (u-1) := by
      rw [eval_gen pb,map_neg,map_one]
      congr 1
      unfold u
      ring
    rw [R,atRoot,ev,hf,ite_eq_right h₄,mul_one]
  rw [←hL,←hR]
  apply descend (b:=b) hm hl (hL.trans_ne h₃) (hR.trans_ne h₄)
  apply minpoly.dvd F pb.gen
  rw [map_add,map_pow,←hb,hw,curve,map_mul,map_mul,map_add,map_add,aeval_X,
    map_one,aeval_C]
  unfold u
  ring

end ReciprocalSums.Diophantine.Trace.Pair
