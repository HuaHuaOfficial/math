import ReciprocalSums.TraceMatrices.Fail

/-! In the bad case the residual divisor lies above a branch point, or is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

lemma norm_nonzero (m : k) (P : k[X]) (hq : Q ≠ 0) :
    P^2 - cubic m*Q^2 ≠ 0 := by
  intro he
  have he' := congrArg natDegree (sub_eq_zero.mp he)
  rw [natDegree_pow,natDegree_mul (cubic_ne _) (pow_ne_zero _ hq),
    cubic_deg,natDegree_pow] at he'
  omega

lemma linear_dvd {L P : k[X]} {a : k} (hl : L.natDegree=1)
    (ha : L.eval a = 0) (hp : P.eval a = 0) : L ∣ P := by
  obtain ⟨c,hc,b,hb⟩ := natDegree_eq_one.mp hl
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot).mpr (show P.IsRoot a from hp)
  have he : b= -c*a := by
    rw [←hb] at ha
    simp only [eval_add,eval_mul,eval_X,eval_C] at ha
    linear_combination ha
  refine ⟨C c⁻¹ * g,?_⟩
  rw [hg,←hb,he,map_mul,map_neg]
  have hh : C c * C c⁻¹ = (1 : k[X]) := by rw [←map_mul,mul_inv_cancel₀ hc,map_one]
  linear_combination -(X-C a)*g*hh

structure Defect (m : k) (f B P Q L : k[X]) : Prop where
  eigen : P^2 - cubic m*Q^2 = f*L
  congruence : f ∣ B*Q-P
  nonzero : f*L ≠ 0
  v₀ : L ∣ P
  v₁ : L ∣ cubic m

theorem bad_to_defect (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hu : IsCoprime f (cubic m))
    (h : ¬ Checks m r f B) : ∃ P Q L : k[X], Defect m f B P Q L ∧ L.natDegree ≤ 1 := by
  obtain ⟨P,Q,hp,hq,hb,hc,ho⟩ := failure hf hf' h
  have hd' : f ∣ P^2 - cubic m*Q^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left hd (Q^2))
      (dvd_mul_of_dvd_left hc (B*Q+P)) using 1
    ring
  obtain ⟨L,hL⟩ := hd'
  have hn : f*L≠0 := hL.symm.trans_ne (norm_nonzero m P hq)
  have hl := right_ne_zero_of_mul hn
  have hb' := natDegree_sub_le (P^2) (cubic m*Q^2)
  rw [hL,natDegree_mul hf'.ne_zero hl,natDegree_pow,
    natDegree_mul (cubic_ne m) (pow_ne_zero _ hq),cubic_deg,natDegree_pow,hf] at hb'
  refine ⟨P,Q,L,?_,by omega⟩
  by_cases ht : L.natDegree=0
  · obtain ⟨c,hc'⟩ := natDegree_eq_zero.mp ht
    have hcn : c≠0 := fun h₀ => hl (by rw [←hc',h₀,map_zero])
    have hunit : IsUnit L := hc' ▸ (isUnit_iff_ne_zero.mpr hcn).map C
    exact ⟨hL,hc,hn,hunit.dvd,hunit.dvd⟩
  have hl' : L.natDegree=1 := by omega
  obtain ⟨a,ha,hpa⟩ := ho.resolve_left (by omega)
  have hfa : f.eval a ≠ 0 := by
    intro hfa
    obtain ⟨u,v,huv⟩ := hu
    have hc' := congrArg (eval a) huv
    simp only [eval_add,eval_mul,hfa,ha,mul_zero,zero_add,eval_one] at hc'
    exact zero_ne_one hc'
  have hla : L.eval a = 0 := by
    have hc' := congrArg (eval a) hL
    simp only [eval_sub,eval_pow,eval_mul,hpa,ha,zero_mul,zero_pow (by decide : 2≠0),
      sub_zero] at hc'
    exact (mul_eq_zero.mp hc'.symm).resolve_left hfa
  exact ⟨hL,hc,hn,linear_dvd hl' hla hpa,linear_dvd hl' hla ha⟩

end ReciprocalSums.TraceMatrices
