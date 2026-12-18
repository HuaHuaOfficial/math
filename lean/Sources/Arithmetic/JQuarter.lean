import AstraJLocalization

/-!
# An explicit four-torsion section after adjoining a square root of -D

Its Galois boundary represents the constant pair (-D,0). In the
original model D=-1 the section is rational and its geometric half
represents the other positive class.
-/
noncomputable section
namespace AstraJ
open AstraSelmer (Ω Γ ι sign)
open WeierstrassCurve AddCommGroup
open scoped Classical

section Algebra
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] {m D x y d : k}
  (hm : m≠0) (hl : m≠1) (hd : D≠0)

omit [DecidableEq k] in
theorem at_zero (hx : (J m D).Nonsingular x y) (he : x=0) :
    Affine.Point.some _ _ hx = T₀ hm hl hd := by
  rw [T₀,Affine.Point.some.injEq]
  exact ⟨he,eq_zero_of_pow_eq_zero (n:=2) (by rw [equation.mp hx.1,he,zero_mul])⟩

theorem double_zero_x (hx : (J m D).Nonsingular x y) (hy : y≠0)
    (he : x^2=D^2*(1-m)^2) :
    Affine.Point.some _ _ hx + Affine.Point.some _ _ hx = T₀ hm hl hd := by
  have hn : y≠(J m D).negY x y := by
    rw [neg_y]
    exact fun h => hy (by linear_combination h/2)
  rw [Affine.Point.add_self_of_Y_ne hn]
  apply at_zero hm hl hd
  rw [duplicate_x hx hn,he,sub_self,zero_pow (by decide : 2≠0),zero_div]

omit [DecidableEq k] in
include hm hl hd in
theorem quarter_smooth (he : d^2= -D) :
    (J m D).Nonsingular (-D*(1-m)) (-2*D*d*(1-m)) := by
  rw [smooth hm hl hd]
  linear_combination 4*D^2*(1-m)^2*he

def quarter (he : d^2= -D) : Points m D :=
  .some _ _ (quarter_smooth hm hl hd he)

theorem quarter_double (he : d^2= -D) :
    quarter hm hl hd he + quarter hm hl hd he = T₀ hm hl hd := by
  have hn : d≠0 := fun h => neg_ne_zero.mpr hd (by rw [←he,h]; ring)
  apply double_zero_x hm hl hd
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd) hn) (sub_ne_zero.mpr hl.symm)
  ring

end Algebra

variable {k : Type} [Field k] [CharZero k] {m D : k}
  (hm : m≠0) (hl : m≠1) (hd : D≠0)

theorem quarter_realizes {d : Ω k} (he : d^2= -(ι k D)) :
    Realizes (boundary m D (quarter (emb_zero hm) (emb_one hl) (emb_zero hd) he)) (-D) 0 := by
  let P := quarter (emb_zero hm) (emb_one hl) (emb_zero hd) he
  have hn : d≠0 := fun hd₀ => neg_ne_zero.mpr (emb_zero hd) (by rw [←he,hd₀];ring)
  refine ⟨fun _ => d,fun r hr => ⟨hn,by simp [evalPair,he],fun σ => ?_⟩⟩
  have hs : (σ d)^2=d^2 := by rw [←map_pow,he,map_neg,σ.commutes]
  change σ d=sign (Ω k) (mark (root (ι k D) (σ r)) ((boundary m D P).val σ))*d
  rw [boundary_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · have hp : act m D σ P=P := by
      unfold P quarter
      rw [act_some,Affine.Point.some.injEq]
      simp [h,map_ofNat]
    rw [hp,sub_self,mark_zero,AstraSelmer.sign_one,one_mul,h]
  have hp : act m D σ P= -P := by
    unfold P quarter
    rw [act_some,Affine.Point.neg_some,Affine.Point.some.injEq,neg_y]
    simp [h,map_ofNat]
  have h₂ : -P-P=T₀ (emb_zero hm) (emb_one hl) (emb_zero hd) := by
    unfold P;rw [sub_eq_add_neg,←neg_add,quarter_double]
    exact (eq_neg_of_add_eq_zero_left (double_T₀ _ _ _)).symm
  rw [hp,h₂,mark_T₀ _ _ _ (root_ne (emb_zero hd) (emb_one hl) (act_root hr σ)),
    AstraSelmer.sign_neg_one,neg_one_mul,h]

include hm hl hd in
theorem negative_scalar :
    ∃ R : Geom m D, R ∈ primaryComponent (Geom m D) 2 ∧
      boundary m D R+boundary m D R=0 ∧ Realizes (boundary m D R) (-D) 0 := by
  obtain ⟨d,he⟩ := IsAlgClosed.exists_pow_nat_eq (-(ι k D)) (show 0<2 by decide)
  let R := quarter (emb_zero hm) (emb_one hl) (emb_zero hd) he
  have hh : R+R=base m D (T₀ hm hl hd) :=
    (quarter_double (emb_zero hm) (emb_one hl) (emb_zero hd) he).trans (by
      rw [T₀,T₀,base,onPoints_some,Affine.Point.some.injEq];simp)
  refine ⟨R,mem_primaryComponent.mpr ⟨2,?_⟩,boundary_double hh,quarter_realizes hm hl hd he⟩
  rw [pow_two,mul_smul,two_smul,two_smul]
  unfold R
  rw [quarter_double,double_T₀]

end AstraJ
#print axioms AstraJ.quarter_double
#print axioms AstraJ.quarter_realizes
#print axioms AstraJ.negative_scalar
