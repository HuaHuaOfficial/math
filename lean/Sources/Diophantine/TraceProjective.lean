import DotsTracePair
import DotsCover

/-! Euclidean descent preserving the two Legendre coordinates at once.
The induction includes all branch points and a possible constant complementary factor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace DotsTrace.Pair
open Polynomial DotsCover
open scoped Classical
variable {F : Type*} [Field F] {m : F} {f b : F[X]}

lemma ratio {u v z : F} (hv : v≠0) (he : v*u=z^2) : IsSquare (u/v) := by
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨z/v,by rw [div_pow,←he]; field_simp⟩

lemma null_class (h : f.natDegree=0) (hf : f≠0) :
    Cover m (L m f) (R m f) := by
  have he : f = C f.leadingCoeff := by rw [leadingCoeff,h]; exact eq_C_of_natDegree_eq_zero h
  generalize hv : f.leadingCoeff = d at he
  have hd : d≠0 := hv ▸ leadingCoeff_ne_zero.mpr hf
  have H : Cover m (d^2) (d^2) :=
    rescale one_ne_zero one_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hd)
      (by simpa using (IsSquare.sq d).inv) (by simpa using (IsSquare.sq d).inv) unit
  rw [he]
  simpa only [L,R,atRoot,eval_C,ite_eq_right hd,leadingCoeff_C,sq] using H

lemma lin_tag (u d t z : F) (hd : d≠0) (he : f=C d*X+C (d*u)) :
    atRoot t z f = d^2*(if t+u=0 then z else t+u) := by
  rw [he,atRoot,eval_add,eval_mul,eval_X,eval_C,eval_C,←mul_add,map_add,derivative_C,
    derivative_C_mul_X,add_zero,eval_C]
  have hl : (C d * X + C (d*u)).leadingCoeff=d := by
    rw [show C d * X + C (d*u) = C d *(X+C u) by rw [map_mul,mul_add],leadingCoeff_mul]
    simp
  rw [hl]
  by_cases hh : t+u=0
  · rw [hh,ite_eq_left rfl,mul_zero,ite_eq_left rfl]
    ring
  rw [ite_eq_right hh,ite_eq_right (mul_ne_zero hd hh)]
  ring

lemma linear_class (hm : m≠0) (hl : m≠1)
    (h : f.natDegree=1) (hv : f ∣ curve m+b^2) : Cover m (L m f) (R m f) := by
  have hf : f≠0 := by intro he; simp [he] at h
  let d := f.leadingCoeff
  let u := f.eval 0 / d
  have hd : d≠0 := leadingCoeff_ne_zero.mpr hf
  have he : f=C d*X+C (d*u) := by
    rw [show d*u=f.eval 0 by exact mul_div_cancel₀ _ hd]
    unfold d
    rw [leadingCoeff,h,← coeff_zero_eq_eval_zero]
    exact eq_X_add_C_of_natDegree_le_one h.le
  have hr : f.eval (-u)=0 := by
    conv_lhs => rhs;rw [he]
    simp
  obtain ⟨g,hg⟩ := hv
  have hh := congrArg (Polynomial.eval (-u)) hg
  simp only [curve,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C,hr,zero_mul] at hh
  let a := if u=0 then m else u
  let c := if u=1 then 1-m else u-1
  have ha : a≠0 := by unfold a; split_ifs <;> assumption
  have hc : c≠0 := by unfold c; split_ifs <;> apply sub_ne_zero.mpr <;> first | exact hl.symm | assumption
  have hz : Cover m a c := by
    by_cases h₀ : u=0
    · simpa [a,c,h₀] using shift_zero one_ne_zero (unit (m:=m))
    by_cases h₁ : u=1
    · simpa [a,c,h₁] using shift_one one_ne_zero (unit (m:=m))
    have hv : (b.eval (-u))^2=u*(u-1)*(u-m) := by linear_combination hh
    have hu : u-1≠0 := sub_ne_zero.mpr h₁
    simp only [a,c,ite_eq_right h₀,ite_eq_right h₁]
    refine ⟨1,1,b.eval (-u)/(u*(u-1)),1,by simp,by ring,?_⟩
    rw [div_pow,hv]
    field_simp
    ring
  have hL : L m f=d^2*a := by simp [L,lin_tag u d 0 m hd he,a]
  have hR : R m f=d^2*c := by
    rw [R,lin_tag u d (-1) (1-m) hd he,neg_add_eq_sub,sub_eq_zero]
  rw [hL,hR]
  exact rescale ha hc (mul_ne_zero (pow_ne_zero 2 hd) ha) (mul_ne_zero (pow_ne_zero 2 hd) hc)
    (by rw [show a/(d^2*a)=(d^2)⁻¹ by field_simp];exact (IsSquare.sq d).inv) (by rw [show c/(d^2*c)=(d^2)⁻¹ by field_simp];exact (IsSquare.sq d).inv) hz

lemma reduced (h : f ∣ curve m+b^2) : f ∣ curve m+(b%f)^2 :=
  Square.mod_class h

lemma deg3 (m : F) : (curve m).natDegree=3 := by
  have h₁ : (X+1:F[X]).leadingCoeff=1 := by simpa only [map_one] using leadingCoeff_X_add_C (1:F)
  have h₂ : (X+C m).leadingCoeff=1 := by simp
  have he : ((X+1)*(X+C m)).leadingCoeff=(1:F) := by rw [leadingCoeff_mul,h₁,h₂,one_mul]
  rw [curve,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mp (he.trans_ne one_ne_zero)),
    natDegree_mul (leadingCoeff_ne_zero.mp (h₁.trans_ne one_ne_zero))
      (leadingCoeff_ne_zero.mp (h₂.trans_ne one_ne_zero))]
  simp

theorem descend (hm : m≠0) (hl : m≠1) (hL : L m f≠0) (hR : R m f≠0)
    (hv : f ∣ curve m+b^2) : Cover m (L m f) (R m f) := by
  generalize hn : f.natDegree=n
  induction n using Nat.strong_induction_on generalizing f b with
  | ind n ih =>
    have hf : f≠0 := by intro he; simp [he,L,atRoot] at hL
    by_cases hc : f.natDegree=0
    · exact null_class hc hf
    by_cases hd : f.natDegree=1
    · exact linear_class hm hl hd hv
    obtain ⟨g,hg⟩ := reduced hv
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := tag_pair hm hl hg
    have h₁ : L m g≠0 := (mul_ne_zero_iff.mp (hx'.trans_ne (pow_ne_zero 2 hx))).2
    have h₂ : R m g≠0 := (mul_ne_zero_iff.mp (hy'.trans_ne (pow_ne_zero 2 hy))).2
    have h₃ : g≠0 := by intro he; simp [he,L,atRoot] at h₁
    have hsmall : (b%f).natDegree < f.natDegree := natDegree_mod_lt b (by omega)
    have hdeg : (curve m+(b%f)^2).natDegree < 2*n := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_pow,deg3]
      omega
    rw [hg,natDegree_mul hf h₃] at hdeg
    exact rescale h₁ h₂ hL hR (ratio hL hx') (ratio hR hy')
      (ih g.natDegree (by omega) h₁ h₂ (show g ∣ curve m+(b%f)^2 from
        ⟨f,hg.trans (mul_comm _ _)⟩) rfl)

end DotsTrace.Pair
#check DotsTrace.Pair.descend
#print axioms DotsTrace.Pair.descend
#check @DotsCover.cover_iff_kummer
#check @DotsCover.shift_zero
