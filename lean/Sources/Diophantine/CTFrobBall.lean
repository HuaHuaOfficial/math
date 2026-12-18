import DotsCTFrobModel

/-!
# Uniform Frobenius multiplier on the actual dyadic sample

In any unramified field embedded in C₂, [2](F²+F+[2]) sends every
point to the radius-one logarithm chart. A further doubling places it
in the radius-half isometry chart. This bound uses the coefficient
valuation at the sample, not the degree of the extension or the order
of the reduction.  The opposite action has the reciprocal polynomial.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver
open DotsCurve.Center.Receiver.CM.Tate (two_norm incl incl_norm add_norm_le)
open DotsCurve.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve AstraSelmer
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

/-- The normalized denominator never divides out a formal zero. -/
theorem twice_eq (P:(E m).Nonsingular x y) (hn:y≠(E m).negY x y) :
    X ((E m).addX x x ((E m).slope x x y y)) * (2*Y x y+X x)^2 =
      ((X x)^2-U m)^2 := by
  let l := (E m).slope x x y y
  have hs : l*(2*y)=3*x^2+2*(-(1+m))*x+m := by
    rw [show 2*y=y-(E m).negY x y by rw [neg_y];ring]
    unfold l
    rw [Affine.slope_of_Y_ne rfl hn,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
    change 3*x^2+2*(-(1+m))*x+m-0*y=_
    ring
  have h : ((E m).addX x x l-1)*(2*y)^2=((x-1)^2-(1-m))^2 := by
    change (l^2+0*l-(-(1+m))-x-x-1)*(2*y)^2=_
    rw [show (l^2+0*l-(-(1+m))-x-x-1)*(2*y)^2=
      (l*(2*y))^2 + 4*(m-2*x)*y^2 by ring,hs,equation.mp P.1]
    ring
  change X ((E m).addX x x l) * _=_
  unfold X Y U
  linear_combination h/256

theorem small_or_large (P:(E m).Nonsingular x y)
    (hm:Sat (U m) 1) (hx:‖X x‖≤1/2 ∨ 2≤‖X x‖) :
    Tube.ball 1 ((.some x y P:Points m)+.some x y P) := by
  by_cases hn:y=(E m).negY x y
  · rw [Affine.Point.add_self_of_Y_eq hn]
    exact Tube.zero_in (by norm_num)
  have hh: 0<‖(2*Y x y+X x)^2‖ := by
    have h0 : 2*Y x y+X x≠0 := by
      intro he
      apply hn
      rw [neg_y]
      unfold X Y at he
      linear_combination 8*he
    exact norm_pos_iff.mpr (pow_ne_zero _ h0)
  rw [Affine.Point.add_self_of_Y_ne hn]
  apply large_in hm
  apply le_of_mul_le_mul_right _ hh
  rw [←norm_mul,twice_eq P hn,norm_pow ((X x)^2-U m)]
  have hd : (2*Y x y+X x)^2=(1+4*X x)*X x*(X x+4*U m) := by
    linear_combination 4*scale P
  have hu:=hm.unit Sat.one (mul_one _)
  rw [hd,norm_mul,norm_mul]
  rcases hx with hx|hx
  · have h₁ : ‖1+4*X x‖≤1 := add_norm_le norm_one.le
      ((Tube.mul_unit nfour.le (hx.trans (by norm_num))).trans (by norm_num))
    have h₂ : ‖X x+4*U m‖≤1/2 := add_norm_le hx
      ((Tube.mul_unit nfour.le hm.bound).trans (by norm_num))
    have h₃ : ‖(X x)^2-U m‖=1 := by
      rw [sub_eq_add_neg,add_comm,norm_dominates,norm_neg,hu]
      rw [norm_neg,norm_pow,hu];nlinarith [norm_nonneg (X x)]
    rw [h₃]
    have h₄:=mul_le_mul (mul_le_mul h₁ hx (norm_nonneg _) (by norm_num)) h₂
      (norm_nonneg _) (by norm_num)
    linarith
  · have h₁ : ‖1+4*X x‖≤‖X x‖^2/4 := by
      apply add_norm_le
      · rw [norm_one];nlinarith
      rw [norm_mul,nfour]
      nlinarith
    have h₂ : ‖X x+4*U m‖≤‖X x‖ :=
      add_norm_le le_rfl ((Tube.mul_unit nfour.le hm.bound).trans (by linarith))
    have h₃ : ‖(X x)^2-U m‖=‖X x‖^2 := by
      rw [sub_eq_add_neg,norm_dominates,norm_pow]
      rw [norm_neg,norm_pow,hu];nlinarith
    rw [h₃]
    calc
      _ ≤ 4*(‖X x‖^2/4*‖X x‖*‖X x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
            (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring

variable {F:Type*} [Field F]
structure Lift (κ:F→+*C) (f:F→+*F) : Prop where
  iso : ∀u:F,‖κ (f u)‖=‖κ u‖
  square : ∀u:F,‖κ u‖≤1 → ‖κ (f u)-(κ u)^2‖≤1/2

namespace Lift
variable {κ:F→+*C} {f:F→+*F} (hf:Lift κ f)
include hf

theorem small (u:F) (h:‖κ u‖<1) : ‖κ u‖≤1/2 := by
  by_contra! hi
  have hh:=hf.square u h.le
  have ha:=norm_dominates (a:=κ (f u)) (b:= -((κ u)^2))
    (by rw [hf.iso,norm_neg,norm_pow];nlinarith)
  rw [sub_eq_add_neg,ha,hf.iso] at hh
  exact hi.not_ge hh

theorem gap (u:F) (h:‖κ u‖≠1) : ‖κ u‖≤1/2 ∨ 2≤‖κ u‖ := by
  rcases lt_or_gt_of_ne h with h|h
  · exact Or.inl (hf.small u h)
  have hh:=hf.small u⁻¹ (by rw [map_inv₀,norm_inv];exact inv_lt_one_of_one_lt₀ h)
  rw [map_inv₀,norm_inv,inv_eq_one_div,div_le_div_iff₀ (by linarith) (by norm_num)] at hh
  exact Or.inr (by linarith)

theorem step {u:F} {a:B} (h:Sat (κ u) a) :
    Sat (κ (f u)) (a^2) := (h.pow 2).move (hf.square u h.bound)

theorem steps (u v:F)
    {a b:B} (ha:Sat (X (κ u)) a) (hb:Sat (Y (κ u) (κ v)) b) :
    Sat (X (κ (f u))) (a^2) ∧ Sat (Y (κ (f u)) (κ (f v))) (b^2) ∧
    Sat (X (κ (f (f u)))) (a^4) ∧ Sat (Y (κ (f (f u))) (κ (f (f v)))) (b^4) := by
  let t:=(u-1)/4
  let z:=(v-(u-1))/8
  have ha' : Sat (κ t) a := by simpa only [t,map_div₀,map_sub,map_one,map_ofNat,X] using ha
  have hb' : Sat (κ z) b := by simpa only [z,map_div₀,map_sub,map_one,map_ofNat,Y] using hb
  have ha₁:=hf.step ha'
  have hb₁:=hf.step hb'
  have ha₂:=hf.step ha₁
  have hb₂:=hf.step hb₁
  simp only [t,z,map_div₀,map_sub,map_one,map_ofNat,←pow_mul,show 2*2=4 by decide] at ha₁ hb₁ ha₂ hb₂
  exact ⟨ha₁,hb₁,ha₂,hb₂⟩

theorem iso_x (u:F) : ‖X (κ (f u))‖=‖X (κ u)‖ := by
  simpa only [map_div₀,map_sub,map_one,map_ofNat,X] using hf.iso ((u-1)/4)

variable {d:F} (hd:κ d=m) (he:f d=d)

theorem polynomial (hm:Sat (U m) 1) (P:Points d) :
    let φ:=pointHom f he
    Tube.ball 1 (pointHom κ hd ((2:ℕ) • (P+P+φ P+φ (φ P)))) := by
  intro φ
  cases P with
  | zero =>
    simp only [show (Affine.Point.zero:Points d)=0 from rfl,map_zero,zero_add,smul_zero]
    exact Tube.zero_in (by norm_num)
  | some u v h =>
    have P := (nonsingular_map κ hd _ _).mpr h
    have h₁ := (nonsingular_map f he _ _).mpr h
    have Q := (nonsingular_map κ hd _ _).mpr h₁
    have R := (nonsingular_map κ hd _ _).mpr ((nonsingular_map f he _ _).mpr h₁)
    rw [map_nsmul,map_add,map_add,map_add]
    change Tube.ball 1 ((2:ℕ) •
      ((.some _ _ P:Points m)+.some _ _ P+.some _ _ Q+.some _ _ R))
    have hm' := sample_bound hm
    by_cases hu:‖X (κ u)‖=1
    · obtain ⟨a,ha⟩:=Sat.exists_of hu.le
      obtain ⟨b,hb⟩:=Sat.exists_of (y_bdd P hm.bound hu.le)
      obtain ⟨ht,hz,hr,hw⟩:=hf.steps u v ha hb
      have he' := unit_case hm P Q R hu ha hb ht hz hr hw
      rw [two_smul]
      exact (Tube.sum hm' le_rfl he' he').1
    have hx : ‖X (κ u)‖≤1/2 ∨ 2≤‖X (κ u)‖ := by
      simpa only [X,map_div₀,map_sub,map_one,map_ofNat] using
        hf.gap ((u-1)/4) (by simpa only [X,map_div₀,map_sub,map_one,map_ofNat] using hu)
    have hp:=small_or_large P hm hx
    have hq:=small_or_large Q hm (by rw [hf.iso_x];exact hx)
    have hr:=small_or_large R hm (by rw [hf.iso_x,hf.iso_x];exact hx)
    rw [smul_add,smul_add,smul_add,two_smul,two_smul,two_smul]
    exact (Tube.sum hm' le_rfl (Tube.sum hm' le_rfl
      (Tube.sum hm' le_rfl hp hp).1 hq).1 hr).1

end Lift

theorem sample_mod_two {K:ℕ} {ε d:ℚ} (s:Sample K ε d) : Sat (U (d:C)) 1 := by
  obtain ⟨_,_,h₄⟩:=data s
  let u:ℚ_[2]:=(1-(d:ℚ_[2]))/16
  have hu : ‖u‖=1 := by
    rw [show u=(1-(d:ℚ_[2]))/16 by rfl,norm_div, FiveTermTwo.norm_v4 h₄,
      show (16:ℚ_[2])=2^4 by norm_num,norm_pow,FiveTermTwo.norm_two]
    norm_num
  let z:ℤ_[2]:=⟨u,hu.le⟩
  have hi : incl z=U (d:C) := by
    change algebraMap ℚ_[2] C u=_
    rw [show u=(1-(d:ℚ_[2]))/16 by rfl,map_div₀,map_sub,map_one,map_ratCast,map_ofNat]
    rfl
  have hv : PadicInt.toZMod z≠0 := by
    intro h
    have h':=CM.QSeries.even_norm h
    rw [incl_norm] at h'
    change ‖u‖≤1/2 at h'
    linarith
  have h₁ : PadicInt.toZMod z=1 :=
    (show ∀a:ZMod 2,a≠0→a=1 by decide) _ hv
  apply Sat.one.move
  rw [←hi,←map_one incl,←map_sub]
  exact CM.QSeries.even_norm (by rw [map_sub,h₁,map_one,sub_self])

/-- Degree-independent bound on the original equation. -/
theorem uniform {K:ℕ} {ε d:ℚ} (s:Sample K ε d) {κ:F→+*C} {f:F→+*F}
    (hf:Lift κ f) {m₀:F} (hd:κ m₀=(d:C)) (he:f m₀=m₀) (P:Points m₀) :
    let φ:=pointHom f he
    Tube.ball (1/2) (pointHom κ hd ((4:ℕ) • (P+P+φ P+φ (φ P)))) := by
  intro φ
  have hm:=sample_mod_two s
  have hp:=hf.polynomial hd he hm P
  rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul,map_add]
  exact Tube.shrink (sample_bound hm) le_rfl hp

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.twice_eq
#print axioms DotsCT.LocalTwo.Unram.small_or_large
#print axioms DotsCT.LocalTwo.Unram.Lift.gap
#print axioms DotsCT.LocalTwo.Unram.Lift.polynomial
#print axioms DotsCT.LocalTwo.Unram.sample_mod_two
#print axioms DotsCT.LocalTwo.Unram.uniform
end