import DotsCrossHFraction
import ReceiverSplitLog

/-! Both signs of the actual Legendre readout are retained. Their
difference, after undoing the scale, has rational finite approximants. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsLift.CrossPrime.Triad.Ray
open DotsCurve.Center.Receiver
open WeierstrassCurve
open G5.AstraFrob (AA)
open scoped Classical
local notation "K₂" => ℂ_[2]

private theorem core_d (u d y:K₂) (hu:u≠0) :
    (if (u^3*y)^2=u^2*(u^2*d)^2 then -(u^2*d)/(4*(u^3*y))
     else -(u^2*d)*(u^3*y)/((u^3*y)^2-u^2*(u^2*d)^2)) =
     (-d/(y-d) - -d/(-y-d))/(2*u) := by
  have h : (u^3*y)^2-u^2*(u^2*d)^2=u^6*(y-d)*(y+d) := by ring
  by_cases hy:y=d
  · subst y
    rw [if_pos (show (u^3*d)^2=u^2*(u^2*d)^2 by ring),sub_self,div_zero]
    by_cases hd:d=0
    · simp [hd]
    rw [show -d-d= -(2*d) by ring]
    field_simp <;> ring
  by_cases hz:y= -d
  · subst y
    rw [if_pos (show (u^3* -d)^2=u^2*(u^2*d)^2 by ring),neg_neg,sub_self,div_zero]
    have hd : d≠0 := by intro he; apply hy; simp [he]
    rw [show -d-d= -(2*d) by ring]
    field_simp <;> ring
  have h₁ : y-d≠0 := sub_ne_zero.mpr hy
  have h₂ : y+d≠0 := by rw [←sub_neg_eq_add]; exact sub_ne_zero.mpr hz
  have h₃ : (u^3*y)^2≠u^2*(u^2*d)^2 :=
    sub_ne_zero.mp (h.trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) h₁) h₂))
  rw [if_neg h₃,h,show -y-d= -(y+d) by ring]
  field_simp <;> ring

theorem core_scaled (u x y:K₂) (hu:u≠0) :
    oddCore (u^2) (u^2*x) (u^3*y) =
     (-(x-1)/(y-(x-1)) - -(x-1)/(-y-(x-1)))/(2*u) := by
  unfold oddCore
  rw [show u^2*x-u^2=u^2*(x-1) by ring]
  exact core_d u (x-1) y hu

variable {a b u:K₂}

def slopes (b:K₂) (hu:u^2=a) (ha:a≠0) : DotsCurve.Points (b/a) ≃+ Points a b :=
  let h₀ : u≠0 := fun h => ha (by rw [←hu,h];norm_num)
  let h₁ : a=u^2*1 := by rw [hu,mul_one]
  let h₂ : b=u^2*(b/a) := by rw [hu,mul_div_cancel₀ _ ha]
  AddEquiv.ofBijective ((reframe h₀ h₁ h₂).comp (legAs (b/a)))
    ((reframe_bijective h₀ h₁ h₂).comp (legAs_bijective _))

theorem slopes_ratio (hu:u^2=a) (ha:a≠0) (P:DotsCurve.Points (b/a)) :
    Tube.ratio P=u*actualRatio (slopes b hu ha P) := by
  have hu₀ : u≠0 := fun h => ha (by rw [←hu,h];norm_num)
  cases P with
  | zero => change 0=u*0; rw [mul_zero]
  | some x y h =>
    change -x/y=u*(-(u^2*x)/(u^3*y))
    by_cases hy:y=0
    · simp [hy]
    field_simp <;> ring

theorem slopes_odd (hu:u^2=a) (ha:a≠0) (P:DotsCurve.Points (b/a)) :
    oddPoint (slopes b hu ha P)=(Tube.spot P-Tube.spot (-P))/(2*u) := by
  have hu₀ : u≠0 := fun h => ha (by rw [←hu,h];norm_num)
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : DotsCurve.Points (b/a))=0 from rfl,neg_zero,sub_self,
      zero_div,map_zero];rfl
  | some x y h =>
    rw [Affine.Point.neg_some]
    change oddCore a (u^2*x) (u^3*y) =
      (-(x-1)/(y-(x-1)) - -(x-1)/((DotsCurve.E (b/a)).negY x y-(x-1)))/(2*u)
    rw [DotsCurve.neg_y,←hu]
    exact core_scaled u x y hu₀

theorem slope_section (hu:u^2=a) (ha:a≠0) (P:Points a b) (k:ℕ) :
    let Q := (slopes b hu ha).symm P
    oddPoint ((2^k:ℕ) • (P+P))/(2:K₂)^k =
    (Tube.sectionAt (Q+Q) k-Tube.sectionAt (-Q + -Q) k)/(2*u) := by
  obtain ⟨Q,rfl⟩ := (slopes b hu ha).surjective P
  dsimp only
  rw [AddEquiv.symm_apply_apply,← map_add,← map_nsmul,slopes_odd,Tube.sectionAt,
    Tube.sectionAt,←neg_add,smul_neg,←sub_div,div_right_comm]

variable {α β δ:ℚ}

theorem rational_step (hu:u^2=(α:K₂)) (ha:(α:K₂)≠0) (ρ:AA→+*K₂) (k:ℕ)
    (P:Geom α β) :
    let Q := (slopes (β:K₂) hu ha).symm (actualPlace ρ α β P)
    ρ (fraction k δ P) =
      (Tube.sectionAt (Q+Q) k-Tube.sectionAt (-Q + -Q) k)/(2*u)/(2*(δ:K₂)) := by
  rw [fraction,map_div₀,map_div₀,map_pow,map_ofNat,map_mul,map_ofNat,map_ratCast,
      oddPoint_place,map_nsmul,map_add]
  exact congrArg (fun x:K₂=> x/(2*(δ:K₂))) (slope_section hu ha _ k)

end DotsLift.CrossPrime.Triad.Ray
#print axioms DotsLift.CrossPrime.Triad.Ray.core_scaled
#print axioms DotsLift.CrossPrime.Triad.Ray.slopes_ratio
#print axioms DotsLift.CrossPrime.Triad.Ray.slopes_odd
#print axioms DotsLift.CrossPrime.Triad.Ray.slope_section
#print axioms DotsLift.CrossPrime.Triad.Ray.rational_step
