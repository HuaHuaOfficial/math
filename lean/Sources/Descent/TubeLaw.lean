import ReceiverTubeBound

/-! RR20c. Statements on the actual points of the Legendre curve over C₂. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCurve.Center.Receiver.Tube
open CM.Tate IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {m x y x' y' s t w z : K₂} {r : ℝ}

def spot : Points m → K₂
  | .zero => 0
  | .some X Y _ => -(X-1)/(Y-(X-1))

def active : Points m → Prop
  | .zero => True
  | .some X Y _ => Y-(X-1)≠0 ∧ ‖(-1:K₂)/(Y-(X-1))‖ ≤ 1

abbrev ball (r : ℝ) (P : Points m) := active P ∧ ‖spot P‖ ≤ r

theorem zero_in (hr : 0≤r) : ball r (0:Points m) := ⟨True.intro, by change ‖(0:K₂)‖≤r; rwa [norm_zero]⟩

theorem chart_of {P : (E m).Nonsingular x y} (hp : active (.some x y P : Points m)) :
    ∃ w : K₂, Chart (x-1) (y-(x-1)) (spot (.some x y P : Points m)) w ∧ ‖w‖≤1 := by
  change y-(x-1) ≠ 0 ∧ _ at hp
  refine ⟨_,⟨mul_div_cancel₀ _ hp.1,?_⟩,hp.2⟩
  rw [spot,←mul_div_assoc,mul_neg_one]

theorem of_chart (P : (E m).Nonsingular x y) (C : Chart (x-1) (y-(x-1)) s w)
    (hw : ‖w‖≤1) :
    active (.some x y P : Points m) ∧ spot (.some x y P : Points m)=s := by
  have he : -1/(y-(x-1))=w := (div_eq_iff C.vne).mpr (by rw [mul_comm,C.1])
  refine ⟨⟨C.vne,by rwa [he]⟩,?_⟩
  exact (div_eq_iff C.vne).mpr C.sv.symm

variable (hm : ‖1-m‖ ≤ 1/4)
include hm

theorem law_affine (P : (E m).Nonsingular x y) (Q : (E m).Nonsingular x' y')
    (hn : ¬ (x=x' ∧ y=(E m).negY x' y'))
    (hr : r≤1)
    (C : Chart (x-1) (y-(x-1)) s w) (C' : Chart (x'-1) (y'-(x'-1)) t z)
    (hs : ‖s‖≤r) (ht : ‖t‖≤r) (hw : ‖w‖≤1) (hz : ‖z‖≤1) :
    let l := tangentN (1-m) s t z / tangentD (1-m) s w z
    let b := w-l*s
    let X := (.some x y P : Points m)+(.some x' y' Q : Points m)
    ball r X ∧ ‖spot X-(s+t)‖≤r^2/2 ∧ spot X=reflect (thirdS (1-m) s t l b) := by
  intro l b X
  have hW := w_bound hm (C.beam (translate P)) hs hw hr
  have hZ := w_bound hm (C'.beam (translate Q)) ht hz hr
  have hL : ‖l‖≤r^2 := slope_bound hm hr hs ht hW hZ
  have hB : ‖b‖≤r^2 := sub_norm_le hW (mul_unit hL (hs.trans hr))
  have hL' := (lead_unit hm (hL.trans ((rr ((norm_nonneg _).trans hs) hr).trans hr))).1
  let u := thirdS (1-m) s t l b
  have hu : ‖u‖≤r := (sum_bound hm hr hs ht hL hB).1
  have hu' := hu.trans hr
  let slope₀ := (E m).slope x x' y y'
  let a := (E m).addX x x' slope₀
  let c := (E m).negAddY x x' y slope₀
  have h₃ : Chart (a-1) (c-(a-1)) u (l*u+b) :=
    intersection P Q hn C C'
      (unit_nonzero (den hm (hs.trans hr) hw hz).1) rfl rfl (unit_nonzero hL')
  have h₄ := reflection h₃ hu'
  rw [show -(c-(a-1))-2*(a-1)= -c-(a-1) by ring] at h₄
  have hp : (E m).Nonsingular a ((E m).addY x x' y slope₀) :=
    Affine.nonsingular_add P Q hn
  have hh : Chart (a-1) ((E m).addY x x' y slope₀-(a-1))
      (reflect u) (-(l*u+b)/(1-2*u)) := by
    rw [Affine.addY,neg_y]
    exact h₄
  have hh' := of_chart hp hh (by
    rw [norm_div,unit_lin hu',div_one,norm_neg]
    exact (sum_bound hm hr hs ht hL hB).2.1)
  dsimp only [X]
  rw [Affine.Point.add_some hn]
  refine ⟨⟨hh'.1,?_⟩,?_,hh'.2⟩
  · exact (congrArg norm hh'.2).trans_le ((norm_refl hu').trans_le hu)
  exact (congrArg (fun e : K₂ => ‖e-(s+t)‖) hh'.2).trans_le
    (sum_bound hm hr hs ht hL hB).2.2

theorem sum (hr : r≤1) {P Q : Points m} (hp : ball r P) (hq : ball r Q) :
    ball r (P+Q) ∧ ‖spot (P+Q)-(spot P+spot Q)‖ ≤ r^2/2 := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : Points m)=0 from rfl,zero_add]
    exact ⟨hq,by change ‖spot Q-(0+spot Q)‖ ≤ _;rw [zero_add,sub_self,norm_zero];positivity⟩
  | some x y P =>
    cases Q with
    | zero =>
      rw [show (Affine.Point.zero : Points m)=0 from rfl,add_zero]
      exact ⟨hp,by rw [show spot (0:Points m)=0 from rfl,add_zero,sub_self,norm_zero];positivity⟩
    | some a b Q =>
      obtain ⟨w,C,hw⟩ := chart_of hp.1
      obtain ⟨z,C',hz⟩ := chart_of hq.1
      by_cases hn : x=a ∧ y=(E m).negY a b
      · rw [Affine.Point.add_of_Y_eq hn.1 hn.2]
        have H := reflection C' (hq.2.trans hr)
        rw [show -(b-(a-1))-2*(a-1)=y-(x-1) by rw [hn.2,neg_y,hn.1]; ring] at H
        have hx : x-1=a-1 := by rw [hn.1]
        have C₀ : Chart (a-1) (y-(x-1)) (spot (.some x y P : Points m)) w := by
          rw [←hx]
          exact C
        have he := (C₀.unique H).1
        refine ⟨zero_in ((norm_nonneg _).trans hp.2),?_⟩
        rw [show spot (0:Points m)=0 from rfl,zero_sub,norm_neg,he]
        exact reflect_err hq.2 hr
      exact ⟨(law_affine hm P Q hn hr C C' hp.2 hq.2 hw hz).1,
        (law_affine hm P Q hn hr C C' hp.2 hq.2 hw hz).2.1⟩

#print axioms chart_of
#print axioms law_affine
#print axioms sum
end DotsCurve.Center.Receiver.Tube