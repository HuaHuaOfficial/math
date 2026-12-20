import ReciprocalSums.DescentCohomology.CTFrobBall

/-! An explicit annulus for the nodal model. No component group theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

def deep (m:C) : Points m → Prop
  | .zero => False
  | .some x _ _ => ‖Unram.U m‖ < ‖X x‖ ∧ ‖X x‖ < 1

def high (m:C) : Points m → Prop
  | .zero => True
  | .some x _ _ => 1 ≤ ‖X x‖

def radius (m:C) : Points m → ℝ
  | .zero => 0
  | .some x _ _ => ‖X x‖

theorem inside (P:(E m).Nonsingular x y) (hi:deep m (.some x y P)) :
    ‖y‖=‖x-1‖ ∧ y≠0 := by
  change ‖Unram.U m‖ < ‖X x‖ ∧ ‖X x‖ < 1 at hi
  rw [Unram.U,X,norm_div,norm_div,nfour,show (16:C)=4^2 by norm_num,norm_pow,nfour] at hi
  have hd : ‖1-m‖ * (1/4:ℝ) < ‖x-1‖ * (1/4:ℝ)^2 :=
    (div_lt_div_iff₀ (by norm_num) (by norm_num)).mp hi.1
  have hlt : ‖1-m‖ < ‖x-1‖ := by linarith only [hd,norm_nonneg (1-m)]
  have hx : ‖x‖=1 := by
    have h := norm_dominates (a:=(1:C)) (b:=x-1) (by rw [norm_one];linarith)
    rw [add_comm,sub_add_cancel,norm_one] at h
    exact h
  have hm : ‖x-m‖=‖x-1‖ := by
    rw [show x-m=x-1+(1-m) by ring]
    exact norm_dominates hlt
  have hh := congrArg norm (equation.mp P.1)
  rw [norm_pow,norm_mul,norm_mul,hx,hm,one_mul] at hh
  have hp : 0<‖x-1‖ := (norm_nonneg (1-m)).trans_lt hlt
  have hy : ‖y‖=‖x-1‖ := by nlinarith [norm_nonneg y]
  exact ⟨hy,norm_pos_iff.mp (hp.trans_eq hy.symm)⟩

theorem deep_double (P:Points m) (hi:deep m P)
    (hne:radius m P ^ 2 ≠ ‖Unram.U m‖) : deep m (P+P) := by
  cases P with
  | zero => exact False.elim hi
  | some x y h =>
    obtain ⟨_,hy⟩ := inside h hi
    change ‖Unram.U m‖ < ‖X x‖ ∧ ‖X x‖ < 1 at hi
    change ‖X x‖^2 ≠ ‖Unram.U m‖ at hne
    have hx := (norm_nonneg _).trans_lt hi.1
    have hn : y ≠ (E m).negY x y := by
      rw [neg_y]; exact fun he => hy (by linear_combination he/2)
    have hd : (2*Y x y+X x)^2=(1+4*X x)*X x*(X x+4*Unram.U m) := by
      linear_combination 4*scale h
    have h₁ : ‖1+4*X x‖=1 := by
      rw [norm_dominates,norm_one]
      rw [norm_mul,nfour,norm_one]; linarith
    have h₂ : ‖X x+4*Unram.U m‖=‖X x‖ :=
      norm_dominates (by rw [norm_mul,nfour];linarith)
    have hc : ‖(X x)^2-Unram.U m‖=max (‖X x‖^2) ‖Unram.U m‖ := by
      rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by
        rw [norm_neg,norm_pow]; exact hne),norm_neg,norm_pow]
    have hb := congrArg norm (twice_eq h hn)
    rw [hd,norm_mul,norm_mul,norm_mul,h₁,h₂,one_mul,←sq,norm_pow ((X x)^2-Unram.U m),hc] at hb
    rw [Affine.Point.add_self_of_Y_ne hn]
    change ‖Unram.U m‖ < ‖X _‖ ∧ ‖X _‖ < 1
    constructor
    · apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖X x‖)
      rw [hb]
      rcases lt_or_gt_of_ne hne with hs|hs
      · rw [max_eq_right hs.le,sq ‖Unram.U m‖]
        exact mul_lt_mul_of_pos_left hs ((sq_nonneg _).trans_lt hs)
      rw [max_eq_left hs.le,sq (‖X x‖^2)]
      exact mul_lt_mul_of_pos_right hs (pow_pos hx 2)
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖X x‖)
    rw [hb,one_mul]
    have hh : max (‖X x‖^2) ‖Unram.U m‖ < ‖X x‖ := max_lt (by nlinarith [hi.2]) hi.1
    nlinarith [(norm_nonneg _).trans (le_max_right (‖X x‖^2) ‖Unram.U m‖)]

theorem out_double (hu0:0<‖Unram.U m‖) (hm:‖Unram.U m‖<1) (P:Points m) (hi:¬ deep m P) :
    high m (P+P) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero:Points m)=0 from rfl,zero_add]
    exact True.intro
  | some x y h =>
    by_cases hn:y=(E m).negY x y
    · rw [Affine.Point.add_self_of_Y_eq hn]
      exact True.intro
    have hh: 0<‖(2*Y x y+X x)^2‖ := by
      have h0 : 2*Y x y+X x≠0 := by
        intro he
        apply hn
        rw [neg_y]
        unfold X Y at he
        linear_combination 8*he
      exact norm_pos_iff.mpr (pow_ne_zero _ h0)
    rw [Affine.Point.add_self_of_Y_ne hn]
    change 1 ≤ ‖X _‖
    apply le_of_mul_le_mul_right _ hh
    rw [one_mul,←norm_mul,twice_eq h hn,norm_pow ((X x)^2-Unram.U m)]
    have hd : (2*Y x y+X x)^2=(1+4*X x)*X x*(X x+4*Unram.U m) := by
      linear_combination 4*scale h
    rw [hd,norm_mul,norm_mul]
    by_cases hx:‖X x‖<1
    · have hu : ‖X x‖≤‖Unram.U m‖ := le_of_not_gt (fun hh=>hi ⟨hh,hx⟩)
      have h₁ : ‖1+4*X x‖≤1 := add_norm_le norm_one.le (by rw [norm_mul,nfour];linarith)
      have h₂ : ‖X x+4*Unram.U m‖≤‖Unram.U m‖ :=
        add_norm_le hu (by rw [norm_mul,nfour];linarith [norm_nonneg (Unram.U m)])
      have h₃ : ‖(X x)^2-Unram.U m‖=‖Unram.U m‖ := by
        rw [sub_eq_add_neg,add_comm,norm_dominates,norm_neg]
        rw [norm_neg,norm_pow]
        nlinarith [norm_nonneg (X x),hu0]
      rw [h₃,sq]
      exact mul_le_mul ((mul_le_mul h₁ hu (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)) h₂ (norm_nonneg _) (norm_nonneg _)
    have hx := le_of_not_gt hx
    have h₁ : ‖1+4*X x‖≤‖X x‖^2 :=
      add_norm_le (by rw [norm_one]; nlinarith) (by rw [norm_mul,nfour]; nlinarith)
    have h₂ : ‖X x+4*Unram.U m‖≤‖X x‖ :=
      add_norm_le le_rfl (by rw [norm_mul,nfour];linarith)
    have h₃ : ‖(X x)^2-Unram.U m‖=‖X x‖^2 := by
      rw [sub_eq_add_neg,norm_dominates,norm_pow]
      rw [norm_neg,norm_pow];nlinarith
    rw [h₃,mul_assoc,sq (‖X x‖^2)]
    exact mul_le_mul h₁ ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq
      (sq _).symm) (by positivity) (sq_nonneg _)

end ReciprocalSums.CrossDyad.Node
