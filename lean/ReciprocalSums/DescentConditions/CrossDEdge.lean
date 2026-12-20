import ReciprocalSums.DescentCohomology.CTFourLog

/-! The actual 2-adic model with v(1-m) congruent to 2 mod 4.
Only a local model: no identification over the rational base is made. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver FiveTermTwo WeierstrassCurve
open ReciprocalSums.DescentCohomology.LocalTwo IsUltrametricDist
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
local notation "F" => ℚ_[2]
variable {m x y : F}

structure Stiff (m : F) : Prop where
  small : ‖1-m‖ ≤ (1/256:ℝ)
  parity : ∀ j : ℤ, (1-m).valuation ≠ 4*j

theorem Stiff.left (hm : Stiff m) : m ≠ 0 := by
  intro h
  have hh := hm.small
  rw [h,sub_zero,norm_one] at hh
  norm_num at hh

theorem Stiff.right (hm : Stiff m) : m ≠ 1 := by
  intro h
  have hh := hm.parity 0
  rw [h,sub_self,Padic.valuation_zero,mul_zero] at hh
  exact hh rfl

theorem Stiff.no_mid (hm : Stiff m) (hx : x ≠ 1) (h : IsSquare (x-1)) :
    ‖x-1‖^2 ≠ ‖1-m‖ := by
  intro he
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h
  rw [←norm_pow,Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 (sub_ne_zero.mpr hx)),
    Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hm.right.symm)] at he
  have he' := (zpow_right_strictMono₀ (show (1:ℝ)< ↑(2:ℕ) by norm_num)).injective he
  rw [ha,Padic.valuation_pow,Padic.valuation_pow] at he'
  exact hm.parity a.valuation (by push_cast at he'; omega)

def Inner (m : F) : Points m → Prop
  | .zero => False
  | .some x _ _ => ‖1-m‖ < ‖x-1‖ ∧ ‖x-1‖ < 1

theorem inside (h : (E m).Nonsingular x y)
    (hi : Inner m (.some x y h)) :
    ‖x‖ = 1 ∧ ‖x-m‖ = ‖x-1‖ ∧ ‖y‖ = ‖x-1‖ ∧ y ≠ 0 := by
  change ‖1-m‖ < ‖x-1‖ ∧ ‖x-1‖ < 1 at hi
  have hx := norm_one_close hi.2
  have hm : ‖x-m‖=‖x-1‖ := by
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [show x-m-(x-1)=1-m by ring]
    exact hi.1
  have hh := congrArg norm (equation.mp h.1)
  rw [norm_pow,norm_mul,norm_mul,hx,hm,one_mul] at hh
  have hp := lt_of_le_of_lt (norm_nonneg _) hi.1
  have hy : ‖y‖=‖x-1‖ := by nlinarith [norm_nonneg y]
  exact ⟨hx,hm,hy,norm_pos_iff.mp (hp.trans_eq hy.symm)⟩

theorem Stiff.next (hm : Stiff m) (P : Points m)
    (hd : P ∈ doubled m) (hi : Inner m P) : Inner m (P+P) := by
  cases P with
  | zero => exact False.elim hi
  | some x y h =>
    obtain ⟨hX,hM,_,hy⟩ := inside h hi
    change ‖1-m‖ < ‖x-1‖ ∧ ‖x-1‖ < 1 at hi
    have hp := lt_of_le_of_lt (norm_nonneg _) hi.1
    have hx : x ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hp)
    have hsb := ((doubled_iff hm.left hm.right _).mp hd).2
    have hs : IsSquare (x-1) := by simpa [pair,adjusted,sub_ne_zero.mpr hx] using hsb
    have hgap := (gap hm.left hm.right hx h hd).resolve_left (not_le.mpr hi.2)
    have ht : IsSquare ((x-m)/(x-1)) := by
      have hn : x ≠ 0 := norm_ne_zero_iff.mp (hX.trans_ne one_ne_zero)
      have ht' := ((doubled_iff hm.left hm.right _).mp hd).1
      have hX' : IsSquare x := by simpa [pair,adjusted,hn] using ht'
      have hx' := sub_ne_zero.mpr hx
      rw [show (x-m)/(x-1) = y^2/(x*(x-1)^2) by rw [equation.mp h.1]; field_simp <;> ring]
      exact (IsSquare.sq y).div (hX'.mul (IsSquare.sq _))
    have hratio := close_of_square
      (show ‖(x-m)/(x-1)‖=1 by rw [norm_div,hM,div_self hp.ne']) norm_one
      (by rw [div_one]; exact ht)
    rw [show (x-m)/(x-1)-1=(1-m)/(x-1) by
          have := sub_ne_zero.mpr hx; field_simp; ring,
        norm_div,div_lt_iff₀ hp] at hratio
    have hn : y ≠ (E m).negY x y := by
      rw [neg_y]; exact fun he => hy (by linear_combination he/2)
    rw [Affine.Point.add_self_of_Y_ne hn]
    change ‖1-m‖ < ‖tangent m x y-1‖ ∧ ‖tangent m x y-1‖ < 1
    have hh := tangent_norm hy (equation.mp h.1)
    rw [hX,hM,one_mul,←sq] at hh
    have hc : ‖(x-1)^2-(1-m)‖=max (‖x-1‖^2) ‖1-m‖ := by
      rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by
        rw [norm_neg,norm_pow]; exact hm.no_mid hx hs),norm_neg,norm_pow]
    rw [hc] at hh
    have hmax : max (‖x-1‖^2) ‖1-m‖ < ‖x-1‖/2 := by
      exact max_lt (by nlinarith) (by linarith)
    have hp' := pow_pos hp 2
    constructor
    · apply lt_of_mul_lt_mul_right _ hp'.le
      rw [hh]
      have hlo : ‖1-m‖ * ‖x-1‖^2 ≤ (max (‖x-1‖^2) ‖1-m‖)^2 := by
        rw [sq (max _ _)]
        exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hp'.le
          (le_trans hp'.le (le_max_left _ _))
      nlinarith [pow_pos (lt_of_lt_of_le hp' (le_max_left _ ‖1-m‖)) 2]
    apply lt_of_mul_lt_mul_right _ hp'.le
    rw [hh]
    have hlow := lt_of_lt_of_le hp' (le_max_left _ ‖1-m‖)
    nlinarith

theorem Stiff.edge (hm : Stiff m) (hy:y≠0) (he:y^2=x*(x-1)*(x-m))
    (hb:1≤‖x-1‖ ∨ ‖x-1‖≤‖1-m‖) : 4≤‖tangent m x y-1‖ := by
  have h1 := hm.small
  have hp : 0<‖x‖*‖x-1‖*‖x-m‖ := by
    rw [←norm_mul,←norm_mul,←he,norm_pow]
    exact pow_pos (norm_pos_iff.mpr hy) _
  apply le_of_mul_le_mul_right _ hp
  rw [tangent_norm hy he]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ha : ‖x-m‖≤ max ‖x-1‖ ‖1-m‖ := by
    have h := Padic.nonarchimedean (x-1) (1-m)
    rw [show x-1+(1-m)=x-m by ring] at h
    exact h
  rcases hb with hb|hb
  · have hc : ‖(x-1)^2-(1-m)‖=‖(x-1)^2‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow]
      nlinarith only [h1,hb]
    have hX : ‖x‖≤‖x-1‖ := by
      have h := Padic.nonarchimedean (x-1) (1:F)
      rw [sub_add_cancel,norm_one,max_eq_left hb] at h
      exact h
    have hM : ‖x-m‖≤‖x-1‖ := ha.trans (max_le le_rfl (by linarith))
    rw [hc,norm_pow]
    calc
      _ ≤ ‖x-1‖*‖x-1‖*‖x-1‖ := mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) hM (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖x-1‖*‖x-1‖*‖x-1‖*‖x-1‖ := le_mul_of_one_le_right (by positivity) hb
      _ = _ := by ring
  have hc : ‖(x-1)^2-(1-m)‖=‖1-m‖ := by
    rw [norm_sub_rev]
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow]
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr hm.right.symm)
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by nlinarith only [h1,hh])
  rw [hc,norm_one_close (show ‖x-1‖<1 by linarith),one_mul,sq]
  exact mul_le_mul hb (ha.trans (max_le hb le_rfl)) (norm_nonneg _) (norm_nonneg _)

theorem Stiff.far (hm : Stiff m) (P : Points m) (hp : ¬ Inner m P) : Far (P+P) := by
  cases P with
  | zero => change Far ((0:Points m)+0);rw [zero_add];trivial
  | some x y h =>
    by_cases hy : y=0
    · rw [Affine.Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])]
      trivial
    have hn : y≠(E m).negY x y := by
      rw [neg_y]
      exact fun e=>hy (by linear_combination e/2)
    rw [Affine.Point.add_self_of_Y_ne hn]
    apply hm.edge hy (equation.mp h.1)
    exact or_iff_not_imp_left.mpr (fun hu =>
      le_of_not_gt (fun he => hp ⟨he,lt_of_not_ge hu⟩))

theorem Stiff.far_two (hm : Stiff m) (P : Points m) (hf : Far P) (hp : P+P=0) :
    P=0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy : y=0 := by
      by_contra hne
      have hn : y≠(E m).negY x y := by
        rw [neg_y]
        exact fun he=>hne (by linear_combination he/2)
      rw [Affine.Point.add_self_of_Y_ne hn] at hp
      cases hp
    subst y
    have hr : x=0 ∨ x=1 ∨ x=m := by
      simpa [mul_eq_zero,or_assoc,sub_eq_zero] using (equation.mp h.1).symm
    change 4≤‖x-1‖ at hf
    exfalso
    rcases hr with rfl|rfl|rfl
    · norm_num at hf
    · norm_num at hf
    rw [norm_sub_rev] at hf
    linarith [hm.small]

theorem Stiff.stop (hm : Stiff m) (P:Points m) (hp:(8:ℕ) • P=0) :
    (4:ℕ) • P=0 := by
  rw [show (8:ℕ)=2*(2*2) by decide,mul_smul,mul_smul,two_smul,two_smul,two_smul] at hp
  rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul,two_smul]
  refine hm.far_two _ (hm.far _ ?_) hp
  intro hi
  have hj := hm.next _ ((mem_doubled _).mpr ⟨P,rfl⟩) hi
  have hk := hm.next _ ((mem_doubled _).mpr ⟨P+P,rfl⟩) hj
  rw [hp] at hk
  exact hk

theorem Stiff.bound (hm : Stiff m)
    (n:ℕ) (P:Points m) (hp:(2:ℕ)^n • P=0) : (4:ℕ) • P=0 := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_smul] at hp
    rw [hp,smul_zero]
  | succ n ih =>
    rw [pow_succ,mul_smul] at hp
    have hh := ih _ hp
    rw [←mul_smul,show (4:ℕ)*2=8 by decide] at hh
    exact hm.stop P hh


end ReciprocalSums.CrossDyad
