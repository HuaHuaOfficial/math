import ReciprocalSums.DescentConditions.CrossDEdge
import Mathlib.Data.Fintype.Pigeonhole

/-! A finite orbit argument on the genuine multiplicative annulus.
No density, uniformization, or reduction type theorem enters. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver FiveTermTwo WeierstrassCurve
open ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
local notation "F" => ℚ_[2]
variable {m x y : F}

private theorem small_sum {a b:F} (ha:‖a‖<1) (hb:‖b‖<1) : ‖a+b‖<1 :=
  (Padic.nonarchimedean _ _).trans_lt (max_lt ha hb)

private theorem closer {a b:F} (he:‖a‖=‖b‖) : ‖a-b‖ ≤ ‖b‖/2 := by
  by_cases hb : b=0
  · rw [hb,norm_zero] at he
    rw [norm_eq_zero.mp he,hb]; norm_num
  have hp := norm_pos_iff.mpr hb
  have ht := norm_le_half (unit_sub_one
    (show ‖a/b‖=1 by rw [norm_div,he,div_self hp.ne']))
  rw [show a/b-1=(a-b)/b by field_simp,norm_div,div_le_iff₀ hp] at ht
  linarith

private theorem unequal {a b:F} (hb:b≠0) (he:‖a‖=‖b‖) : ‖a-b‖ ≠ ‖a+b‖ := by
  intro h
  have h₁ := closer he
  have h₂ := closer h
  rw [show (a-b)-(a+b)=-(2*b) by ring,norm_neg,norm_mul,norm_two] at h₂
  linarith [norm_pos_iff.mpr hb]

private theorem chord {u v:F} {h:(E m).Nonsingular x y} {h':(E m).Nonsingular u v}
    (hx : x ≠ u) (hm : ‖1-m‖<1) (hX : ‖x-1‖<1) (hU : ‖u-1‖<1)
    (ht : Inner m ((.some x y h : Points m) + (.some u v h' : Points m))) :
    ‖y-v‖=‖x-u‖ := by
  rw [Affine.Point.add_of_X_ne hx] at ht
  let k := (E m).slope x u y v
  have hi : ‖(E m).addX x u k - 1‖ < 1 := ht.2
  have ha := small_sum (small_sum hi hX) (small_sum hU hm)
  rw [show ((E m).addX x u k - 1 + (x-1)) + (u-1 + (1-m)) = k^2-1 by
      simp only [Affine.addX,E]; ring] at ha
  have hb := norm_one_close ha
  rw [norm_pow] at hb
  have hk : ‖k‖=1 := by nlinarith [norm_nonneg k]
  unfold k at hk
  rw [Affine.slope_of_X_ne hx,norm_div,div_eq_iff (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr hx)),one_mul] at hk
  exact hk

def deep (m : F) : Points m → ℤ
  | .zero => 0
  | .some x _ _ => (x-1).valuation

theorem Stiff.depth (hm : Stiff m) (P : Points m) (hi : Inner m P) :
    deep m P ∈ Set.Icc 0 (1-m).valuation := by
  cases P with
  | zero => exact False.elim hi
  | some x y h =>
    change ‖1-m‖ < ‖x-1‖ ∧ ‖x-1‖ < 1 at hi
    have hp := lt_of_le_of_lt (norm_nonneg _) hi.1
    have hv := hi.1
    rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hm.right.symm),
      Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp hp),
      zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<↑(2:ℕ)),neg_lt_neg_iff] at hv
    exact ⟨(Padic.norm_le_one_iff_val_nonneg _).mp hi.2.le,hv.le⟩

theorem Stiff.collide (hm : Stiff m) (P Q : Points m)
    (hp : Inner m P) (hq : Inner m Q) (he : deep m P=deep m Q)
    (ha : Inner m (P+Q)) (hb : Inner m (P-Q)) : False := by
  cases P with
  | zero => exact hp
  | some x y h =>
    cases Q with
    | zero => exact hq
    | some u v h' =>
      obtain ⟨_,_,hy,_⟩ := inside h hp
      obtain ⟨_,_,hv,hv'⟩ := inside h' hq
      change ‖1-m‖ < ‖x-1‖ ∧ ‖x-1‖ < 1 at hp
      change ‖1-m‖ < ‖u-1‖ ∧ ‖u-1‖ < 1 at hq
      by_cases hx : x=u
      · subst u
        have heq := (equation.mp h.1).trans (equation.mp h'.1).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hh|hh
        · subst v
          rw [sub_self] at hb
          exact hb
        rw [Affine.Point.add_of_Y_eq rfl (by rw [neg_y];exact hh)] at ha
        exact ha
      have hh : ‖y‖ = ‖v‖ := by
        change (x-1).valuation=(u-1).valuation at he
        have hx₁ := norm_pos_iff.mp ((norm_nonneg _).trans_lt hp.1)
        have hu₁ := norm_pos_iff.mp ((norm_nonneg _).trans_lt hq.1)
        rw [hy,hv,Padic.norm_eq_zpow_neg_valuation hx₁,
          Padic.norm_eq_zpow_neg_valuation hu₁,he]
      have hs := hp.1.trans hp.2
      rw [sub_eq_add_neg,Affine.Point.neg_some] at hb
      have h₁ := chord hx hs hp.2 hq.2 ha
      have h₂ := chord hx hs hp.2 hq.2 hb
      rw [neg_y,sub_neg_eq_add] at h₂
      exact unequal hv' hh (h₁.trans h₂.symm)

theorem Stiff.far_odd (hm : Stiff m) (P : Points m) :
    ∃ k : ℕ, Odd k ∧ Far ((4:ℕ) • (k • P)) := by
  by_contra h0
  have hi (k:ℕ) (hk:Odd k) (i:ℕ) :
      Inner m ((2:ℕ)^(i+1) • (k • P)) := by
    induction i with
    | zero =>
      by_contra he
      apply h0
      refine ⟨k,hk,?_⟩
      rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul]
      rw [pow_one] at he
      exact hm.far _ he
    | succ i ih =>
      have hd : (2:ℕ)^(i+1) • (k • P) ∈ doubled m := by
        rw [pow_succ',mul_smul,two_smul]
        exact (mem_doubled _).mpr ⟨_,rfl⟩
      rw [pow_succ' 2 (i+1), mul_smul,two_smul]
      exact hm.next _ hd ih
  let Z (i:ℕ) := (2:ℕ)^(i+1) • P
  have hz (i:ℕ) : Inner m (Z i) := by
    simpa only [one_smul] using hi 1 odd_one i
  let H (i:ℕ) : Set.Icc (0:ℤ) (1-m).valuation := ⟨_,hm.depth _ (hz i)⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite H
  have hpair : ∃ i j : ℕ, i < j ∧ H j = H i := by
    rcases hij.lt_or_gt with h|h
    · exact ⟨i,j,h,he.symm⟩
    exact ⟨j,i,h,he⟩
  obtain ⟨i,j,hij,he⟩ := hpair
  let d := (2:ℕ)^(j-i)
  have hd : 0 < d := by unfold d; positivity
  have hde : Even d := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i≠0 by omega)
    unfold d
    rw [hk,pow_succ,mul_two]
    exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := hde
  have hp : Odd (d+1) := ⟨k,by omega⟩
  have hn : Odd (d-1) := ⟨k-1,by omega⟩
  have hD : Z j = d • Z i := by
    unfold Z d
    rw [←mul_smul,←pow_add,show j-i+(i+1)=j+1 by omega]
  apply hm.collide _ _ (hz j) (hz i) (congrArg Subtype.val he)
  · rw [hD,←succ_nsmul,show (d+1) • Z i=(2:ℕ)^(i+1) • ((d+1) • P) from smul_comm _ _ _]
    exact hi _ hp i
  have heq : d • Z i-Z i=(d-1) • Z i := by
    rw [sub_eq_iff_eq_add,←succ_nsmul,Nat.sub_add_cancel hd]
  rw [hD,heq,show (d-1) • Z i=(2:ℕ)^(i+1) • ((d-1) • P) from smul_comm _ _ _]
  exact hi _ hn i

end ReciprocalSums.CrossDyad
