import ReciprocalSums.DescentConditions.CrossDFrob
import ReciprocalSums.LocalRamification.RamThin

/-! The second outer edge gives exactly the same doubling formula after
Z ↦ U / Z. This keeps both the exponent and the first doubling sharp. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
variable {j n:ℕ}

variable {m x y:C₂}

private theorem escape {a b:C₂} (hm:Sat (U m) 0) (ha:1<‖a‖)
    (hb:b*((1+4*a)*a*(a+4*U m))=(a^2-U m)^2) :
    min 4 (‖a‖^2) ≤ ‖b‖ := by
  have hs : ‖a^2-U m‖=‖a‖^2 := by
    rw [sub_eq_add_neg,norm_dominates,norm_pow]
    rw [norm_neg,norm_pow]
    exact hm.bound.trans_lt (one_lt_pow₀ ha (by decide))
  have he:=congrArg norm hb
  rw [norm_mul,norm_mul,norm_mul,norm_pow,hs] at he
  have hw : ‖a+4*U m‖=‖a‖ :=
    norm_dominates ((Tube.mul_unit nfour.le hm.bound).trans_lt (by linarith))
  rw [hw] at he
  have hpos:0<‖a‖:=by linarith
  have hq:0<‖1+4*a‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg _),zero_mul,zero_mul,mul_zero] at he
    exact (ne_of_gt (by positivity : 0<(‖a‖^2)^2)) he.symm
  have hsmall: min 4 (‖a‖^2)*‖1+4*a‖ ≤ ‖a‖^2 := by
    have hmax : ‖1+4*a‖≤ max 1 (‖a‖^2/4) := by
      apply add_norm_le
      · rw [norm_one];exact le_max_left _ _
      rw [norm_mul,nfour]
      exact (show 1/4*‖a‖≤‖a‖^2/4 by nlinarith).trans (le_max_right _ _)
    apply (mul_le_mul_of_nonneg_left hmax (by positivity : 0≤ min 4 (‖a‖^2))).trans
    rcases max_choice (1:ℝ) (‖a‖^2/4) with h|h
    · rw [h,mul_one]; exact min_le_right _ _
    rw [h]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0≤‖a‖^2/4)).trans
      (by linarith)
  apply le_of_mul_le_mul_right _ (show 0<‖1+4*a‖*‖a‖*‖a‖ by positivity)
  rw [he,←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hpos.le) hpos.le).trans
    (by apply le_of_eq; ring)

private theorem double_bound (s:Depth m j) (P:(E m).Nonsingular x y)
    (hn:y≠(E m).negY x y)
    (he:(‖X x‖/‖U m‖)^(2^n:ℕ)≤1/2 ∨ 2≤‖X x‖^(2^n:ℕ)) :
    ∃a:ℝ, 0<a ∧ 2≤a^(2^n:ℕ) ∧
      min 4 (a^2) ≤ ‖X ((E m).addX x x ((E m).slope x x y y))‖ := by
  have h:=twice_eq P hn
  have hd:(2*Y x y+X x)^2=(1+4*X x)*X x*(X x+4*U m) := by
    linear_combination 4*scale P
  rw [hd] at h
  have hx:X x≠0 := by
    intro hz
    have hu:=norm_pos_iff.mp s.pos
    simp [hz] at h
    exact pow_ne_zero 2 hu h.symm
  rcases he with hlo|hhi
  · have hlo':2≤‖U m/X x‖^(2^n:ℕ) := by
      rw [norm_div,←inv_div,inv_pow]
      exact (le_inv_comm₀ (by norm_num) (by have hh:=s.pos; have hp:=norm_pos_iff.mpr hx; positivity)).mpr
        (by rwa [←one_div])
    have hx':1<‖U m/X x‖ :=
      lt_of_not_ge (fun h' => by
        linarith [pow_le_one₀ (norm_nonneg _) h' (n:=(2:ℕ)^n)])
    refine ⟨_,lt_trans zero_lt_one hx',hlo',escape s.mark hx' ?_⟩
    rw [show (1+4*(U m/X x))*(U m/X x)*(U m/X x+4*U m)=
        ((1+4*X x)*X x*(X x+4*U m))*((U m)^2/(X x)^4) by field_simp <;> ring,
      ←mul_assoc,h]
    field_simp
    <;> ring
  have hx':1<‖X x‖ :=
    lt_of_not_ge (fun h' => by
      linarith [pow_le_one₀ (norm_nonneg _) h' (n:=(2:ℕ)^n)])
  exact ⟨‖X x‖,norm_pos_iff.mpr hx,hhi,escape s.mark hx' h⟩

theorem node_ram_ball (s:Depth m j) (P:(E m).Nonsingular x y)
    (he:(‖X x‖/‖U m‖)^(2^n:ℕ)≤1/2 ∨ 2≤‖X x‖^(2^n:ℕ)) :
    Tube.ball (1/2) ((2:ℕ)^(n+2) • (.some x y P:Points m)) := by
  induction n generalizing x y with
  | zero =>
    rw [show (2:ℕ)^(0+2)=2*2 by decide,mul_smul,two_smul,two_smul]
    apply Tube.shrink (node_sample_bound s.mark) le_rfl
    by_cases hn:y=(E m).negY x y
    · rw [Affine.Point.add_self_of_Y_eq hn]
      exact Tube.zero_in (by norm_num)
    rw [Affine.Point.add_self_of_Y_ne hn]
    apply node_large_in s.mark
    obtain ⟨a,ha,ht,hb⟩:=double_bound s P hn he
    rw [pow_zero,pow_one] at ht
    exact (le_min le_rfl (by nlinarith)).trans hb
  | succ n ih =>
    rw [show (2:ℕ)^(n.succ+2)=2^(n+2)*2 from pow_succ _ _,mul_smul,two_smul]
    by_cases hn:y=(E m).negY x y
    · rw [Affine.Point.add_self_of_Y_eq hn,smul_zero]
      exact Tube.zero_in (by norm_num)
    rw [Affine.Point.add_self_of_Y_ne hn]
    apply ih _
    right
    obtain ⟨a,ha,ht,hb⟩:=double_bound s P hn he
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb _)
    rcases min_choice (4:ℝ) (a^2) with h|h
    · rw [h]
      exact (show (2:ℝ)≤4 by norm_num).trans
        (le_self_pow₀ (by norm_num) (by positivity))
    rw [h,←pow_mul,←pow_succ']
    exact ht

end ReciprocalSums.CrossDyad.Node
