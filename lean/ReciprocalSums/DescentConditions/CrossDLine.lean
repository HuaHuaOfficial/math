import ReciprocalSums.DescentConditions.CrossDLow
import ReciprocalSums.DescentConditions.CrossDLog

/-! Exact point-line comparison, retaining j+3 without a uniform
odd multiplier. Pull is mod 2, so the possible odd annihilator disappears. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer AddCommGroup AddSubgroup Module Filter
open ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical ReciprocalSums.DescentCohomology.LocalTwo TensorProduct Topology
set_option autoImplicit false
set_option maxHeartbeats 610000
local notation "F" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:F} {L:Points m →+ F}


private theorem log_four (L:Points m→+F) (P:Points m) (h:(4:ℕ) • P=0) :
    L P=0 := by
  have he := congrArg L h
  rw [map_nsmul,map_zero,nsmul_eq_mul,Nat.cast_ofNat] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem Matches.live (hm:m≠0) (hl:m≠1) (h₀:Stiff m) (hL:Matches L)
    {P:Points m} (hp:pull hm hl P≠0) : L P≠0 := by
  intro h
  obtain ⟨k,⟨j,hj⟩,hk⟩ := (hL.norm h₀ P).2 h
  apply hp
  rw [←AddMonoidHom.mem_ker,h₀.kernel hm hl]
  refine AddSubgroup.mem_sup.mpr ⟨k • P,hk,_,⟨-(j • P),rfl⟩,?_⟩
  rw [show k=2*j+1 by omega,add_smul,one_smul,mul_smul,
    show byTwo (Points m) (-(j • P))=(2:ℕ) • (-(j • P)) from rfl,smul_neg]
  abel

theorem Matches.linear (hm:m≠0) (hl:m≠1) (h₀:Stiff m)
    (hL:Matches L) {P Q:Points m} {a:O} (he:linePoint hm hl Q=a • linePoint hm hl P) :
    L Q=(a:F)*L P := by
  have bound (n:ℕ) : ‖L Q-(a:F)*L P‖≤(1/2:ℝ)^n*2 := by
    let z := dyadicModuleEquiv (denominator n)
    have hz : (2:ℕ)^n • z=0 := by
      rw [show z=dyadicModuleEquiv (denominator n) from rfl,←map_nsmul,denominator_killed,map_zero]
    have hz' : (2:ℕ)^n • linePoint hm hl P z=0 := by rw [←map_nsmul,hz,map_zero]
    have hx : linePoint hm hl (Q-a.appr n • P) z=0 := by
      rw [map_sub,map_nsmul,he]
      change a • linePoint hm hl P z-a.appr n • linePoint hm hl P z=0
      rw [smul_at a hz',sub_self]
    obtain ⟨T,hT⟩ := (h₀.term (line_term hm hl (Q-a.appr n • P) n)).mp hx
    have ht := log_four L _ hT
    rw [map_sub,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] at ht
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (a.appr_spec n)
    have he' := congrArg (fun w:O=>(w:F)) hb
    rw [PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_mul,PadicInt.coe_pow,
      PadicInt.coe_natCast,Nat.cast_ofNat] at he'
    have ha : L Q-(a:F)*L P=(2:F)^n*(L T+ -((b:F)*L P)) := by
      linear_combination ht - L P*he'
    rw [ha,norm_mul,norm_pow,FiveTermTwo.norm_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Padic.nonarchimedean _ _).trans (max_le (hL.norm h₀ T).1 ?_)
    rw [norm_neg,norm_mul,PadicInt.norm_coe]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one b)).trans
      (hL.norm h₀ P).1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hlim : Tendsto (fun n:ℕ=>(1/2:ℝ)^n*2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num)).mul_const 2
  exact ge_of_tendsto hlim (Eventually.of_forall bound)

theorem log_bridge (hm:m≠0) (hl:m≠1) (h₀:Stiff m) (hL:Matches L) :
    ∃ j:RationalTate F (image m) ≃ₗ[F] F,
       ∀ P:Points m, j ((1:F) ⊗ₜ[O] linePoint hm hl P)=L P := by
  obtain ⟨P,hp⟩ := Stiff.exists_odd hm hl h₀
  have hlp : L P ≠ 0 := Matches.live hm hl h₀ hL hp
  obtain ⟨e,he⟩ := Stiff.line_integral hm hl h₀ hp
  let j : RationalTate F (image m) ≃ₗ[F] F := (e.baseChange O F _ _).trans
    (TensorProduct.AlgebraTensorModule.rid O F F)
  refine ⟨j.trans (LinearEquiv.smulOfNeZero F F (L P) hlp),fun Q=>?_⟩
  let a := e (linePoint hm hl Q)
  have ha : linePoint hm hl Q=a • linePoint hm hl P := by
    apply e.injective
    rw [map_smul,he,smul_eq_mul,mul_one]
  have ha' : j ((1:F) ⊗ₜ[O] linePoint hm hl Q)=(a:F) := by
    change a • (1:F)=(a:F)
    rw [Algebra.smul_def,mul_one]
    rfl
  change L P * j ((1:F) ⊗ₜ[O] linePoint hm hl Q)=L Q
  rw [ha',mul_comm]
  exact (hL.linear hm hl h₀ ha).symm

variable (hm:m≠0) (hl:m≠1)

lemma log_multiple (h₀:Stiff m) (hL:Matches L)
    {U V:Points m} (a:O) (h:L V=(a:F)*L U) :
    linePoint hm hl V=a • linePoint hm hl U:=by
  obtain ⟨S,hs⟩:=Stiff.exists_odd hm hl h₀
  have hn : L S ≠ 0 := Matches.live hm hl h₀ hL hs
  obtain ⟨e,he⟩:=Stiff.line_integral hm hl h₀ hs
  have hu (R:Points m) : L R=(e (linePoint hm hl R):F)*L S:=by
    apply hL.linear hm hl h₀
    apply e.injective
    rw [map_smul,he,smul_eq_mul,mul_one]
  apply e.injective
  rw [map_smul,smul_eq_mul]
  apply Subtype.ext
  change (e (linePoint hm hl V):F)=((a*e (linePoint hm hl U):O):F)
  apply mul_right_cancel₀ hn
  rw [PadicInt.coe_mul,mul_assoc,←hu,←hu,h]

lemma line_saturation (h₀:Stiff m) {U V:Points m} {a:O}
    (he:linePoint hm hl V=a • linePoint hm hl U) (n:ℕ) :
    ∃ T:Points m,(4:ℕ) • V=(4*a.appr n:ℕ) • U+((2:ℕ)^n) • T:=by
  let z:=dyadicModuleEquiv (denominator n)
  have hz:(2:ℕ)^n • z=0:=by
    rw [show z=dyadicModuleEquiv (denominator n) from rfl,←map_nsmul,denominator_killed,map_zero]
  have hz':(2:ℕ)^n • linePoint hm hl U z=0:=by rw [←map_nsmul,hz,map_zero]
  have hx:linePoint hm hl (V-a.appr n • U) z=0:=by
    rw [map_sub,map_nsmul,he]
    change a • linePoint hm hl U z-a.appr n • linePoint hm hl U z=0
    rw [smul_at a hz',sub_self]
  obtain ⟨T,hT⟩:=(h₀.term (line_term hm hl (V-a.appr n • U) n)).mp hx
  refine ⟨(4:ℕ) • T,?_⟩
  rw [smul_sub,smul_sub,smul_comm (4:ℕ) ((2:ℕ)^n)] at hT
  rw [mul_smul]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hT) |>.trans (add_comm _ _)

include hm hl in
theorem index_bound (h₀:Stiff m) (hL:Matches L)
    {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖) (V:Points m) (n:ℕ) :
    ∃ (k:ℕ) (T:Points m), ((2:ℕ)^(j+3)) • V=k • U+((2:ℕ)^n) • T:=by
  have hp:0<‖L U‖:=lt_of_lt_of_le (by positivity) hj
  have hn:L U≠0:=norm_pos_iff.mp hp
  let W:=((2:ℕ)^(j+1)) • V
  have hw:‖L W/L U‖≤1:=by
    rw [norm_div,div_le_one hp]
    unfold W
    rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,FiveTermTwo.norm_two]
    refine le_trans (mul_le_mul_of_nonneg_left (hL.norm h₀ V).1 (by positivity)) ?_
    rw [pow_succ]
    linarith
  let a:O:=⟨L W/L U,hw⟩
  have ha:L W=(a:F)*L U:=(div_mul_cancel₀ _ hn).symm
  obtain ⟨T,hT⟩:=line_saturation hm hl h₀ (log_multiple hm hl h₀ hL a ha) n
  refine ⟨4*a.appr n,T,?_⟩
  rw [show (2:ℕ)^(j+3)=4*2^(j+1) by rw [show j+3=2+(j+1) by omega,pow_add];rfl,
    mul_smul]
  exact hT

end ReciprocalSums.CrossDyad
