import ReciprocalSums.DescentConditions.CrossDGlide
import ReciprocalSums.ModularForms.CrossHCalibrate

/-! The logarithmic comparison is only required on the actual formal
neighbourhood.  The following argument uses no continuity off that ball. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Ω)
open ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {α β:ℚ}

open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology
namespace Disk
variable {ρ:AA→+*C} {δ:ℚ} {G:Geom α β→+C}
variable {Z:Points (α:C) (β:C)→+C}
variable {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C}

private theorem tagged {m:C} (hm:‖1-m‖≤1/4) {u:C}
    (hu:u≠0) (ha:u^2=(α:C)) (hb:(α:C)*m=(β:C))
    (hd:δ≠0) (hG:Ray.Calibrated (α:=α) (β:=β) ρ δ G)
    {f:ReciprocalSums.EllipticCurves.Points m→+C}
    (hL:∀P,Tube.ball 1 P → Tendsto (Tube.sectionAt P) atTop (𝓝 (f P)))
    (P:Geom α β) {R:ReciprocalSums.EllipticCurves.Points m} (hR:turn hu ha hb R=actualPlace ρ α β P)
    (hball:Tube.ball 1 R) : u*(δ:C)*G P=f R := by
  have ha₀:(α:C)≠0 := by rw [←ha];exact pow_ne_zero 2 hu
  have hrat : m=(β:C)/(α:C) := by rw [←hb,mul_div_cancel_left₀ _ ha₀]
  subst m
  let E:=Ray.slopes (β:C) ha ha₀
  have he : E R=actualPlace ρ α β P := hR
  have hδ:(δ:C)≠0:=Rat.cast_ne_zero.mpr hd
  have hp:=norm_pos_iff.mpr (mul_ne_zero hu hδ)
  obtain ⟨i,hi⟩:=((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num:(0:ℝ)≤1/2) (by norm_num)).eventually (gt_mem_nhds hp)).exists
  change (1/2:ℝ)^i<‖u*(δ:C)‖ at hi
  let Q:=(2:ℕ)^i • P
  let S:=(2:ℕ)^i • R
  have hq : E S=actualPlace ρ α β Q := by
    unfold S Q
    rw [map_nsmul,map_nsmul,he]
  have hs := Tube.at_level hm hball i
  have hi₁:(1/2:ℝ)^i≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs₁ : Tube.ball 1 S := ⟨hs.1,hs.2.trans hi₁⟩
  have hadd:=Tube.shrink hm hi₁ hs
  have ht : ‖tag ρ (δ:C) Q‖≤1 := by
    have he' : Tube.ratio S=u*actualRatio (actualPlace ρ α β Q) := by
      rw [←hq]
      exact Ray.slopes_ratio ha ha₀ S
    rw [tag,show actualRatio (actualPlace ρ α β Q)/(δ:C)=Tube.ratio S/(u*(δ:C))
      by rw [he'];field_simp]
    rw [norm_div,div_le_iff₀ hp,one_mul,←(Tube.relative_step hm S hs₁).1,
      norm_div,CM.Tate.two_norm,div_le_iff₀ (by norm_num)]
    exact hadd.2.trans (by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_right hi.le (by norm_num))
  have h₁ := hL (S+S) ⟨hadd.1,hadd.2.trans (by linarith)⟩
  have h₂ := hL (-S + -S) (by
    rw [show -S + -S = -(S+S) by abel]
    exact Tube.neg le_rfl ⟨hadd.1,hadd.2.trans (by linarith)⟩)
  have hw : Tendsto (fun j:ℕ=>ρ (Ray.fraction j δ Q)) atTop
      (𝓝 ((f (S+S)-f (-S + -S))/(2*u)/(2*(δ:C)))) := by
    refine (((h₁.sub h₂).div_const (2*u)).div_const (2*(δ:C))).congr'
      (Eventually.of_forall fun j=>?_)
    have hh := Ray.rational_step (δ:=δ) ha ha₀ ρ j Q
    have hi' : (Ray.slopes (β:C) ha ha₀).symm (actualPlace ρ α β Q)=S := by
      rw [←hq];exact E.symm_apply_apply S
    dsimp only at hh
    rw [hi'] at hh
    exact hh.symm
  have hfinal:=tendsto_nhds_unique (hG Q ht).1 hw
  have heq:u*(δ:C)*G Q=f S:=by
    rw [hfinal,map_add,map_add,map_neg]
    field_simp
    <;> ring
  unfold Q S at heq
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm] at heq
  exact mul_left_cancel₀ (by norm_cast;positivity) heq

theorem on_branch (M:Packet α β) (d:Key α) {a:Γ ℚ}
    (hd:δ≠0) (hG:Ray.Calibrated (α:=α) (β:=β) (emb a) δ G)
    (hL:ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) L)
    (P:Geom α β)
    (hp:Tube.ball 1 (local_view (β/α) (back β d a P))) :
    CM.Tate.incl (root α)*(δ:C)*G P=L (local_view (β/α) (back β d a P)) :=
  tagged M.cbound d.cnz d.complex (ratio d β) hd hG (f:=L)
    (fun _ h=>(hL _ h).1) P (back_view d a P) hp

end Disk
end ReciprocalSums.CrossPrime.Triad
end
