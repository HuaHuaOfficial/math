import ReciprocalSums.DescentConditions.CrossDFrame
import ReciprocalSums.ModularForms.CrossHCalibrate
import ReciprocalSums.LocalRamification.RamLog

/-! A local change of Weierstrass coordinates over Q₂, not a rational
untwisting. The two signed limits determine exactly the chosen logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire Tube Tube.WireLog
open ReciprocalSums.Frobenius (AA)
open Filter WeierstrassCurve
open scoped Classical Topology

namespace Stream
local notation "K₂" => ℂ_[2]
variable {α β δ:ℚ} {ρ:AA→+*K₂} {V:Type} {s:Grid V}
    {G:Geom α β→+K₂} {Y:V→Geom α β}

def near (pk:Packet α β) (ρ:AA→+*K₂) (P:Geom α β) :
    ReciprocalSums.EllipticCurves.Points ((β:K₂)/(α:K₂)) :=
  (Ray.slopes (β:K₂) pk.disk.complex
    (Rat.cast_ne_zero.mpr pk.disk.nz)).symm (actualPlace ρ α β P)

theorem near_ratio (pk:Packet α β) (ρ:AA→+*K₂) (P:Geom α β) :
    ratio (near pk ρ P) = incl (Disk.root α)*actualRatio (actualPlace ρ α β P) := by
  unfold near
  rw [Ray.slopes_ratio pk.disk.complex (Rat.cast_ne_zero.mpr pk.disk.nz),
    AddEquiv.apply_symm_apply]

theorem near_bound (pk:Packet α β) : ‖1-(β:K₂)/(α:K₂)‖≤1/4 := by
  rw [←Rat.cast_div]
  exact pk.cbound

theorem near_row (s:Grid V) (a:ℤ_[2]) : (fun _:V=>incl a)∈s.row := by
  have hi:Continuous incl:=by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub,incl_norm]
  have hc:IsClosed (s.row:Set (V→K₂)) := (intPoly.map (draw s.clock s.arg)).isClosed_topologicalClosure
  let F:=fun t:ℤ_[2]=>fun _:V=>incl t
  have hf:Continuous F:=continuous_pi fun _=>hi
  have hh:F a∈s.row:=by
    refine PadicInt.denseRange_natCast.induction_on a (hc.preimage hf) ?_
    intro n
    change (fun _:V=>incl n)∈s.row
    simp only [map_natCast]
    exact natCast_mem s.row n
  exact hh

theorem near_tag (pk:Packet α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (htag:(fun v=>Triad.tag ρ (δ:K₂) (Y v))∈s.row) :
    (fun v=>ratio (near pk ρ (Y v)))∈s.row ∧
    (fun v=>ratio (near pk ρ (Y v))/(incl (Disk.root α)*(δ:K₂)))∈s.row := by
  have hu:=pk.disk.cnz
  have hd':(δ:K₂)≠0:=Rat.cast_ne_zero.mpr hd
  constructor
  · convert s.row.mul_mem (near_row s (Disk.root α))
      (s.row.mul_mem htag (ring_constant s δ hδ)) using 1
    funext v
    change ratio (near pk ρ (Y v)) =
      incl (Disk.root α)*(actualRatio (actualPlace ρ α β (Y v))/(δ:K₂)*(δ:K₂))
    rw [near_ratio,div_mul_cancel₀ _ hd']
  convert htag using 1
  funext v
  rw [near_ratio,mul_div_mul_left _ _ hu] <;> rfl

private theorem neg_abs {m:K₂} (P:ReciprocalSums.EllipticCurves.Points m) :
    ‖ratio (-P)‖ = ‖ratio P‖ := by
  cases P with
  | zero => rw [show (Affine.Point.zero:ReciprocalSums.EllipticCurves.Points m)=0 from rfl,neg_zero]
  | some x y h =>
    rw [Affine.Point.neg_some,ratio,ratio,ReciprocalSums.EllipticCurves.neg_y,norm_div,norm_div,norm_neg y]

theorem near_log (pk:Packet α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (hc:Ray.Calibrated ρ δ G)
    (htag:(fun v=>Triad.tag ρ (δ:K₂) (Y v))∈s.row)
    (h:∀v,Thin (near pk ρ (Y v))) (ha:(fun v=>dist1 (near pk ρ (Y v)))∈s.row) :
    (fun v=>G (Y v))∈s.row := by
  let u:=incl (Disk.root α)
  have hu:u≠0:=pk.disk.cnz
  have hd':(δ:K₂)≠0:=Rat.cast_ne_zero.mpr hd
  have hd₀:=near_bound pk
  have hD:(fun _:V=>1-(β:K₂)/(α:K₂))∈s.row := by
    simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_div] using
      ring_constant s (1-β/α) (by rw [Rat.cast_sub,Rat.cast_one];exact pk.norm_m.trans (by norm_num))
  obtain ⟨ht,hv⟩:=near_tag pk hd hδ htag
  apply logarithm hd₀ hD h ha ht (u*(δ:K₂)) hv
  intro v
  let Q:=near pk ρ (Y v)
  obtain ⟨L,hL⟩:=Tube.paired_log hd₀
  have hq:‖ratio Q‖≤1:=((h v).bounds hd₀).2
  have hp:=(hL Q hq).1
  have hn:=(hL (-Q) ((neg_abs Q).trans_le hq)).1
  have hp':=(hp.sub hn).div_const (2*u) |>.div_const (2*(δ:K₂))
  have H:=(hc (Y v) (packet_bound s.small htag v)).1
  have hx: (L (Q+Q) - L (-Q + -Q))/(2*u)/(2*(δ:K₂))=G (Y v) := by
    refine tendsto_nhds_unique ?_ H
    refine hp'.congr' (Eventually.of_forall fun k=>?_)
    exact (Ray.rational_step (δ:=δ) pk.disk.complex
      (Rat.cast_ne_zero.mpr pk.disk.nz) ρ k (Y v)).symm
  have he : L (Q+Q)/(2*(u*(δ:K₂)))=G (Y v) := by
    rw [←hx,map_add,map_add,map_neg]
    field_simp <;> ring
  rw [←he]
  exact hp.div_const _

end Stream
end ReciprocalSums.CrossPrime.Triad
