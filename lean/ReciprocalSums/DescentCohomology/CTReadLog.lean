import ReciprocalSums.DescentCohomology.CTFourLog
import ReciprocalSums.DescentCohomology.CTLocalTate
import ReciprocalSums.Descent.SplitPrimes.Log

/-!
# Agreement with the actual calibrated reader, including untubed points

The input reader is exactly the one in Ray.Calibrated. Its action outside
the disk is not assumed continuous. For a rational point, multiply it by
a power of two which puts both of its realizations in the common tube;
there the two sequences are termwise the same. Cancel the point multiplier
only after taking the limits in characteristic zero.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer Filter CM.AxisPair.Ray ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "F" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {d ε δ:ℚ} {K:ℕ} {ρ:AA→+*C} {G:Geom d→+C}

def embedC (ρ:AA→+*C) (d:ℚ) : Points d →+ Points (d:C) :=
  (Tube.placePoint ρ d).comp (extendPoint d)

def viaC (d:ℚ) : Points d →+ Points (j₂ (d:F)) := (liftC _).comp (atTwo d)

theorem same_coords (ρ:AA→+*C) (P:Points d) :
    Tube.ratio (embedC ρ d P)=Tube.ratio (viaC d P) ∧
    Tube.spot (embedC ρ d P)=Tube.spot (viaC d P) := by
  cases P with
  | zero => exact ⟨rfl,rfl⟩
  | some x y h =>
    change (-ρ (ι ℚ x)/ρ (ι ℚ y)= -j₂ (x:F)/j₂ (y:F)) ∧
      -(ρ (ι ℚ x)-1)/(ρ (ι ℚ y)-(ρ (ι ℚ x)-1)) =
        -(j₂ (x:F)-1)/(j₂ (y:F)-(j₂ (x:F)-1))
    simp [ReciprocalSums.Selmer.ι]

theorem same_sequence (ρ:AA→+*C) (P:Points d) :
    (fun k:ℕ=>ρ (fraction k δ (base d P))) =
    fun k:ℕ=>Tube.sectionAt (viaC d P+viaC d P) k/(2*(δ:C)) := by
  funext k
  rw [rational_step]
  change Tube.sectionAt (embedC ρ d P+embedC ρ d P) k/(2*(δ:C))=_
  rw [←map_add,←map_add,Tube.sectionAt,Tube.sectionAt,←map_nsmul,←map_nsmul,
    (same_coords ρ _).2]

theorem in_common (s:Sample K ε d) (P:Points d) (hd:δ≠0) (ρ:AA→+*C) :
    ∃ n:ℕ,n≠0 ∧ ‖Tube.tag ρ (δ:C) (base d (n • P))‖≤1 ∧
      Tube.ball 1 (viaC d (n • P)+viaC d (n • P)) := by
  obtain ⟨hm,hl,h4⟩ := data s
  have hc : ‖1-j₂ (d:F)‖ ≤ 1/4 := by rw [map_ratCast];exact Tube.sample_bound s
  have hp : Tube.ball 1 (viaC d ((4:ℕ) • P)) := by
    obtain ⟨⟨h,h'⟩,_⟩ := far_small h4 (four_far hm hl h4 (atTwo d P))
    change Tube.ball 1 (liftC (d:F) (atTwo d ((4:ℕ) • P)))
    rw [map_nsmul]
    exact ⟨h,h'.trans (by norm_num)⟩
  have hδ := norm_pos_iff.mpr (show (δ:C)≠0 by exact_mod_cast hd)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)).eventually (gt_mem_nhds hδ)).exists
  change (1/2:ℝ)^k<‖(δ:C)‖ at hk
  let n := (2:ℕ)^k*4
  have hQ : Tube.ball ((1/2:ℝ)^k) (viaC d (n • P)) := by
    dsimp only [n]
    rw [mul_smul,map_nsmul]
    exact Tube.at_level hc hp k
  have hsmall : (1/2:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hadd := Tube.shrink hc hsmall hQ
  refine ⟨n,by dsimp only [n];positivity,?_,⟨hadd.1,hadd.2.trans (by linarith)⟩⟩
  change ‖Tube.ratio (embedC ρ d (n • P))/(δ:C)‖≤1
  rw [norm_div,div_le_iff₀ hδ,one_mul,(same_coords ρ _).1,
    ←(Tube.relative_step hc (viaC d (n • P)) ⟨hQ.1,hQ.2.trans hsmall⟩).1,norm_div,
    CM.Tate.two_norm,div_le_iff₀ (by norm_num)]
  exact hadd.2.trans (by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_right hk.le (by norm_num))

theorem same_reader (s:Sample K ε d) (hd:δ≠0)
    {L:Points (d:F)→+F} (hL:IsQLog L) (hG:Calibrated ρ δ G) (P:Points d) :
    (δ:C)*G (base d P)=j₂ (L (atTwo d P)) := by
  obtain ⟨hm,hl,h4⟩ := data s
  obtain ⟨L',hL',hlift⟩ := qlog hm hl h4
  have he (Q:Points (d:F)) : L' Q=L Q :=
    mul_left_cancel₀ (by norm_num : (4:F)≠0)
      (tendsto_nhds_unique (hL' Q).1 (hL Q).1)
  have hc : ‖1-j₂ (d:F)‖≤1/4 := by rw [map_ratCast];exact Tube.sample_bound s
  obtain ⟨A,hA⟩ := Tube.extend hc
  obtain ⟨n,hn,ht,hb⟩ := in_common s P hd ρ
  have h := (hG _ ht).1
  rw [same_sequence] at h
  have hx := tendsto_nhds_unique h ((hA _ hb).1.div_const (2*(δ:C)))
  have hδ : (δ:C)≠0 := Rat.cast_ne_zero.mpr hd
  rw [map_add] at hx
  have hB : (δ:C)*G (base d (n • P))=j₂ (L (atTwo d (n • P))) := by
    rw [hx,←he,hlift A (fun _ hi=>(hA _ hi).1)]
    change (δ:C)*((A (viaC d (n • P))+A (viaC d (n • P)))/(2*(δ:C)))=A (viaC d (n • P))
    field_simp
    <;> ring
  change (δ:C)*G (extendPoint d (n • P))=j₂ (L (atTwo d (n • P))) at hB
  rw [map_nsmul,map_nsmul,map_nsmul,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
    mul_left_comm (δ:C)] at hB
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:C)≠0) hB

end ReciprocalSums.DescentCohomology.LocalTwo
end
