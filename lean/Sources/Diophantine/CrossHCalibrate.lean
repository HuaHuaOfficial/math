import DotsCrossHSlope
import ReceiverSplitGauss

/-! Compatibility of the actual rational truncations and the actual
additive logarithm, including its normalization under either square root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsLift.CrossPrime.Triad.Ray
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM.Tate
open CM.AxisPair.Ray (cross unit_sum)
open WeierstrassCurve Filter IsUltrametricDist
open AstraSelmer (ι Quad Cuts)
open G5.AstraFrob (AA)
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
variable {α β δ:ℚ} {ρ:AA→+*K₂} {u:K₂}

def Calibrated (ρ:AA→+*K₂) (δ:ℚ) (G:Geom α β→+K₂) : Prop :=
  ∀ P:Geom α β, ‖tag ρ (δ:K₂) P‖≤1 →
    Tendsto (fun k:ℕ=>ρ (fraction k δ P)) atTop (𝓝 (G P)) ∧
    ‖G P - tag ρ (δ:K₂) P‖≤1/2

private theorem neg_ratio {m:K₂} (P:DotsCurve.Points m) :
    ‖Tube.ratio (-P)‖ = ‖Tube.ratio P‖ := by
  cases P with
  | zero => rw [show (Affine.Point.zero:DotsCurve.Points m)=0 from rfl,neg_zero]
  | some x y h =>
    rw [Affine.Point.neg_some,Tube.ratio,Tube.ratio,DotsCurve.neg_y,norm_div,
      norm_div,norm_neg y]

theorem calibrated_with (hu:u^2=(α:K₂)) (ha:(α:K₂)≠0) (hn:‖(α:K₂)‖≤1)
    (ρ:AA→+*K₂) (hd:δ≠0) (hd₁:‖(δ:K₂)‖≤1)
    (L:DotsCurve.Points ((β:K₂)/(α:K₂)) →+ K₂)
    (hL:∀ Q, ‖Tube.ratio Q‖≤1 →
      Tendsto (Tube.sectionAt (Q+Q)) atTop (𝓝 (L (Q+Q))) ∧
      ‖L Q-Tube.ratio Q‖ ≤ ‖Tube.ratio Q‖/2) :
    ∃ G:Geom α β→+K₂, Calibrated ρ δ G ∧
      ∀P, u*(δ:K₂)*G P=L ((slopes (β:K₂) hu ha).symm (actualPlace ρ α β P)) := by
  have hu₀ : u≠0 := fun h=>ha (by rw [←hu,h];norm_num)
  have hu₁ : ‖u‖≤1 := by
    have h : ‖u‖^2≤1 := by rwa [←norm_pow,hu]
    nlinarith [norm_nonneg u]
  have hd' : (δ:K₂)≠0 := Rat.cast_ne_zero.mpr hd
  let e := slopes (β:K₂) hu ha
  let W := e.symm.toAddMonoidHom.comp (actualPlace ρ α β)
  let G := AddMonoidHom.mk' (fun P:Geom α β=>L (W P)/(u*(δ:K₂)))
    (by intro P Q;rw [map_add,map_add,add_div])
  refine ⟨G,?_,fun P=>mul_div_cancel₀ (L (W P)) (mul_ne_zero hu₀ hd')⟩
  intro P ht
  have hpos := norm_pos_iff.mpr hd'
  rw [tag,norm_div,div_le_iff₀ hpos,one_mul] at ht
  have he : Tube.ratio (W P)=u*actualRatio (actualPlace ρ α β P) := by
    change Tube.ratio (e.symm (actualPlace ρ α β P))=_
    rw [slopes_ratio hu ha]
    exact congrArg (fun X=>u*actualRatio X) (e.apply_symm_apply _)
  have hp : ‖Tube.ratio (W P)‖≤1 := by
    rw [he,norm_mul];exact mul_le_one₀ hu₁ (norm_nonneg _) (ht.trans hd₁)
  obtain ⟨h₁,h₂⟩ := hL _ hp
  constructor
  · have h₃ := (hL (-(W P)) ((neg_ratio _).trans_le hp)).1
    have h₄ := ((h₁.sub h₃).div_const (2*u)).div_const (2*(δ:K₂))
    have hf : (L (W P + W P)-L (-W P + -W P))/(2*u)/(2*(δ:K₂))=G P := by
      change _=L (W P)/(u*(δ:K₂))
      rw [map_add,map_add,map_neg];field_simp <;> ring
    rw [hf] at h₄
    exact h₄.congr' (Eventually.of_forall fun k => (rational_step (δ:=δ) hu ha ρ k P).symm)
  change ‖L (W P)/(u*(δ:K₂))-actualRatio (actualPlace ρ α β P)/(δ:K₂)‖≤1/2
  rw [show L (W P)/(u*(δ:K₂))-actualRatio (actualPlace ρ α β P)/(δ:K₂)=
      (L (W P)-Tube.ratio (W P))/(u*(δ:K₂)) by rw [he];field_simp <;> ring,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero hu₀ hd')),norm_mul]
  have hh : ‖Tube.ratio (W P)‖≤‖u‖*‖(δ:K₂)‖ := by
    rw [he,norm_mul];exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  linarith

theorem calibrated (hα:α≠0) (ha:‖(α:ℚ_[2])‖≤1) (hm:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4)
    (ρ:AA→+*K₂) (hd:δ≠0) (hd₁:‖(δ:K₂)‖≤1) :
    ∃ G:Geom α β→+K₂, Calibrated ρ δ G := by
  have he : ‖algebraMap ℚ_[2] K₂ (1-((β/α:ℚ):ℚ_[2]))‖=‖1-((β/α:ℚ):ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 _
  have hu : ‖algebraMap ℚ_[2] K₂ (α:ℚ_[2])‖=‖(α:ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 _
  rw [map_sub,map_one,map_ratCast] at he
  rw [map_ratCast] at hu
  have he' : ‖1-(β:K₂)/(α:K₂)‖≤1/4 := by rw [←Rat.cast_div,he]; exact hm
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ α) (show 0<2 by decide)
  have hw' : (ρ w)^2=(α:K₂) := by rw [←map_pow,hw];exact map_ratCast ρ α
  obtain ⟨L,hL⟩ := Tube.paired_log he'
  obtain ⟨G,hG,_⟩ := calibrated_with hw' (by exact_mod_cast hα) (hu.trans_le ha) ρ hd hd₁ L hL
  exact ⟨G,hG⟩

variable {n p:ℕ}
variable {J:Type} [Fintype J] {χ:Quad ℚ}
    {Y:J→Geom α β} {i:J→ZMod (2^n)} {G:Geom α β→+K₂}

theorem Calibrated.cross (hc:Calibrated ρ δ G)
    (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖tag ρ (δ:K₂) (Y j)‖≤1) (t:ZMod (2^n)) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=CM.AxisPair.Ray.cross i (G ∘ Y) t :=
  cross_rational (ρ:=ρ) (δ:=δ) (G:=G) h hd hs (fun j=>(hc _ (hb j)).1) t

theorem Calibrated.bounded (hc:Calibrated ρ δ G)
    {P:Geom α β} (hb:‖tag ρ (δ:K₂) P‖≤1) : ‖G P‖≤1 := by
  have h := add_norm_le (((hc _ hb).2).trans (by norm_num : (1:ℝ)/2≤1)) hb
  rwa [sub_add_cancel] at h

theorem integral_cross {i:J→ZMod (2^n)} {Y:J→Geom α β} {G:Geom α β→+K₂}
    (hc:Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖tag ρ (δ:K₂) (Y j)‖≤1) (t:ZMod (2^n)) :
    ∃q:ℤ_[2],algebraMap ℚ_[2] K₂ (q:ℚ_[2])=cross i (G ∘ Y) t := by
  obtain ⟨q,hq⟩ := hc.cross h hd hs hb t
  have hl : ‖q‖≤1 := by
    have hn : ‖algebraMap ℚ_[2] K₂ q‖=‖q‖ := PadicComplex.norm_extends' 2 q
    rw [←hn,hq,cross]
    refine unit_sum _ (fun j=>unit_sum _ (fun k=>?_) _) _
    split_ifs
    · exact Tube.mul_unit (hc.bounded (hb j)) (hc.bounded (hb k))
    simp
  exact ⟨⟨q,hl⟩,hq⟩

end DotsLift.CrossPrime.Triad.Ray
#print axioms DotsLift.CrossPrime.Triad.Ray.calibrated_with
#print axioms DotsLift.CrossPrime.Triad.Ray.calibrated
#print axioms DotsLift.CrossPrime.Triad.Ray.Calibrated.cross
#print axioms DotsLift.CrossPrime.Triad.Ray.Calibrated.bounded
#print axioms DotsLift.CrossPrime.Triad.Ray.integral_cross
