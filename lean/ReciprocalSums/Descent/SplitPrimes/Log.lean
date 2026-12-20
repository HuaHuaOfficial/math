import ReciprocalSums.Descent.SplitPrimes.Rational
import ReciprocalSums.Descent.SplitPrimes.Moment

/-! The group logarithm is evaluated by limits of the rational truncations
on every actual read row. No continuity of a chosen off-ball extension
or of an absolute Galois action on the completed target is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Tube
open Filter CM.Tate WeierstrassCurve IsUltrametricDist
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
variable {m:K₂}

private theorem paired_log_aux (hm:‖1-m‖≤1/4)
    {L:Points m→+K₂} (hL:∀P:Points m,ball 1 P→
      Tendsto (sectionAt P) atTop (𝓝 (L P)) ∧ ‖L P-spot P‖ ≤ ‖spot P‖^2)
    (P:Points m) (hp:ball 1 P) :
    Tendsto (sectionAt (P+P)) atTop (𝓝 (L (P+P))) ∧ ‖L P-ratio P‖ ≤ ‖ratio P‖/2 := by
  obtain ⟨hA,hB⟩ := relative_step hm P hp
  have h := shrink hm le_rfl hp
  have hC := (hL _ ⟨h.1,h.2.trans (by norm_num)⟩).2
  have h₀ := h.2
  rw [norm_div,two_norm] at hA
  have hD : ‖spot (P+P)‖=‖ratio P‖/2 := by linarith
  have hu : ‖ratio P‖≤1 := by linarith
  refine ⟨(hL _ ⟨h.1,h.2.trans (by norm_num)⟩).1,?_⟩
  have he : ‖L P-spot (P+P)/2‖≤‖ratio P‖/2 := by
    rw [show L P-spot (P+P)/2=(L (P+P)-spot (P+P))/2 by rw [map_add];ring,
      norm_div,two_norm]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1/2)).mpr
    rw [hD] at hC
    nlinarith [rr (norm_nonneg _) hu]
  have hg := add_norm_le he hB
  rwa [sub_add_sub_cancel] at hg

theorem paired_log (hm : ‖1-m‖ ≤ 1/4) :
    ∃ L : Points m →+ K₂, ∀ P, ‖ratio P‖≤1 →
      Tendsto (sectionAt (P+P)) atTop (𝓝 (L (P+P))) ∧ ‖L P-ratio P‖ ≤ ‖ratio P‖/2 := by
  obtain ⟨L,hL⟩ := extend hm
  refine ⟨L,fun P hp => ?_⟩
  have cut : ball 1 P ∨ (P+P=0 ∧ ratio P=0) := by
    cases P with
    | zero => exact Or.inl (zero_in zero_le_one)
    | some x y hx =>
      by_cases hy : y=0
      · have hz := Affine.Point.add_of_Y_eq (h₁:=hx) (h₂:=hx) rfl
          (show y=(E m).negY x y by rw [neg_y,hy,neg_zero])
        exact Or.inr ⟨hz,by rw [ratio,hy,div_zero]⟩
      exact Or.inl (tube_of_norm hm hx hy hp)
  rcases cut with hball|⟨hz,hr⟩
  · exact paired_log_aux hm hL P hball
  rw [hz,hr]
  have hh := congrArg L hz
  rw [map_add,map_zero,←two_mul] at hh
  have he := (mul_eq_zero.mp hh).resolve_left two_ne_zero
  exact ⟨(hL _ (zero_in zero_le_one)).1,by rw [he];norm_num⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Tube

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Filter Tube Tate IsUltrametricDist
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {m ε δ:ℚ} {K p n:ℕ} {ρ:AA→+*K₂}

theorem rational_step (ρ:AA→+*K₂) (k:ℕ) (P:Geom m) :
    ρ (fraction k δ P)=sectionAt (placePoint ρ m P+placePoint ρ m P) k / (2*(δ:K₂)) := by
  rw [fraction,sectionAt,←map_add,←map_nsmul,map_div₀,map_div₀,map_pow,map_ofNat,
      map_mul,map_ofNat,map_ratCast]
  cases (2^k:ℕ) • (P+P) with
  | zero =>
    change ρ 0 / (2:K₂)^k / _=(0:K₂)/(2:K₂)^k/_
    rw [map_zero]
  | some x y h =>
    change ρ (-(x-1)/(y-(x-1))) / (2:K₂)^k / _ =
      (-(ρ x-1)/(ρ y-(ρ x-1))) / (2:K₂)^k / (2*(δ:K₂))
    rw [map_div₀,map_neg,map_sub,map_sub,map_sub,map_one]

def Calibrated (ρ:AA→+*K₂) (δ:ℚ) (G:Geom m→+K₂) : Prop :=
  ∀ P:Geom m, ‖tag ρ (δ:K₂) P‖≤1 →
    Tendsto (fun k:ℕ=>ρ (fraction k δ P)) atTop (𝓝 (G P)) ∧
    ‖G P - tag ρ (δ:K₂) P‖≤1/2

theorem calibrated (s:Sample K ε m) (ρ:AA→+*K₂) (hd:δ≠0) (hd₁:‖(δ:K₂)‖≤1) :
    ∃ G:Geom m→+K₂, Calibrated ρ δ G := by
  obtain ⟨L,hL⟩ := paired_log (sample_bound s)
  let G := AddMonoidHom.mk' (fun P : Geom m => L (placePoint ρ m P) / δ)
    (by intro P Q; rw [map_add,map_add,add_div])
  refine ⟨G,fun P ht => ?_⟩
  have hd' : (δ:K₂)≠0 := Rat.cast_ne_zero.mpr hd
  have hpos := norm_pos_iff.mpr hd'
  rw [tag,norm_div,div_le_iff₀ hpos,one_mul] at ht
  obtain ⟨h₁,h₂⟩ := hL _ (ht.trans hd₁)
  constructor
  · simp only [rational_step]
    have hh := h₁.div_const (2*(δ:K₂))
    rw [map_add] at hh
    change Tendsto _ _ (𝓝 (L (placePoint ρ m P)/(δ:K₂)))
    convert hh using 2
    field_simp
    <;> ring
  change ‖L (placePoint ρ m P)/(δ:K₂)-Tube.ratio (placePoint ρ m P)/(δ:K₂)‖ ≤ 1/2
  rw [←sub_div,norm_div,div_le_iff₀ hpos]
  exact h₂.trans (by linarith)

variable {J:Type} [Fintype J] {χ:Quad ℚ}
    {Y:J→Geom m} {i:J→ZMod (2^n)} {G:Geom m→+K₂}

theorem Calibrated.cross (hc:Calibrated ρ δ G)
    (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖tag ρ (δ:K₂) (Y j)‖≤1) (t:ZMod (2^n)) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=Ray.cross i (G ∘ Y) t :=
  cross_rational (ρ:=ρ) (δ:=δ) (G:=G) h hd hs (fun j=>(hc _ (hb j)).1) t

theorem Calibrated.bounded (hc:Calibrated ρ δ G)
    {P:Geom m} (hb:‖tag ρ (δ:K₂) P‖≤1) : ‖G P‖≤1 := by
  have h := add_norm_le (((hc _ hb).2).trans (by norm_num : (1:ℝ)/2≤1)) hb
  rwa [sub_add_cancel] at h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
