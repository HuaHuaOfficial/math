import DotsAnchorCluster
import Mathlib.Topology.Order.IntermediateValue

namespace DotsLift.Chord
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
variable {h : ℝ} {P Q X Y : Tri ℝ}

def normalized (a : ℝ) (U : Tri ℝ) := scale (a / sum U) U
def raw (h : ℝ) (X Y P : Tri ℝ) := turn h X (turn h Y P)
def move (h a : ℝ) (X Y P : Tri ℝ) := normalized a (raw h X Y P)

theorem sscale (s : ℝ) (P : Tri ℝ) : sum (scale s P) = s * sum P := by
  simp only [sum,scale];ring

theorem raw_scale (s : ℝ) : raw h X Y (scale s P) = scale ((s^2)^2) (raw h X Y P) := by
  simp only [raw,turn_scale]

theorem normalized_scale {s a : ℝ} (hs : s ≠ 0) (ha : sum P = a) (hn : a ≠ 0) :
    normalized a (scale s P) = P := by
  rw [normalized,sscale,ha,scale_scale]
  have he : a / (s*a) * s = 1 := by field_simp
  rw [he]
  simp [scale]

theorem move_sum {a : ℝ} (hn : sum (raw h X Y P) ≠ 0) : sum (move h a X Y P) = a := by
  rw [move,normalized,sscale,div_mul_cancel₀ _ hn]

theorem move_ok {a : ℝ} (hx : form h X = 0) (hy : form h Y = 0) (hp : form h P = 0) :
    form h (move h a X Y P) = 0 := by
  rw [move,normalized,raw,scale_form,on_plane h X _ hx (on_plane h Y P hy hp),mul_zero]

theorem move_rat (h a : ℚ) (hx : Rational X) (hy : Rational Y) (hp : Rational P) :
    Rational (move h a X Y P) := by
  have hr := rat_turn (rat_turn hp hy h) hx h
  change Rational (normalized (a:ℝ) (turn (h:ℝ) X (turn (h:ℝ) Y P)))
  obtain ⟨x,hx⟩ := hr
  rw [hx,normalized]
  have ee : (a:ℝ) / sum (liftQ x) = ((a / sum x : ℚ) : ℝ) := by simp [sum,liftQ]
  rw [ee]
  exact rat_scale ⟨x,rfl⟩ _

theorem move_ne {a : ℝ} (h₁ : P.1 ≠ 0) (hg : grad h P ≠ 0)
    (hp : form h P = 0) (hx : form h X = 0) (hy : form h Y = 0)
    (hr : pol h X P ≠ 0) (hs : pol h Y P ≠ 0) (hxy : ¬ Aligned X Y)
    (ha : a ≠ 0) (hn : sum (raw h X Y P) ≠ 0) : move h a X Y P ≠ P := by
  intro he
  let k := a / sum (raw h X Y P)
  have hk : k ≠ 0 := div_ne_zero ha hn
  apply no_fixed h P X Y k⁻¹ h₁ hg hp hx hy hr hs hxy (inv_ne_zero hk)
  change raw h X Y P = scale k⁻¹ P
  change scale k (raw h X Y P) = P at he
  have hb := congrArg (scale k⁻¹) he
  rw [scale_scale,inv_mul_cancel₀ hk] at hb
  simpa only [scale,one_mul] using hb

theorem move_same {a : ℝ} (hq : form h Q = 0) (hr : pol h Q P ≠ 0)
    (ha : sum P = a) (hn : a ≠ 0) :
    sum (raw h Q Q P) ≠ 0 ∧ move h a Q Q P = P := by
  have ht := neg_ne_zero.mpr (pow_ne_zero 3 hr)
  rw [move,raw,back h Q P hq,sscale,ha]
  exact ⟨mul_ne_zero ht hn, normalized_scale ht ha hn⟩

theorem move_inverse {a : ℝ} (hx : form h X = 0) (hy : form h Y = 0)
    (hr : pol h X P ≠ 0) (hs : pol h Y (turn h X P) ≠ 0)
    (ha : sum P = a) (hn : a ≠ 0) (hb : sum (raw h Y X P) ≠ 0) :
    move h a X Y (move h a Y X P) = P := by
  let s := a / sum (raw h Y X P)
  have hs₀ : s ≠ 0 := div_ne_zero hn hb
  let u := -(pol h Y (turn h X P))^3
  let v := -(pol h X P)^3
  have hu : u ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hs)
  have hv : v ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hr)
  have hY : turn h Y (turn h Y (turn h X P)) = scale u (turn h X P) :=
    back h Y (turn h X P) hy
  have hX : turn h X (turn h X P) = scale v P := back h X P hx
  have hh : raw h X Y (raw h Y X P) = scale (u^2*v) P := by
    change turn h X (turn h Y (turn h Y (turn h X P))) = _
    rw [hY,turn_scale,hX,scale_scale]
  have hk : (s^2)^2*(u^2*v) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 hs₀)) (mul_ne_zero (pow_ne_zero 2 hu) hv)
  change normalized a (raw h X Y (scale s (raw h Y X P))) = P
  rw [raw_scale,hh,scale_scale]
  exact normalized_scale hk ha hn

theorem opposes {a b r s : ℝ} {F : ℝ → ℝ} (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b)
    (hf : ContinuousOn F (Ioo a b)) (he : F s = r)
    (hn : ∀ u ∈ Ioo a b, F u ≠ u) : F r < r ∧ r < s ∨ s < r ∧ r < F r := by
  rcases lt_or_gt_of_ne (hn r hr) with h|h
  · refine Or.inl ⟨h,?_⟩
    by_contra ht
    obtain ⟨u,hu,heq⟩ := isPreconnected_Ioo.intermediate_value₂ hr hs hf continuousOn_id h.le
      (show s ≤ F s by rw [he]; exact le_of_not_gt ht)
    exact hn u hu heq
  · refine Or.inr ⟨?_,h⟩
    by_contra ht
    obtain ⟨u,hu,heq⟩ := isPreconnected_Ioo.intermediate_value₂ hs hr hf continuousOn_id
      (show F s ≤ s by rw [he];exact le_of_not_gt ht) h.le
    exact hn u hu heq

#print axioms move_sum
#print axioms move_ok
#print axioms move_rat
#print axioms move_ne
#print axioms move_same
#print axioms move_inverse
#print axioms opposes
end
end DotsLift.Chord