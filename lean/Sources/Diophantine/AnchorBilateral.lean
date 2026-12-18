import DotsAnchorWings

namespace DotsLift.Chord
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

theorem weighted_gap {P : Tri ℝ} (hp : Bright P) (he : P.1 ≠ P.2.1) :
    9 < sum P * recsum P ∧ det P ≠ 0 := by
  obtain ⟨hx,hy,hz⟩ := hp
  have h₁ := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have h₂ := sq_nonneg (P.2.1-P.2.2)
  have h₃ := sq_nonneg (P.2.2-P.1)
  constructor
  · have hu : sum P * recsum P - 9 =
        (P.1-P.2.1)^2/(P.1*P.2.1)+(P.2.1-P.2.2)^2/(P.2.1*P.2.2)+
          (P.2.2-P.1)^2/(P.2.2*P.1) := by
      unfold sum recsum;field_simp;ring
    apply sub_pos.mp
    rw [hu]
    positivity
  · have ht : 0 < sum P := by unfold sum; positivity
    intro en
    have eq := det_expanded P
    rw [en,mul_zero] at eq
    exact (mul_pos ht (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₁ h₂) h₃)).ne eq

theorem wings_of_cluster {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x ≠ y) (hc : ∃ q, Cluster (((x+y+z) * (x⁻¹+y⁻¹+z⁻¹) : ℚ) : ℝ) q) :
    Wings (x+y+z : ℚ) (x⁻¹+y⁻¹+z⁻¹ : ℚ) (point x y z) := by
  let a := x+y+z
  let b := x⁻¹+y⁻¹+z⁻¹
  let P := point x y z
  have hp : Bright P := by
    change 0 < (x:ℝ) ∧ 0 < (y:ℝ) ∧ 0 < (z:ℝ)
    exact_mod_cast (show 0<x ∧ 0<y ∧ 0<z from ⟨hx,hy,hz⟩)
  have ha : sum P = (a:ℝ) := by simp [P,point,liftQ,sum,a]
  have hb : recsum P = (b:ℝ) := by simp [P,point,liftQ,recsum,b]
  have he' : P.1 ≠ P.2.1 := by change (x:ℝ) ≠ (y:ℝ);exact_mod_cast he
  have hGap := weighted_gap hp he'
  rw [ha,hb] at hGap
  obtain ⟨Q,hQ⟩ := hc
  rw [Rat.cast_mul] at hQ
  obtain ⟨U,hu,hup⟩ := point_away hQ hGap.2 (by linarith [hGap.1]) (by linarith [hGap.1])
    (by linarith [hGap.1])
  have hm : ∃ e : ℝ, e^2=1 ∧ 0<e*(P.1-P.2.1) := by
    rcases lt_or_gt_of_ne he' with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,one_pow _,by linarith⟩
  obtain ⟨e,h1,h2⟩ := hm
  exact swing hp ⟨(x,y,z),rfl⟩ ha hb hu hup h1 h2 hGap.1

theorem wings_of_anchor {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x ≠ y) (hv : v x = v y) (hne : v x ≠ v z) :
    Wings (x+y+z : ℚ) (x⁻¹+y⁻¹+z⁻¹ : ℚ) (point x y z) := by
  apply wings_of_cluster hx hy hz he
  have hf : DotsLift.Binary.Plane ((x+y+z)*(x⁻¹+y⁻¹+z⁻¹)) x y z := by
    unfold DotsLift.Binary.Plane;field_simp;ring
  exact cluster_of_anchor hf hx.ne' hy.ne' hz.ne' he hv hne

theorem wings_of_right_anchor {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x ≠ y) (he' : y ≠ z) (hv : v y = v z) (hne : v y ≠ v x) :
    Wings (x+y+z : ℚ) (x⁻¹+y⁻¹+z⁻¹ : ℚ) (point x y z) := by
  apply wings_of_cluster hx hy hz he
  have hf : DotsLift.Binary.Plane ((x+y+z)*(x⁻¹+y⁻¹+z⁻¹)) y z x := by
    unfold DotsLift.Binary.Plane;field_simp;ring
  exact cluster_of_anchor hf hy.ne' hz.ne' hx.ne' he' hv hne

#print axioms weighted_gap
#print axioms wings_of_cluster
#print axioms wings_of_right_anchor
#print axioms wings_of_anchor
end
end DotsLift.Chord