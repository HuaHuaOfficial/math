import DotsAnchorBilateral

namespace DotsLift.Chord.Live
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {P : Tri ℝ} {a b e z l r : ℝ}

def quad (a b z : ℝ) := (a-z)*(b*z-1)-4*z

theorem quad_pos (hz : 0 < z) (ha : 0 < a-z) (hb : 0 < b-z⁻¹) :
    0 < quad a b z ↔ 0 < disc a b z := by
  have q : quad a b z * (a-z) = disc a b z * ((b-z⁻¹)*z) := by
    unfold quad disc
    rw [←mul_assoc,sub_mul (_^2),div_mul_cancel₀ _ hb.ne']
    field_simp
  rw [← mul_pos_iff_of_pos_right ha,q,mul_pos_iff_of_pos_right (mul_pos hb hz)]

theorem live_span (hp : live a b l) (hq : live a b r) (hz : z ∈ Icc l r) :
    live a b z := by
  obtain ⟨hu,hv⟩ := hz
  obtain ⟨hl,u,v,w⟩ := hp
  obtain ⟨hr,i,j,k⟩ := hq
  have ha : 0 < a-z := by linarith
  have hb : 0 < b-z⁻¹ := by exact sub_pos.mpr (lt_of_le_of_lt (by simpa only [one_div] using one_div_le_one_div_of_le hl hu) (sub_pos.mp v))
  refine ⟨hl.trans_le hu, ha, hb, (quad_pos (hl.trans_le hu) ha hb).mp ?_⟩
  have p := (quad_pos hl u v).mpr w
  have q := (quad_pos hr i j).mpr k
  rcases (hu.trans hv).eq_or_lt with he|hlt
  · rw [le_antisymm hv (he ▸ hu)];exact q
  have m : 0 < b := (inv_pos.mpr hl).trans (sub_pos.mp v)
  have H : (r-l)*quad a b z = (r-z)*quad a b l + (z-l)*quad a b r +
      b*(r-l)*(z-l)*(r-z) := by unfold quad;ring
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr hlt)).mp
  rw [H]
  have h₁ := sub_nonneg.mpr hu
  have h₂ := sub_nonneg.mpr hv
  have h₃ := sub_pos.mpr hlt
  rcases hu.eq_or_lt with he|ho
  · rw [←he,sub_self,zero_mul,mul_zero,zero_mul,add_zero,add_zero]
    exact mul_pos h₃ p
  have h₄ := sub_pos.mpr ho
  positivity

theorem arc_bright (hl : live a b z) (h : e^2 = 1) :
    Bright (arc a b e z) ∧ 0 < e*((arc a b e z).1-(arc a b e z).2.1) := by
  obtain ⟨hz,h₁,h₂,h₃⟩ := hl
  have hd := Real.sq_sqrt h₃.le
  have hd' := Real.sqrt_pos.mpr h₃
  have ht : (e*Real.sqrt (disc a b z))^2 < (a-z)^2 := by
    rw [mul_pow,h,one_mul,hd,disc]
    exact sub_lt_self _ (by positivity)
  simp only [Bright,arc]
  refine ⟨⟨?_,?_,hz⟩,?_⟩
  · apply div_pos _ (by norm_num); by_contra! hle; nlinarith [sq_le_sq₀ h₁.le (by linarith : 0 ≤ -(e*Real.sqrt (disc a b z))) |>.mpr (by linarith)]
  · apply div_pos _ (by norm_num); by_contra! hle; nlinarith [sq_le_sq₀ h₁.le (by linarith : 0 ≤ e*Real.sqrt (disc a b z)) |>.mpr (by linarith)]
  · convert hd' using 1
    linear_combination Real.sqrt (disc a b z) * h

theorem sweep {S : Set (Tri ℝ)} (hc : IsClosed S)
    (h : ∀ z, live a b z → arc a b e z ∈ S →
      ∀ δ > (0:ℝ), (∃ w, arc a b e w ∈ S ∧ z-δ < w ∧ w < z) ∧
        (∃ w, arc a b e w ∈ S ∧ z < w ∧ w < z+δ))
    (hl : live a b l) (hr : live a b r) (hu : arc a b e l ∈ S) : arc a b e r ∈ S := by
  have hh {x y : ℝ} (hx : live a b x) (hy : live a b y) :
      IsCompact (Icc x y ∩ arc a b e ⁻¹' S) := by
    have hA : ContinuousOn (arc a b e) (Icc x y) :=
      fun _ hq => (continuous_arc (live_span hx hy hq)).continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset (hA.preimage_isClosed_of_isClosed isClosed_Icc hc)
      inter_subset_left
  rcases le_total l r with h₁|h₁
  · obtain ⟨x,⟨h₂,h₃⟩,h₄⟩ := (hh hl hr).exists_isMaxOn
      ⟨l,⟨le_rfl,h₁⟩,hu⟩ continuousOn_id
    rcases h₂.2.eq_or_lt with he|hi
    · exact he ▸ (show arc a b e x ∈ S from h₃)
    obtain ⟨y,hy,hxy,hyr⟩ := (h x (live_span hl hr h₂) h₃ (r-x) (by linarith)).2
    exact False.elim (hxy.not_ge (isMaxOn_iff.mp h₄ y ⟨⟨h₂.1.trans hxy.le,by linarith⟩,hy⟩))
  obtain ⟨x,⟨h₂,h₃⟩,h₄⟩ := (hh hr hl).exists_isMinOn
    ⟨l,⟨h₁,le_rfl⟩,hu⟩ continuousOn_id
  rcases h₂.1.eq_or_lt with he|hi
  · exact he.symm ▸ (show arc a b e x ∈ S from h₃)
  obtain ⟨y,hy,hyr,hxy⟩ := (h x (live_span hr hl h₂) h₃ (x-r) (by linarith)).1
  exact False.elim (hxy.not_ge (isMinOn_iff.mp h₄ y ⟨⟨by linarith,hxy.le.trans h₂.2⟩,hy⟩))

#print axioms quad_pos
#print axioms live_span
#print axioms arc_bright
#print axioms sweep
end
end DotsLift.Chord.Live