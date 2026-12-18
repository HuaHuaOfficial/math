import DotsCloudTile

namespace DotsLift.Cloud
open DotsLift.Chord DotsLift.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


def price (t : ℝ) := (t*t)⁻¹
def score (L X : I → ℝ) := ∑ r, L r * X r

theorem score.cont (L : I → ℝ) : Continuous (score L) :=
  continuous_finsetSum (f:=fun r (X:I→ℝ) => L r * X r) Finset.univ
    (fun i _ => continuous_const.mul (continuous_apply i))

theorem price_anti {u v:ℝ} (hu : 0<u) (h : u<v) : price v < price u := by
  simpa only [price,one_div] using one_div_lt_one_div_of_lt
    (mul_pos hu hu) (mul_lt_mul h h.le hu (hu.trans h).le)

theorem price_mono {u v:ℝ} (hu : 0<u) (h : u≤v) : price v ≤ price u := by
  rcases h.eq_or_lt with e|h
  · rw [e]
  exact (price_anti hu h).le

def penalty (d x y:ℝ) := d * (y-x)^2 / (x*x*y)

theorem point_identity {x y l c d:ℝ} (hx : 0<x) (hy : 0<y) (hl : l = c+d*price x) :
    penalty d x y = (l*y-l*x) - c*(y-x) + d*(y⁻¹-x⁻¹) := by
  rw [hl,price,penalty]
  field_simp
  ring

theorem score_gap {a b c d:ℝ} {L : I → ℝ} (hx : level a b x) (hy : level a b y)
    (hl : ∀ i, L i = c+d*price (x i)) :
    (∑ r, penalty d (x r) (y r)) = score L y - score L x := by
  simp_rw [fun r => point_identity (hx.1 r) (hy.1 r) (hl r)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    hy.2.1,hx.2.1,hy.2.2,hx.2.2,sub_self,sub_self,mul_zero,mul_zero,sub_zero,add_zero]
  rfl

theorem score_strict {a b c d:ℝ} {L : I → ℝ} (hx : level a b x) (hy : level a b y)
    (hd : 0<d) (hl : ∀ i, L i = c+d*price (x i)) (he : x ≠ y) :
    score L x < score L y := by
  rw [← sub_pos,← score_gap hx hy hl]
  apply Finset.sum_pos'
  · intro r _
    exact div_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (mul_pos (mul_pos (hx.1 r) (hx.1 r)) (hy.1 r)).le
  obtain ⟨r,hr⟩ := Function.ne_iff.mp he
  exact ⟨r,Finset.mem_univ _,div_pos (mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.symm)))
      (mul_pos (mul_pos (hx.1 r) (hx.1 r)) (hy.1 r))⟩

theorem score_unique {a b c d:ℝ} (hx : level a b x) (hy : level a b y)
    (hd : 0<d) (hl : ∀ i, price (y i) = c+d*price (x i)) : x=y := by
  by_contra h
  exact (score_strict hx hy hd hl h).not_ge
    (score_strict (c:=0) (d:=1) (L:=fun i => price (y i)) hy hx one_pos
      (fun i => by ring) (Ne.symm h)).le

theorem extrema {n : ℕ} {a b : ℝ} {t : Fin n → ℝ} (hn : 0<n) (h : level a b t)
    (ht : ∀ i, ∃ k, t k ≠ t i) : ∃ i j, i ≠ j ∧ price (t i) < price (t j) ∧
    ∀ k, price (t i) ≤ price (t k) ∧ price (t k) ≤ price (t j) := by
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hᵢ⟩ := Finset.exists_max_image Finset.univ t hU
  obtain ⟨j,_,hⱼ⟩ := Finset.exists_min_image Finset.univ t hU
  have hij : t j < t i := by
    obtain ⟨k,hk⟩ := ht i
    exact (hⱼ k (Finset.mem_univ _)).trans_lt ((hᵢ k (Finset.mem_univ _)).lt_of_ne hk)
  exact ⟨i,j,fun he => hij.ne' (congrArg t he),price_anti (h.1 _) hij,fun k =>
    ⟨price_mono (h.1 _) (hᵢ _ (Finset.mem_univ _)),price_mono (h.1 _) (hⱼ _ (Finset.mem_univ _))⟩⟩

#print axioms score.cont
#print axioms score_gap
#print axioms score_unique
#print axioms extrema
end
end DotsLift.Cloud