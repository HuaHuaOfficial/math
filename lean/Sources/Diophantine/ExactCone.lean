import DotsExactBroad

/-! One entirely explicit choice inside the cone. This gives a uniform
sheared support, and an ordinary-plane instance for the existing mass.
No decomposition, selection of subdomains for estimates, or search. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace DotsExact
open DotsRectangle G5.AstraCount

def center (K : ℕ) : ℚ := (K:ℚ)-35/2
def radius (K : ℕ) : ℚ := 1/(20*(K:ℚ))

theorem sheared {K : ℕ} {x y : ℝ} (hz : |((K:ℝ)*y-x)-35/2| ≤ 1/400)
    (hy : |y-1| ≤ 1/400) :
    87*y+5*x < 5*(K:ℝ)*y ∧ 5*(K:ℝ)*y < 88*y+5*x := by
  obtain ⟨az,bz⟩ := abs_le.mp hz
  obtain ⟨ay,by'⟩ := abs_le.mp hy
  constructor <;> linarith

theorem fixed_inside {K : ℕ} (hk : 32≤K) (x y : ℝ)
    (hi : Inside (center K) (radius K) x y) :
    87*y+5*x < 5*(K:ℝ)*y ∧ 5*(K:ℝ)*y < 88*y+5*x := by
  have hK : (32:ℝ) ≤ K := by exact_mod_cast hk
  have hK0 : 0 < (K:ℝ) := by linarith
  unfold Inside radius center at hi
  push_cast at hi
  have h0 : 1/(20*(K:ℝ)) ≤ 1/640 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨ax,bx⟩ := abs_le.mp (hi.1.trans h0)
  obtain ⟨ay,by'⟩ := abs_le.mp (hi.2.trans h0)
  obtain ⟨a,b⟩ := abs_le.mp hi.2
  have hm := (le_div_iff₀ (by positivity : 0 < 20*(K:ℝ))).mp b
  have hn := (le_div_iff₀ (by positivity : 0 < 20*(K:ℝ))).mp (neg_le.mp a)
  constructor <;> linarith

theorem fixed_strict {K : ℕ} (hk : 32≤K) : Strict K (center K) (radius K) := by
  have hu : 0 < K := by omega
  refine ⟨by unfold radius;positivity,?_⟩
  intro x y hi
  obtain ⟨hl,hr⟩ := fixed_inside hk x y hi
  obtain ⟨hy,hxy,hK,hh,_⟩ := cone_margin hk hl hr
  have h0 : y<x := by linarith
  exact ⟨hy,h0,hK,lt_trans (div_pos (mul_pos (sub_pos.mpr h0) (sub_pos.mpr hK))
    (by norm_num)) hh⟩

theorem fixed_band {K : ℕ} (hk : 32≤K) : Band K (center K) (radius K) (1/10) := by
  intro x y hi
  obtain ⟨hl,hr⟩ := fixed_inside hk x y hi
  obtain ⟨_,hxy,_,_,hh⟩ := cone_margin hk hl hr
  exact ⟨hxy,by push_cast;linarith⟩

theorem ribbon_natural {K x y : ℕ} {H : ℝ} (hH : 0<H)
    (hl : 87*((y:ℝ)/H)+5*((x:ℝ)/H)<5*(K:ℝ)*((y:ℝ)/H))
    (hr : 5*(K:ℝ)*((y:ℝ)/H)<88*((y:ℝ)/H)+5*((x:ℝ)/H)) : Ribbon K x y := by
  field_simp at hl hr
  unfold Ribbon
  constructor <;> norm_cast at hl hr <;> nlinarith

namespace Window
variable {N : ℕ} (w : Window N)

def broadSupport (H : ℝ) :=
  box (w.A*w.L^3) (w.A*w.a) w.b (center (K₀ N)) (radius (K₀ N)) H

lemma from_support {H : ℝ} (hH : 0 < H) {z : ℕ × ℕ}
    (hz : z ∈ w.broadSupport H) (hw : 0<w.weight z) : w.RibbonPoint z := by
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy,hi⟩ := (mem_box hH).mp hz
  obtain ⟨hl,hr⟩ := fixed_inside w.plan.low _ _ hi
  exact ⟨hx,hy,ribbon_natural hH hl hr,hw⟩

lemma from_surplus {P : ℚ → Prop} {H : ℝ} (hH : 0 < H) {E : ℕ × ℕ → ℝ}
    (hE : ∀ z ∈ w.broadSupport H, 0≤E z)
    (hP : ∀ z ∈ w.broadSupport H, E z < w.weight z → P (w.mu z))
    (hs : ∑ z ∈ w.broadSupport H, E z < ∑ z ∈ w.broadSupport H, w.weight z) :
    ∃ z, w.RibbonPoint z ∧ P (w.mu z) := by
  have hp : 0 < ∑ z ∈ w.broadSupport H, (w.weight z-E z) := by
    rw [Finset.sum_sub_distrib]
    exact sub_pos.mpr hs
  obtain ⟨z,hz,hd⟩ := G5.RootSieveAssembly.exists_positive_term _ _ hp
  exact ⟨z,w.from_support hH hz ((hE z hz).trans_lt (sub_pos.mp hd)),hP z hz (sub_pos.mp hd)⟩

end Window

end DotsExact
#check DotsExact.fixed_strict
#print axioms DotsExact.sheared
#print axioms DotsExact.fixed_strict
#print axioms DotsExact.fixed_band
#print axioms DotsExact.Window.from_surplus
