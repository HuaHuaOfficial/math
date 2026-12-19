import ReciprocalSums.RationalRepresentation.Real
import ReciprocalSums.RationalRepresentation.Clear
import Mathlib.Order.Filter.Finite

/-! The complement involution transports the real target, its neighborhood,
and the whole finite forbidden set at once.  Clearing then leaves exactly
the same normalized real point. -/
namespace ReciprocalSums.RationalRepresentation
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n : ℕ} {R : ℚ}

private def reflectAtOne (z : Fin n → ℝ) : Fin n → ℝ := fun i => 1-z i

private theorem reflect_twice (z : Fin n → ℝ) : reflectAtOne (reflectAtOne z) = z := by
  funext i
  exact sub_sub_cancel 1 (z i)

private theorem real_window {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 t) :
    {x : Fin n → ℝ | (∀ i, x i < 1) ∧ reflectAtOne x ∈ s} ∈ 𝓝 (reflectAtOne t) := by
  have hlt : ∀ᶠ x in 𝓝 (reflectAtOne t), ∀ i, x i < 1 := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually
      (gt_mem_nhds (show reflectAtOne t i < 1 from sub_lt_self _ (ht.1 i).1))
  have hc : Continuous (reflectAtOne (n:=n)) := by
    unfold reflectAtOne
    fun_prop
  have hm : Tendsto reflectAtOne (𝓝 (reflectAtOne t)) (𝓝 t) := by
    simpa only [reflect_twice] using hc.tendsto (reflectAtOne t)
  have hw : ∀ᶠ x in 𝓝 (reflectAtOne t), reflectAtOne x ∈ s := hm hs
  exact hlt.and hw

theorem recover (hn : 5 ≤ n) (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ))
    (h : ∀ {a b : ℚ}, 0 < a → 0 < b → (n:ℚ)^2 < a*b →
      ∀ {y : Fin n → ℝ}, level (a:ℝ) (b:ℝ) y →
        ∀ U ∈ 𝓝 y, ∀ f : Finset (Fin n → ℝ), ∃ x : Fin n → ℚ,
          level a b x ∧ Function.Injective x ∧ lift x ∈ U ∧ lift x ∉ f) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      (∑ i, (x i:ℚ) / (∑ j ∈ Finset.univ.erase i, (x j:ℚ))) = R ∧
      natLift x ∈ realLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S := by
  classical
  obtain ⟨ha,hb,hg⟩ := parameters hn hr
  have hl : level (((n:ℚ)-1:ℚ):ℝ) (((n:ℚ)+R:ℚ):ℝ) (reflectAtOne t) := by
    simp only [Rat.cast_natCast,Rat.cast_sub,Rat.cast_add,Rat.cast_one]
    exact real_complement ht
  obtain ⟨u,hu,hui,hw,hf⟩ := h ha hb hg hl _ (real_window ht hs) (S.image reflectAtOne)
  let z : Fin n → ℚ := fun i => 1-u i
  have he : lift z = reflectAtOne (lift u) := by
    funext i
    simp [lift,z,reflectAtOne]
  have hz (i : Fin n) : 0 < z i := by
    have he' : (u i:ℝ) < 1 := hw.1 i
    exact sub_pos.mpr (by exact_mod_cast he')
  have hzi : Function.Injective z := by
    intro i j hij
    change 1-u i = 1-u j at hij
    apply hui
    linarith only [hij]
  obtain ⟨hsz,hrz⟩ := complement_sums hu
  obtain ⟨x,hx,hxi,hp,hlx,hrx⟩ := «clear» hz hsz hzi
  refine ⟨x,hx,hxi,hp,hrx.trans hrz,?_,?_,?_⟩
  · rw [hlx,he]
    have hc : level ((n:ℝ)-1) ((n:ℝ)+R) (lift u) := by
      simpa only [Rat.cast_natCast,Rat.cast_sub,Rat.cast_add,Rat.cast_one] using hu.cast
    exact complement_real hc hw.1
  · rw [hlx,he]
    exact hw.2
  · rw [hlx,he]
    intro hm
    exact hf (Finset.mem_image.mpr ⟨_,hm,reflect_twice (lift u)⟩)

end
end ReciprocalSums.RationalRepresentation
