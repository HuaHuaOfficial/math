import ReciprocalSums.RationalRepresentation.Minimum
import ReciprocalSums.RationalRepresentation.Slope
import ReciprocalSums.RationalRepresentation.Pad

/-! A single supporting linear form determines every target, even at repeated coordinates. -/
namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Chord ReciprocalSums.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


theorem price_line (hb : 0 < b) (hij : i ≠ j) (hx : x ∈ cloud a b i j)
    (L : I → ℝ) (hm : IsMinOn (score L) (cloud a b i j) x) (hxij : x j < x i) (hl : L i < L j) :
    ∃ c d, (0:ℝ)<d ∧ ∀ k, L k = c+d*price (x k) := by
  classical
  have hp := (cloud_level hb hx).1
  have hgap := sub_pos.mpr (price_anti (hp _) hxij)
  let d := (L j - L i)/(price (x j)-price (x i))
  have he : d*(price (x j)-price (x i))=L j-L i := div_mul_cancel₀ _ hgap.ne'
  refine ⟨L i-d*price (x i),d,div_pos (sub_pos.mpr hl) hgap,fun k => ?_⟩
  by_cases ki : k=i
  · rw [ki]
    ring
  by_cases kj : k=j
  · rw [kj]
    linear_combination -he
  have ht : Three i j k := ⟨hij,ki,kj⟩
  have H : (L k-L i)*(price (x j)-price (x i)) -
      (L j-L i)*(price (x k)-price (x i))=0 := by
    apply tri_slope (hp i) (hp j) (hp k) hxij
    intro U hU hne hA hB
    have hΔ := sub_nonneg.mpr (isMinOn_iff.mp hm _ (ht.propagate hx hp hU hne hA hB))
    rwa [ht.score_gap] at hΔ
  apply mul_right_cancel₀ hgap.ne'
  linear_combination H - (price (x k)-price (x i))*he

theorem cover {n : ℕ} (hn : 5≤n) (ha : 0<a) (hb : 0<b) (hg : (n:ℚ)^2<a*b)
    (hs : ∀ K : ℚ, 25<K → CrossX.Anchored K)
    {t : Fin n → ℝ} (ht : level (a:ℝ) (b:ℝ) t) :
    ∃ i j, i ≠ j ∧ t ∈ cloud a b i j := by
  have hg' : (n:ℝ)^2 < (a:ℝ)*(b:ℝ) := by exact_mod_cast hg
  obtain ⟨i,j,ne,hl,he⟩ := extrema (by omega : 0<n) ht (ht.different hg')
  have h₀ := start hn i j ne ha hb hg hs
  let L := fun k => price (t k)
  obtain ⟨x,hx,hm,hgt⟩ := seat_min (by omega : 2<n) ne hb hg' h₀ L he
  obtain ⟨c,d,hd,hL⟩ := price_line hb ne hx L hm hgt hl
  have heq : x=t := score_unique (cloud_level hb hx) ht hd hL
  exact ⟨i,j,ne,heq ▸ hx⟩

end
end ReciprocalSums.RationalRepresentation
