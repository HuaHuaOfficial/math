import ReciprocalSums.RationalRepresentation.Walk
import ReciprocalSums.RationalRepresentation.Compact
import ReciprocalSums.RationalRepresentation.Score

namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Chord ReciprocalSums.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


variable [DecidableEq I] {L : I → ℝ} {U : Tri ℝ}

theorem Three.score_gap (h : Three i j k) (L x : I → ℝ) (U : Tri ℝ) :
    score L (patch i j k x U) - score L x =
      L i*(U.1-x i)+L j*(U.2.1-x j)+L k*(U.2.2-x k) := by
  simp only [mul_sub]
  exact h.bill x U (fun r s => L r * s)

theorem Three.reseat (h : Three i j k) (hx : x ∈ cloud a b i j)
    (hpos : ∀ i, 0 < x i) (hm : IsMinOn (score L) (cloud a b i j) x)
    (hp : Bright U) (hne : U.2.1 < U.1)
    (hs : sum U = sum (pick i j k x)) (hb : recsum U = recsum (pick i j k x))
    (hd : L i*(U.1-x i)+L j*(U.2.1-x j)+L k*(U.2.2-x k) ≤ 0) :
    ∃ y ∈ cloud a b i j, IsMinOn (score L) (cloud a b i j) y ∧ y j<y i := by
  refine ⟨_,h.propagate hx hpos hp hne.ne' hs hb,?_,?_⟩
  · rw [←h.score_gap] at hd
    exact isMinOn_iff.mpr (fun z hz => (sub_nonpos.mp hd).trans (isMinOn_iff.mp hm z hz))
  simpa only [patch,h.ij.symm,if_false,if_true] using hne

theorem seat_min {n : ℕ} (hn : 2<n) {i j : Fin n} (hij : i ≠ j)
    (hb : 0<b) (hg : (n:ℝ)^2 < (a:ℝ)*b) (hs : (base a b i j).Nonempty)
    (L : Fin n → ℝ) (hl : ∀ k, L i ≤ L k ∧ L k ≤ L j) :
    ∃ y ∈ cloud a b i j, IsMinOn (score L) (cloud a b i j) y ∧ y j<y i := by
  obtain ⟨x,hx,hm⟩ := (compact_cloud i j a hb).exists_isMinOn
    (hs.mono subset_closure) (score.cont L).continuousOn
  have hv := cloud_level hb hx
  have hp := hv.1
  rcases lt_trichotomy (x j) (x i) with h|h|h
  · exact ⟨x,hx,hm,h⟩
  · obtain ⟨k,hk⟩ := hv.different hg i
    have hk' : Three i j k :=
      ⟨hij,fun e => hk (congrArg x e),fun e => hk ((congrArg x e).trans h)⟩
    rcases hk.lt_or_gt with hkx|hkx
    · have hjk := hkx.trans_eq h.symm
      refine hk'.reseat (U:=(x i,x k,x j)) hx hp hm ⟨hp _,hp _,hp _⟩ hkx
        (by simp only [sum,pick];ring) (by simp only [recsum,pick];ring) ?_
      dsimp
      linear_combination mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl k).2) (sub_nonneg.mpr hjk.le)
    have hjk := h.trans_lt hkx
    refine hk'.reseat (U:=(x k,x j,x i)) hx hp hm ⟨hp _,hp _,hp _⟩ hjk
      (by simp only [sum,pick];ring) (by simp only [recsum,pick];ring) ?_
    dsimp
    linear_combination mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl k).1) (sub_nonneg.mpr hkx.le)
  obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  have hk : Three i j k := ⟨hij,hki,hkj⟩
  refine hk.reseat (U:=(x j,x i,x k)) hx hp hm ⟨hp _,hp _,hp _⟩ h
    (by simp only [sum,pick];ring) (by simp only [recsum,pick];ring) ?_
  dsimp
  linear_combination mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl j).1) (sub_nonneg.mpr h.le)

end
end ReciprocalSums.RationalRepresentation
