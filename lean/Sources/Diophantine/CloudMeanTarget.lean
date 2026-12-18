import DotsCloudApprox
import DotsCloudThreshold
import DotsCrossChosenAnchor

namespace DotsLift.Cloud
open Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {n : ℕ} {R : ℚ}

def meanRays (n : ℕ) (R : ℚ) : Set (Fin n → ℝ) :=
  {t | t ∈ meanLevel n R ∧ ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
    prim x ∧ meanRatio (fun i => (x i:ℚ)) = R ∧ natLift x = t}

def MeanTarget : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ R : ℚ, 1 < R →
    (meanLevel n R).Nonempty ∧ meanLevel n R ⊆ closure (meanRays n R) ∧
    ∀ V : Set (Fin n → ℝ), IsOpen V → (meanLevel n R ∩ V).Nonempty →
      (meanRays n R ∩ V).Infinite

section
variable (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K)
include hs

theorem mean_window (hn : 5 ≤ n) (hr : 1 < R) {t : Fin n → ℝ}
    (ht : t ∈ meanLevel n R) {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 t)
    (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R ∧ natLift x ∈ meanLevel n R ∧
      natLift x ∈ U ∧ natLift x ∉ S :=
  mean_dense hn hr ht hU S (fun {_ _} ha hb hg {_} hy => approximate hn hs ha hb hg hy)

theorem mean_of_anchor : MeanTarget := by
  intro n hn R hr
  refine ⟨mean_nonempty hn hr hs,?_,?_⟩
  · intro t ht
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨x,hx,hi,hp,he,hm,hu,_⟩ := mean_window hs hn hr ht hU ∅
    exact ⟨natLift x,hu,hm,x,hx,hi,hp,he,rfl⟩
  intro V ho hv
  obtain ⟨t,ht,htV⟩ := hv
  intro hf
  obtain ⟨x,hx,hi,hp,he,hm,hu,hS⟩ := mean_window hs hn hr ht (ho.mem_nhds htV) hf.toFinset
  exact hS (hf.mem_toFinset.mpr ⟨⟨hm,x,hx,hi,hp,he,rfl⟩,hu⟩)

theorem mean_realizable (hn : 5 ≤ n) (R : ℚ) :
    (∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R) ↔ 1 ≤ R := by
  constructor
  · rintro ⟨x,hx,_,he⟩
    let z := fun i => (x i:ℚ)
    have hp (i : Fin n) : 0 < lift z i := by
      change 0 < ((x i:ℚ):ℝ)
      exact_mod_cast hx i
    have h := (mean_threshold (by omega) hp).1
    rw [mean_cast,show meanRatio z = R from he] at h
    exact_mod_cast h
  intro hR
  rcases hR.eq_or_lt with h|h
  · obtain ⟨hp,hm,_⟩ := endpoints (show 2 ≤ n by omega)
    exact ⟨fun _ => 1,fun _ => Nat.zero_lt_one,hp,by simpa only [Nat.cast_one] using hm.trans h⟩
  obtain ⟨t,ht⟩ := mean_nonempty hn h hs
  obtain ⟨x,hx,_,hp,he,_⟩ := mean_window hs hn h ht (Filter.univ_mem : Set.univ ∈ 𝓝 t) ∅
  exact ⟨x,hx,hp,he⟩
end

theorem mean_of_chart (hc : CrossX.ChartRule) : MeanTarget :=
  mean_of_anchor (CrossX.anchor_six hc)

theorem mean_of_ct (ct : G5.CTSk.Corollary13ii) : MeanTarget :=
  mean_of_anchor (CrossX.anchor_ct ct)

theorem mean_iff_of_chart (hc : CrossX.ChartRule) (hn : 5 ≤ n) (R : ℚ) :
    (∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R) ↔ 1 ≤ R :=
  mean_realizable (CrossX.anchor_six hc) hn R

theorem mean_iff_of_ct (ct : G5.CTSk.Corollary13ii) (hn : 5 ≤ n) (R : ℚ) :
    (∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R) ↔ 1 ≤ R :=
  mean_realizable (CrossX.anchor_ct ct) hn R

theorem exact_means (ct : G5.CTSk.Corollary13ii) (hn : 5 ≤ n) (hr : 1 < R)
    {t : Fin n → ℝ} (ht : t ∈ meanLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧
      ((∑ i, (x i:ℚ)) / (n:ℚ)) / ((n:ℚ) / (∑ i, (x i:ℚ)⁻¹)) = R ∧
      natLift x ∈ meanLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S :=
  mean_window (CrossX.anchor_ct ct) hn hr ht hu S

#print axioms mean_window
#print axioms mean_of_anchor
#print axioms mean_realizable
#print axioms mean_of_chart
#print axioms mean_of_ct
#print axioms mean_iff_of_chart
#print axioms mean_iff_of_ct
#print axioms exact_means
end
end DotsLift.Cloud
