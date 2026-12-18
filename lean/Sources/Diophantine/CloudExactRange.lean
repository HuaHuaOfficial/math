import DotsCloudDense
import DotsCloudMeanTarget

/-! Exact rational range, with and without distinctness.  Both directions
refer to positive primitive integer representatives, not arbitrary real points. -/
namespace DotsLift.Cloud
open Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {n : ℕ}

def omittedValue (x : Fin n → ℕ) : ℚ :=
  ∑ i, (x i:ℚ) / (∑ j ∈ Finset.univ.erase i, (x j:ℚ))

def meanValue (x : Fin n → ℕ) : ℚ :=
  meanRatio (fun i => (x i:ℚ))

def sharpRange (F : (Fin n → ℕ) → ℚ) (B : ℚ) : Prop :=
  ∀ R : ℚ,
    ((∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧ F x = R) ↔ B ≤ R) ∧
    ((∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧ Function.Injective x ∧ F x = R) ↔ B < R)

def ExactRanges : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    sharpRange (omittedValue (n:=n)) ((n:ℚ)/((n:ℚ)-1)) ∧
    sharpRange (meanValue (n:=n)) 1

private theorem tied {x : Fin n → ℕ} (hn : 2 ≤ n) {c : ℝ}
    (he : ∀ i, (x i:ℝ) = c) : ¬ Function.Injective x := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
  intro hin
  exact hij (hin (Nat.cast_injective (R:=ℝ) ((he i).trans (he j).symm)))

theorem omitted_lower {x : Fin n → ℕ} (hn : 2 ≤ n) (hx : ∀ i, 0 < x i) :
    (n:ℚ)/((n:ℚ)-1) ≤ omittedValue x ∧
      (omittedValue x = (n:ℚ)/((n:ℚ)-1) → ¬ Function.Injective x) := by
  have hp (i : Fin n) : 0 < (x i:ℝ) := by exact_mod_cast hx i
  have hl := omitted_threshold hn hp
  have hF : ((omittedValue x:ℚ):ℝ) =
      ∑ i, (x i:ℝ) / (∑ j ∈ Finset.univ.erase i, (x j:ℝ)) := by
    unfold omittedValue
    push_cast <;> rfl
  have hB : (((n:ℚ)/((n:ℚ)-1):ℚ):ℝ) = (n:ℝ)/((n:ℝ)-1) := by simp
  rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)] at hF
  rw [← hF,← hB] at hl
  refine ⟨by exact_mod_cast hl.1,fun he => tied (x:=x) (c:=(∑ j, (x j:ℝ)) / n) hn ?_⟩
  exact hl.2.mp (congrArg (fun u : ℚ => (u:ℝ)) he)

theorem mean_lower {x : Fin n → ℕ} (hn : 2 ≤ n) (hx : ∀ i, 0 < x i) :
    1 ≤ meanValue x ∧ (meanValue x = 1 → ¬ Function.Injective x) := by
  have hp (i : Fin n) : 0 < (x i:ℝ) := by exact_mod_cast hx i
  have hl := mean_threshold (by omega) hp
  have hF : ((meanValue x:ℚ):ℝ) = meanRatio (fun i => (x i:ℝ)) := by
    unfold meanValue meanRatio
    push_cast <;> rfl
  rw [← hF] at hl
  refine ⟨by exact_mod_cast hl.1,fun he => tied (x:=x) (c:=(∑ j, (x j:ℝ)) / n) hn ?_⟩
  exact hl.2.mp (by rw [he,Rat.cast_one])

private theorem exact_range {F : (Fin n → ℕ) → ℚ} {B : ℚ}
    (hl : ∀ x : Fin n → ℕ, (∀ i, 0 < x i) → B ≤ F x ∧ (F x = B → ¬ Function.Injective x))
    (hp : prim (fun _ : Fin n => 1)) (he : F (fun _ => 1) = B)
    (hg : ∀ R : ℚ, B < R →
      ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ prim x ∧ Function.Injective x ∧ F x = R) :
    sharpRange F B := by
  intro R
  constructor
  · constructor
    · rintro ⟨x,hx,_,rfl⟩
      exact (hl x hx).1
    intro hR
    rcases hR.eq_or_lt with h|h
    · exact ⟨fun _ => 1,fun _ => Nat.zero_lt_one,hp,he.trans h⟩
    obtain ⟨x,hx,hp',_,he'⟩ := hg R h
    exact ⟨x,hx,hp',he'⟩
  refine ⟨?_,hg R⟩
  rintro ⟨x,hx,_,hi,rfl⟩
  exact (hl x hx).1.lt_of_ne (fun h => (hl x hx).2 h.symm hi)

theorem ranges_of_anchor (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K) : ExactRanges := by
  intro n hn
  have h₂ : 2 ≤ n := by omega
  obtain ⟨hp,hm,ho⟩ := endpoints h₂
  constructor
  · refine exact_range (fun _ hx => omitted_lower h₂ hx) hp ?_ ?_
    · unfold omittedValue
      rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
      simpa only [Nat.cast_one] using ho
    intro R hr
    obtain ⟨t,ht⟩ := real_nonempty hn hr
    obtain ⟨x,⟨hx,hi,hprim,_,he⟩,_⟩ :=
      in_window hs hn hr ht (Filter.univ_mem : Set.univ ∈ 𝓝 t) ∅
    refine ⟨x,hx,hprim,hi,?_⟩
    unfold omittedValue
    rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    exact he
  refine exact_range (fun _ hx => mean_lower h₂ hx) hp ?_ ?_
  · unfold meanValue
    simpa only [Nat.cast_one] using hm
  intro R hr
  obtain ⟨t,ht⟩ := mean_nonempty hn hr hs
  obtain ⟨x,hx,hi,hprim,he,_⟩ :=
    mean_window hs hn hr ht (Filter.univ_mem : Set.univ ∈ 𝓝 t) ∅
  exact ⟨x,hx,hprim,hi,he⟩

theorem ranges_of_chart (hc : CrossX.ChartRule) : ExactRanges :=
  ranges_of_anchor (CrossX.anchor_six hc)

theorem ranges_of_ct (ct : G5.CTSk.Corollary13ii) : ExactRanges :=
  ranges_of_anchor (CrossX.anchor_ct ct)

#print axioms omitted_lower
#print axioms mean_lower
#print axioms ranges_of_anchor
#print axioms ranges_of_chart
#print axioms ranges_of_ct
end
end DotsLift.Cloud
