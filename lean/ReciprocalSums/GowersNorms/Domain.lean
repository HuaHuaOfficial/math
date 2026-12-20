import ReciprocalSums.GowersNorms.Moment
import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeBoundary

/-! The centered integer moment of a weight supported in [1,H] equals the
actual sum over ReciprocalSums.Diophantine.IntervalCube.Between, with precisely the original vertices. -/
open Finset ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.IntervalCube ReciprocalSums.MeanValues.Lattice
open scoped Classical BigOperators
noncomputable section
namespace ReciprocalSums.MeanValues.Cube
variable {r X H : ℕ}

def indexSet (v : Vertex r) := univ.filter (fun i => v i = true)

theorem eval_index (v : Vertex r) (z : Point r ℤ) :
    eval v z = atVertex z (indexSet v) := by
  rw [atVertex,indexSet,sum_filter]
  rfl

theorem index_surjective (r : ℕ) : Function.Surjective (indexSet (r := r)) := by
  intro S
  refine ⟨fun i => decide (i ∈ S),?_⟩
  ext i
  simp [indexSet]

theorem between_iff (z : Point r ℤ) :
    Between 1 H z ↔ ∀ v : Vertex r, 1 ≤ eval v z ∧ eval v z ≤ (H:ℤ) := by
  constructor
  · intro h v
    rw [eval_index]
    exact h _
  · intro h S
    obtain ⟨v,rfl⟩ := index_surjective r S
    rw [← eval_index]
    exact h v

theorem between_ambient (hx : H ≤ X) {z : Point r ℤ} (h : Between 1 H z) :
    z ∈ ambient r X := by
  have h0 := h ∅
  simp only [atVertex,sum_empty,add_zero] at h0
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  have hi := h {i}
  simp only [atVertex,sum_singleton] at hi
  exact mem_Icc.mpr ⟨by omega,by omega⟩

def valid (r H : ℕ) := (ambient r H).filter (Between 1 H)

theorem mem_valid {z : Point r ℤ} : z ∈ valid r H ↔ Between 1 H z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨between_ambient le_rfl h,h⟩⟩

theorem valid_card (r H : ℕ) : (valid r H).card ≤ (2*H+1)*(4*H+1)^r := by
  refine (card_le_card (show valid r H ⊆ ambient r H from filter_subset ..)).trans_eq ?_
  rw [ambient,card_product,short_card,direction_card,show 2*(2*H)=4*H by ring]

def restrict (H : ℕ) (f : ℤ → ℝ) (x : ℤ) := if 1 ≤ x ∧ x ≤ (H:ℤ) then f x else 0

theorem restrict_confined (h : H ≤ X) (f : ℤ → ℝ) :
    confined X (realWeight (restrict H f)) := by
  intro x hx
  by_contra he
  have hn : ¬(1 ≤ x ∧ x ≤ (H:ℤ)) := by omega
  exact hx (by simp [realWeight,restrict,hn])

theorem raw_valid (h : H ≤ X) (r : ℕ) (f : ℤ → ℝ) :
    raw r X (restrict H f) = ∑ z ∈ valid r H, cubeProd f z := by
  have hs : valid r H ⊆ ambient r X := fun _ hz => between_ambient h (mem_valid.mp hz)
  unfold raw
  rw [← sum_subset hs (by
    intro z _ hz
    have hn := mt (between_iff z).mpr (mt mem_valid.mpr hz)
    obtain ⟨v,hv⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ v) (by simp [restrict,hv]))]
  refine sum_congr rfl ?_
  intro z hz
  refine prod_congr rfl ?_
  intro v _
  exact ite_eq_left ((between_iff z).mp (mem_valid.mp hz) v)

theorem moment_valid (h : H ≤ X) (r : ℕ) (f : ℤ → ℝ) :
    integerMoment X r (realWeight (restrict H f)) =
      ∑ z ∈ valid (r+1) H, cubeProd f z := by
  rw [moment_raw (restrict_confined h f),raw_valid h]

end ReciprocalSums.MeanValues.Cube
