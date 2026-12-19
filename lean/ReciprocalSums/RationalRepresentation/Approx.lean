import ReciprocalSums.RationalRepresentation.Cover
import ReciprocalSums.RationalRepresentation.Avoid
namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Chord ReciprocalSums.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


variable {n : ℕ}

/-- The two rational moments are fixed exactly, even if the real centre has ties.
One can require distinct coordinates and exclude an arbitrary finite list. -/
theorem approximate (hn : 5 ≤ n) (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hg : (n:ℚ)^2 < a*b)
    {y : Fin n → ℝ} (hy : level (a:ℝ) (b:ℝ) y)
    (U : Set (Fin n → ℝ)) (hU : U ∈ 𝓝 y) (f : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℚ, level a b x ∧ Function.Injective x ∧ lift x ∈ U ∧ lift x ∉ f := by
  obtain ⟨i,j,hij,h⟩ := cover hn ha hb hg hs hy
  exact avoid hn hij h U hU f

end
end ReciprocalSums.RationalRepresentation
