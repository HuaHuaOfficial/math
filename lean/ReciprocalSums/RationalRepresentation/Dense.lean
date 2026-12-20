import ReciprocalSums.RationalRepresentation.Approx
import ReciprocalSums.RationalRepresentation.Recover

/-! Finite avoidance is imposed after normalization, so multiples of one tuple
do not count as new solutions.  The topology here is the ordinary real topology. -/
namespace ReciprocalSums.RationalRepresentation
open Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {n : ℕ} {R : ℚ}

/-- The actual sum of ratios, not an unconstrained reciprocal layer. -/
def primitive (R : ℚ) (x : Fin n → ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
  (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, x j) ∧
  (∑ i, (x i:ℚ) / (∑ j ∈ Finset.univ.erase i, (x j:ℚ))) = R

def rays (n : ℕ) (R : ℚ) : Set (Fin n → ℝ) :=
  {t | t ∈ realLevel n R ∧ ∃ x : Fin n → ℕ, primitive R x ∧ natLift x = t}

/-- The image in the normalized real surface is dense and every nonempty
relative open set contains infinitely many distinct images. -/
def Target : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ R : ℚ, (n:ℚ)/((n:ℚ)-1) < R →
    (realLevel n R).Nonempty ∧ realLevel n R ⊆ closure (rays n R) ∧
    ∀ V : Set (Fin n → ℝ), IsOpen V → (realLevel n R ∩ V).Nonempty →
      (rays n R ∩ V).Infinite

theorem denom (hn : 5 ≤ n) {x : Fin n → ℕ} (hx : ∀ i, 0 < x i) (i : Fin n) :
    0 < ∑ j ∈ Finset.univ.erase i, x j := by
  obtain ⟨k,hi,_⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
  exact Finset.sum_pos (fun j _ => hx j)
    ⟨k, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩

variable (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K)
include hs

theorem in_window (hn : 5 ≤ n) (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, primitive R x ∧ natLift x ∈ realLevel n R ∧
      natLift x ∈ s ∧ natLift x ∉ S := by
  obtain ⟨x,hx,hi,hp,he,hr',hu',hS⟩ := recover hn hr ht hu S
    (fun {_ _} ha hb hg {_} hy => approximate hn hs ha hb hg hy)
  exact ⟨x,⟨hx,hi,hp,denom hn hx,he⟩,hr',hu',hS⟩

theorem abundant (hn : 5 ≤ n) (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) :
    (rays n R ∩ s).Infinite := by
  classical
  intro hf
  obtain ⟨x,hx,hy,hz,hne⟩ := in_window hs hn hr ht hu hf.toFinset
  exact hne (hf.mem_toFinset.mpr ⟨⟨hy,x,hx,rfl⟩,hz⟩)

theorem of_anchor : Target := by
  intro n hn R hr
  refine ⟨real_nonempty hn hr, ?_, ?_⟩
  · intro t ht
    apply mem_closure_iff_nhds.mpr
    intro s hu
    obtain ⟨x,hx,hy,hz,_⟩ := in_window hs hn hr ht hu ∅
    exact ⟨_,hz,hy,x,hx,rfl⟩
  intro V hV ho
  obtain ⟨t,ht,htV⟩ := ho
  exact abundant hs hn hr ht (hV.mem_nhds htV)

end
end ReciprocalSums.RationalRepresentation
