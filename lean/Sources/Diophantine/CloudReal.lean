import DotsCloudTile
import Mathlib.Topology.Order.IntermediateValue

/-! The original normalized surface and its open complementary chart.
One polynomial along a single segment supplies a real interior point. -/
namespace DotsLift.Cloud
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {n : ℕ} {R : ℚ}

def realLevel (n : ℕ) (R : ℚ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 < z i ∧ z i < 1) ∧ (∑ i, z i) = 1 ∧
    (∑ i, z i / (1-z i)) = (R:ℝ)}

theorem parameters (hn : 5 ≤ n) (hr : (n:ℚ)/((n:ℚ)-1) < R) :
    0 < (n:ℚ)-1 ∧ 0 < (n:ℚ)+R ∧ (n:ℚ)^2 < ((n:ℚ)-1)*((n:ℚ)+R) := by
  have h5 : (5:ℚ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℚ)-1 := by linarith
  have hR : 0 < R := (div_pos (by linarith : 0 < (n:ℚ)) h₁).trans hr
  refine ⟨h₁,by positivity,?_⟩
  have hh := (div_lt_iff₀ h₁).mp hr
  linarith only [hh]

theorem complement_sums {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z : Fin n → K} {r : K} (h : level ((n:K)-1) ((n:K)+r) z) :
    (∑ i, (1-z i)) = 1 ∧ (∑ i, (1-z i)/(1-(1-z i))) = r := by
  have he (i : Fin n) : (1-z i)/(1-(1-z i)) = (z i)⁻¹-1 := by
    rw [sub_sub_cancel,sub_div,one_div,div_self (h.1 i).ne']
  constructor
  · rw [Finset.sum_sub_distrib,h.2.1]
    simp
  · simp_rw [he]
    rw [Finset.sum_sub_distrib,h.2.2]
    simp

theorem real_complement {z : Fin n → ℝ} (h : z ∈ realLevel n R) :
    level ((n:ℝ)-1) ((n:ℝ)+R) (fun i => 1-z i) := by
  obtain ⟨hz,hs,hr⟩ := h
  refine ⟨fun i => sub_pos.mpr (hz i).2,?_,?_⟩
  · rw [Finset.sum_sub_distrib,hs]
    simp
  · have h₁ (i : Fin n) : (1-z i)⁻¹ = 1 + z i / (1-z i) := by
      have hu := (sub_pos.mpr (hz i).2).ne'
      field_simp
      ring
    simp_rw [h₁]
    rw [Finset.sum_add_distrib,hr]
    simp

theorem complement_real {z : Fin n → ℝ} (h : level ((n:ℝ)-1) ((n:ℝ)+R) z)
    (hz : ∀ i, z i < 1) : (fun i => 1-z i) ∈ realLevel n R :=
  ⟨fun i => ⟨sub_pos.mpr (hz i),sub_lt_self _ (h.1 i)⟩,complement_sums h⟩

private theorem mark_sum (i : Fin n) (u c : ℝ) (f : ℝ → ℝ) :
    (∑ j : Fin n, f (if j=i then u else c)) = f u + ((n:ℝ)-1)*f c := by
  have he (j : Fin n) :
      f (if j=i then u else c) = (if j=i then f u - f c else 0) + f c := by
    split <;> simp
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [nsmul_eq_mul]
  ring

private theorem interior {b : ℝ} (hn : 5 ≤ n)
    (hg : (n:ℝ)^2 < ((n:ℝ)-1)*b) :
    ∃ y : Fin n → ℝ, level ((n:ℝ)-1) b y ∧ ∀ i, y i < 1 := by
  let A := (n:ℝ)-1
  have hn₅ : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have ha : 1 < A := by unfold A;linarith
  have ha' : 0 < A := by linarith
  have hq : 0 < A/n := div_pos ha' hp
  have hq' : A/n < 1 := (div_lt_one hp).mpr (by unfold A;linarith)
  let f : ℝ → ℝ := fun u => (A-u) + A^2*u - b*u*(A-u)
  have hf : Continuous f := by unfold f;fun_prop
  have h₀ : 0 < f 0 := by simpa [f] using ha'
  have h₁ : f (A/n) < 0 := by
    have he : f (A/n) = (A/n)^2 * ((n:ℝ)^2 - A*b) := by
      unfold f A
      field_simp
      ring
    rw [he]
    exact mul_neg_of_pos_of_neg (pow_pos hq 2) (sub_neg.mpr hg)
  obtain ⟨u,hu,hfu⟩ := intermediate_value_Ioo' hq.le hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f (A/n)) (f 0) from ⟨h₁,h₀⟩)
  have hu₀ := hu.1
  have hu₁ := hu.2.trans hq'
  have hsub : 0 < A-u := sub_pos.mpr (hu₁.trans ha)
  let c := (A-u)/A
  have hc : 0 < c := div_pos hsub ha'
  have hc' : c < 1 := (div_lt_one ha').mpr (sub_lt_self _ hu₀)
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨fun j => if j=i then u else c,⟨?_,?_,?_⟩,?_⟩
  · intro j
    change 0 < (if j=i then u else c)
    split <;> assumption
  · have he := mark_sum i u c id
    simp only [id_eq] at he
    rw [he]
    change u + A*c = A
    rw [show A*c = A-u from mul_div_cancel₀ _ ha'.ne']
    ring
  · rw [mark_sum i u c (fun z => z⁻¹)]
    change u⁻¹ + A*((A-u)/A)⁻¹ = b
    change (A-u) + A^2*u - b*u*(A-u) = 0 at hfu
    rw [inv_div]
    field_simp
    linear_combination hfu
  · intro j
    change (if j=i then u else c) < 1
    split <;> assumption

theorem real_nonempty (hn : 5 ≤ n) (hr : (n:ℚ)/((n:ℚ)-1) < R) :
    (realLevel n R).Nonempty := by
  obtain ⟨y,hy,hlt⟩ := interior (b:=(n:ℝ)+R) hn (by
    exact_mod_cast (parameters hn hr).2.2)
  exact ⟨_,complement_real hy hlt⟩

#print axioms parameters
#print axioms complement_sums
#print axioms real_complement
#print axioms complement_real
#print axioms real_nonempty
end
end DotsLift.Cloud
