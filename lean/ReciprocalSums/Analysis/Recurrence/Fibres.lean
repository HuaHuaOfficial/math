import ReciprocalSums.Analysis.Recurrence.Aggregate
open ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.StrictRecurrence
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff


def window (H j : ℕ) : Finset ℕ := Ioc (cut H) (H / 2^j)

def trim (H j : ℕ) (δ : ℝ) (E : Pairs) : Pairs :=
  E.filter (fun z => δ/2 * (2:ℝ)^j < (len H (cut H) j z.1 z.2:ℝ))

theorem window_size (H j : ℕ) : ((window H j).card:ℝ) ≤ (H:ℝ)/2^j := by
  have hi : (window H j).card ≤ H/2^j := by rw [window,Nat.card_Ioc]; exact Nat.sub_le _ _
  apply (Nat.cast_le.mpr hi).trans
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self H (2^j))

theorem trimmed_le (H j : ℕ) (E : Pairs)
    (hs : E ⊆ window H j ×ˢ window H j) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ((trim H j δ E).card:ℝ) ≤ δ/2 * ((H:ℝ)/2^j)^2) :
    (2:ℝ)^j * mass H j E ≤ δ * (H:ℝ)^2 := by
  let B := trim H j δ E
  let X := (H:ℝ)/2^j
  let M := (2:ℝ)^j
  have he : (E.card:ℝ) ≤ X^2 := by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_product,Nat.cast_mul,←sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (window_size H j) 2
  have hm : 0 < M := by unfold M; positivity
  have hsum : mass H j E ≤ (E.card:ℝ) * (δ/2*M) + (B.card:ℝ) * M := by
    calc
      _ ≤ ∑ z ∈ E, (δ/2*M + if δ/2*M < (len H (cut H) j z.1 z.2:ℝ) then M else 0) := by
        refine sum_le_sum fun z _ => ?_
        split
        · exact (show (len H (cut H) j z.1 z.2:ℝ) ≤ M by unfold M;exact_mod_cast len_le_pow _ _ _ _ _).trans
            (le_add_of_nonneg_left (by positivity))
        · rw [add_zero]
          exact le_of_not_gt (by assumption)
      _ = _ := by rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];rfl
  calc
    _ ≤ M * (X^2 * (δ/2*M) + (δ/2 * X^2) * M) :=
      mul_le_mul_of_nonneg_left (hsum.trans (add_le_add
        (mul_le_mul_of_nonneg_right he (by positivity)) (mul_le_mul_of_nonneg_right hc hm.le))) hm.le
    _ = _ := by unfold X M;field_simp; ring

def row (I : Finset ℕ) (B : Pairs) (a : ℕ) := I.filter (fun b => (a,b) ∈ B)

def heavy (I : Finset ℕ) (B : Pairs) (t : ℝ) :=
  I.filter (fun a => t < ((row I B a).card:ℝ))

theorem sum_rows (I : Finset ℕ) (B : Pairs) (hB : B ⊆ I ×ˢ I) :
    (B.card:ℝ) = ∑ a ∈ I, ((row I B a).card:ℝ) := by
  have he : (I ×ˢ I).filter (fun z => z ∈ B) = B := by
    ext z
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hB h,h⟩⟩
  calc
    _ = ∑ z ∈ (I ×ˢ I).filter (fun z => z ∈ B), (1:ℝ) := by simp [he]
    _ = _ := by
      rw [sum_filter,sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl

theorem heavy_le (I : Finset ℕ) (B : Pairs) (hB : B ⊆ I ×ˢ I)
    {t X : ℝ} (ht : 0 ≤ t) (hX : (I.card:ℝ) ≤ X)
    (hh : ((heavy I B t).card:ℝ) ≤ t) : (B.card:ℝ) ≤ 2*t*X := by
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  rw [sum_rows I B hB]
  calc
    _ ≤ ∑ a ∈ I, (t + if t < ((row I B a).card:ℝ) then X else 0) := by
      refine sum_le_sum fun a _ => ?_
      split
      · exact ((Nat.cast_le.mpr (card_filter_le _ _)).trans hX).trans (le_add_of_nonneg_left ht)
      · rw [add_zero]
        exact le_of_not_gt (by assumption)
    _ = (I.card:ℝ)*t + ((heavy I B t).card:ℝ)*X := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rfl
    _ ≤ X*t+t*X := add_le_add (mul_le_mul_of_nonneg_right hX ht) (mul_le_mul_of_nonneg_right hh hx)
    _ = _ := by ring

def crowded (H j : ℕ) (δ : ℝ) (E : Pairs) :=
  heavy (window H j) (trim H j δ E) (δ / 4 * ((H:ℝ)/2^j))

theorem sparse_le (H j : ℕ) (E : Pairs)
    (hs : E ⊆ window H j ×ˢ window H j) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ((crowded H j δ E).card:ℝ) ≤ δ / 4 * ((H:ℝ)/2^j)) :
    (2:ℝ)^j * mass H j E ≤ δ * (H:ℝ)^2 := by
  apply trimmed_le H j E hs hd
  have hb : trim H j δ E ⊆ window H j ×ˢ window H j := (filter_subset _ _).trans hs
  exact (heavy_le _ _ hb (by positivity) (window_size H j) hc).trans_eq (by ring)
end ReciprocalSums.StrictRecurrence
