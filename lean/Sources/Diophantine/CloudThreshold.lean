import DotsCloudMeans
import DotsCloudScore

/-! One identity gives the sharp lower thresholds, including equality,
for the homogeneous mean ratio and the omitted-index sum separately. -/
namespace DotsLift.Cloud
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {n : ℕ}

private theorem total_pos {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ i, 0 < x i) :
    0 < ∑ i, x i :=
  Finset.sum_pos (fun i _ => hx i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩

theorem reciprocal_threshold {x : Fin n → ℝ} {S : ℝ} (hn : 0 < n)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = S) :
    (n:ℝ)^2 ≤ S * (∑ i, (x i)⁻¹) ∧
      (S * (∑ i, (x i)⁻¹) = (n:ℝ)^2 ↔ ∀ i, x i = S / n) := by
  have hS : 0 < S := (total_pos hn hx).trans_eq hs
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let c := S / n
  have hc : 0 < c := div_pos hS hn'
  have hnc : (n:ℝ)*c = S := mul_div_cancel₀ _ hn'.ne'
  have hpoint (i : Fin n) :
      penalty 1 c (x i) = (x i)⁻¹ - c⁻¹ + price c * (x i - c) := by
    rw [point_identity hc (hx i) (show 0 = -price c + 1*price c by ring)]
    ring
  have hsum : (∑ i, penalty 1 c (x i)) = (∑ i, (x i)⁻¹) - (n:ℝ)*c⁻¹ := by
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hs]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hnc,
      sub_self,mul_zero,add_zero]
  have hsq : S*((n:ℝ)*c⁻¹) = (n:ℝ)^2 := by
    rw [← hnc]
    field_simp
  have hgap : S*(∑ i, penalty 1 c (x i)) = S*(∑ i, (x i)⁻¹) - (n:ℝ)^2 := by
    rw [hsum,mul_sub,hsq]
  have hp (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : 0 ≤ penalty 1 c (x i) :=
    div_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) (mul_pos (mul_pos hc hc) (hx i)).le
  constructor
  · rw [← sub_nonneg,← hgap]
    exact mul_nonneg hS.le (Finset.sum_nonneg hp)
  rw [← sub_eq_zero,← hgap,mul_eq_zero,or_iff_right hS.ne']
  constructor
  · intro he i
    by_contra h
    have hgt : 0 < ∑ i, penalty 1 c (x i) := by
      refine Finset.sum_pos' hp ⟨i,Finset.mem_univ _,?_⟩
      exact div_pos (mul_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
        (mul_pos (mul_pos hc hc) (hx i))
    exact hgt.ne' he
  intro h
  exact Finset.sum_eq_zero (fun i _ => by change penalty 1 (S/n) (x i) = 0; simp [penalty,h i])

theorem mean_threshold {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ i, 0 < x i) :
    1 ≤ meanRatio x ∧ (meanRatio x = 1 ↔ ∀ i, x i = (∑ j, x j) / n) := by
  have hn' : 0 < (n:ℝ)^2 := pow_pos (by exact_mod_cast hn : 0 < (n:ℝ)) _
  rw [mean_product,le_div_iff₀ hn',div_eq_iff hn'.ne',one_mul]
  exact reciprocal_threshold hn hx rfl

theorem omitted_threshold {x : Fin n → ℝ} (hn : 2 ≤ n) (hx : ∀ i, 0 < x i) :
    (n:ℝ)/((n:ℝ)-1) ≤ (∑ i, x i / (∑ j ∈ Finset.univ.erase i, x j)) ∧
    ((∑ i, x i / (∑ j ∈ Finset.univ.erase i, x j)) = (n:ℝ)/((n:ℝ)-1) ↔
      ∀ i, x i = (∑ j, x j) / n) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hn₁ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : 0 < (n:ℝ)-1 := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  let S := ∑ i, x i
  let y := fun i => S-x i
  have he (i : Fin n) : (∑ j ∈ Finset.univ.erase i, x j) = y i :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  have hy (i : Fin n) : 0 < y i := by
    obtain ⟨j,hj⟩ := exists_ne i
    rw [← he]
    exact Finset.sum_pos (fun j _ => hx j)
      ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  have hys : (∑ i, y i) = ((n:ℝ)-1)*S := by
    unfold y
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_mul,one_mul]
  have hpoint (i : Fin n) : x i / y i = S * (y i)⁻¹ - 1 := by
    rw [← div_eq_mul_inv,← div_self (hy i).ne',← sub_div]
    change x i / y i = (S-(S-x i)) / y i
    rw [sub_sub_cancel]
  simp_rw [he,hpoint]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  obtain ⟨hb,hc⟩ := reciprocal_threshold (by omega) hy hys
  rw [div_le_iff₀ hn₂,eq_div_iff hn₂.ne']
  have hz (i : Fin n) : y i = ((n:ℝ)-1)*S/n ↔ x i = S/n := by
    unfold y
    rw [eq_div_iff hn₀.ne',eq_div_iff hn₀.ne']
    constructor <;> intro h <;> linarith only [h]
  constructor
  · linarith only [hb]
  change _ ↔ ∀ i, x i = S/n
  simp_rw [← hz]
  rw [← hc]
  constructor <;> intro h <;> linarith only [h]

theorem endpoints (hn : 2 ≤ n) :
    prim (fun _ : Fin n => 1) ∧ meanRatio (fun _ : Fin n => (1:ℚ)) = 1 ∧
      (∑ i : Fin n, (1:ℚ) / (∑ _j ∈ Finset.univ.erase i, (1:ℚ))) = (n:ℚ)/((n:ℚ)-1) := by
  have hn' : 0 < n := by omega
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have he : ∀ _i : Fin n, (1:ℝ) = (∑ _j : Fin n, (1:ℝ)) / n := by
    intro i
    simp [nsmul_eq_mul,hn₀.ne']
  refine ⟨Nat.eq_one_of_dvd_one (Finset.gcd_dvd (f:=fun _ : Fin n => 1)
    (Finset.mem_univ (⟨0,hn'⟩ : Fin n))),?_,?_⟩
  · have h := (mean_threshold (x:=fun _ => 1) hn' (fun _ => one_pos)).2.mpr he
    apply Rat.cast_injective (α:=ℝ)
    simpa [meanRatio] using h
  · have h := (omitted_threshold (x:=fun _ => 1) hn (fun _ => one_pos)).2.mpr he
    apply Rat.cast_injective (α:=ℝ)
    push_cast
    exact h

#print axioms reciprocal_threshold
#print axioms mean_threshold
#print axioms omitted_threshold
#print axioms endpoints
end
end DotsLift.Cloud
