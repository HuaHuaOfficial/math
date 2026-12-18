import DotsCloudClear
import DotsCloudPad

/-! An independent homogeneous corollary.  The arithmetic/harmonic
mean ratio is not the sum of omitted-denominator fractions. -/
namespace DotsLift.Cloud
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {n : ℕ} {R : ℚ}

/-- Literal quotient of the arithmetic and harmonic means. -/
def meanRatio {K : Type*} [Field K] (x : Fin n → K) : K :=
  ((∑ i, x i) / (n:K)) / ((n:K) / (∑ i, (x i)⁻¹))

def meanLevel (n : ℕ) (R : ℚ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ (∑ i, z i) = 1 ∧ meanRatio z = (R:ℝ)}

theorem mean_product {K : Type*} [Field K] (x : Fin n → K) :
    meanRatio x = (∑ i, x i) * (∑ i, (x i)⁻¹) / (n:K)^2 := by
  simp only [meanRatio,div_eq_mul_inv,pow_two,mul_inv_rev,inv_inv]
  ring

theorem mean_scale {K : Type*} [Field K] (x : Fin n → K) {c : K} (hc : c ≠ 0) :
    meanRatio (fun i => c * x i) = meanRatio x := by
  rw [mean_product,mean_product]
  simp_rw [mul_inv_rev]
  rw [← Finset.mul_sum,← Finset.sum_mul]
  congr 1
  calc
    _ = (c*c⁻¹)*((∑ i, x i)*(∑ i, (x i)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc,one_mul]

theorem mean_cast (x : Fin n → ℚ) :
    meanRatio (lift x) = ((meanRatio x : ℚ) : ℝ) := by
  simp [meanRatio,lift]

private theorem mean_chart (hn : 5 ≤ n) {t : Fin n → ℝ} :
    t ∈ meanLevel n R ↔ level (1:ℝ) ((n:ℝ)^2*(R:ℝ)) t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rintro ⟨hp,hs,hm⟩
    rw [mean_product,hs,one_mul,div_eq_iff (pow_pos hn' 2).ne',mul_comm (R:ℝ)] at hm
    exact ⟨hp,hs,hm⟩
  · rintro ⟨hp,hs,hm⟩
    refine ⟨hp,hs,?_⟩
    rw [mean_product,hs,one_mul,hm,mul_comm ((n:ℝ)^2),mul_div_cancel_right₀ _ (pow_pos hn' 2).ne']

private theorem mean_parameters (hn : 5 ≤ n) (hr : 1 < R) :
    0 < (n:ℚ)^2*R ∧ (n:ℚ)^2 < 1*((n:ℚ)^2*R) := by
  have h₀ : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hp := pow_pos h₀ 2
  rw [one_mul]
  exact ⟨mul_pos hp (zero_lt_one.trans hr),lt_mul_of_one_lt_right hp hr⟩

private theorem mean_mem_of_chart (hn : 5 ≤ n) {x : Fin n → ℚ}
    (h : level 1 ((n:ℚ)^2*R) x) : lift x ∈ meanLevel n R := by
  apply (mean_chart hn).mpr
  simpa only [Rat.cast_one,Rat.cast_natCast,Rat.cast_mul,pow_two] using h.cast

theorem mean_nonempty (hn : 5 ≤ n) (hr : 1 < R)
    (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K) :
    (meanLevel n R).Nonempty := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    exact (zero_ne_one : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  obtain ⟨hb,hg⟩ := mean_parameters hn hr
  obtain ⟨_,x,rfl,hx,_⟩ := start hn i j hij zero_lt_one hb hg hs
  exact ⟨_,mean_mem_of_chart hn hx⟩

private theorem mean_decode (hn : 5 ≤ n) {x : Fin n → ℕ}
    (hp : ∀ i, 0 < x i) (h : natLift x ∈ meanLevel n R) :
    meanRatio (fun i => (x i:ℚ)) = R := by
  have hs : 0 < ∑ i, (x i:ℝ) :=
    Finset.sum_pos (fun i _ => by exact_mod_cast hp i)
      ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have he : natLift x = (fun i => (∑ j, (x j:ℝ))⁻¹ * lift (fun j => (x j:ℚ)) i) := by
    funext i
    simp [natLift,lift,div_eq_mul_inv,mul_comm]
  have hm := h.2.2
  rw [he,mean_scale _ (inv_ne_zero hs.ne'),mean_cast] at hm
  exact Rat.cast_injective (α:=ℝ) hm

theorem mean_dense (hn : 5 ≤ n) (hr : 1 < R) {t : Fin n → ℝ} (ht : t ∈ meanLevel n R)
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 t) (S : Finset (Fin n → ℝ))
    (h : ∀ {a b : ℚ}, 0 < a → 0 < b → (n:ℚ)^2 < a*b →
      ∀ {y : Fin n → ℝ}, level (a:ℝ) (b:ℝ) y →
        ∀ V ∈ 𝓝 y, ∀ f : Finset (Fin n → ℝ), ∃ x : Fin n → ℚ,
          level a b x ∧ Function.Injective x ∧ lift x ∈ V ∧ lift x ∉ f) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R ∧ natLift x ∈ meanLevel n R ∧
      natLift x ∈ U ∧ natLift x ∉ S := by
  obtain ⟨hb,hg⟩ := mean_parameters hn hr
  have h₀ : level ((1:ℚ):ℝ) (((n:ℚ)^2*R:ℚ):ℝ) t := by
    simpa only [Rat.cast_one,Rat.cast_natCast,Rat.cast_mul,pow_two] using (mean_chart hn).mp ht
  obtain ⟨z,hz,hin,hV,hS⟩ := h zero_lt_one hb hg h₀ U hU S
  obtain ⟨x,hx,hi,hp,he,_⟩ := «clear» hz.1 hz.2.1 hin
  have hm : natLift x ∈ meanLevel n R := by rw [he]; exact mean_mem_of_chart hn hz
  exact ⟨x,hx,hi,hp,mean_decode hn hx hm,hm,by rw [he];exact hV,by rw [he];exact hS⟩

/-- On the unnormalized positive cone use the single dilation prescribed
by the target.  The finite excluded set still lives on rays of sum one. -/
theorem scaled_dense (hn : 5 ≤ n) (hr : 1 < R) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (htR : meanRatio t = (R:ℝ))
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 t) (S : Finset (Fin n → ℝ))
    (h : ∀ {a b : ℚ}, 0 < a → 0 < b → (n:ℚ)^2 < a*b →
      ∀ {y : Fin n → ℝ}, level (a:ℝ) (b:ℝ) y →
        ∀ V ∈ 𝓝 y, ∀ f : Finset (Fin n → ℝ), ∃ x : Fin n → ℚ,
          level a b x ∧ Function.Injective x ∧ lift x ∈ V ∧ lift x ∉ f) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      meanRatio (fun i => (x i:ℚ)) = R ∧ natLift x ∈ meanLevel n R ∧
      (fun i => (∑ j, t j) * natLift x i) ∈ U ∧ natLift x ∉ S := by
  let c := ∑ i, t i
  have hc : 0 < c := Finset.sum_pos (fun i _ => ht i) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let z := fun i => c⁻¹ * t i
  have hz : z ∈ meanLevel n R := by
    refine ⟨fun i => mul_pos (inv_pos.mpr hc) (ht i),?_,?_⟩
    · unfold z
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hc.ne'
    · exact (mean_scale t (inv_ne_zero hc.ne')).trans htR
  let F : (Fin n → ℝ) → Fin n → ℝ := fun x i => c * x i
  have hF : Continuous F := by unfold F;fun_prop
  have he : F z = t := by
    funext i
    exact mul_inv_cancel_left₀ hc.ne' _
  have hw : F ⁻¹' U ∈ 𝓝 z := hF.continuousAt.preimage_mem_nhds (by rwa [he])
  exact mean_dense hn hr hz hw S h

#print axioms mean_product
#print axioms mean_scale
#print axioms mean_cast
#print axioms mean_nonempty
#print axioms mean_dense
#print axioms scaled_dense
end
end DotsLift.Cloud
