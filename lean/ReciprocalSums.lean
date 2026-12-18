import RationalLevelSets
import G5Boundary

/-! The three functions of Theorem 1.3, with normalized witnesses.
The density theorem is imported from the frozen proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ReciprocalSums
open Set Topology

variable {n : ℕ}

def productValue (x : Fin n → ℕ) : ℚ :=
  (∑ i, (x i : ℚ)) * (∑ i, (x i : ℚ)⁻¹)

def productLevel (n : ℕ) (K : ℚ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ (∑ i, y i) = 1 ∧
    (∑ i, y i) * (∑ i, (y i)⁻¹) = (K : ℝ)}

def productRays (n : ℕ) (K : ℚ) : Set (Fin n → ℝ) :=
  {y | y ∈ productLevel n K ∧ ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧
    Function.Injective x ∧ Finset.univ.gcd x = 1 ∧ productValue x = K ∧ natLift x = y}

theorem scale_eq (hn : 0 < n) (K : ℚ) (x : Fin n → ℕ) :
    meanValue x = K / (n:ℚ)^2 ↔ productValue x = K := by
  have hn' : (n : ℚ)^2 ≠ 0 := by positivity
  unfold meanValue productValue
  rw [mean_product, div_left_inj₀ hn']

theorem level_eq (hn : 0 < n) (K : ℚ) :
    productLevel n K = meanLevel n (K / (n:ℚ)^2) := by
  have hn' : (n : ℝ)^2 ≠ 0 := by positivity
  ext y
  simp only [productLevel, meanLevel, Set.mem_ofPred_eq, mean_product,
    Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, div_left_inj₀ hn']

theorem rays_eq (hn : 0 < n) (K : ℚ) :
    productRays n K = meanRays n (K / (n:ℚ)^2) := by
  ext y
  simp only [productRays, meanRays, Set.mem_ofPred_eq, level_eq hn K]
  change (_ ∧ ∃ x : Fin n → ℕ, _ ∧ _ ∧ _ ∧ productValue x = K ∧ _) ↔
    (_ ∧ ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      meanValue x = K / (n:ℚ)^2 ∧ natLift x = y)
  simp only [scale_eq hn K, prim]

theorem product_range (hn : 5 ≤ n) :
    sharpRange (productValue (n:=n)) ((n:ℚ)^2) := by
  intro K
  have hpos : 0 < (n : ℚ)^2 := by positivity
  have h := (full_extension.2.2 n hn).2 (K / (n:ℚ)^2)
  simpa only [scale_eq (by omega : 0 < n) K, le_div_iff₀ hpos, lt_div_iff₀ hpos,
    one_mul] using h

theorem product_density (hn : 5 ≤ n) {K : ℚ} (hk : (n:ℚ)^2 < K) :
    (productLevel n K).Nonempty ∧ productLevel n K ⊆ closure (productRays n K) ∧
    ∀ V : Set (Fin n → ℝ), IsOpen V → (productLevel n K ∩ V).Nonempty →
      (productRays n K ∩ V).Infinite := by
  have hp : 0 < n := by omega
  rw [level_eq hp K, rays_eq hp K]
  apply full_extension.2.1 n hn
  rw [lt_div_iff₀ (by positivity : 0 < (n:ℚ)^2), one_mul]
  exact hk

private theorem tied_primitive {x : Fin n → ℕ} (h : prim x)
    {c : ℝ} (hc : ∀ i, (x i : ℝ) = c) : x = fun _ => 1 := by
  funext i
  apply Nat.eq_one_of_dvd_one
  have hd : x i ∣ Finset.univ.gcd x := by
    apply Finset.dvd_gcd
    intro j _
    have he : x i = x j := Nat.cast_injective (R:=ℝ) ((hc i).trans (hc j).symm)
    exact dvd_of_eq he
  rwa [show Finset.univ.gcd x = 1 from h] at hd

theorem unique_endpoints (hn : 5 ≤ n) {x : Fin n → ℕ}
    (hx : ∀ i, 0 < x i) (hp : prim x)
    (h : omittedValue x = (n:ℚ)/((n:ℚ)-1) ∨ meanValue x = 1 ∨
         productValue x = (n:ℚ)^2) :
    x = fun _ => 1 := by
  have h0 : 0 < n := by omega
  have hx' (i : Fin n) : 0 < (x i : ℝ) := by exact_mod_cast hx i
  rcases h with h | h
  · apply tied_primitive hp
      (c := (∑ i, (x i : ℝ)) / n)
    apply (omitted_threshold (by omega : 2 ≤ n) hx').2.mp
    have he := congrArg (fun r : ℚ => (r:ℝ)) h
    unfold omittedValue at he
    rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)] at he
    push_cast at he
    exact he
  · have hm : meanValue x = 1 := by
      rcases h with h | h
      · exact h
      · rw [(scale_eq h0 _ x).mpr h, div_self (by positivity : (n:ℚ)^2 ≠ 0)]
    apply tied_primitive hp (c := (∑ i, (x i : ℝ)) / n)
    apply (mean_threshold h0 hx').2.mp
    have he := congrArg (fun r : ℚ => (r:ℝ)) hm
    unfold meanValue meanRatio at he
    push_cast at he
    exact he

/-- The three ranges, the unique primitive endpoints and the three
density statements. Each open window is intersected with its own level. -/
theorem theorem_1_3 :
    Target ∧ MeanTarget ∧ ExactRanges ∧
    ∀ n : ℕ, 5 ≤ n →
      sharpRange (productValue (n:=n)) ((n:ℚ)^2) ∧
      (∀ x : Fin n → ℕ, (∀ i, 0 < x i) → prim x →
        (omittedValue x = (n:ℚ)/((n:ℚ)-1) ∨ meanValue x = 1 ∨
          productValue x = (n:ℚ)^2) → x = fun _ => 1) ∧
      ∀ K : ℚ, (n:ℚ)^2 < K →
        (productLevel n K).Nonempty ∧ productLevel n K ⊆ closure (productRays n K) ∧
        ∀ V : Set (Fin n → ℝ), IsOpen V → (productLevel n K ∩ V).Nonempty →
          (productRays n K ∩ V).Infinite :=
  ⟨full_extension.1, full_extension.2.1, full_extension.2.2,
   fun _ hn => ⟨product_range hn, fun _ => unique_endpoints hn, fun _ => product_density hn⟩⟩


/-- Section 11.3. The nonzero square factor determines the representative
used for the Hilbert symbol when H9 is a square. -/
theorem H25_representative {κ w : ℚ} (hk : 25 < κ)
    (hw : w^2 = (κ-9)*(κ-1)) :
    ∃ c : ℚ, c ≠ 0 ∧
      (κ-25)*(κ-1) = ((κ-9)*(κ-25))*c^2 := by
  have h9 : 0 < κ-9 := by linarith
  have h1 : 0 < κ-1 := by linarith
  have hw' : w ≠ 0 := by
    intro h
    have : 0 < w^2 := by rw [hw]; exact mul_pos h9 h1
    exact (ne_of_gt this) (by rw [h]; norm_num)
  refine ⟨w/(κ-9), div_ne_zero hw' h9.ne', ?_⟩
  rw [div_pow, hw]
  field_simp

/-- The numerator of the difference after dividing -γ by p=r/s.
This identity is over the integers, before reduction modulo s. -/
theorem divided_unit (I J r s : ℤ) :
    -49 * I * (s-r) * (16*s-9*r) - 49 * (9*r*(J*s-I*r)) =
      49*s*(25*I*r-16*I*s-9*J*r) := by ring

/-- Multiplication by x+y√D in the basis (1,√D) multiplies the
determinant of two coefficient rows by the field norm. -/
theorem determinant_norm (a b c d x y D : ℚ) :
    (a*x+b*y)*(c*D*y+d*x) - (a*D*y+b*x)*(c*x+d*y) =
      (a*d-b*c)*(x^2-D*y^2) := by ring

#print axioms H25_representative
#print axioms divided_unit
#print axioms determinant_norm


/-- The two definitions of the denominator agree term by term. -/
theorem omit_eq (x : Fin n → ℕ) : omittedValue x = Reciprocal.value x := by
  unfold omittedValue Reciprocal.value
  apply Finset.sum_congr rfl
  intro i hi
  rw [eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ
    (fun j => (x j : ℚ)) hi)]

/-- Theorem 1.2 including the full four-variable family. -/
theorem theorem_1_2 :
    Reciprocal.Universal 5 ∧
    (∀ g : ℕ, Reciprocal.Universal g → 5 ≤ g) ∧
    ∀ s : ℕ, 0 < s → s % 4 ≠ 2 → ∀ x : Fin 4 → ℕ, (∀ i, 0 < x i) →
      omittedValue x ≠ 12*(s:ℚ)^2-4 := by
  refine ⟨?_, fun _ h => Reciprocal.threshold_lower h, ?_⟩
  · intro n hn N hN
    have hn' : (5:ℚ) ≤ n := by exact_mod_cast hn
    have hN' : (2:ℚ) ≤ N := by exact_mod_cast hN
    have h : (n:ℚ)/((n:ℚ)-1) ≤ N := by
      apply le_trans _ hN'
      rw [div_le_iff₀ (by linarith : 0 < (n:ℚ)-1)]
      linarith
    obtain ⟨x,hx,_,he⟩ := (((theorem_1_3.2.2.1 n hn).1 (N:ℚ)).1).mpr h
    exact ⟨x,hx,(omit_eq x).symm.trans he⟩
  · intro s _ hs x hx
    rw [omit_eq]
    exact Reciprocal.original_four_family s hs x hx

#print axioms theorem_1_2

#print axioms product_range
#print axioms product_density
#print axioms unique_endpoints
#print axioms theorem_1_3
end ReciprocalSums
end

