import RootDisjointBlocks

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootSieveDivisors
open G5.RootDisjointBlocks G5.RootBlockPolynomial

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (B : J → Finset ℕ)

def parts (q : ∀ j, Finset (B j)) (j : J) : Finset ℕ := (q j).image Subtype.val

lemma parts_subset (q : ∀ j, Finset (B j)) (j : J) : parts B q j ⊆ B j := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  exact a.property

theorem parts_injective : Function.Injective (parts B) := by
  intro q r h
  funext j
  apply Finset.ext
  intro p
  have hj := congrFun h j
  constructor
  · intro hp
    have hp' : p.val ∈ parts B q j := Finset.mem_image_of_mem Subtype.val hp
    rw [hj] at hp'
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hp'
    have he' : a = p := Subtype.ext he
    simpa [he'] using ha
  · intro hp
    have hp' : p.val ∈ parts B r j := Finset.mem_image_of_mem Subtype.val hp
    rw [← hj] at hp'
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hp'
    have he' : a = p := Subtype.ext he
    simpa [he'] using ha

def divisor (q : ∀ j, Finset (B j)) : ℕ := ∏ p ∈ assembled (parts B q), p

theorem divisor_injective
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hprime : ∀ j p, p ∈ B j → p.Prime) : Function.Injective (divisor B) := by
  intro q r h
  apply parts_injective B
  exact product_assembled_injective B _ _ hB hprime (parts_subset B q) (parts_subset B r) h

theorem divisor_product (q : ∀ j, Finset (B j))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    divisor B q = ∏ j, ∏ p ∈ parts B q j, p := by
  unfold divisor assembled
  apply Finset.prod_biUnion
  intro i hi j hj hij
  exact (hB i j hij).mono (parts_subset B q i) (parts_subset B q j)

theorem divisor_pos (q : ∀ j, Finset (B j))
    (hprime : ∀ j p, p ∈ B j → p.Prime) : 0 < divisor B q := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
  exact (hprime j p (parts_subset B q j hpj)).pos

theorem sum_over_divisors (T : Finset (∀ j, Finset (B j)))
    (w : (∀ j, Finset (B j)) → ℝ) (F : ℕ → ℝ) (D : ℕ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hprime : ∀ j p, p ∈ B j → p.Prime)
    (hD : ∀ q ∈ T, divisor B q ≤ D)
    (hF : ∀ d ∈ Finset.Icc 1 D, 0 ≤ F d)
    (hw : ∀ q ∈ T, w q ≤ F (divisor B q)) :
    (∑ q ∈ T, w q) ≤ ∑ d ∈ Finset.Icc 1 D, F d := by
  have hi := divisor_injective B hB hprime
  calc
    (∑ q ∈ T, w q) ≤ ∑ q ∈ T, F (divisor B q) := Finset.sum_le_sum hw
    _ = ∑ d ∈ T.image (divisor B), F d :=
      (Finset.sum_image (fun q hq r hr h => hi h)).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 D, F d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_Icc.mpr ⟨divisor_pos B q hprime,hD q hq⟩
      · intro d hd hn
        exact hF d hd

end G5.RootSieveDivisors

#print axioms G5.RootSieveDivisors.divisor_injective
#print axioms G5.RootSieveDivisors.divisor_product
#print axioms G5.RootSieveDivisors.sum_over_divisors
