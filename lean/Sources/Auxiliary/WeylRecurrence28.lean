import Shell24

/-!
# Quantitative Fiber Pigeonhole, Bohr Recurrence & Weyl Differencing Engine (Zero-`sorry`)

**Compilation status**: NOT COMPILED in this sandbox (Lean 4.36.0 and Mathlib are not installed
in the sandbox VM). Imports `Shell24` to stay inside the existing `CP24`/`CP26`/`CP27` build graph.

## Main Results (Step 5 of B2 Resonance Transfer)
1. `exists_dense_fiber`: if `E ⊆ I ×ˢ J` has density `≥ δ` (`δ * #I * #J ≤ #E`) and `I.Nonempty`,
   there exists `a ∈ I` whose fiber `{b ∈ J : (a, b) ∈ E}` has size `≥ δ * #J`.
2. `exists_small_gap_in_Ioc`: for any `F ⊆ Ioc V (V + N)` with `2 ≤ F.card`, there exist
   `b₁ < b₂` in `F` with `(b₂ - b₁) * (F.card - 1) ≤ N`.
3. `linear_bohr_recurrence`: exact quantitative step-1 Bohr recurrence — if `F ⊆ Ioc V (V + N)`
   with `2 ≤ F.card` satisfies `‖b * β + φ‖_{ℝ/ℤ} ≤ ε` on `F`, then there exists `0 < q` with
   `q * (F.card - 1) ≤ N` such that `‖q * β‖_{ℝ/ℤ} ≤ 2 * ε`.
4. `exists_dense_weyl_shift`: exact inductive Weyl differencing step for arbitrary degree `k` —
   if `F ⊆ Ioc V (V + N)` with `2 ≤ F.card` and `1 ≤ N` satisfies `‖P b‖_{ℝ/ℤ} ≤ ε` on `F`,
   then there exists `h ∈ Ioc 0 N` such that the shifted intersection `F_h = {a ∈ F : a + h ∈ F}`
   satisfies `F.card * (F.card - 1) ≤ 2 * N * F_h.card` and `‖P (a + h) - P a‖_{ℝ/ℤ} ≤ 2 * ε`
   for all `a ∈ F_h`.
-/

open Finset
open scoped Classical BigOperators

noncomputable section
namespace CP28
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- **Bilinear Fiber Pigeonhole**:
If `E ⊆ I ×ˢ J` satisfies `δ * #I * #J ≤ #E` and `I.Nonempty`, then some `a ∈ I` has fiber
`E.filter (fun z => z.1 = a)` of cardinality `≥ δ * #J`. -/
theorem exists_dense_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} {E : Finset (α × β)} {δ : ℝ}
    (hI : I.Nonempty) (hsub : E ⊆ I ×ˢ J)
    (hdens : δ * (I.card : ℝ) * (J.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ a ∈ I, δ * (J.card : ℝ) ≤ ((E.filter (fun z => z.1 = a)).card : ℝ) := by
  have hsum_nat : ∑ a ∈ I, (E.filter (fun z => z.1 = a)).card = E.card := by
    rw [← card_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨a, _, hz, _⟩; exact hz
      · intro hz
        exact ⟨z.1, (mem_product.mp (hsub hz)).1, hz, rfl⟩
    · intro a₁ _ a₂ _ hne
      apply Finset.disjoint_left.mpr
      intro z hz₁ hz₂
      exact hne ((mem_filter.mp hz₁).2.symm.trans (mem_filter.mp hz₂).2)
  have hsum : ∑ a ∈ I, ((E.filter (fun z => z.1 = a)).card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast hsum_nat
  by_contra hall
  have hlt : ∀ a ∈ I, ((E.filter (fun z => z.1 = a)).card : ℝ) < δ * (J.card : ℝ) := by
    intro a ha
    by_contra hge
    exact hall ⟨a, ha, le_of_not_gt hge⟩
  have hstrict : ∑ a ∈ I, ((E.filter (fun z => z.1 = a)).card : ℝ) <
      ∑ _a ∈ I, (δ * (J.card : ℝ)) := sum_lt_sum_of_nonempty hI hlt
  rw [hsum, sum_const, nsmul_eq_mul] at hstrict
  linarith

/-- **Sharp Pigeonhole Gap Lemma**:
Any subset `F ⊆ Ioc V (V + N)` with `2 ≤ F.card` contains two elements `b₁ < b₂` with
`(b₂ - b₁) * (F.card - 1) ≤ N`. -/
theorem exists_small_gap_in_Ioc :
    ∀ k : ℕ, 2 ≤ k → ∀ V N : ℕ, ∀ F : Finset ℕ,
      F.card = k → F ⊆ Ioc V (V + N) →
      ∃ b₁ ∈ F, ∃ b₂ ∈ F, b₁ < b₂ ∧ (b₂ - b₁) * (k - 1) ≤ N := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro V N F hcard hsub
    have hne : F.Nonempty := card_pos.mp (by omega)
    let m₁ := F.min' hne
    let m₂ := F.max' hne
    have hm₁ : m₁ ∈ F := min'_mem F hne
    have hm₂ : m₂ ∈ F := max'_mem F hne
    have hlt : m₁ < m₂ := by
      have hle : m₁ ≤ m₂ := min'_le F m₂ hm₂
      have hne12 : m₁ ≠ m₂ := by
        intro heq
        have hsub1 : F ⊆ {m₁} := by
          intro x hx
          rw [mem_singleton]
          have h1 : m₁ ≤ x := min'_le F x hx
          have h2 : x ≤ m₂ := le_max' F x hx
          omega
        have := card_le_card hsub1
        simp [hcard] at this
      omega
    have hm₁_gt : V < m₁ := (mem_Ioc.mp (hsub hm₁)).1
    have hm₂_le : m₂ ≤ V + N := (mem_Ioc.mp (hsub hm₂)).2
    exact ⟨m₁, hm₁, m₂, hm₂, hlt, by omega⟩
  | succ k hk ih =>
    intro V N F hcard hsub
    have hne : F.Nonempty := card_pos.mp (by omega)
    let m := F.min' hne
    have hm : m ∈ F := min'_mem F hne
    let F' := F.erase m
    have hcard' : F'.card = k := by rw [card_erase_of_mem hm, hcard]; omega
    have hne' : F'.Nonempty := card_pos.mp (by omega)
    let m' := F'.min' hne'
    have hm' : m' ∈ F' := min'_mem F' hne'
    have hm'_F : m' ∈ F := mem_of_mem_erase hm'
    have hlt_mm' : m < m' := by
      have hle : m ≤ m' := min'_le F m' hm'_F
      have hne_mm' : m' ≠ m := (mem_erase.mp hm').1
      omega
    by_cases hgap : (m' - m) * k ≤ N
    · exact ⟨m, hm, m', hm'_F, hlt_mm', by simpa only [Nat.add_sub_cancel] using hgap⟩
    · have hm_gt : V < m := (mem_Ioc.mp (hsub hm)).1
      have hm'_le : m' ≤ V + N := (mem_Ioc.mp (hsub hm'_F)).2
      let V' := m' - 1
      let N' := V + N - V'
      have hsub' : F' ⊆ Ioc V' (V' + N') := by
        intro x hx
        have hxF : x ∈ F := mem_of_mem_erase hx
        have hxm' : m' ≤ x := min'_le F' x hx
        have hxVN : x ≤ V + N := (mem_Ioc.mp (hsub hxF)).2
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hlt12, hbd⟩ := ih V' N' F' hcard' hsub'
      have hN'_le : N' + (m' - m) ≤ N := by dsimp only [N', V']; omega
      have hlt_N : N < (m' - m) * k := Nat.lt_of_not_le hgap
      have hmul : (b₂ - b₁) * k ≤ N := by
        have h1 : (b₂ - b₁) * (k - 1) + (m' - m) ≤ N := le_trans (Nat.add_le_add_right hbd _) hN'_le
        have h2 : (b₂ - b₁) * (k - 1) * k + (m' - m) * k ≤ N * k := by
          calc
            (b₂ - b₁) * (k - 1) * k + (m' - m) * k
                = ((b₂ - b₁) * (k - 1) + (m' - m)) * k := by ring
            _ ≤ N * k := Nat.mul_le_mul_right k h1
        have h3 : (b₂ - b₁) * k * (k - 1) < N * (k - 1) := by
          have hk1 : N * k = N * (k - 1) + N := by
            cases k with
            | zero => omega
            | succ t => simp [Nat.mul_succ]
          nlinarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
      exact ⟨b₁, mem_of_mem_erase hb₁, b₂, mem_of_mem_erase hb₂, hlt12,
        by simpa only [Nat.add_sub_cancel] using hmul⟩

/-- **Quantitative Linear Bohr Recurrence (Step `k = 1`)**:
If `F ⊆ Ioc V (V + N)` with `2 ≤ F.card` satisfies `|b * β + φ - n_b| ≤ ε` for all `b ∈ F`,
then there exists `0 < q` with `q * (F.card - 1) ≤ N` and `n : ℤ` such that `|q * β - n| ≤ 2 * ε`. -/
theorem linear_bohr_recurrence {V N : ℕ} {F : Finset ℕ} {β φ ε : ℝ}
    (hcard : 2 ≤ F.card) (hsub : F ⊆ Ioc V (V + N))
    (happrox : ∀ b ∈ F, ∃ n : ℤ, |(b : ℝ) * β + φ - (n : ℝ)| ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q * (F.card - 1) ≤ N ∧ ∃ n : ℤ, |(q : ℝ) * β - (n : ℝ)| ≤ 2 * ε := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hlt, hgap⟩ := exists_small_gap_in_Ioc F.card hcard V N F rfl hsub
  obtain ⟨n₁, hn₁⟩ := happrox b₁ hb₁
  obtain ⟨n₂, hn₂⟩ := happrox b₂ hb₂
  refine ⟨b₂ - b₁, by omega, hgap, n₂ - n₁, ?_⟩
  have hcast : ((b₂ - b₁ : ℕ) : ℝ) = (b₂ : ℝ) - (b₁ : ℝ) := Nat.cast_sub hlt.le
  have hdiff : ((b₂ - b₁ : ℕ) : ℝ) * β - ((n₂ - n₁ : ℤ) : ℝ) =
      ((b₂ : ℝ) * β + φ - (n₂ : ℝ)) - ((b₁ : ℝ) * β + φ - (n₁ : ℝ)) := by
    rw [hcast]; push_cast; ring
  rw [hdiff]
  calc
    |((b₂ : ℝ) * β + φ - (n₂ : ℝ)) - ((b₁ : ℝ) * β + φ - (n₁ : ℝ))|
        ≤ |(b₂ : ℝ) * β + φ - (n₂ : ℝ)| + |(b₁ : ℝ) * β + φ - (n₁ : ℝ)| := abs_sub _ _
    _ ≤ ε + ε := add_le_add hn₂ hn₁
    _ = 2 * ε := by ring

/-- **Inductive Weyl Differencing Step (Arbitrary Degree `k`)**:
For any `F ⊆ Ioc V (V + N)` with `2 ≤ F.card` and `1 ≤ N`, if `P : ℕ → ℝ` satisfies
`∃ n : ℤ, |P b - n| ≤ ε` on `F`, then there exists a nonzero shift `h ∈ Ioc 0 N` whose
intersection `F_h = F.filter (fun a => a + h ∈ F)` satisfies:
1. `F.card * (F.card - 1) ≤ 2 * N * F_h.card` (quadratic density preservation), and
2. `∀ a ∈ F_h, ∃ n : ℤ, |(P (a + h) - P a) - n| ≤ 2 * ε`. -/
theorem exists_dense_weyl_shift {V N : ℕ} {F : Finset ℕ} {P : ℕ → ℝ} {ε : ℝ}
    (hN : 1 ≤ N) (hcard : 2 ≤ F.card) (hsub : F ⊆ Ioc V (V + N))
    (happrox : ∀ b ∈ F, ∃ n : ℤ, |P b - (n : ℝ)| ≤ ε) :
    ∃ h ∈ Ioc 0 N,
      F.card * (F.card - 1) ≤ 2 * N * (F.filter (fun a => a + h ∈ F)).card ∧
      ∀ a ∈ F.filter (fun a => a + h ∈ F),
        ∃ n : ℤ, |(P (a + h) - P a) - (n : ℝ)| ≤ 2 * ε := by
  let pairs := (F ×ˢ F).filter (fun z => z.1 < z.2)
  let revPairs := (F ×ˢ F).filter (fun z => z.2 < z.1)
  let diagPairs := (F ×ˢ F).filter (fun z => z.1 = z.2)
  -- 1. `2 * pairs.card = F.card * (F.card - 1)`.
  have hrev_card : revPairs.card = pairs.card := by
    refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzF, hlt⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hzF
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hlt⟩
    · intro z₁ _ z₂ _ h
      cases z₁; cases z₂; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro z hz
      obtain ⟨hzF, hlt⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hzF
      exact ⟨(z.2, z.1), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hdiag_card : diagPairs.card = F.card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz; exact (mem_product.mp (mem_filter.mp hz).1).1
    · intro z₁ hz₁ z₂ hz₂ h
      have e₁ := (mem_filter.mp hz₁).2
      have e₂ := (mem_filter.mp hz₂).2
      exact Prod.ext h (e₁.symm.trans (h.trans e₂))
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hpart : pairs.card + revPairs.card + diagPairs.card = (F ×ˢ F).card := by
    have hunion : pairs ∪ revPairs ∪ diagPairs = F ×ˢ F := by
      ext z
      simp only [pairs, revPairs, diagPairs, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy z.1 z.2 with h1 | h2 | h3
        · left; left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
        · left; right; exact ⟨h, h3⟩
    have hd1 : Disjoint pairs revPairs := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (pairs ∪ revPairs) diagPairs := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have he := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with ha | hb
      · have := (mem_filter.mp ha).2; omega
      · have := (mem_filter.mp hb).2; omega
    rw [← hunion, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hpairs_eq : 2 * pairs.card = F.card * (F.card - 1) := by
    rw [hrev_card, hdiag_card, card_product] at hpart
    have hsub1 : F.card * (F.card - 1) + F.card = F.card * F.card := by
      cases hc : F.card with
      | zero => omega
      | succ t => simp [Nat.mul_succ]
    omega
  -- 2. Fiber decomposition over shifts `h ∈ Ioc 0 N`.
  let fiber : ℕ → Finset (ℕ × ℕ) := fun h =>
    (F.filter (fun a => a + h ∈ F)).image (fun a => (a, a + h))
  have hfiber_card : ∀ h, (fiber h).card = (F.filter (fun a => a + h ∈ F)).card := by
    intro h
    exact card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).1)
  have hbiUnion : (Ioc 0 N).biUnion fiber = pairs := by
    ext z
    simp only [fiber, pairs, mem_biUnion, mem_image, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨h, ⟨hh0, _⟩, a, ⟨haF, hahF⟩, rfl⟩
      exact ⟨⟨haF, hahF⟩, by omega⟩
    · rintro ⟨⟨haF, hbF⟩, hlt⟩
      have haI := mem_Ioc.mp (hsub haF)
      have hbI := mem_Ioc.mp (hsub hbF)
      refine ⟨z.2 - z.1, ⟨by omega, by omega⟩, z.1, ⟨haF, ?_⟩, ?_⟩
      · simpa only [Nat.add_sub_of_le hlt.le] using hbF
      · exact Prod.ext rfl (Nat.add_sub_of_le hlt.le)
  have hdisj : Set.PairwiseDisjoint (Ioc 0 N : Set ℕ) fiber := by
    intro h₁ _ h₂ _ hne
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp hz₁
    obtain ⟨a₂, _, heq⟩ := mem_image.mp hz₂
    simp only [Prod.mk.injEq] at heq
    omega
  have hsum : ∑ h ∈ Ioc 0 N, (F.filter (fun a => a + h ∈ F)).card = pairs.card := by
    rw [← hbiUnion, card_biUnion hdisj]
    exact sum_congr rfl fun h _ => (hfiber_card h).symm
  -- 3. Pigeonhole over `h ∈ Ioc 0 N`.
  have hex : ∃ h ∈ Ioc 0 N, pairs.card ≤ N * (F.filter (fun a => a + h ∈ F)).card := by
    by_contra hall
    have hlt : ∀ h ∈ Ioc 0 N, N * (F.filter (fun a => a + h ∈ F)).card < pairs.card := by
      intro h hh
      by_contra hge
      exact hall ⟨h, hh, Nat.le_of_not_lt hge⟩
    have hneI : (Ioc 0 N).Nonempty := ⟨1, mem_Ioc.mpr ⟨by omega, hN⟩⟩
    have hstrict := sum_lt_sum_of_nonempty hneI hlt
    rw [← mul_sum, hsum, sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul] at hstrict
    omega
  obtain ⟨h, hh, hbd⟩ := hex
  refine ⟨h, hh, ?_, ?_⟩
  · rw [←hpairs_eq,mul_assoc]
    exact Nat.mul_le_mul_left 2 hbd
  intro a ha
  obtain ⟨haF, hahF⟩ := mem_filter.mp ha
  obtain ⟨n₁, hn₁⟩ := happrox a haF
  obtain ⟨n₂, hn₂⟩ := happrox (a + h) hahF
  refine ⟨n₂ - n₁, ?_⟩
  have hdiff : (P (a + h) - P a) - ((n₂ - n₁ : ℤ) : ℝ) =
      (P (a + h) - (n₂ : ℝ)) - (P a - (n₁ : ℝ)) := by push_cast; ring
  rw [hdiff]
  calc
    |(P (a + h) - (n₂ : ℝ)) - (P a - (n₁ : ℝ))|
        ≤ |P (a + h) - (n₂ : ℝ)| + |P a - (n₁ : ℝ)| := abs_sub _ _
    _ ≤ ε + ε := add_le_add hn₂ hn₁
    _ = 2 * ε := by ring

#print axioms exists_dense_fiber
#print axioms exists_small_gap_in_Ioc
#print axioms linear_bohr_recurrence
#print axioms exists_dense_weyl_shift
end CP28
