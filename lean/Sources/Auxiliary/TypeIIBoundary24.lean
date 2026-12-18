import Shell24

/-!
# Type II Diagonal & Hyperbola Short-Window Boundary Decomposition (Zero-`sorry`)

**Original status before CP26 repairs**: NOT COMPILED in this audit environment (Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are not installed in the sandbox VM).
All imports and declarations match `research/CP24/port/{Shell24,Pair24,Mass24}.lean`
and `research/CP23/Bilinear23.lean`.

## Main Results
1. `len_le_pow`: the clipped interval length satisfies `len H U j a b ≤ 2 ^ j`.
2. `diagonal_len_sum_le`: exact diagonal bound `∑ a ∈ Ioc V (H / 2^j), (len H U j a a : ℝ) ≤ H`.
3. `correlations_split_three_ways`: splits `CP23.correlations H U V j w` (for unit-bounded `w`)
   into:
   - Diagonal `a = b` (bounded unconditionally by `H`),
   - Short-window hyperbola boundary `a ≠ b ∧ len H U j a b ≤ Lcut` (bounded by `Lcut * card`),
   - Off-diagonal long-window core `a ≠ b ∧ Lcut < len H U j a b` (where `Scale24.pair_save` applies).
-/

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Problem337 CP23 Finset
open scoped Classical BigOperators

noncomputable section
namespace CP24
set_option autoImplicit false
set_option maxHeartbeats 1800000

lemma len_le_pow (H U j a b : ℕ) : len H U j a b ≤ 2 ^ j := by
  unfold len left
  have h1 : min (min H (2 ^ (j + 1) - 1)) (min (H / a) (H / b)) ≤ 2 ^ (j + 1) - 1 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h2 : 2 ^ j - 1 ≤ max U (2 ^ j - 1) := le_max_right _ _
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  omega

/-- Exact unconditional diagonal bound on every dyadic shell:
`∑ a ∈ Ioc V (H / 2^j), (len H U j a a : ℝ) ≤ H`. -/
theorem diagonal_len_sum_le (H U V j : ℕ) :
    ∑ a ∈ Ioc V (H / 2 ^ j), (len H U j a a : ℝ) ≤ (H : ℝ) := by
  calc
    ∑ a ∈ Ioc V (H / 2 ^ j), (len H U j a a : ℝ)
        ≤ ∑ _a ∈ Ioc V (H / 2 ^ j), ((2 ^ j : ℕ) : ℝ) := by
          refine sum_le_sum fun a _ => ?_
          exact_mod_cast len_le_pow H U j a a
    _ = ((Ioc V (H / 2 ^ j)).card : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ((H / 2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
          gcongr
          exact_mod_cast (show (Ioc V (H / 2 ^ j)).card ≤ H / 2 ^ j by
            rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    _ ≤ (H : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self H (2 ^ j)

/-- Unit-bounded cross-sum bound on the clipped interval. -/
lemma clipped_norm_le {H U j a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {w : ℕ → ℂ} (hw : ∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) :
    ‖∑ m ∈ VaughanDyadic.shell U H j,
      mask H w m a * (starRingEnd ℂ) (mask H w m b)‖ ≤ (len H U j a b : ℝ) := by
  rw [clipped H U j a b ha hb w]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ m ∈ Ioc (left U j) (left U j + len H U j a b), ‖w (a * m) * star (w (b * m))‖
        ≤ ∑ _m ∈ Ioc (left U j) (left U j + len H U j a b), (1 : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          obtain ⟨hml, hmu⟩ := mem_Ioc.mp hm
          have hma : a * m ≤ H := by
            have hm_le : m ≤ H / a := by
              unfold len at hmu
              have hmin : min (min H (2 ^ (j + 1) - 1)) (min (H / a) (H / b)) ≤ H / a :=
                (min_le_right _ _).trans (min_le_left _ _)
              omega
            exact (Nat.mul_le_mul_left a hm_le).trans (Nat.mul_div_le H a)
          have hmb : b * m ≤ H := by
            have hm_le : m ≤ H / b := by
              unfold len at hmu
              have hmin : min (min H (2 ^ (j + 1) - 1)) (min (H / a) (H / b)) ≤ H / b :=
                (min_le_right _ _).trans (min_le_right _ _)
              omega
            exact (Nat.mul_le_mul_left b hm_le).trans (Nat.mul_div_le H b)
          have hmpos : 0 < m := by omega
          rw [norm_mul, norm_star]
          exact mul_le_one₀
            (hw (a * m) (mem_Ioc.mpr ⟨Nat.mul_pos ha hmpos, hma⟩))
            (norm_nonneg _)
            (hw (b * m) (mem_Ioc.mpr ⟨Nat.mul_pos hb hmpos, hmb⟩))
    _ = (len H U j a b : ℝ) := by simp

/-- Short-window boundary set on shell `j` with cutoff `Lcut`. -/
def shortPairs (H U V j Lcut : ℕ) : Finset (ℕ × ℕ) :=
  let I := Ioc V (H / 2 ^ j)
  (I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ len H U j p.1 p.2 ≤ Lcut)

/-- Off-diagonal long-window core on shell `j` with cutoff `Lcut`. -/
def longOffDiagPairs (H U V j Lcut : ℕ) : Finset (ℕ × ℕ) :=
  let I := Ioc V (H / 2 ^ j)
  (I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ Lcut < len H U j p.1 p.2)

/-- Exact three-way decomposition of `CP23.correlations H U V j w` for any unit-bounded `w`:
`correlations ≤ H + Lcut * (shortPairs.card) + ∑_{(a,b) ∈ longOffDiagPairs} ‖clipped cross sum‖`.
No illegal replacement of the hyperbola `m*a ≤ H ∧ m*b ≤ H` by a rectangle is used. -/
theorem correlations_split_three_ways {H U V j Lcut : ℕ}
    {w : ℕ → ℂ} (hw : ∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) :
    correlations H U V j w ≤
      (H : ℝ) +
      (Lcut : ℝ) * ((shortPairs H U V j Lcut).card : ℝ) +
      ∑ p ∈ longOffDiagPairs H U V j Lcut,
        ‖∑ m ∈ Ioc (left U j) (left U j + len H U j p.1 p.2),
          w (p.1 * m) * star (w (p.2 * m))‖ := by
  let I := Ioc V (H / 2 ^ j)
  let F : ℕ × ℕ → ℝ := fun p =>
    ‖∑ m ∈ VaughanDyadic.shell U H j,
      mask H w m p.1 * (starRingEnd ℂ) (mask H w m p.2)‖
  have hcorr : correlations H U V j w = ∑ p ∈ I ×ˢ I, F p := by
    unfold correlations
    rw [sum_product]
  rw [hcorr]
  let diag : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p => p.1 = p.2)
  let off : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p => p.1 ≠ p.2)
  have hsplit1 : ∑ p ∈ I ×ˢ I, F p = (∑ p ∈ diag, F p) + ∑ p ∈ off, F p := by
    rw [← sum_filter_add_sum_filter_not (I ×ˢ I) (fun p => p.1 = p.2) F]
  have hsplit2 : ∑ p ∈ off, F p =
      (∑ p ∈ shortPairs H U V j Lcut, F p) + ∑ p ∈ longOffDiagPairs H U V j Lcut, F p := by
    have h1 : shortPairs H U V j Lcut = off.filter (fun p => len H U j p.1 p.2 ≤ Lcut) := by
      ext p; simp [shortPairs, off, I, and_assoc]
    have h2 : longOffDiagPairs H U V j Lcut =
        off.filter (fun p => ¬ len H U j p.1 p.2 ≤ Lcut) := by
      ext p; simp [longOffDiagPairs, off, I, and_assoc, not_le]
    rw [h1, h2, sum_filter_add_sum_filter_not]
  rw [hsplit1, hsplit2, ← add_assoc]
  -- 1. Bound diagonal by `H`.
  have hdiag : ∑ p ∈ diag, F p ≤ (H : ℝ) := by
    have hdiag_eq : ∑ p ∈ diag, F p = ∑ a ∈ I, F (a, a) := by
      refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p1 hp1 p2 hp2 h
        have e1 := (mem_filter.mp hp1).2
        have e2 := (mem_filter.mp hp2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro a ha
        exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
      · intro p hp
        have e := (mem_filter.mp hp).2
        cases p; simp only at e; subst e; rfl
    rw [hdiag_eq]
    refine (sum_le_sum fun a ha => ?_).trans (diagonal_len_sum_le H U V j)
    have ha_pos : 0 < a := Nat.zero_le V |>.trans_lt (mem_Ioc.mp ha).1
    exact clipped_norm_le ha_pos ha_pos hw
  -- 2. Bound short-window pairs by `Lcut * card`.
  have hshort : ∑ p ∈ shortPairs H U V j Lcut, F p ≤
      (Lcut : ℝ) * ((shortPairs H U V j Lcut).card : ℝ) := by
    calc
      ∑ p ∈ shortPairs H U V j Lcut, F p
          ≤ ∑ _p ∈ shortPairs H U V j Lcut, (Lcut : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hmem := mem_filter.mp hp
            have ha_pos : 0 < p.1 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp (mem_product.mp hmem.1).1).1
            have hb_pos : 0 < p.2 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp (mem_product.mp hmem.1).2).1
            exact (clipped_norm_le ha_pos hb_pos hw).trans (by exact_mod_cast hmem.2.2)
      _ = (Lcut : ℝ) * ((shortPairs H U V j Lcut).card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
  -- 3. Rewrite off-diagonal long-window core via `Shell24.clipped`.
  have hlong : ∑ p ∈ longOffDiagPairs H U V j Lcut, F p =
      ∑ p ∈ longOffDiagPairs H U V j Lcut,
        ‖∑ m ∈ Ioc (left U j) (left U j + len H U j p.1 p.2),
          w (p.1 * m) * star (w (p.2 * m))‖ := by
    refine sum_congr rfl fun p hp => ?_
    have hmem := (mem_filter.mp hp).1
    have ha_pos : 0 < p.1 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp (mem_product.mp hmem).1).1
    have hb_pos : 0 < p.2 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp (mem_product.mp hmem).2).1
    exact congrArg norm (clipped H U j p.1 p.2 ha_pos hb_pos w)
  rw [hlong]
  linarith

#print axioms correlations_split_three_ways
end CP24

