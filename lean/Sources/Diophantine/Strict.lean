import G5Boundary

/-!
Independent statement check against the frozen problem. The target and the
coordinates below live in ℤ; every quotient is in ℚ. Positivity of all
denominators is asserted, so totalized division cannot create a witness.
No prime, rank, or point input occurs in the translations.
-/
set_option autoImplicit false
namespace DotsStrict
open Reciprocal

def SignedSolves (n : ℕ) (N : ℤ) : Prop :=
  ∃ x : Fin n → ℤ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (∑ j, x j) - x i) ∧
    ∑ i, (x i : ℚ) / (((∑ j, x j) - x i : ℤ) : ℚ) = (N : ℚ)

def SignedUniversal (g : ℕ) : Prop :=
  ∀ n : ℕ, g ≤ n → ∀ N : ℤ, 2 ≤ N → SignedSolves n N

def Five : Prop :=
  ∀ N : ℤ, 2 ≤ N → ∃ a b c d e : ℤ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    (a : ℚ) / (b+c+d+e) + (b : ℚ) / (a+c+d+e) +
    (c : ℚ) / (a+b+d+e) + (d : ℚ) / (a+b+c+e) +
    (e : ℚ) / (a+b+c+d) = (N : ℚ)

theorem denominators {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℤ}
    (hx : ∀ i, 0 < x i) (i : Fin n) : 0 < (∑ j, x j) - x i := by
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro h
    have : 0 = (1:ℕ) := congrArg Fin.val h
    omega⟩⟩
  obtain ⟨j,hj⟩ := exists_ne i
  exact sub_pos.mpr (Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j)
    (hx j) (fun k _ _ => (hx k).le))

theorem to_nat {n N : ℕ} (h : SignedSolves n N) : Solves n N := by
  obtain ⟨x,hx,-,he⟩ := h
  let y (i : Fin n) := (x i).toNat
  have hy : ∀ i, 0 < y i := by intro i; have := hx i; unfold y; omega
  have freeze : x = fun i => (y i : ℤ) := funext fun i =>
    (Int.toNat_of_nonneg (hx i).le).symm
  refine ⟨y,hy,?_⟩
  rw [freeze] at he
  push_cast at he
  exact he

theorem to_signed {n N : ℕ} (hn : 2 ≤ n) (h : Solves n N) : SignedSolves n N := by
  obtain ⟨x,hx,he⟩ := h
  have hp : ∀ i, 0 < (x i : ℤ) := by intro i; exact_mod_cast hx i
  refine ⟨fun i => x i,hp,denominators hn hp,?_⟩
  push_cast
  exact he

theorem signed_iff {n N : ℕ} (hn : 2 ≤ n) : SignedSolves n N ↔ Solves n N :=
  ⟨to_nat, to_signed hn⟩

theorem universal_iff (g : ℕ) : SignedUniversal g ↔ Universal g := by
  constructor
  · intro h n hn N hN
    exact to_nat (h n hn N (by exact_mod_cast hN))
  · intro h n hn N hN
    have hg := threshold_lower h
    have he := to_signed (n:=n) (by omega) (h n hn N.toNat (by omega))
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ N)] at he

theorem threshold_iff : IsLeast {g : ℕ | SignedUniversal g} 5 ↔ Universal 5 := by
  refine ⟨fun h => (universal_iff 5).mp h.1,fun h => ?_⟩
  exact ⟨(universal_iff 5).mpr h,fun g hg => threshold_lower ((universal_iff g).mp hg)⟩

theorem integer_five_iff : Five ↔ (∀ N : ℕ, 2 ≤ N → Solves 5 N) := by
  constructor
  · intro h N hN
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hf⟩ := h N (by exact_mod_cast hN)
    let x : Fin 5 → ℤ := ![a,b,c,d,e]
    have hx : ∀ i, 0 < x i := by
      intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
    apply to_nat
    refine ⟨x,hx,denominators (by decide) hx,?_⟩
    rw [←hf]
    simp only [Fin.sum_univ_succ]
    norm_num [x]
    ring
  · intro h N hN
    have hh := to_signed (n:=5) (by decide) (h N.toNat (by omega))
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ N)] at hh
    obtain ⟨x,hx,-,he⟩ := hh
    refine ⟨x 0,x 1,x 2,x 3,x 4,hx 0,hx 1,hx 2,hx 3,hx 4,?_⟩
    rw [←he]
    simp only [Fin.sum_univ_succ]
    norm_num
    ring

theorem exact_readout (u : Universal 5) :
    Five ∧ IsLeast {g : ℕ | SignedUniversal g} 5 :=
  ⟨integer_five_iff.mpr (u 5 le_rfl),threshold_iff.mpr u⟩

theorem signed_four_no_eight : ¬ SignedSolves 4 8 :=
  fun h => not_solves_four_eight (to_nat (N:=8) h)

theorem signed_two (n : ℕ) (hn : 5 ≤ n) : SignedSolves n 2 :=
  to_signed (N:=2) (by omega) (solves_two n hn)

end DotsStrict
#print DotsStrict.SignedSolves
#print DotsStrict.SignedUniversal
#print DotsStrict.Five
#print axioms DotsStrict.signed_iff
#print axioms DotsStrict.universal_iff
#print axioms DotsStrict.integer_five_iff
#print axioms DotsStrict.exact_readout
#print axioms DotsStrict.signed_four_no_eight
#print axioms DotsStrict.signed_two
