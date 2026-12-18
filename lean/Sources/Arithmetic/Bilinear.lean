import Mathlib

/-!
Separation of a comparison between a row label and a column label.
The comparison costs at most the binary length of the labels.
No Fourier analysis, exceptional pairs, or hypotheses on bilinear cancellation are used.
-/
open Finset
noncomputable section
namespace AstraBilinear

variable {α β γ : Type*}

def sign (σ : γ → Bool) (i : γ) : ℂ := if σ i then 1 else -1

theorem norm_sign (σ : γ → Bool) (i : γ) : ‖sign σ i‖ = 1 := by
  unfold sign
  split <;> simp

def flip [DecidableEq γ] (i : γ) (σ : γ → Bool) (j : γ) :=
  if j = i then !(σ j) else σ j

theorem flip_flip [DecidableEq γ] (i : γ) : Function.Involutive (flip i) := by
  intro σ
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem sign_orthogonal [Fintype γ] [DecidableEq γ] (i j : γ) :
    (∑ σ : γ → Bool, sign σ i * sign σ j) =
      if i = j then (Fintype.card (γ → Bool) : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    have hs (σ : γ → Bool) : sign σ i * sign σ i = 1 := by
      unfold sign
      split <;> simp
    simp [hs]
  rw [ite_eq_right h]
  let e : Equiv.Perm (γ → Bool) := Function.Involutive.toPerm (flip i) (flip_flip i)
  have hp (σ : γ → Bool) : sign (e σ) i * sign (e σ) j = -(sign σ i * sign σ j) := by
    change sign (flip i σ) i * sign (flip i σ) j = _
    cases hh : σ i <;> cases hj : σ j <;> simp [sign,flip,Ne.symm h,hh,hj]
  have he := Equiv.sum_comp e (fun σ => sign σ i * sign σ j)
  simp only [hp,sum_neg_distrib] at he
  exact neg_eq_self.mp he

def form (I : Finset α) (J : Finset β) (K : α → β → ℂ) (a : α → ℂ) (b : β → ℂ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, a i * b j * K i j

def eqSum [DecidableEq γ] (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → γ) (v : β → γ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, if u i = v j then K i j else 0

def ltSum (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, if u i < v j then K i j else 0

def leSum (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, if u i ≤ v j then K i j else 0

theorem sign_expansion [Fintype γ] [DecidableEq γ]
    (I : Finset α) (J : Finset β) (K : α → β → ℂ) (u : α → γ) (v : β → γ) :
    (∑ σ : γ → Bool, form I J K (fun i => sign σ (u i)) (fun j => sign σ (v j))) =
      (Fintype.card (γ → Bool) : ℂ) * eqSum I J K u v := by
  unfold form eqSum
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,sign_orthogonal]
  split <;> simp

theorem separate_eq [Fintype γ] [DecidableEq γ]
    (I : Finset α) (J : Finset β) (K : α → β → ℂ) (u : α → γ) (v : β → γ) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖eqSum I J K u v‖ ≤ ‖form I J K a b‖ := by
  let f := fun σ : γ → Bool => form I J K (fun i => sign σ (u i)) (fun j => sign σ (v j))
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ (fun τ => ‖f τ‖) univ_nonempty
  refine ⟨_,_,fun i => (norm_sign σ (u i)).le,fun j => (norm_sign σ (v j)).le,?_⟩
  have hp : (0:ℝ) < Fintype.card (γ → Bool) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖∑ τ, f τ‖ := by
      dsimp [f]
      rw [sign_expansion,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ τ, ‖f τ‖ := norm_sum_le _ _
    _ ≤ ∑ _τ : γ → Bool, ‖f σ‖ := sum_le_sum hσ
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def restrictLabel (B n : ℕ) : Fin (B+1) :=
  ⟨min n B,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem separate_eq_nat (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) (B : ℕ)
    (hu : ∀ i ∈ I, u i ≤ B) (hv : ∀ j ∈ J, v j ≤ B) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖eqSum I J K u v‖ ≤ ‖form I J K a b‖ := by
  have he : eqSum I J K u v =
      eqSum I J K (fun i => restrictLabel B (u i)) (fun j => restrictLabel B (v j)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp [restrictLabel,Fin.ext_iff,min_eq_left (hu i hi),min_eq_left (hv j hj)]
  rw [he]
  exact separate_eq _ _ _ _ _

/-- Exact recurrence isolating the least significant differing digit. -/
theorem ltSum_step (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) :
    ltSum I J K u v =
      ltSum I J K (fun i => u i / 2) (fun j => v j / 2) +
      eqSum I J (fun i j => if u i % 2 = 0 ∧ v j % 2 = 1 then K i j else 0)
        (fun i => u i / 2) (fun j => v j / 2) := by
  unfold ltSum eqSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change (if u i < v j then K i j else 0) =
    (if u i / 2 < v j / 2 then K i j else 0) +
      (if u i / 2 = v j / 2 then
        (if u i % 2 = 0 ∧ v j % 2 = 1 then K i j else 0) else 0)
  split_ifs <;> first | (exfalso; omega) | simp

theorem combine (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) {X Y : ℂ}
    (hx : ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖X‖ ≤ m * ‖form I J K a b‖)
    (hy : ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖Y‖ ≤ n * ‖form I J K a b‖) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖X + Y‖ ≤ (m+n) * ‖form I J K a b‖ := by
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  obtain ⟨c,d,hc,hd,hy⟩ := hy
  rcases le_total ‖form I J K a b‖ ‖form I J K c d‖ with h|h
  · refine ⟨c,d,hc,hd,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx.trans (mul_le_mul_of_nonneg_left h hm)) hy)
  · refine ⟨a,b,ha,hb,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left h hn)))

theorem separate_lt_pow (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (n : ℕ) (u : α → ℕ) (v : β → ℕ)
    (hu : ∀ i ∈ I, u i < 2^n) (hv : ∀ j ∈ J, v j < 2^n) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖ltSum I J K u v‖ ≤ (n:ℝ) * ‖form I J K a b‖ := by
  induction n generalizing u v with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ => by simp,fun _ => by simp,?_⟩
    have he : ltSum I J K u v = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j hj
      have hj' : v j = 0 := by simpa using hv j hj
      simp [hj']
    simp [he]
  | succ n ih =>
    have hu' (i) (hi : i ∈ I) : u i / 2 < 2^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using hu i hi
    have hv' (j) (hj : j ∈ J) : v j / 2 < 2^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using hv j hj
    rw [ltSum_step,Nat.cast_succ]
    apply combine I J K (Nat.cast_nonneg _) (by norm_num)
    · exact ih _ _ hu' hv'
    · let M := fun i j => if u i % 2 = 0 ∧ v j % 2 = 1 then K i j else 0
      obtain ⟨a,b,ha,hb,he⟩ := separate_eq_nat I J M (fun i => u i / 2) (fun j => v j / 2)
        (2^n) (fun i hi => (hu' i hi).le) (fun j hj => (hv' j hj).le)
      let c := fun i => if u i % 2 = 0 then a i else 0
      let d := fun j => if v j % 2 = 1 then b j else 0
      have he' : form I J M a b = form I J K c d := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : u i % 2 = 0 <;> by_cases h' : v j % 2 = 1 <;> simp [M,c,d,h,h']
      refine ⟨c,d,?_,?_,?_⟩
      · intro i
        dsimp [c]
        split
        · exact ha i
        · simp
      · intro j
        dsimp [d]
        split
        · exact hb j
        · simp
      · rw [one_mul,← he']
        exact he

theorem separate_lt (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) (B : ℕ)
    (hu : ∀ i ∈ I, u i ≤ B) (hv : ∀ j ∈ J, v j ≤ B) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖ltSum I J K u v‖ ≤ ((B.log2:ℝ)+1) * ‖form I J K a b‖ := by
  simpa only [Nat.cast_add,Nat.cast_one] using separate_lt_pow I J K (B.log2+1) u v
    (fun i hi => (hu i hi).trans_lt Nat.lt_log2_self)
    (fun j hj => (hv j hj).trans_lt Nat.lt_log2_self)

theorem separate_le (I : Finset α) (J : Finset β) (K : α → β → ℂ)
    (u : α → ℕ) (v : β → ℕ) (B : ℕ)
    (hu : ∀ i ∈ I, u i ≤ B) (hv : ∀ j ∈ J, v j ≤ B) :
    ∃ (a : α → ℂ) (b : β → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      ‖leSum I J K u v‖ ≤ (((B+1).log2:ℝ)+1) * ‖form I J K a b‖ := by
  have he : leSum I J K u v = ltSum I J K u (fun j => v j + 1) := by
    simp [leSum,ltSum]
  rw [he]
  exact separate_lt I J K _ _ (B+1) (fun i hi => (hu i hi).trans (Nat.le_succ _))
    (fun j hj => Nat.succ_le_succ (hv j hj))

end AstraBilinear
#check AstraBilinear.separate_eq_nat
#check AstraBilinear.separate_lt
#check AstraBilinear.separate_le
#print axioms AstraBilinear.sign_orthogonal
#print axioms AstraBilinear.sign_expansion
#print axioms AstraBilinear.separate_eq_nat
#print axioms AstraBilinear.separate_lt
#print axioms AstraBilinear.separate_le
