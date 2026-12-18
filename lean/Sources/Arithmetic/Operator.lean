import AstraBilinear

/-! Explicit finite bilinear norms, row embeddings, and bounded coefficients. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraBilinear
variable {α β δ : Type*}

def values (D : Finset δ) (J : Finset β) (K : δ → β → ℂ) : Set ℝ :=
  { t | ∃ (a : δ → ℂ) (b : β → ℂ), (∀ d, ‖a d‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      t = ‖form D J K a b‖ }

def cap (D : Finset δ) (J : Finset β) (K : δ → β → ℂ) := sSup (values D J K)

theorem form_le_cap (D : Finset δ) (J : Finset β) (K : δ → β → ℂ)
    (a : δ → ℂ) (b : β → ℂ) (ha : ∀ d, ‖a d‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖form D J K a b‖ ≤ cap D J K := by
  apply le_csSup _ (show ‖form D J K a b‖ ∈ values D J K from ⟨a,b,ha,hb,rfl⟩)
  refine ⟨∑ d ∈ D, ∑ j ∈ J, ‖K d j‖,?_⟩
  rintro t ⟨a,b,ha,hb,rfl⟩
  unfold form
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro d _
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [norm_mul,norm_mul]
  have h : ‖a d‖ * ‖b j‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (hb j)).trans (ha d)
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem cap_nonneg (D : Finset δ) (J : Finset β) (K : δ → β → ℂ) :
    0 ≤ cap D J K :=
  (norm_nonneg _).trans (form_le_cap D J K (fun _ => 0) (fun _ => 0)
    (fun _ => by simp) (fun _ => by simp))

/-- Push an arbitrary injective family of rows into the full bilinear sum. -/
theorem form_sub (I : Finset α) (D : Finset δ) (J : Finset β)
    (K : δ → β → ℂ) (d : α → δ) (hi : Set.InjOn d ↑I) (hd : ∀ i ∈ I, d i ∈ D)
    (a : α → ℂ) (b : β → ℂ) (ha : ∀ i ∈ I, ‖a i‖ ≤ 1) (hb : ∀ j ∈ J, ‖b j‖ ≤ 1) :
    ‖form I J (fun i => K (d i)) a b‖ ≤ cap D J K := by
  let g : δ → ℂ := fun x => if h : x ∈ I.image d then a (Classical.choose (mem_image.mp h)) else 0
  let c : β → ℂ := fun j => if j ∈ J then b j else 0
  have hg (x : δ) : ‖g x‖ ≤ 1 := by
    dsimp [g]
    split
    next h => exact ha _ (Classical.choose_spec (mem_image.mp h)).1
    next => simp
  have hc (j : β) : ‖c j‖ ≤ 1 := by
    dsimp [c]
    split
    next h => exact hb _ h
    next => simp
  have he (i : α) (h : i ∈ I) : g (d i) = a i := by
    have hmem : d i ∈ I.image d := mem_image_of_mem _ h
    rw [show g (d i) = a (Classical.choose (mem_image.mp hmem)) by
      simp only [g,dite_eq_left hmem]]
    have hs := Classical.choose_spec (mem_image.mp hmem)
    exact congrArg a (hi hs.1 h hs.2)
  have hs : I.image d ⊆ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact hd i h
  have hf : form D J K g c = form I J (fun i => K (d i)) a b := by
    unfold form
    rw [← sum_subset hs (by
      intro x _ hx
      simp only [g,dite_eq_right hx,zero_mul,sum_const_zero]),sum_image hi]
    apply sum_congr rfl
    intro i h
    apply sum_congr rfl
    intro j hj
    simp only [he i h,c,ite_eq_left hj]
  rw [← hf]
  exact form_le_cap _ _ _ _ _ hg hc

theorem weighted_form_bound (I : Finset α) (D : Finset δ) (J : Finset β)
    (K : δ → β → ℂ) (d : α → δ) (hi : Set.InjOn d ↑I) (hd : ∀ i ∈ I, d i ∈ D)
    (r : α → ℂ) (s : β → ℂ) (C : ℝ) (hC : 0 < C)
    (hr : ∀ i ∈ I, ‖r i‖ ≤ 1) (hs : ∀ j ∈ J, ‖s j‖ ≤ C)
    (a : α → ℂ) (b : β → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖form I J (fun i j => r i * s j * K (d i) j) a b‖ ≤ C * cap D J K := by
  let g := fun i => a i * r i
  let c := fun j => (b j * s j) / (C:ℂ)
  have hg (i) (h : i ∈ I) : ‖g i‖ ≤ 1 := by
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr i h)).trans (ha i)
  have hc (j) (h : j ∈ J) : ‖c j‖ ≤ 1 := by
    dsimp [c]
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans (hs j h)
  have hn : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have he : form I J (fun i j => r i * s j * K (d i) j) a b =
      (C:ℂ) * form I J (fun i => K (d i)) g c := by
    unfold form
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [g,c]
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left (form_sub I D J K d hi hd g c hg hc) hC.le

theorem linear_bound (I : Finset α) (D : Finset δ)
    (A : δ → ℂ) (d : α → δ) (hi : Set.InjOn d ↑I)
    (r : α → ℂ) (hd : ∀ i ∈ I, r i ≠ 0 → d i ∈ D) (hr : ∀ i ∈ I, ‖r i‖ ≤ 1) :
    ‖∑ i ∈ I, r i * A (d i)‖ ≤ ∑ x ∈ D, ‖A x‖ := by
  let S := I.filter (fun i => r i ≠ 0)
  have hsub : S ⊆ I := filter_subset _ _
  have hinj : Set.InjOn d ↑S := hi.mono hsub
  have hD : S.image d ⊆ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact hd _ (mem_filter.mp h).1 (mem_filter.mp h).2
  rw [← sum_subset hsub (by
    intro i hi hn
    have h : r i = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [h])]
  calc
    _ ≤ ∑ i ∈ S, ‖r i * A (d i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ‖A (d i)‖ := by
      apply sum_le_sum
      intro i h
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr _ (hsub h))
    _ = ∑ x ∈ S.image d, ‖A x‖ := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD (by intros; exact norm_nonneg _)

theorem bounded_le_comparison (I : Finset α) (D : Finset δ) (J : Finset β)
    (K : δ → β → ℂ) (d : α → δ) (hi : Set.InjOn d ↑I)
    (r : α → ℂ) (s : β → ℂ) (C : ℝ) (hC : 0 < C)
    (hd : ∀ i ∈ I, r i ≠ 0 → d i ∈ D)
    (hr : ∀ i ∈ I, ‖r i‖ ≤ 1) (hs : ∀ j ∈ J, ‖s j‖ ≤ C)
    (u : α → ℕ) (v : β → ℕ) (B : ℕ)
    (hu : ∀ i ∈ I, u i ≤ B) (hv : ∀ j ∈ J, v j ≤ B) :
    ‖leSum I J (fun i j => r i * s j * K (d i) j) u v‖ ≤
      (((B+1).log2:ℝ)+1) * (C * cap D J K) := by
  let S := I.filter (fun i => r i ≠ 0)
  have hsub : S ⊆ I := filter_subset _ _
  have hinj : Set.InjOn d ↑S := hi.mono hsub
  have hD (i) (h : i ∈ S) : d i ∈ D :=
    hd _ (mem_filter.mp h).1 (mem_filter.mp h).2
  have he : leSum I J (fun i j => r i * s j * K (d i) j) u v =
      leSum S J (fun i j => r i * s j * K (d i) j) u v := by
    symm
    apply sum_subset hsub
    intro i hi hn
    have h : r i = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [h]
  rw [he]
  obtain ⟨a,b,ha,hb,h⟩ := separate_le S J (fun i j => r i * s j * K (d i) j)
    u v B (fun _ h => hu _ (hsub h)) hv
  exact h.trans (mul_le_mul_of_nonneg_left
    (weighted_form_bound S D J K d hinj hD r s C hC
      (fun _ h => hr _ (hsub h)) hs a b ha hb) (by positivity))

theorem bounded_eq_comparison (I : Finset α) (D : Finset δ) (J : Finset β)
    (K : δ → β → ℂ) (d : α → δ) (hi : Set.InjOn d ↑I) (hd : ∀ i ∈ I, d i ∈ D)
    (r : α → ℂ) (s : β → ℂ) (C : ℝ) (hC : 0 < C)
    (hr : ∀ i ∈ I, ‖r i‖ ≤ 1) (hs : ∀ j ∈ J, ‖s j‖ ≤ C)
    (u : α → ℕ) (v : β → ℕ) (B : ℕ)
    (hu : ∀ i ∈ I, u i ≤ B) (hv : ∀ j ∈ J, v j ≤ B) :
    ‖eqSum I J (fun i j => r i * s j * K (d i) j) u v‖ ≤ C * cap D J K := by
  obtain ⟨a,b,ha,hb,h⟩ := separate_eq_nat I J (fun i j => r i * s j * K (d i) j)
    u v B hu hv
  exact h.trans (weighted_form_bound I D J K d hi hd r s C hC hr hs a b ha hb)

end AstraBilinear

#check AstraBilinear.bounded_le_comparison
#check AstraBilinear.linear_bound
#print axioms AstraBilinear.form_le_cap
#print axioms AstraBilinear.form_sub
#print axioms AstraBilinear.weighted_form_bound
#print axioms AstraBilinear.linear_bound
#print axioms AstraBilinear.bounded_le_comparison
#print axioms AstraBilinear.bounded_eq_comparison
