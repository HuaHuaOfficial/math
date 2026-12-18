import AstraDetList

/-! Explicit loss from discarded Type II pairs. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.GP
variable {ι : Type} {K : Type*} [Field K] [NumberField K]

theorem discard_card [DecidableEq ι] {X : Type*} (T : Finset ι) (B : List X) (F : X → ι → ℤ)
    {C : ℕ} (hf : ∀ b ∈ B, (T.filter fun i => F b i = 0).card ≤ C) :
    (T \ T.filter (fun i => ∀ b ∈ B, F b i ≠ 0)).card ≤ B.length * C := by
  induction B with
  | nil => simp
  | cons b B ih =>
    have h : (T \ T.filter (fun i => ∀ t ∈ b::B, F t i ≠ 0)) ⊆
        (T \ T.filter (fun i => ∀ t ∈ B, F t i ≠ 0)) ∪ T.filter (fun i => F b i = 0) := by
      intro i hi
      obtain ⟨ht,he⟩ := mem_sdiff.mp hi
      by_cases h0 : F b i = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,h0⟩)
      apply mem_union_left
      refine mem_sdiff.mpr ⟨ht,fun hh => he (mem_filter.mpr ⟨ht,?_⟩)⟩
      intro t hm
      rcases List.mem_cons.mp hm with h1|h2
      · rwa [h1]
      · exact (mem_filter.mp hh).2 t h2
    rw [List.length_cons,add_mul,one_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))) (hf b (List.mem_cons_self ..))))

variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {m : ι → Ideal (𝓞 K)} {J L d A : ℕ}

theorem Geometry.irregular (g : Geometry U a B m J L d) (hA : 0 < A) :
    ((U \ regular a A U).card:ℝ) ≤ 9*(J:ℝ)^2/A := by
  obtain ⟨ha,hi⟩ := g.vector a (List.mem_cons_self ..)
  let S := U.image a
  have hs : ∀ v ∈ S, height v ≤ J := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact ha i h
  refine le_trans ?_ (exceptional_content S J A hA hs)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn a
  · intro i h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    have ht : A < content (a i) := lt_of_not_ge (fun e => h2 (mem_filter.mpr ⟨h1,e⟩))
    exact mem_filter.mpr ⟨mem_image_of_mem a h1,ht⟩
  · exact hi.mono (fun _ h => (mem_sdiff.mp h).1)

theorem Geometry.collinear (g : Geometry U a B m J L d) (A : ℕ) :
    ((regular a A U ×ˢ U) \ goodPairs U a B A).card ≤
      (B.length+1) * (U.card * (A*L+1)) := by
  refine discard_card (regular a A U ×ˢ U) (a :: B) (rightDet a) ?_
  intro b hb
  exact det_cross U a b g.size (g.vector b hb).1 (g.vector b hb).2 _ (Subset.refl _) 0

def badRows (J A L s : ℕ) : ℝ :=
  9*(J:ℝ)^2/A + ((s:ℝ)+1)*((A:ℝ)*L+1)

theorem Geometry.bad (g : Geometry U a B m J L d) (hA : 0 < A) :
    (((U ×ˢ U) \ goodPairs U a B A).card:ℝ) ≤
      badRows J A L B.length * U.card := by
  let V := regular a A U
  let T := goodPairs U a B A
  have h : (U ×ˢ U) \ T ⊆ ((U \ V) ×ˢ U) ∪ ((V ×ˢ U) \ T) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨h3,h4⟩ := mem_product.mp h1
    by_cases hm : z.1 ∈ V
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_product.mpr ⟨hm,h4⟩,h2⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨h3,hm⟩,h4⟩)
  have hs := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (g.collinear A) _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hs).trans ?_
  rw [card_product]
  push_cast
  unfold badRows
  rw [add_mul (9*(J:ℝ)^2/A)]
  exact add_le_add (mul_le_mul_of_nonneg_right (g.irregular hA) (by positivity)) (le_of_eq (by ring))

end AstraMean.GP
#check AstraMean.GP.Geometry.bad
#print AstraMean.GP.badRows
#print axioms AstraMean.GP.Geometry.irregular
#print axioms AstraMean.GP.Geometry.collinear
#print axioms AstraMean.GP.Geometry.bad
