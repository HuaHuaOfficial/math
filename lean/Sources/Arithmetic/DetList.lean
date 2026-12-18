import AstraSameSide
import AstraFreqList

/-! The arithmetic slope list for a bilinear correlation. The same-variable
lines are controlled by norm fibres. Cross-variable lines use the content
cutoff on the distinguished vector. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.GP
variable {ι : Type} {K : Type*} [Field K] [NumberField K]
abbrev Vector (ι : Type) := ι → ℤ × ℤ

def leftDet (a b : Vector ι) (z : ι × ι) := det (a z.1) (b z.1)
def rightDet (a b : Vector ι) (z : ι × ι) := det (a z.1) (b z.2)

def detList (a : Vector ι) (B : List (Vector ι)) :=
  B.map (leftDet a) ++ (a :: B).map (rightDet a)

theorem detList_length (a : Vector ι) (B : List (Vector ι)) :
    (detList a B).length = 2*B.length+1 := by simp [detList,two_mul,add_assoc]

def goodPairs (U : Finset ι) (a : Vector ι) (B : List (Vector ι)) (A : ℕ) :=
  (regular a A U ×ˢ U).filter (fun z => ∀ b ∈ a :: B, rightDet a b z ≠ 0)

theorem good_regular (U : Finset ι) (a : Vector ι) (B : List (Vector ι)) (A : ℕ) :
    goodPairs U a B A ⊆ regular a A U ×ˢ U := filter_subset _ _

theorem good_sub (U : Finset ι) (a : Vector ι) (B : List (Vector ι)) (A : ℕ) :
    goodPairs U a B A ⊆ U ×ˢ U :=
  (good_regular _ _ _ _).trans (product_subset_product (filter_subset _ _) (Subset.refl _))

structure Geometry (U : Finset ι) (a : Vector ι) (B : List (Vector ι))
    (m : ι → Ideal (𝓞 K)) (J L d : ℕ) : Prop where
  degree : Module.finrank ℚ K = 2
  inj : Set.InjOn m ↑U
  nz : ∀ i ∈ U, Ideal.absNorm (m i) ≠ 0
  den : 0 < d
  size : ∀ i ∈ U, 2*J+1 ≤ L * height (a i)
  vector : ∀ b ∈ a :: B, (∀ i ∈ U, height (b i) ≤ J) ∧ Set.InjOn b ↑U
  norm : ∀ b ∈ B, ∃ c : ℕ, 0 < c ∧
    ∀ i ∈ U, c * Ideal.absNorm (m i) = d * (det (a i) (b i)).natAbs

variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {m : ι → Ideal (𝓞 K)} {J L d : ℕ}

theorem Geometry.valid (g : Geometry U a B m J L d) (A H : ℕ) :
    admissible H (2*J^2*(2*H)) (evalList (goodPairs U a B A) (detList a B)) := by
  intro z t ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hi,hj⟩ := mem_product.mp (good_sub U a B A z.property)
  have ha := (g.vector a (List.mem_cons_self ..)).1 z.val.1 hi
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have hu := (g.vector b (List.mem_cons_of_mem _ hb)).1 z.val.1 hi
    refine ⟨?_,Nat.mul_le_mul_right _ (det_bound ha hu)⟩
    obtain ⟨c,hc,hn⟩ := g.norm b hb
    intro he
    change det (a z.val.1) (b z.val.1) = 0 at he
    have hq := hn _ hi
    rw [he,Int.natAbs_zero,mul_zero] at hq
    exact (Nat.mul_ne_zero hc.ne' (g.nz _ hi)) hq
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have hu := (g.vector b hb).1 z.val.2 hj
    exact ⟨(mem_filter.mp z.property).2 b hb,Nat.mul_le_mul_right _ (det_bound ha hu)⟩

def detFactor (A L d : ℕ) := max (tau d) ((2*(A*L+1):ℕ):ℝ)

theorem Geometry.fibre (g : Geometry U a B m J L d) (A : ℕ) {r : ℕ} (hr : 0 < r) :
    ∀ f ∈ detList a B, fibreCost (goodPairs U a B A) r f ≤
      U.card * detFactor A L d * tau r := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨c,hc,hn⟩ := g.norm b hb
    refine (same_side_card g.degree U m g.inj a b hc g.den hn _ (good_sub U a B A) hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (tau_nonneg _)
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨hu,hv⟩ := g.vector b hb
    have hw := det_cross_abs U a b g.size hu hv _ (good_regular U a B A) r
    refine (Nat.cast_le (α := ℝ) |>.mpr hw).trans ?_
    rw [Nat.cast_mul]
    have hmax : 0 ≤ detFactor A L d := (tau_nonneg _).trans (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_right (tau d) _) (by positivity)) ?_
    exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hmax) (tau_ge_one hr.ne')

theorem Geometry.freq (g : Geometry U a B m J L d) {A : ℕ}
    (ht : (goodPairs U a B A).Nonempty) {r : ℕ} (hr : 0 < r) :
    GP.freq (sample _ ht) (evalList (goodPairs U a B A) (detList a B)) r ≤
      ((2*B.length+1:ℕ) * ((U.card:ℝ) * detFactor A L d) / (goodPairs U a B A).card) * tau r := by
  have h := freq_eval_le _ ht _ (g.fibre A hr)
  rwa [detList_length] at h

end AstraMean.GP
#check AstraMean.GP.Geometry.freq
#print AstraMean.GP.Geometry
#print axioms AstraMean.GP.Geometry.valid
#print axioms AstraMean.GP.Geometry.fibre
#print axioms AstraMean.GP.Geometry.freq
