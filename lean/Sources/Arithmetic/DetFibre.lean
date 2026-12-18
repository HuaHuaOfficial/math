import AstraExceptional
import AstraDivisor

/-! Bilinear determinant fibres, including the exceptional value zero.
Restricting the first vector to small content also bounds every fibre
of the second vector. No average coprimality assumption is needed.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

variable {ι : Type*}

theorem det_bound {a b : ℤ × ℤ} {J : ℕ}
    (ha : height a ≤ J) (hb : height b ≤ J) : (det a b).natAbs ≤ 2*J^2 := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp ha
  obtain ⟨h3,h4⟩ := max_le_iff.mp hb
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul h1 h4) (Nat.mul_le_mul h2 h3)

theorem height_square {a : ℤ × ℤ} {J : ℕ} (ha : height a ≤ J) :
    a ∈ square (-(J:ℤ)) (2*J+1) := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp ha
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩

theorem det_fibre (U : Finset ι) (a : ℤ × ℤ) (b : ι → ℤ × ℤ)
    {J A L : ℕ} (ha : content a ≤ A) (hl : 2*J+1 ≤ L * height a)
    (hb : ∀ i ∈ U, height (b i) ≤ J) (hi : Set.InjOn b ↑U)
    (t : ℤ) :
    (U.filter fun i => det a (b i) = t).card ≤ A * L + 1 := by
  let S := U.filter fun i => det a (b i) = t
  let c := (-a.2,a.1)
  have hh : height c = height a := by simp [height,c,max_comm]
  have hc : content c = content a := by simp [c,content,Int.gcd_comm]
  have h0 : 0 < height a := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hl; omega
  have hS : S.image b ⊆ square (-(J:ℤ)) (2*J+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact height_square (hb i (mem_filter.mp hi).1)
  have he (z) (hz : z ∈ S.image b) : dot c z = t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [← (mem_filter.mp hi).2]
    unfold dot det
    dsimp [c]
    ring
  have h := fibre_scaled _ c _ _ (hh.symm ▸ h0) hS
    (fun z hz w hw => (he z hz).trans (he w hw).symm)
  have hin : Set.InjOn b ↑S := hi.mono (show (↑S : Set ι) ⊆ ↑U from
    fun _ i => (mem_filter.mp i).1)
  rw [card_image_of_injOn hin,hh,hc] at h
  apply Nat.le_of_mul_le_mul_right _ h0
  rw [add_mul,one_mul,mul_assoc]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul ha hl) _)

theorem row_card (U : Finset ι) (T : Finset (ι × ι))
    (R : ι → Finset ι) {B : ℕ}
    (ht : ∀ z ∈ T, z.1 ∈ U ∧ z.2 ∈ R z.1)
    (hr : ∀ i ∈ U, (R i).card ≤ B) : T.card ≤ U.card * B := by
  have h : T ⊆ U.biUnion (fun i => ({i} : Finset ι) ×ˢ R i) := by
    intro z hz
    exact mem_biUnion.mpr ⟨z.1,(ht z hz).1,mem_product.mpr ⟨mem_singleton_self _,(ht z hz).2⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  simp only [card_product,card_singleton,one_mul]
  exact (sum_le_sum hr).trans (by simp)

def regular (a : ι → ℤ × ℤ) (A : ℕ) (U : Finset ι) :=
  U.filter (fun i => content (a i) ≤ A)

theorem det_cross (U : Finset ι) (a b : ι → ℤ × ℤ)
    {J A L : ℕ} (hl : ∀ i ∈ U, 2*J+1 ≤ L * height (a i))
    (hb : ∀ i ∈ U, height (b i) ≤ J) (hi : Set.InjOn b ↑U)
    (T : Finset (ι × ι)) (ht : T ⊆ regular a A U ×ˢ U) (t : ℤ) :
    (T.filter (fun z => det (a z.1) (b z.2) = t)).card ≤ U.card * (A*L+1) := by
  have hr : (regular a A U).card ≤ U.card := card_filter_le _ _
  refine le_trans ?_ (Nat.mul_le_mul_right _ hr)
  apply row_card _ _ (fun i => U.filter fun j => det (a i) (b j) = t)
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_product.mp (ht h1)
    exact ⟨h3,mem_filter.mpr ⟨h4,h2⟩⟩
  · intro i hi'
    obtain ⟨h1,h2⟩ := mem_filter.mp hi'
    exact det_fibre U _ _ h2 (hl i h1) hb hi t

theorem det_cross_abs (U : Finset ι) (a b : ι → ℤ × ℤ)
    {J A L : ℕ} (hl : ∀ i ∈ U, 2*J+1 ≤ L * height (a i))
    (hb : ∀ i ∈ U, height (b i) ≤ J) (hi : Set.InjOn b ↑U)
    (T : Finset (ι × ι)) (ht : T ⊆ regular a A U ×ˢ U) (r : ℕ) :
    (T.filter (fun z => (det (a z.1) (b z.2)).natAbs = r)).card ≤
      U.card * (2*(A*L+1)) := by
  let S (t : ℤ) := T.filter fun z => det (a z.1) (b z.2) = t
  have h : T.filter (fun z => (det (a z.1) (b z.2)).natAbs = r) ⊆
      S r ∪ S (-(r:ℤ)) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    simp only [S,mem_union,mem_filter,h1,true_and]
    omega
  rw [two_mul,mul_add]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (det_cross U a b hl hb hi T ht _) (det_cross U a b hl hb hi T ht _)))

end AstraMean
#check AstraMean.det_cross
#check AstraMean.det_cross_abs
#print axioms AstraMean.det_bound
#print axioms AstraMean.det_fibre
#print axioms AstraMean.det_cross_abs
