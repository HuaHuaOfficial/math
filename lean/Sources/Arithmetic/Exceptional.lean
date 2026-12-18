import AstraFibres

/-!
A uniform count for the exceptional nonprimitive projections in the
bilinear argument. No angular equidistribution is needed.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

theorem content_le_height (a : ℤ × ℤ) : content a ≤ height a := by
  rcases eq_or_ne a.1 0 with h|h
  · simp [content,height,h]
  · have hd := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a.1 a.2)
    rw [Int.natAbs_natCast] at hd
    exact (Nat.le_of_dvd (by omega) hd).trans (le_max_left _ _)

theorem short_card (J : ℕ) : (short J).card = 2*J+1 := by
  rw [short,Int.card_Icc]
  omega

theorem content_slice (S : Finset (ℤ × ℤ)) (J d : ℕ) (hd : 0 < d)
    (hJ : ∀ a ∈ S, height a ≤ J) :
    (S.filter fun a => content a = d).card ≤ (2*(J/d)+1)^2 := by
  let B := short (J/d) ×ˢ short (J/d)
  let w : ℤ × ℤ → ℤ × ℤ := fun z => ((d:ℤ)*z.1,(d:ℤ)*z.2)
  have hs : (S.filter fun a => content a = d) ⊆ B.image w := by
    intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    obtain ⟨hx,hy⟩ := max_le_iff.mp (hJ a ha)
    have hl : (d:ℤ) ∣ a.1 := by rw [← hc]; exact Int.gcd_dvd_left .. 
    have hr : (d:ℤ) ∣ a.2 := by rw [← hc]; exact Int.gcd_dvd_right ..
    obtain ⟨x,hx'⟩ := hl
    obtain ⟨y,hy'⟩ := hr
    rw [hx',Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hx
    rw [hy',Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hy
    have hx'' := (Nat.le_div_iff_mul_le hd).mpr hx
    have hy'' := (Nat.le_div_iff_mul_le hd).mpr hy
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨?_,?_⟩,Prod.ext hx'.symm hy'.symm⟩
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  unfold B
  rw [card_product,short_card,sq]

theorem slice_majorant {J d : ℕ} (hd : 1 < d) (hdJ : d ≤ J) :
    (((2*(J/d)+1)^2:ℕ):ℝ) ≤ 9*(J:ℝ)^2 * (1/((d:ℝ)*(d-1))) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < (d:ℝ) := by linarith
  have h1 : 0 < (d:ℝ)-1 := by linarith
  have h2 : (↑(2*(J/d)+1:ℕ):ℝ) * d ≤ 3*(J:ℝ) := by
    have h : (2*(J/d)+1)*d ≤ 3*J := by
      rw [add_mul,one_mul,mul_assoc]
      have hq := Nat.div_mul_le_self J d
      omega
    exact_mod_cast h
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  let A := ((2*(J/d)+1:ℕ):ℝ)
  have h4 : 0 ≤ A^2 * d := by positivity
  rw [Nat.cast_pow]
  change A^2 ≤ _
  field_simp
  change (A*(d:ℝ))^2 ≤ _ at h3
  nlinarith

theorem telescope {A J : ℕ} (hA : 0 < A) (hAJ : A ≤ J) :
    ∑ d ∈ Ico (A+1) (J+1), (1/((d:ℝ)*(d-1))) = 1/(A:ℝ) - 1/(J:ℝ) := by
  induction J, hAJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    have hj : 0 < J := hA.trans_le hJ
    rw [sum_Ico_succ_top (by omega),ih,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    ring

theorem exceptional_content (S : Finset (ℤ × ℤ)) (J A : ℕ) (hA : 0 < A)
    (hJ : ∀ a ∈ S, height a ≤ J) :
    ((S.filter fun a => A < content a).card : ℝ) ≤ 9*(J:ℝ)^2/A := by
  let E := S.filter fun a => A < content a
  have hE (a) (ha : a ∈ E) : content a ∈ Ico (A+1) (J+1) := by
    obtain ⟨hs,ht⟩ := mem_filter.mp ha
    exact mem_Ico.mpr ⟨ht,Nat.lt_succ_of_le ((content_le_height a).trans (hJ a hs))⟩
  by_cases hAJ : A ≤ J
  · have hc : (E.card:ℝ) =
        ∑ d ∈ Ico (A+1) (J+1), ((E.filter fun a => content a = d).card:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (sum_fiberwise_of_maps_to hE (fun _ => (1:ℝ))).symm
    change (E.card:ℝ) ≤ _
    rw [hc]
    calc
      _ ≤ ∑ d ∈ Ico (A+1) (J+1), 9*(J:ℝ)^2 * (1/((d:ℝ)*(d-1))) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hl,hr⟩ := mem_Ico.mp hd
        refine le_trans ?_ (slice_majorant (by omega : 1 < d) (by omega : d ≤ J))
        exact_mod_cast content_slice E J d (by omega) (fun a ha => hJ a (mem_filter.mp ha).1)
      _ ≤ _ := by
        rw [← mul_sum,telescope hA hAJ]
        rw [div_eq_mul_one_div (9*(J:ℝ)^2)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  · have he : E = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨hl,hr⟩ := mem_Ico.mp (hE a ha)
      omega
    change (E.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    positivity

end AstraMean

#check AstraMean.exceptional_content
#print axioms AstraMean.content_slice
#print axioms AstraMean.exceptional_content
