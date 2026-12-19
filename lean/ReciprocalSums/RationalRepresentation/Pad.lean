import ReciprocalSums.RationalRepresentation.Tile
import ReciprocalSums.SimultaneousPrimes.CrossTagX
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic

/-! QD10, §1. A single five-coordinate witness, rescaled just once.
The additional entries all equal the arithmetic mean.  Its two special
indices can be placed at any ordered pair in the final dimension. -/
namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Binary
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 690000

private theorem pair_integral {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (vx : v x = -1) (vy : v y = -1) : 0 ≤ v (x+y) := by
  have hv : Val (-x/y) 0 := by
    have h : Val (-x) (-1) := (show Val x (-1) from ⟨hx.ne',vx⟩).minus
    refine ⟨div_ne_zero h.nz hy.ne',?_⟩
    exact (padicValRat.div h.nz hy.ne').trans (by
      change v (-x) - v y = 0
      rw [h.eq,vy,sub_self])
  have hu : -x/y ≠ 1 := fun h =>
    (show -x ≠ 1*y by linarith) ((div_eq_iff hy.ne').mp h)
  have ht : Val (-x/y-1) (v (-x/y-1)) := ⟨sub_ne_zero.mpr hu,rfl⟩
  have h := (ht.times (show Val y (-1) from ⟨hy.ne',vy⟩).minus).eq
  rw [show (-x/y-1)*(-y) = x+y by field_simp <;> ring] at h
  have hp := unit_diff _ hv hu
  omega

private theorem add_integral {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (vx : 0 ≤ v x) (vy : 0 ≤ v y) : 0 ≤ v (x+y) :=
  (le_min vx vy).trans (padicValRat.min_le_padicValRat_add (add_pos hx hy).ne')

private theorem padded_five {t b : ℚ} (ht : 0 < t)
    (hs : CrossX.Anchored (5*t*b)) :
    ∃ y : Fin 5 → ℚ, level (5*t) b y ∧ tags 0 1 y ∧ v (y 0) < v t := by
  obtain ⟨x,hx,hprod,hne,h₀,h₁,h₄,h₂,h₃,-⟩ := hs
  let S := ∑ k, x k
  have hS : 0 < S := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hs0 : 0 ≤ v S := by
    unfold S
    rw [Fin.sum_univ_five]
    exact add_integral (add_pos (add_pos (add_pos (hx 0) (hx 1)) (hx 2)) (hx 3)) (hx 4)
      (add_integral (add_pos (add_pos (hx 0) (hx 1)) (hx 2)) (hx 3)
        (add_integral (add_pos (hx 0) (hx 1)) (hx 2)
          (pair_integral (hx 0) (hx 1) h₀ h₁) h₂.le) h₃.le) h₄.ge
  let c := 5*t/S
  have hc : 0 < c := div_pos (by positivity) hS
  have he : c*S = 5*t := div_mul_cancel₀ _ hS.ne'
  have hv : Val (5:ℚ) 0 := by
    have h := (show Val (1:ℚ) 0 from ⟨one_ne_zero,padicValRat.one⟩).lower
      Binary.two.sq (by decide)
    norm_num at h
    exact h
  have hvc : v c + v S = 0 + v t := by
    have h := ((show Val c (v c) from ⟨hc.ne',rfl⟩).times
      (show Val S (v S) from ⟨hS.ne',rfl⟩)).eq
    rw [he] at h
    exact h.symm.trans (hv.times (show Val t (v t) from ⟨ht.ne',rfl⟩)).eq
  have hcval (i : Fin 5) : v (c*x i) = v c + v (x i) :=
    padicValRat.mul hc.ne' (hx i).ne'
  refine ⟨fun i => c*x i,⟨fun i => mul_pos hc (hx i),?_,?_⟩,
    ⟨fun h => hne (mul_left_cancel₀ hc.ne' h),?_,?_⟩,?_⟩
  · rw [← Finset.mul_sum]
    exact he
  · simp only [mul_inv,← Finset.mul_sum]
    rw [← div_eq_inv_mul]
    apply (div_eq_iff hc.ne').mpr
    apply mul_right_cancel₀ hS.ne'
    rw [mul_assoc,he]
    exact (mul_comm _ S).trans (hprod.trans (mul_comm _ _))
  · rw [hcval,hcval,h₀,h₁]
  · intro k hk hk'
    rw [hcval,hcval,h₀]
    have he' : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases he' with rfl|rfl|rfl <;> omega
  · rw [hcval,h₀]
    omega

private theorem ordered_pair {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ e : Fin n ≃ (Fin 5 ⊕ Fin (n-5)), e i = Sum.inl 0 ∧ e j = Sum.inl 1 := by
  let e : Fin n ≃ (Fin 5 ⊕ Fin (n-5)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let f := e.trans (Equiv.swap (e i) (Sum.inl 0))
  have hi : f i = Sum.inl 0 := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f j) (Sum.inl 1)),?_,Equiv.swap_apply_left _ _⟩
  exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne hij)
    (show f i ≠ Sum.inl 1 by rw [hi];simp)).trans hi

theorem start {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) (hij : i ≠ j)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hg : (n:ℚ)^2 < a*b)
    (hs : ∀ K : ℚ, 25 < K → CrossX.Anchored K) :
    (base a b i j).Nonempty := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  let t := a / n
  have ht : 0 < t := div_pos ha hn'
  have hc : ((n-5:ℕ):ℚ) = (n:ℚ)-5 := by rw [Nat.cast_sub hn];norm_num
  let B := b - ((n-5:ℕ):ℚ)*t⁻¹
  have hid : 5*t*B = 25 + 5*(a*b-(n:ℚ)^2)/n := by
    unfold B t
    rw [hc]
    field_simp;ring
  have hK : 25 < 5*t*B := by
    rw [hid]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (sub_pos.mpr hg)) hn')
  obtain ⟨y,hy,htag,hsmall⟩ := padded_five ht (hs _ hK)
  obtain ⟨e,hi,hj⟩ := ordered_pair hn i j hij
  let f : Fin 5 ⊕ Fin (n-5) → ℚ := Sum.elim y (fun _ => t)
  let x : Fin n → ℚ := fun k => f (e k)
  have hxi : x i = y 0 := congrArg f hi
  have hxj : x j = y 1 := congrArg f hj
  refine ⟨lift x,x,rfl,⟨?_,?_,?_⟩,?_⟩
  · intro k
    change 0 < f (e k)
    cases e k with
    | inl r => exact hy.1 r
    | inr _ => exact ht
  · change (∑ k, f (e k)) = a
    rw [e.sum_comp f,Fintype.sum_sum_type]
    change (∑ k, y k) + (∑ _ : Fin (n-5), t) = a
    rw [hy.2.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc]
    unfold t
    field_simp;ring
  · change (∑ k, (f (e k))⁻¹) = b
    rw [e.sum_comp (fun r => (f r)⁻¹),Fintype.sum_sum_type]
    change (∑ k, (y k)⁻¹) + (∑ _ : Fin (n-5), t⁻¹) = b
    rw [hy.2.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_add_cancel _ _
  · unfold tags
    rw [hxi,hxj]
    refine ⟨htag.1,htag.2.1,?_⟩
    intro k ki kj
    change v (y 0) < v (f (e k))
    cases hk : e k with
    | inl r =>
      exact htag.2.2 r
        (fun he => ki (e.injective (by rw [hk,he,hi])))
        (fun he => kj (e.injective (by rw [hk,he,hj])))
    | inr _ => exact hsmall

end
end ReciprocalSums.RationalRepresentation
