import DotsCrossForms
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose

/-! One compact positivity margin and one threshold for all coordinates.
Neither the arithmetic class nor the real rectangle depends on L. -/
namespace DotsLift.CrossPrime
open Filter Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {D : Frame k}

theorem real_value_continuous (F : Forms k) (j : Slot k) :
    Continuous (fun z : ℝ × ℝ => V F z.1 z.2 j) := by
  rcases j with _|i
  · simp only [V]
    exact ((continuous_const.mul (continuous_fst.pow 2)).add
      ((continuous_const.mul continuous_fst).mul continuous_snd)).add
      (continuous_const.mul (continuous_snd.pow 2))
  · simp only [V]
    exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem Admissible.real_floor (h : Admissible D) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ,
      (D.u₀:ℝ) ≤ x → x ≤ (D.u₁:ℝ) → (D.v₀:ℝ) ≤ y → y ≤ (D.v₁:ℝ) →
      ∀ j, c ≤ V D.forms x y j := by
  let C := Set.Icc (D.u₀:ℝ) (D.u₁:ℝ) ×ˢ Set.Icc (D.v₀:ℝ) (D.v₁:ℝ)
  have hc : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hh : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ z ∈ C, c ≤ V D.forms z.1 z.2 j :=
    fun j => hc.exists_forall_le' (real_value_continuous D.forms j).continuousOn
      (fun z hz => h.closure z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2 j)
  choose c h₀ using hh
  obtain ⟨i,_,h₁⟩ := Finset.exists_min_image univ c ⟨none,mem_univ none⟩
  refine ⟨c i,(h₀ i).1,?_⟩
  intro x y hx hx' hy hy' j
  exact (h₁ j (mem_univ j)).trans ((h₀ j).2 (x,y) ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩)

theorem rescale_lines (F : Forms k) (x y : ℤ) {B : ℝ} (hB : B ≠ 0) (i : Fin k) :
    B * V F ((x:ℝ)/B) ((y:ℝ)/B) (some i) = ((V F x y (some i) : ℤ) : ℝ) := by
  simp only [V,Int.cast_add,Int.cast_mul,Int.cast_id]
  field_simp
  <;> ring

theorem rescale_quad (F : Forms k) (x y : ℤ) {B : ℝ} (hB : B ≠ 0) :
    B^2 * V F ((x:ℝ)/B) ((y:ℝ)/B) none = ((V F x y none : ℤ) : ℝ) := by
  simp only [V,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_id]
  field_simp
  <;> ring

theorem Admissible.real_bill (h : Admissible D) (L : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ x y : ℤ,
      (D.u₀:ℝ) * B ≤ x → (x:ℝ) ≤ (D.u₁:ℝ) * B →
      (D.v₀:ℝ) * B ≤ y → (y:ℝ) ≤ (D.v₁:ℝ) * B →
      (∀ i, (G D (some i):ℤ) * L < V D.forms x y (some i)) ∧
        (G D none:ℤ) * (L:ℤ)^2 < V D.forms x y none := by
  obtain ⟨c,hc,hfloor⟩ := h.real_floor
  let g := univ.sup (G D)
  have hg : ∀ i, G D i ≤ g := fun i => Finset.le_sup (mem_univ i)
  let n : ℕ := g*L + g*L^2
  obtain ⟨B₀,h₀⟩ := exists_nat_gt ((n:ℝ)/c)
  filter_upwards [eventually_ge_atTop B₀,eventually_ge_atTop 1] with B hb hb'
  intro x y hx hx' hy hy'
  have h₁ : (1:ℝ) ≤ B := by exact_mod_cast hb'
  have hB : (0:ℝ) < B := zero_lt_one.trans_le h₁
  have hw : (n:ℝ) < B*c :=
    (div_lt_iff₀ hc).mp (h₀.trans_le (by exact_mod_cast hb))
  have hV := hfloor ((x:ℝ)/B) ((y:ℝ)/B)
    ((le_div_iff₀ hB).mpr hx) ((div_le_iff₀ hB).mpr hx')
    ((le_div_iff₀ hB).mpr hy) ((div_le_iff₀ hB).mpr hy')
  constructor
  · intro i
    have hprice : G D (some i)*L ≤ n :=
      (Nat.mul_le_mul_right L (hg (some i))).trans (Nat.le_add_right _ _)
    have ht : (n:ℝ) < ((V D.forms x y (some i) : ℤ) : ℝ) := by
      rw [← rescale_lines D.forms x y hB.ne' i]
      exact hw.trans_le (mul_le_mul_of_nonneg_left (hV _) hB.le)
    exact lt_of_le_of_lt (show (G D (some i):ℤ) * L ≤ (n:ℤ) by exact_mod_cast hprice)
      (by exact_mod_cast ht)
  · have hprice : G D none * L^2 ≤ n :=
      (Nat.mul_le_mul_right _ (hg none)).trans (Nat.le_add_left _ _)
    have ht : (n:ℝ) < ((V D.forms x y none : ℤ) : ℝ) := by
      rw [← rescale_quad D.forms x y hB.ne']
      exact hw.trans_le (mul_le_mul (show (B:ℝ) ≤ (B:ℝ)^2 by rw [sq]; exact le_mul_of_one_le_right hB.le h₁) (hV none) hc.le (sq_nonneg _))
    exact lt_of_le_of_lt (show (G D none:ℤ)*(L:ℤ)^2 ≤ (n:ℤ) by exact_mod_cast hprice)
      (by exact_mod_cast ht)

#print axioms Admissible.real_floor
#print axioms Admissible.real_bill
end DotsLift.CrossPrime
