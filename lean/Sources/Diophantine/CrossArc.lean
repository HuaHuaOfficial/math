import DotsCrossDistinct
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

/-! Reduction to one fixed admissible class with individual prime outputs.
The desired result is existential in an open window.  Choose one interior
window at the start; there is no partition or summation over subwindows. -/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k L : ℕ} {D F : Frame k}

private theorem margin {a b e x : ℚ} (ha : a < x) (hb : x < b) (he : 0 < e) :
    ∃ l r, a < l ∧ l < r ∧ r < b ∧ x-e < l ∧ r < x+e := by
  obtain ⟨l,h₀,h₁⟩ := exists_between
    (show max a (x-e) < x from max_lt_iff.mpr ⟨ha,sub_lt_self _ he⟩)
  obtain ⟨r,h₂,h₃⟩ := exists_between
    (show x < min b (x+e) from lt_min hb (lt_add_of_pos_right _ he))
  exact ⟨l,r,(max_lt_iff.mp h₀).1,h₁.trans h₂,(lt_min_iff.mp h₃).1,
    (max_lt_iff.mp h₀).2,(lt_min_iff.mp h₃).2⟩

/-- A positive rational rectangle contains a smaller positive rational
rectangle disjoint from any given pricing ray. -/
private theorem off_window {u₀ u₁ v₀ v₁ A C : ℚ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hA : 0 < A) (hC : 0 < C) :
    ∃ l r s t : ℚ, (u₀ < l ∧ l < r ∧ r < u₁) ∧ (v₀ < s ∧ s < t ∧ t < v₁) ∧
      ∀ B X Y : ℚ, 0 < B → l*B < X → X < r*B → s*B < Y → Y < t*B → X*A ≠ Y*C := by
  obtain ⟨y,hy₀,hy₁⟩ := exists_between hv
  have hx : ∃ x : ℚ, u₀ < x ∧ x < u₁ ∧ x*A ≠ y*C := by
    by_contra! bad
    obtain ⟨a,ha,hb⟩ := exists_between hu
    obtain ⟨b,hc,hd⟩ := exists_between ha
    exact (ne_of_lt hd) (mul_right_cancel₀ hA.ne'
      ((bad b hc (hd.trans hb)).trans (bad a ha hb).symm))
  obtain ⟨x,hx₀,hx₁,hn⟩ := hx
  let e := |x*A-y*C| / (A+C)
  have hg := add_pos hA hC
  have he : 0 < e := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) hg
  have heq : e * (A+C) = |x*A-y*C| := div_mul_cancel₀ _ hg.ne'
  obtain ⟨l,r,hl,hr,hr',h₁,h₂⟩ := margin hx₀ hx₁ he
  obtain ⟨s,t,hs,ht,ht',h₃,h₄⟩ := margin hy₀ hy₁ he
  refine ⟨l,r,s,t,⟨hl,hr,hr'⟩,⟨hs,ht,ht'⟩,?_⟩
  intro B X Y hB hlB hrB hsB htB hxy
  have h₅ : |x*B-X| < e*B := by
    apply abs_lt.mpr
    constructor
    · linarith only [hrB.trans (mul_lt_mul_of_pos_right h₂ hB)]
    · linarith only [(mul_lt_mul_of_pos_right h₁ hB).trans hlB]
  have h₆ : |Y-y*B| < e*B := by
    apply abs_lt.mpr
    constructor
    · linarith only [(mul_lt_mul_of_pos_right h₃ hB).trans hsB]
    · linarith only [htB.trans (mul_lt_mul_of_pos_right h₄ hB)]
  have hvv : |x*A-y*C| * B < |x*A-y*C| * B := by
    calc
      _ = |(x*A-y*C)*B| := by rw [abs_mul,abs_of_pos hB]
      _ = |(x*B-X)*A + (Y-y*B)*C| := by
        rw [show (x*B-X)*A + (Y-y*B)*C = (x*A-y*C)*B by linear_combination -hxy]
      _ ≤ |(x*B-X)*A| + |(Y-y*B)*C| := abs_add_le _ _
      _ = |x*B-X| * A + |Y-y*B| * C := by rw [abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hC]
      _ < e*B*A + e*B*C := add_lt_add
        (mul_lt_mul_of_pos_right h₅ hA) (mul_lt_mul_of_pos_right h₆ hC)
      _ = _ := by rw [← heq]; ring
  exact (lt_irrefl _ hvv)

/-- What is needed from the analytic prime-ideal argument. A scalar ideal
may be returned instead of a norm prime, provided its rational prime
divides both coordinates. The same x,y occur throughout. -/
def SingleSample (D : Frame k) : Prop :=
  ∀ L : ℕ, ∃ (B : ℕ) (x y : ℤ), L < B ∧ InClass D x y ∧
    (D.u₀ * (B:ℚ) < (x:ℚ) ∧ (x:ℚ) < D.u₁ * (B:ℚ)) ∧
    (D.v₀ * (B:ℚ) < (y:ℚ) ∧ (y:ℚ) < D.v₁ * (B:ℚ)) ∧
    (∀ i, ∃ p : ℕ, p.Prime ∧ L < p ∧
      V D.forms x y (some i) = (G D (some i) : ℤ) * p) ∧
    ((∃ p : ℕ, p.Prime ∧ L < p ∧ V D.forms x y none = (G D none : ℤ) * p) ∨
      ∃ p : ℕ, p.Prime ∧ L < p ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)

/-- Prepare the modulus freely in the course of proving SingleSample. -/
theorem Refinement.single (h : Refinement F D) (hs : SingleSample F) : SingleSample D := by
  intro n
  obtain ⟨B,x,y,hB,hc,hx,hy,hl,hq⟩ := hs n
  refine ⟨B,x,y,hB,h.congr _ _ hc,?_,?_,?_,?_⟩
  · rw [← h.u₀,← h.u₁]
    exact hx
  · rw [← h.v₀,← h.v₁]
    exact hy
  · rw [← h.forms,← h.costs]
    exact hl
  · rw [← h.forms,← h.costs]
    exact hq

theorem Admissible.one_window (h : Admissible D) (hc : Coordinates D.forms) :
    ∃ F : Frame k, Coordinates F.forms ∧ Admissible F ∧ (SingleSample F → E D) := by
  obtain ⟨i,j,hi,hi',hj,hj'⟩ := hc
  obtain ⟨u₀,u₁,v₀,v₁,⟨hu,hu',hu''⟩,⟨hv,hv',hv''⟩,hoff⟩ :=
    off_window h.area.2.1 h.area.2.2.2
      (show 0 < (G D (some j) : ℚ) by exact_mod_cast h.G_pos (some j))
      (show 0 < (G D (some i) : ℚ) by exact_mod_cast h.G_pos (some i))
  let F : Frame k := {D with u₀ := u₀, u₁ := u₁, v₀ := v₀, v₁ := v₁}
  have hF : Admissible F := by
    refine ⟨h.regular,⟨h.area.1.trans hu,hu',(h.area.2.2.1).trans hv,hv'⟩,
      ?_,h.modulus,h.support,h.primitive,h.fixed,h.outside⟩
    intro x y hx hx' hy hy'
    exact h.closure x y
      (le_trans (show (D.u₀:ℝ) ≤ (u₀:ℝ) by exact_mod_cast hu.le) hx)
      (le_trans hx' (show (u₁:ℝ) ≤ (D.u₁:ℝ) by exact_mod_cast hu''.le))
      (le_trans (show (D.v₀:ℝ) ≤ (v₀:ℝ) by exact_mod_cast hv.le) hy)
      (le_trans hy' (show (v₁:ℝ) ≤ (D.v₁:ℝ) by exact_mod_cast hv''.le))
  refine ⟨F,⟨i,j,hi,hi',hj,hj'⟩,hF,?_⟩
  intro hs n
  obtain ⟨B,x,y,hB,hxy,⟨hx,hx'⟩,⟨hy,hy'⟩,hl,hq⟩ := hs (max n (hurdle D))
  have hBn : n < B := (max_lt_iff.mp hB).1
  have hBr : (0:ℚ) < (B:ℚ) := by exact_mod_cast (Nat.zero_le n).trans_lt hBn
  have ht : ∃ p : ℕ, p.Prime ∧ max n (hurdle D) < p ∧
      V D.forms x y none = (G D none : ℤ)*p := by
    rcases hq with hq | ⟨p,hp,hbig,hpx,hpy⟩
    · exact hq
    · have hn : (x:ℚ) * (G D (some j):ℚ) ≠ (y:ℚ) * (G D (some i):ℚ) :=
        hoff B x y hBr hx hx' hy hy'
      have hh : V D.forms x y (some i) * (G D (some j):ℤ) ≠
          V D.forms x y (some j) * (G D (some i):ℤ) := by
        simp only [V,Int.cast_id,hi,hi',hj,hj',one_mul,zero_mul,add_zero,zero_add]
        exact_mod_cast hn
      choose q hq using hl
      exact (h.no_scalar hp (max_lt_iff.mp hbig).2 (q:=q)
        (fun a => (hq a).1) (fun a => (hq a).2.2) hh hpx hpy).elim
  have hall : ∀ a, ∃ p : ℕ, p.Prime ∧ max n (hurdle D) < p ∧
      V D.forms x y a = (G D a : ℤ)*p := by
    rintro (_|a)
    · exact ht
    · exact hl a
  choose q hq using hall
  refine ⟨B,x,y,q,h.finish hBn hxy ?_ ?_ (fun a => (hq a).1)
    (fun a => (hq a).2.1) (fun a => (hq a).2.2)⟩
  · exact ⟨(mul_lt_mul_of_pos_right hu hBr).trans hx,
      hx'.trans (mul_lt_mul_of_pos_right hu'' hBr)⟩
  · exact ⟨(mul_lt_mul_of_pos_right hv hBr).trans hy,
      hy'.trans (mul_lt_mul_of_pos_right hv'' hBr)⟩

theorem narrow_of_single
    (sel : ∀ D : Frame k, Coordinates D.forms → Admissible D → SingleSample D) :
    NarrowSelection k := by
  intro D hc h
  obtain ⟨F,hc',hF,hback⟩ := h.one_window hc
  exact hback (sel F hc' hF)

#print axioms Refinement.single
#print axioms Admissible.one_window
#print axioms narrow_of_single
end DotsLift.CrossPrime
