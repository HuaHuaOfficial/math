import DotsCrossWiden
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.LinearCombination

/-! Distinctness for all the rational primes at a single input.
No diagonal-density subtraction and no primality hypothesis on the forms'
contents.  All determinant and resultant exceptions are fixed in advance. -/
namespace DotsLift.CrossPrime
open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k p B L : ℕ} {D : Frame k} {F : Forms k} {x y : ℤ}

theorem Nondegenerate.a_ne (h : Nondegenerate F) : F.a ≠ 0 := by
  intro e
  exact h.nonsquare ⟨F.b,by simp [disc,e]⟩

def crossRes (F : Forms k) (i : Fin k) : ℤ :=
  F.a * F.right i ^ 2 - F.b * F.left i * F.right i + F.c * F.left i ^ 2

theorem Nondegenerate.res_ne (h : Nondegenerate F) (i : Fin k) : crossRes F i ≠ 0 := by
  intro he
  by_cases hl : F.left i = 0
  · have hr := (h.nonzero i).resolve_left (not_not.mpr hl)
    exact (mul_ne_zero h.a_ne (pow_ne_zero 2 hr)) (by simpa [crossRes,hl] using he)
  have hid : (F.b * F.left i - 2 * F.a * F.right i)^2 =
      F.left i ^ 2 * disc F := by
    unfold crossRes at he
    unfold disc
    linear_combination 4 * F.a * he
  have hd : F.left i ∣ F.b * F.left i - 2 * F.a * F.right i :=
    (Int.pow_dvd_pow_iff (show 2 ≠ (0:ℕ) by decide)).mp ⟨disc F,hid⟩
  obtain ⟨z,hz⟩ := hd
  rw [hz,mul_pow] at hid
  exact h.nonsquare ⟨z,(mul_left_cancel₀ (pow_ne_zero 2 hl) hid).symm⟩

def obstacle (F : Forms k) : Slot k → Slot k → ℤ
  | none, none => 0
  | none, some j => crossRes F j
  | some i, none => crossRes F i
  | some i, some j => F.left i * F.right j - F.left j * F.right i

theorem Nondegenerate.obstacle_ne (h : Nondegenerate F) {i j : Slot k} (hn : i ≠ j) :
    obstacle F i j ≠ 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · exact (hn rfl).elim
  · exact h.res_ne j
  · exact h.res_ne i
  · exact sub_ne_zero.mpr (h.det i j (fun e => hn (congrArg some e)))

/-- All constants needed to separate the normalized labels. -/
def hurdle (D : Frame k) : ℕ :=
  D.modulus + univ.sup (G D) +
    univ.sup (fun i => univ.sup (fun j => (obstacle D.forms i j).natAbs))

theorem hurdle_mod (D : Frame k) : D.modulus ≤ hurdle D := by
  unfold hurdle
  omega

theorem hurdle_cost (D : Frame k) (i : Slot k) : G D i ≤ hurdle D := by
  have hh : G D i ≤ univ.sup (G D) := Finset.le_sup (mem_univ i)
  unfold hurdle
  omega

theorem hurdle_pair (D : Frame k) (i j : Slot k) :
    (obstacle D.forms i j).natAbs ≤ hurdle D := by
  unfold hurdle
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.le_sup_of_le (mem_univ i) (Finset.le_sup (f:=fun j => (obstacle D.forms i j).natAbs) (mem_univ j))

private theorem res_divides {i : Fin k} (hp : p.Prime)
    (ha : (p:ℤ) ∣ V F x y (some i)) (hb : (p:ℤ) ∣ V F x y none)
    (hn : ¬ (p:ℤ) ∣ crossRes F i) : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  simp only [V,Int.cast_id] at ha hb
  have h₁ : (p:ℤ) ∣ crossRes F i * x^2 := by
    rw [show crossRes F i * x^2 =
      (F.a*x^2+F.b*x*y+F.c*y^2)*F.right i^2 -
      (F.left i*x+F.right i*y)*(F.b*F.right i*x+F.c*(F.right i*y-F.left i*x))
      by unfold crossRes; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  have h₂ : (p:ℤ) ∣ crossRes F i * y^2 := by
    rw [show crossRes F i * y^2 =
      (F.a*x^2+F.b*x*y+F.c*y^2)*F.left i^2 -
      (F.left i*x+F.right i*y)*(F.a*(F.left i*x-F.right i*y)+F.b*F.left i*y)
      by unfold crossRes; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  have hi := Nat.prime_iff_prime_int.mp hp
  exact ⟨hi.dvd_of_dvd_pow ((hi.dvd_or_dvd h₁).resolve_left hn),
    hi.dvd_of_dvd_pow ((hi.dvd_or_dvd h₂).resolve_left hn)⟩

theorem common_coordinate {i j : Slot k} (hp : p.Prime)
    (ha : (p:ℤ) ∣ V F x y i) (hb : (p:ℤ) ∣ V F x y j)
    (hn : ¬ (p:ℤ) ∣ obstacle F i j) : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  rcases i with _ | i <;> rcases j with _ | j
  · exact (hn (dvd_zero _)).elim
  · exact res_divides hp hb ha hn
  · exact res_divides hp ha hb hn
  · simp only [V,Int.cast_id] at ha hb
    have h₁ : (p:ℤ) ∣ obstacle F (some i) (some j) * x := by
      rw [show obstacle F (some i) (some j) * x =
        (F.left i*x+F.right i*y)*F.right j - (F.left j*x+F.right j*y)*F.right i
        by simp only [obstacle]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    have h₂ : (p:ℤ) ∣ obstacle F (some i) (some j) * y := by
      rw [show obstacle F (some i) (some j) * y =
        (F.left j*x+F.right j*y)*F.left i - (F.left i*x+F.right i*y)*F.left j
        by simp only [obstacle]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
    have hi := Nat.prime_iff_prime_int.mp hp
    exact ⟨(hi.dvd_or_dvd h₁).resolve_left hn,(hi.dvd_or_dvd h₂).resolve_left hn⟩

theorem Admissible.axis_eq (h : Admissible D) (hp : p.Prime) (hl : hurdle D < p)
    {q : ℕ} {i : Slot k} (hq : q.Prime)
    (hv : V D.forms x y i = (G D i : ℤ) * q) (hd : (p:ℤ) ∣ V D.forms x y i) :
    p = q := by
  rw [hv,← Nat.cast_mul] at hd
  have hn : ¬ p ∣ G D i := fun hpg =>
    (not_le.mpr ((hurdle_cost D i).trans_lt hl)) (Nat.le_of_dvd (h.G_pos i) hpg)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hd)).resolve_left hn)

theorem Admissible.no_common (h : Admissible D) (hp : p.Prime) (hl : hurdle D < p)
    {q : ℕ} (hq : q.Prime) (hv : V D.forms x y none = (G D none : ℤ) * q)
    (hx : (p:ℤ) ∣ x) (hy : (p:ℤ) ∣ y) : False := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv'⟩ := hy
  have ht : (p:ℤ)^2 ∣ V D.forms x y none := by
    refine ⟨V D.forms u v none,?_⟩
    rw [hu,hv']
    simp only [V,Int.cast_id]
    ring
  have he := h.axis_eq hp hl hq hv ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans ht)
  rw [hv,← he,sq] at ht
  have hd := (mul_dvd_mul_iff_right (Nat.prime_iff_prime_int.mp hp).ne_zero).mp ht
  exact (not_le.mpr ((hurdle_cost D none).trans_lt hl))
    (Nat.le_of_dvd (h.G_pos none) (Int.natCast_dvd_natCast.mp hd))

/-- Pairwise separation is automatic, including linear/quadratic pairs. -/
theorem Admissible.injective (h : Admissible D) {q : Slot k → ℕ}
    (hp : ∀ i, (q i).Prime) (hl : ∀ i, hurdle D < q i)
    (hv : ∀ i, V D.forms x y i = (G D i : ℤ) * q i) : Function.Injective q := by
  intro i j he
  by_contra hn
  have hobs := h.regular.obstacle_ne hn
  have no : ¬ (q i:ℤ) ∣ obstacle D.forms i j := by
    intro hd
    exact (not_le.mpr ((hurdle_pair D i j).trans_lt (hl i))) (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hobs)) (Int.natCast_dvd.mp hd))
  have hi : (q i:ℤ) ∣ V D.forms x y i := by rw [hv i]; exact dvd_mul_left _ _
  have hj : (q i:ℤ) ∣ V D.forms x y j := by rw [hv j,he]; exact dvd_mul_left _ _
  obtain ⟨hx,hy⟩ := common_coordinate (hp i) hi hj no
  exact h.no_common (hp i) (hl i) (hp none) (hv none) hx hy

/-- Final adapter for the analytic selection: no extra sieve for coincidences. -/
theorem Admissible.finish (h : Admissible D) {q : Slot k → ℕ}
    (hB : L < B) (hc : InClass D x y)
    (hx : D.u₀ * (B:ℚ) < (x:ℚ) ∧ (x:ℚ) < D.u₁ * (B:ℚ))
    (hy : D.v₀ * (B:ℚ) < (y:ℚ) ∧ (y:ℚ) < D.v₁ * (B:ℚ))
    (hp : ∀ i, (q i).Prime) (hl : ∀ i, max L (hurdle D) < q i)
    (hv : ∀ i, V D.forms x y i = (G D i : ℤ) * q i) : Joint D L B x y q := by
  have hs := fun i => (max_lt_iff.mp (hl i)).2
  refine ⟨hB,hc,hx,hy,h.injective hp hs hv,hp,?_,hv⟩
  intro i
  refine ⟨?_,(max_lt_iff.mp (hl i)).1⟩
  intro hi
  exact (not_le.mpr ((hurdle_mod D).trans_lt (hs i)))
    (Nat.le_of_dvd h.modulus ((h.support _).mp hi).2)

/-- A scalar prime (in particular a fresh inert prime from a quadratic
ideal calculation) would force all linear prices to give the same quotient.
The pricing ratios may be kept off one diagonal at the outset. -/
theorem Admissible.no_scalar (h : Admissible D) (hp : p.Prime) (hl : hurdle D < p)
    {q : Fin k → ℕ} (hq : ∀ i, (q i).Prime)
    (hv : ∀ i, V D.forms x y (some i) = (G D (some i) : ℤ) * q i)
    {i j : Fin k}
    (hoff : V D.forms x y (some i) * (G D (some j):ℤ) ≠
      V D.forms x y (some j) * (G D (some i):ℤ))
    (hx : (p:ℤ) ∣ x) (hy : (p:ℤ) ∣ y) : False := by
  have hsame : ∀ a, p = q a := by
    intro a
    apply h.axis_eq hp hl (hq a) (hv a)
    simp only [V,Int.cast_id]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  apply hoff
  rw [hv i,hv j,← hsame i,← hsame j]
  ring

#print axioms Nondegenerate.res_ne
#print axioms common_coordinate
#print axioms Admissible.no_common
#print axioms Admissible.injective
#print axioms Admissible.finish
#print axioms Admissible.no_scalar
end DotsLift.CrossPrime
