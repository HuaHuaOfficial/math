import ReciprocalSums.Quantitative.CongruenceClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! # Theorem 10.1 with independent local cosets

Each primitive row excludes at most one affine slope, and the quadratic
excludes at most two. No good-reduction condition on resultants or
determinants is required for this counting argument.
-/
open ReciprocalSums.CrossPrime Finset
namespace ReciprocalSums.Quantitative
set_option autoImplicit false
variable {k : ℕ}

structure TenData (C : Cosets k) : Prop where
  size : 2 ≤ k
  leading : C.forms.a ≠ 0
  positive : 0 < disc C.forms
  nonsquare : ¬ IsSquare (disc C.forms)
  coordinates : Coordinates C.forms
  primitive : ∀ i, Int.gcd (C.forms.left i) (C.forms.right i) = 1
  det : ∀ i j, i ≠ j →
    C.forms.left i * C.forms.right j ≠ C.forms.left j * C.forms.right i
  small : ∀ p : ℕ, p.Prime → p ≤ 2*k+10 → p ∈ C.S
  divides : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ C.forms.a → p ∈ C.S
  local_primitive : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)
  box : C.Box

namespace TenData
variable {C : Cosets k}

theorem regular (h : TenData C) : Nondegenerate C.forms := by
  refine ⟨?_,h.det,h.positive,fun e => h.nonsquare ((isSquare_iff_exists_sq _).mpr e)⟩
  intro i
  by_contra! hz
  have hi := h.primitive i
  simp [hz.1,hz.2] at hi

private theorem quad_cover {p : ℕ} [Fact p.Prime] (F : Forms k) (ha : (F.a : ZMod p) ≠ 0) :
    ∃ r s : ZMod p, ∀ t : ZMod p, V F t 1 none = 0 → t = r ∨ t = s := by
  by_cases h : ∃ r : ZMod p, V F r 1 none = 0
  · obtain ⟨r,hr⟩ := h
    refine ⟨r, -(F.b:ZMod p) / F.a - r, ?_⟩
    intro t ht
    have he : (t-r)*((F.a:ZMod p)*(t+r)+F.b) = 0 := by
      simp only [V] at ht hr
      linear_combination ht - hr
    rcases mul_eq_zero.mp he with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    · right
      rw [eq_sub_iff_add_eq, eq_div_iff ha]
      linear_combination e
  · exact ⟨0,0,fun t ht => False.elim (h ⟨t,ht⟩)⟩

private theorem slope (h : TenData C) {p : ℕ} [Fact p.Prime] (i : Fin k)
    (t : ZMod p) (ht : V C.forms t 1 (some i) = 0) :
    t = -(C.forms.right i:ZMod p) / C.forms.left i := by
  have hl : (C.forms.left i:ZMod p) ≠ 0 := by
    intro hz
    have hr : (C.forms.right i:ZMod p) = 0 := by simpa [V,hz] using ht
    have hd := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr)
    rw [h.primitive] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  rw [eq_div_iff hl]
  simp only [V] at ht
  linear_combination ht

theorem outside (h : TenData C) (p : ℕ) (hp : p.Prime) (hs : p ∉ C.S) :
    ∃ x y : ℤ, ∀ j, ¬ (p:ℤ) ∣ V C.forms x y j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha : (C.forms.a:ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (fun hd => hs (h.divides p hp hd))
  obtain ⟨r,s,hq⟩ := quad_cover C.forms ha
  let f : Fin k → ZMod p := fun i => -(C.forms.right i:ZMod p) / C.forms.left i
  let bad := insert r (insert s (univ.image f))
  have hcount : bad.card < (univ : Finset (ZMod p)).card := by
    have hbig : ¬ p ≤ 2*k+10 := fun e => hs (h.small p hp e)
    have hi : (univ.image f).card ≤ k := by simpa using (card_image_le (s:=univ) (f:=f))
    have hs' := card_insert_le s (univ.image f)
    have hr' := card_insert_le r (insert s (univ.image f))
    rw [card_univ,ZMod.card]
    unfold bad
    omega
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hcount
  refine ⟨t.val,1,?_⟩
  intro j hj
  apply ht
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj
  have he : V C.forms t 1 j = 0 := by
    cases j <;> simpa [V] using hz
  cases j with
  | none =>
    rcases hq t he with e|e <;> simp [bad,e]
  | some i =>
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,(h.slope i t he).symm⟩))

theorem admissible (h : TenData C) : Admissible C.frame :=
  C.admissible h.box h.coordinates h.regular h.local_primitive h.outside
end TenData

theorem theorem_10_1_cosets_of_general (g : General) {C : Cosets k} (h : TenData C) : C.Count :=
  C.count_of_lower (g C.frame h.size h.leading h.coordinates h.admissible)

end ReciprocalSums.Quantitative
