import Mathlib

/-!
# A cyclic coordinate on the residue group

All exponents are natural numbers. Only their congruence modulo eight
will enter the finite scalar obstruction.
-/
noncomputable section
namespace AstraTame
open scoped Classical
variable {r : ℕ} [hr : Fact r.Prime]

theorem cyclic_log (hr8 : r%8=1) :
    ∃ (g : (ZMod r)ˣ) (e : (ZMod r)ˣ → ℕ),
      orderOf g=r-1 ∧ (∀ u, g^(e u)=u) ∧ quadraticChar (ZMod r) g= -1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod r)ˣ)
  have he (u : (ZMod r)ˣ) : ∃ i : ℕ, g^i=u := by
    change u ∈ Submonoid.powers g
    rw [mem_powers_iff_mem_zpowers]
    exact hg u
  choose e he using he
  refine ⟨g,e,?_,he,?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_units,
      Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one'
    (show ringChar (ZMod r)≠2 by rw [ZMod.ringChar_zmod_n];omega)
  apply (quadraticChar_dichotomy g.ne_zero).resolve_left
  intro h
  rw [←he a,Units.val_pow_eq_pow_val,map_pow,h,one_pow] at ha
  norm_num at ha

variable {g : (ZMod r)ˣ} {e : (ZMod r)ˣ → ℕ}

theorem log_eight (hr8 : r%8=1) (hg : orderOf g=r-1)
    (he : ∀ u, g^(e u)=u) {u : (ZMod r)ˣ} {m : ℕ} (h : g^m=u) :
    e u ≡ m [MOD 8] := by
  have ho : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg];have := hr.out.one_lt;omega)
  exact (ho.pow_eq_pow_iff_modEq.mp ((he u).trans h.symm)).of_dvd (by rw [hg];omega)

theorem log_odd (he : ∀ u, g^(e u)=u) (hq : quadraticChar (ZMod r) g= -1)
    {a : (ZMod r)ˣ} (ha : ¬IsSquare (a:ZMod r)) : Odd (e a) := by
  have hh := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  rw [←he a,Units.val_pow_eq_pow_val,map_pow,hq] at hh
  rcases Nat.even_or_odd (e a) with ho|ho
  · rw [ho.neg_one_pow] at hh
    norm_num at hh
  exact ho

end AstraTame
#print axioms AstraTame.cyclic_log
#print axioms AstraTame.log_eight
#print axioms AstraTame.log_odd
