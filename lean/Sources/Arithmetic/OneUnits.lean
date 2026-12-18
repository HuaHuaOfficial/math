import Mathlib

/-! Independent square classes of units in an arbitrary number field.
The first bit records torsion.  It need not be represented by −1,
since the fields further up a tower may already contain a square root. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField NumberField.Units
open scoped Classical
variable {L : Type*} [Field L] [NumberField L]

theorem missing_torsion (L : Type*) [Field L] [NumberField L] :
    ∃ t : torsion L, ∀ u : torsion L, t ≠ u*u := by
  by_contra! h
  have hs : Function.Surjective (fun u : torsion L => u*u) := by
    intro t
    obtain ⟨u,hu⟩ := h t
    exact ⟨u,hu.symm⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  have he : (⟨-1,neg_one_mem_torsion⟩ : torsion L) = 1 := by
    apply hi
    apply Subtype.ext
    simp
  have hf := congrArg (fun u : torsion L => u.val.val) he
  norm_num at hf

abbrev Index (L : Type*) [Field L] [NumberField L] :=
  Fin (NumberField.Units.rank L)

def linear (t : torsion L) (e : Index L → ℤ) : (𝓞 L)ˣ :=
  t.val * ∏ i, fundSystem L i ^ e i

theorem linear_mul (t t' : torsion L) (e e' : Index L → ℤ) :
    linear t e * linear t' e' = linear (t*t') (e+e') := by
  simp only [linear,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,Subgroup.coe_mul]
  ac_rfl

theorem linear_inj {t t' : torsion L} {e e' : Index L → ℤ}
    (h : linear t e = linear t' e') : t=t' ∧ e=e' := by
  have he : (t,e)=(t',e') :=
    (exist_unique_eq_mul_prod L (linear t e)).unique
      (y₁:=(t,e)) (y₂:=(t',e')) rfl h
  exact Prod.mk.inj he

abbrev Bits (L : Type*) [Field L] [NumberField L] :=
  Fin 2 × (Index L → Fin 2)

def unitRep (t : torsion L) (e : Bits L) : (𝓞 L)ˣ :=
  linear (t^e.1.val) (fun i => ((e.2 i).val:ℤ))

theorem unit_separate {t : torsion L} (ht : ∀ u : torsion L, t ≠ u*u)
    (e f : Bits L) (z : (𝓞 L)ˣ) (h : unitRep t e * unitRep t f = z * z) : e=f := by
  obtain ⟨⟨a,v⟩,ha,_⟩ := exist_unique_eq_mul_prod L z
  change z=linear a v at ha
  rw [ha,unitRep,unitRep,linear_mul,linear_mul] at h
  obtain ⟨h₁,h₂⟩ := linear_inj h
  apply Prod.ext
  · have he := e.1.isLt
    have hf := f.1.isLt
    by_contra hn
    have hx : e.1.val + f.1.val = 1 := by omega
    rw [←pow_add,hx,pow_one] at h₁
    exact ht a h₁
  funext i
  have he := (e.2 i).isLt
  have hf := (f.2 i).isLt
  have hv := congrFun h₂ i
  simp only [Pi.add_apply] at hv
  omega

theorem unit_separate_ring {t : torsion L} (ht : ∀ u : torsion L, t ≠ u*u)
    (e f : Bits L) (z : 𝓞 L) (h : (unitRep t e * unitRep t f).val = z * z) : e=f := by
  have hu : IsUnit (z*z) := h ▸ (unitRep t e * unitRep t f).isUnit
  obtain ⟨v,rfl⟩ := isUnit_of_mul_isUnit_left hu
  exact unit_separate ht e f v (Units.ext h)

open NumberField.InfinitePlace in
theorem card_bits {n : ℕ} (hd : 2*n ≤ Module.finrank ℚ L) :
    2^n ≤ Fintype.card (Bits L) := by
  simp only [Bits,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have := card_add_two_mul_card_eq_rank L
  omega

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.missing_torsion
#print axioms G5.AstraOnePlace.unit_separate_ring
#print axioms G5.AstraOnePlace.card_bits

