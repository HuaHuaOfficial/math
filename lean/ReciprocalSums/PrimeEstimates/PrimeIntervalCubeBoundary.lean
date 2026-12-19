import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeCount

noncomputable section
open Finset
open scoped BigOperators Classical

namespace ReciprocalSums.Diophantine.IntervalCube
variable {I : Type*} [DecidableEq I] [Fintype I]

def atVertex (p : ℤ × (I→ℤ)) (S : Finset I) : ℤ := p.1 + ∑ i∈S,p.2 i

def Between (l u : ℤ) (p : ℤ × (I→ℤ)) : Prop :=
  ∀ S : Finset I, l ≤ atVertex p S ∧ atVertex p S ≤ u

abbrev Boundary (I : Type*) (l u l' u' : ℤ) [DecidableEq I] [Fintype I] :=
  {p : ℤ × (I→ℤ) // Between l u p ∧ ¬Between l' u' p}

variable {l u l' u' : ℤ}

def failedVertex (p : Boundary I l u l' u') : Finset I :=
  Classical.choose (not_forall.mp p.property.2)

theorem failedVertex_spec (p : Boundary I l u l' u') :
    ¬(l' ≤ atVertex p.val (failedVertex p) ∧ atVertex p.val (failedVertex p) ≤ u') :=
  Classical.choose_spec (not_forall.mp p.property.2)

def encodeBoundaryValue (l l' u' : ℤ) (a : ℤ) : ℕ :=
  (if a<l' then a-l else l'-l+(a-u'-1)).toNat

theorem encodeBoundaryValue_inj {a b : ℤ} (h₁ : l≤l') (h₂ : l'≤u')
    (ha : l≤a ∧ ¬(l'≤a ∧ a≤u'))
    (hb : l≤b ∧ ¬(l'≤b ∧ b≤u'))
    (h : encodeBoundaryValue l l' u' a = encodeBoundaryValue l l' u' b) : a=b := by
  unfold encodeBoundaryValue at h
  split at h <;> split at h <;> omega

def packBoundary (h₁ : l≤l') (h₂ : l'≤u') (h₃ : u'≤u) (p : Boundary I l u l' u') :
    (Finset I) × ((I→Fin ((2*(u-l)).toNat+1)) × Fin ((l'-l)+(u-u')).toNat) := by
  refine ⟨failedVertex p,(fun i => ⟨(p.val.2 i+(u-l)).toNat,?_⟩),⟨
    encodeBoundaryValue l l' u' (atVertex p.val (failedVertex p)),?_⟩⟩
  · have hs := p.property.1 {i}
    have h0 := p.property.1 ∅
    simp only [atVertex,sum_empty,sum_singleton,add_zero] at hs h0
    omega
  · have h := p.property.1 (failedVertex p)
    have hn := failedVertex_spec p
    unfold encodeBoundaryValue
    split <;> omega

theorem packBoundary_inj (h₁ : l≤l') (h₂ : l'≤u') (h₃ : u'≤u) :
    Function.Injective (packBoundary (I:=I) h₁ h₂ h₃) := by
  intro p q h
  have hS : failedVertex p=failedVertex q := congrArg Prod.fst h
  have hd (i : I) : p.val.2 i=q.val.2 i := by
    have hh := congrArg (fun z => (z.2.1 i).val) h
    change (p.val.2 i+(u-l)).toNat = (q.val.2 i+(u-l)).toNat at hh
    have hs := p.property.1 {i}
    have h0 := p.property.1 ∅
    have hs' := q.property.1 {i}
    have h0' := q.property.1 ∅
    simp only [atVertex,sum_empty,sum_singleton,add_zero] at hs h0 hs' h0'
    omega
  have hv := congrArg (fun z => z.2.2.val) h
  change encodeBoundaryValue l l' u' (atVertex p.val (failedVertex p)) =
    encodeBoundaryValue l l' u' (atVertex q.val (failedVertex q)) at hv
  have hval := encodeBoundaryValue_inj h₁ h₂
    ⟨(p.property.1 (failedVertex p)).1,failedVertex_spec p⟩
    ⟨(q.property.1 (failedVertex q)).1,failedVertex_spec q⟩ hv
  rw [←hS] at hval
  have hsum : (∑ i∈failedVertex p,p.val.2 i) = ∑ i∈failedVertex p,q.val.2 i :=
    sum_congr rfl fun i _ => hd i
  unfold atVertex at hval
  rw [hsum] at hval
  apply Subtype.ext
  exact Prod.ext (add_right_cancel hval) (funext hd)

/-- Exact boundary-slab counting for the full cube polytope, in any fixed
dimension, used before residue averaging. -/
theorem cube_boundary_count (h₁ : l≤l') (h₂ : l'≤u') (h₃ : u'≤u) :
    Nat.card (Boundary I l u l' u') ≤
      2^(Fintype.card I)*(((2*(u-l)).toNat+1)^(Fintype.card I) * ((l'-l)+(u-u')).toNat) := by
  have h := Nat.card_le_card_of_injective _ (packBoundary_inj (I:=I) h₁ h₂ h₃)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_finset] using h

end ReciprocalSums.Diophantine.IntervalCube
