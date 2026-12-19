import ReciprocalSums.LevelStructures.CrossKHecke
import ReciprocalSums.LevelStructures.CrossKCurve

/-! Two singleton fibres (at 0 and x) suffice.  No external estimate
on the number of points over a finite field is needed. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p:ℕ} [hp:Fact p.Prime]

theorem split_strict {x y:ZMod p} (hd:(E x y).Δ≠0) :
    |(p:ℤ)+1-Nat.card (Points x y)|+1<(p:ℤ) := by
  have hx:x≠0 := by
    intro he
    apply hd
    rw [discriminant,he]
    ring
  let e:=Fintype.equivFin (ZMod p)
  let s (z:ZMod p) : Bool := decide (e z < e (-z))
  have hsep {z w:ZMod p} (h:z^2=w^2) (hs:s z=s w) : z=w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact h
    rw [h] at hs ⊢
    simp only [s,neg_neg] at hs
    rcases lt_trichotomy (e (-w)) (e w) with hl|hl|hl
    · simp [hl,not_lt_of_ge hl.le] at hs
    · exact e.injective hl
    simp [hl,not_lt_of_ge hl.le] at hs
  let d:Bool→ZMod p := fun b=>if b then x else 0
  have hi : Function.Injective d := by
    intro b c he
    cases b <;> cases c <;> simp [d,hx,Ne.symm hx] at he ⊢
  have hz (b:Bool) : (d b)*(d b-x)*(d b-y)=0 := by cases b <;> simp [d]
  have hn (b:Bool) : (E x y).Nonsingular (d b) 0 := by
    rw [←Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation,hz]
    ring
  let f:Points x y→Option (ZMod p × Bool)
    | .zero => none
    | .some z w _ => some (z,s w)
  have hf:Function.Injective f := by
    intro P Q he
    cases P with
    | zero => cases Q <;> simp [f] at he ⊢
    | some a b hb =>
      cases Q with
      | zero => simp [f] at he
      | some c d' hd' =>
        have hu:(a,s b)=(c,s d') := Option.some.inj he
        obtain ⟨rfl,hs⟩:=Prod.mk.inj hu
        have hm:=hsep ((equation.mp hb.1).trans (equation.mp hd'.1).symm) hs
        subst d'
        rfl
  have omit_extra (P:Points x y) (i:Bool) : f P≠some (d i,true) := by
    cases P with
    | zero => simp [f]
    | some a b hb =>
      intro he
      have hu:(a,s b)=(d i,true) := Option.some.inj he
      obtain ⟨rfl,hs⟩:=Prod.mk.inj hu
      have h:b^2=0 := (equation.mp hb.1).trans (hz i)
      have h0:b=0 := by simpa using h
      simp [s,h0] at hs
  let ff:Points x y ⊕ Bool→Option (ZMod p × Bool) := Sum.elim f (fun i=>some (d i,true))
  have hff:Function.Injective ff := by
    rintro (P|i) (Q|j) h
    · exact congrArg Sum.inl (hf h)
    · exact (omit_extra P j h).elim
    · exact (omit_extra Q i h.symm).elim
    exact congrArg Sum.inr (hi (Prod.mk.inj (Option.some.inj h)).1)
  let g:Option Bool → Points x y
    | none => .zero
    | some b => .some (d b) 0 (hn b)
  have hg:Function.Injective g := by
    intro i j h
    have h' := congrArg f h
    cases i <;> cases j <;> simp [f,g,hi.eq_iff] at h' ⊢ <;> assumption
  haveI := Finite.of_injective f hf
  haveI := Fintype.ofFinite (Points x y)
  have ha:=Fintype.card_le_of_injective g hg
  have hb:=Fintype.card_le_of_injective ff hff
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_option,Fintype.card_bool] at ha
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,ZMod.card,Fintype.card_bool] at hb
  rw [←lt_sub_iff_add_lt,abs_lt]
  omega

end ReciprocalSums.CrossPrime.Triad.Series
