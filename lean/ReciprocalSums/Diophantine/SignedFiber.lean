import ReciprocalSums.Diophantine.SignedCount

/-! Genuine Legendre reduction and its two Frobenius signs.
The sum of the two orders is 2(ℓ+1), with infinity counted twice. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.Selmer WeierstrassCurve TateImage
open scoped Classical

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    {u : ZMod ℓ}

abbrev subfield (k : Type) [Field k] {ℓ : ℕ} [CharP k ℓ] :=
  ZMod.castHom (dvd_refl ℓ) k
abbrev Fiber (k : Type) [Field k] {ℓ : ℕ} [CharP k ℓ] (u : ZMod ℓ) :=
  Points (subfield k u)

theorem from_base (k : Type) [Field k] [CharP k ℓ] (u : ZMod ℓ) :
    (subfield k u)^ℓ=subfield k u := by rw [←map_pow,ZMod.pow_card]

def frob (k : Type) [Field k] [CharP k ℓ] (u : ZMod ℓ) : Fiber k u →+ Fiber k u :=
  pointHom (frobenius k ℓ) (from_base k u)

def xOf {v : k} : Points v → Option k
  | .zero => none
  | .some x _ _ => some x

theorem x_of_neg {v : k} (P : Points v) : xOf (-P)=xOf P := by
  cases P <;> rfl

theorem same_fiber {v : k} (P Q : Points v) :
    xOf P=xOf Q ↔ P=Q ∨ P= -Q := by
  cases P with
  | zero => cases Q <;> simp [xOf]
  | some x y h =>
    cases Q with
    | zero =>
      change some x=none ↔ _=0 ∨ _= -(0:Points v)
      rw [neg_zero]
      simp
    | some z w g =>
      rw [xOf,xOf,Option.some.injEq,Affine.Point.neg_some,
        Affine.Point.some.injEq,Affine.Point.some.injEq,neg_y]
      refine ⟨fun he => ?_,fun he => he.elim And.left And.left⟩
      subst z
      have he := sq_eq_sq_iff_eq_or_eq_neg.mp
        ((equation.mp h.1).trans (equation.mp g.1).symm)
      exact he.imp (fun ht => ⟨rfl,ht⟩) (fun ht => ⟨rfl,ht⟩)

theorem x_of_frob (P : Fiber k u) :
    xOf (frob k u P)=(xOf P).map (frobenius k ℓ) := by
  cases P <;> rfl

theorem signed_x (s : fixed (frob k u) ⊕ fixed (-frob k u)) :
    ∃ i : Option (ZMod ℓ), i.map (subfield k)=xOf (point s) := by
  have hh : xOf (frob k u (point s))=xOf (point s) := by
    cases s with
    | inl P => exact congrArg xOf (in_fixed.mp P.property)
    | inr P =>
      have hp : frob k u P.val= -P.val := neg_eq_iff_eq_neg.mp (in_fixed.mp P.property)
      exact (congrArg xOf hp).trans (x_of_neg _)
  rw [x_of_frob] at hh
  cases hx : xOf (point s) with
  | none => exact ⟨none,rfl⟩
  | some x =>
    rw [hx,Option.map_some,Option.some.injEq] at hh
    obtain ⟨i,hi⟩ := fixed_of_frobenius (p:=ℓ) (x:=x) hh
    exact ⟨some i,congrArg some hi⟩

omit [Fact ℓ.Prime] in
theorem all_x [IsAlgClosed k] (hd : (E (subfield k u)).Δ≠0)
    (i : Option (ZMod ℓ)) :
    ∃ P : Fiber k u, i.map (subfield k)=xOf P := by
  cases i with
  | none => exact ⟨0,rfl⟩
  | some i =>
    let x := subfield k i
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-1)*(x-subfield k u))
      (by decide : 0<2)
    exact ⟨.some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
      (equation.mpr hy)),rfl⟩

theorem signs_total [IsAlgClosed k] (hd : (E (subfield k u)).Δ≠0) :
    Finite (fixed (frob k u)) ∧ Finite (fixed (-frob k u)) ∧
    Nat.card (fixed (frob k u))+Nat.card (fixed (-frob k u))=(ℓ+1)*2 := by
  choose label hl using fun s : fixed (frob k u) ⊕ fixed (-frob k u) => signed_x s
  rw [show ℓ+1=Fintype.card (Option (ZMod ℓ)) by rw [Fintype.card_option,ZMod.card]]
  apply signed_count label
  intro i
  obtain ⟨P,hP⟩ := all_x hd i
  refine ⟨P,?_,?_⟩
  · rw [←same_fiber,x_of_frob,←hP]
    cases i with
    | none => rfl
    | some i => exact congrArg some (from_base k i)
  · intro s
    rw [←same_fiber,←hP,←hl s]
    exact (Option.map_injective (subfield k (ℓ:=ℓ)).injective).eq_iff.symm

end ReciprocalSums.EllipticCurves.Inert
