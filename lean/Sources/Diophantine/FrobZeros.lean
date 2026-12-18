import DotsFrobDet

/-! Red70. The four groups of zeroes and their actual multiplicities,
including the p-fold Frobenius row.  No assumption that the two fixed
subgroups are disjoint, and no use of their unweighted group sums. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace DotsCurve.FrobProof
open Inert WeierstrassCurve Finset
open scoped Classical

section Family
variable {A : Type} [AddCommGroup A] (F : A →+ A)

abbrev NegRoots := {Z : fixed (-F) // Z ≠ 0}
abbrev Index := Unit ⊕ Unit ⊕ NegRoots F ⊕ fixed F

def nodes (P T U : A) : Index F → A :=
  Sum.elim (fun _ => P) (Sum.elim (fun _ => T)
    (Sum.elim (fun Z => Z.val.val) (fun Z => U+Z.val)))

def mult (p : ℕ) : Index F → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => p) (fun _ => 1))

def Admissible (P : A) : Prop :=
  F P ≠ -P ∧ F P ≠ P+P ∧ F P+F P ≠ P

variable {F} {P T U : A}

lemma minus_not_zero (Z : NegRoots F) : Z.val.val ≠ 0 :=
  fun e => Z.property (Subtype.ext e)

lemma minus_fixed (Z : NegRoots F) : F Z.val.val = -Z.val.val :=
  neg_eq_iff_eq_neg.mp (in_fixed.mp Z.val.property)

lemma translate (hu : F U-U=P) (Z : fixed F) :
    F (U+Z.val) - (U+Z.val) = P := by
  rw [map_add,in_fixed.mp Z.property,←hu]
  abel

lemma Admissible.ne_zero (h : Admissible F P) : P ≠ 0 := by
  intro e
  exact h.1 (by rw [e,map_zero,neg_zero])

lemma Admissible.neq (h : Admissible F P) (ht : F T = -P) : P ≠ T :=
  fun e => h.1 ((congrArg F e).trans ht)

lemma Admissible.nodes_ne (h : Admissible F P) (ht : F T = -P) (hu : F U-U=P) :
    ∀ i, nodes F P T U i ≠ 0 := by
  rintro (_|_|Z|Z)
  · exact h.ne_zero
  · intro e
    change T = 0 at e
    exact h.ne_zero (neg_eq_zero.mp (ht.symm.trans (by rw [e,map_zero])))
  · exact minus_not_zero Z
  intro e
  change U+Z.val=0 at e
  exact h.ne_zero ((translate hu Z).symm.trans (by rw [e,map_zero,sub_zero]))

lemma Admissible.distinct (h : Admissible F P) (ht : F T = -P) (hu : F U-U=P) :
    Function.Injective (nodes F P T U) := by
  have e₁ (Z : fixed F) : P ≠ U+Z.val := by
    intro he
    have hh := translate hu Z
    rw [←he] at hh
    exact h.2.1 (sub_eq_iff_eq_add.mp hh)
  have e₂ (Z : fixed F) : T ≠ U+Z.val := by
    intro he
    have hh := translate hu Z
    rw [←he,ht] at hh
    have he' := congrArg F hh
    rw [map_sub,map_neg,ht] at he'
    apply h.2.2
    symm
    calc
      P = (-(F P)-(-P)) + F P := by abel
      _ = F P + F P := by rw [he']
  have e₃ (Z : NegRoots F) (W : fixed F) : Z.val.val ≠ U+W.val := by
    intro he
    have hh := translate hu W
    rw [←he,minus_fixed] at hh
    apply h.1
    rw [←hh,map_sub,map_neg,minus_fixed]
    abel
  have e₄ (Z : NegRoots F) : P ≠ Z.val.val := by
    intro he
    apply h.1
    rw [he,minus_fixed]
  have e₅ (Z : NegRoots F) : T ≠ Z.val.val := by
    intro he
    have hh := minus_fixed Z
    rw [←he,ht] at hh
    exact h.neq ht (neg_injective hh)
  unfold nodes
  refine Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim ..) ?_ ?_
  · refine Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim ..) ?_ ?_
    · exact Function.Injective.sumElim
        (fun _ _ e => Subtype.ext (Subtype.ext e))
        (fun _ _ e => Subtype.ext (add_left_cancel e)) e₃
    · rintro _ (Z|Z)
      exacts [e₅ Z,e₂ Z]
  · rintro _ (_|Z|Z)
    exacts [h.neq ht,e₄ Z,e₁ Z]

variable [Fintype (fixed F)] [Fintype (fixed (-F))]

lemma multiplicity_count {p : ℕ}
    (hc : Nat.card (fixed F)+Nat.card (fixed (-F)) = (p+1)*2) :
    ∑ i,mult F p i = 3*p+2 := by
  have hg : Fintype.card (NegRoots F) = Fintype.card (fixed (-F))-1 := by
    simpa only [Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun x : fixed (-F) => x=0)
  have ha := Fintype.card_pos (α:=fixed (-F))
  simp only [Nat.card_eq_fintype_card] at hc
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [mult,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_unit,smul_eq_mul,mul_one,hg]
  omega

def tail (F : A →+ A) [Fintype (fixed F)] [Fintype (fixed (-F))] :=
  (∑ Z : NegRoots F, Z.val.val) + (∑ Z : fixed F, Z.val)

lemma total_zero {p : ℕ} (h : ∑ i,mult F p i • nodes F P T U i = 0) :
    P + p • T + Nat.card (fixed F) • U = -tail F := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp only [mult,nodes,Sum.elim_inl,Sum.elim_inr,one_smul,sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_unit] at h
  rw [Nat.card_eq_fintype_card,eq_neg_iff_add_eq_zero,tail]
  convert h using 1
  abel

lemma with_count {p : ℕ}
    (hc : Nat.card (fixed F)+Nat.card (fixed (-F)) = (p+1)*2)
    (h : ∀ [Fintype (Index F)], (∑ i, mult F p i)=3*p+2 →
      (∑ i,mult F p i • nodes F P T U i)=0) :
    P + p • T + Nat.card (fixed F) • U = -tail F :=
  total_zero (h (multiplicity_count hc))

end Family

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {u : ZMod p}
  {P Z U T : Fiber k u}

private theorem lift_high (hz : Z ≠ 0) (h : frob k u Z = -P) :
    detSection (subfield k u) p (xx P) (yy P) ∈ localI Z ^ p := by
  refine section_high ?_ ?_
  · have he := congrArg xx h
    rw [xx_neg] at he
    cases Z with
    | zero => exact (hz rfl).elim
    | some => exact he
  · have he := congrArg yy h
    rw [yy_neg] at he
    cases Z with
    | zero => exact (hz rfl).elim
    | some => exact he

private theorem lift_ordinary (hp : P ≠ 0) (hz : Z ≠ 0)
    (h : Z = P ∨ frob k u Z = -Z ∨ frob k u Z - Z = P) :
    detSection (subfield k u) p (xx P) (yy P) ∈ localI Z ^ 1 ∧
    detSection (subfield k u) p (xx P) (-yy P) ∈ localI (-Z) ^ 1 := by
  rw [pow_one,pow_one]
  refine ⟨section_mem (meets hp hz h),?_⟩
  rw [←yy_neg P,←xx_neg P]
  apply section_mem
  refine meets (neg_ne_zero.mpr hp) (neg_ne_zero.mpr hz) ?_
  rw [map_neg]
  rcases h with rfl|h|h
  · exact .inl rfl
  · exact .inr (.inl (congrArg Neg.neg h))
  · exact .inr (.inr (by rw [←h,neg_sub];abel))

theorem incidences (h : Admissible (frob k u) P)
    (ht : frob k u T = -P) (hu : frob k u U - U = P) (i : Index (frob k u)) :
    let W := nodes (frob k u) P T U i
    detSection (subfield k u) p (xx P) (yy P) ∈ localI W ^ mult (frob k u) p i ∧
    detSection (subfield k u) p (xx P) (-yy P) ∈ localI (-W) ^ mult (frob k u) p i := by
  have hn := h.nodes_ne ht hu i
  rcases i with _|_|Z|Z
  · exact lift_ordinary h.ne_zero h.ne_zero (.inl rfl)
  · change T ≠ 0 at hn
    have h' := lift_high (P:=-P) (neg_ne_zero.mpr hn)
      (show frob k u (-T) = - -P by rw [map_neg,ht])
    rw [xx_neg,yy_neg] at h'
    exact ⟨lift_high hn ht,h'⟩
  · exact lift_ordinary h.ne_zero (minus_not_zero Z) (.inr (.inl (minus_fixed Z)))
  · exact lift_ordinary h.ne_zero hn (.inr (.inr (translate hu Z)))


omit [CharP k p] in
private theorem det_zero {m : k} {I : Type} [Fintype I]
    (hp : 2<p) (a b : k) (P : I → Points m) (w : I → ℕ)
    (h₁ : ∀ i, P i ≠ 0) (h₂ : Function.Injective P)
    (h₃ : ∀ i, detSection m p a b ∈ localI (P i)^w i ∧
          detSection m p a (-b) ∈ localI (-P i)^w i)
    (hw : (∑ i,w i)=3*p+2) :
    (∑ i,w i • P i)=0 := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hd := normX_degree ho hp m a b
  have hn : normX p m a b ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n:=0) (by rw [hd]; exact Nat.succ_pos _)
  exact force_sum w h₁ h₂ (fun i => (h₃ i).1) (fun i => (h₃ i).2)
    (section_norm ho m a b) hn (hd.trans hw.symm).le

theorem weighted_sum (hp : 2<p) (h : Admissible (frob k u) P)
    (ht : frob k u T = -P) (hu : frob k u U - U = P)
    [Fintype (fixed (frob k u))] [Fintype (fixed (-frob k u))]
    (hc : Nat.card (fixed (frob k u)) + Nat.card (fixed (-frob k u)) = (p+1)*2) :
    P + p • T + Nat.card (fixed (frob k u)) • U = -tail (frob k u) := by
  apply with_count (P:=P) (U:=U) (T:=T) hc
  intro t he
  exact det_zero hp (xx P) (yy P) (nodes (frob k u) P T U)
    (mult (frob k u) p) (h.nodes_ne ht hu) (h.distinct ht hu) (incidences h ht hu) he

end DotsCurve.FrobProof
#print axioms DotsCurve.FrobProof.Admissible.distinct
#print axioms DotsCurve.FrobProof.multiplicity_count
#print axioms DotsCurve.FrobProof.weighted_sum