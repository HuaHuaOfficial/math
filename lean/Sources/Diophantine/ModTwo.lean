import DotsLaw
import DotsHalf
import DotsAdic

/-! Concrete bridge on the split Legendre curve.  The quotient is the actual
Mathlib rational point group modulo its subgroup of doubles; the target
is the quotient of pairs with local points at every place. -/
namespace DotsCurve
open DotsCover DotsTerminal
variable {k : Type*} [Field k] [DecidableEq k] {m : k}

def doubled (m : k) : AddSubgroup (Points m) :=
  (nsmulAddMonoidHom 2 : Points m →+ Points m).range

abbrev ModTwo (m : k) := Points m ⧸ doubled m

theorem mem_doubled (P : Points m) : P ∈ doubled m ↔ ∃ Q, Q+Q=P := by
  change (∃ Q : Points m, (2:ℕ) • Q=P) ↔ _
  simp only [two_smul]

theorem represents_self (hm : m≠0) (hl : m≠1) (P : Points m) :
    Represents P (pair P).1 (pair P).2 := by
  obtain ⟨ha,hb⟩ := pair_ne hm hl P
  rw [Represents,div_self ha,div_self hb]
  exact ⟨IsSquare.one,IsSquare.one⟩

variable [CharZero k]

theorem doubled_iff (hm : m≠0) (hl : m≠1) (P : Points m) :
    P ∈ doubled m ↔ IsSquare (pair P).1 ∧ IsSquare (pair P).2 := by
  rw [mem_doubled]
  refine ⟨?_,fun ⟨ha,hb⟩ => half_of_pair hm hl P ha hb⟩
  rintro ⟨Q,rfl⟩
  have h := (compare_iff hm hl (-Q) Q).mp (by
    rw [Represents,pair_neg]
    exact represents_self hm hl Q)
  rwa [neg_neg] at h

theorem mod_eq (hm : m≠0) (hl : m≠1) (P Q : Points m) :
    (P : ModTwo m)=(Q : ModTwo m) ↔ Represents P (pair Q).1 (pair Q).2 := by
  rw [QuotientAddGroup.eq,doubled_iff hm hl,compare_iff hm hl]

section Rational
variable {m a b : ℚ}

def rationalPair (hm : m≠0) (hl : m≠1) (P : Points m) : PairRep m :=
  ⟨pair P,(pair_ne hm hl P).1,(pair_ne hm hl P).2,Every.of_cover
    ((cover_point hm hl (pair_ne hm hl P).1 (pair_ne hm hl P).2).mpr
      ⟨P,represents_self hm hl P⟩)⟩

noncomputable def representative (P : ModTwo m) : Points m :=
  (QuotientAddGroup.mk_surjective P).choose

theorem representative_spec (P : ModTwo m) : (representative P : ModTwo m)=P :=
  (QuotientAddGroup.mk_surjective P).choose_spec

noncomputable def descent (hm : m≠0) (hl : m≠1) (P : ModTwo m) : Classes m :=
  Quotient.mk (relation m) (rationalPair hm hl (representative P))

theorem descent_injective (hm : m≠0) (hl : m≠1) :
    Function.Injective (descent hm hl) := by
  intro P Q h
  rw [← representative_spec P,← representative_spec Q]
  exact (mod_eq hm hl (representative P) (representative Q)).mpr (Quotient.exact h)

theorem descent_mk (hm : m≠0) (hl : m≠1) (P : Points m) :
    descent hm hl (P : ModTwo m)=Quotient.mk (relation m) (rationalPair hm hl P) :=
  Quotient.sound ((mod_eq hm hl (representative (P : ModTwo m)) P).mp (representative_spec _))

theorem in_range_iff (hm : m≠0) (hl : m≠1) (v : PairRep m) :
    Quotient.mk (relation m) v ∈ Set.range (descent hm hl) ↔ Cover m v.val.1 v.val.2 := by
  rw [cover_point hm hl v.property.1 v.property.2.1]
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨representative P,Quotient.exact hP⟩
  rintro ⟨P,hP⟩
  exact ⟨P, (descent_mk hm hl P).trans (Quotient.sound hP)⟩

theorem card_le (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    Nat.card (ModTwo m) ≤ Nat.card (Classes m) :=
  Nat.card_le_card_of_injective _ (descent_injective hm hl)

theorem transfer (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (hcard : Nat.card (Classes m) ≤ Nat.card (ModTwo m))
    (ha : a≠0) (hb : b≠0) (h : Every m a b) : Cover m a b := by
  have hj := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨descent_injective hm hl,le_antisymm (card_le hm hl) hcard⟩
  let v : PairRep m := ⟨(a,b),ha,hb,h⟩
  exact (in_range_iff hm hl v).mp (hj.2 _)

/-- Sufficient rank input on just the curves needed in this argument.
    This is a proposition, not an assertion of the rank inequality. -/
def EightPointClasses : Prop :=
  ∀ m c : ℚ, 0 < m → m < 1 → c < 0 → Every m 1 c → Finite (Classes m) →
    Nat.card (Classes m)=8 → 8 ≤ Nat.card (ModTwo m)

theorem transfer_of_eight (h : EightPointClasses) : EightClassTransfer := by
  intro m c hm hl hc hloc hf hn
  exact transfer hm.ne' hl.ne (hn.le.trans (h m c hm hl hc hloc hf hn)) one_ne_zero hc.ne hloc

theorem threshold_of_eight (hP : ∀ K : ℕ, 32≤K → 4∣K → DotsAdic.OpenP K)
    (h : EightPointClasses) : IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  DotsAdic.threshold_of_open hP (transfer_of_eight h)

end Rational
end DotsCurve
#print axioms DotsCurve.doubled_iff
#print axioms DotsCurve.mod_eq
#print axioms DotsCurve.descent_injective
#print axioms DotsCurve.in_range_iff
#print axioms DotsCurve.transfer
#print axioms DotsCurve.threshold_of_eight
