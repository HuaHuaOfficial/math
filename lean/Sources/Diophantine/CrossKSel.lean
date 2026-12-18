import DotsCrossKLocal
import DotsCrossEvery

/-! The local classes really parametrize the Selmer group for E itself.
An individual ticket has a rational point exactly when its class in Sha is zero. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk WeierstrassCurve
open AstraSelmer (Ω Γ ι Quad Cuts character character_eq cuts_character character_surjective)
open scoped Classical

variable {α β x y : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

def ticket (x y : ℚ) (h : EveryChart α β x y) : Sel α β :=
  ⟨encode ha hb hab (character (Units.mk0 x h.nx),character (Units.mk0 y h.ny)),
    (sel_condition ha hb hab (cuts_character (Units.mk0 x h.nx))
      (cuts_character (Units.mk0 y h.ny))).mpr ⟨h.real,h.finite⟩⟩

theorem ticket_val (x y : ℚ) (h : EveryChart α β x y) :
    (ticket ha hb hab x y h).val =
      encode ha hb hab (character (Units.mk0 x h.nx),character (Units.mk0 y h.ny)) := rfl

theorem ticket_surj (z : Sel α β) :
    ∃ (x y : ℚ) (h : EveryChart α β x y), ticket ha hb hab x y h = z := by
  obtain ⟨⟨χ,ψ⟩,he⟩ := (encode_bijective ha hb hab).surjective z.val
  obtain ⟨x,hx⟩ := character_surjective χ
  obtain ⟨y,hy⟩ := character_surjective ψ
  have hm : encode ha hb hab (χ,ψ) ∈ sel (tri α β) 2 := by rw [he]; exact z.property
  obtain ⟨hr,hf⟩ := (sel_condition ha hb hab hx hy).mp hm
  let t : EveryChart α β x y := ⟨hx.ne,hy.ne,hr,hf⟩
  refine ⟨x,y,t,Subtype.ext ?_⟩
  rw [ticket_val,←he]
  have eq {u : ℚ} {ζ : Quad ℚ} (hz : Cuts u ζ) :
      character (Units.mk0 u hz.ne)=ζ :=
    ((cuts_character _).eq_iff hz).mpr (by change IsSquare (u/u); rw [div_self hz.ne]; exact IsSquare.one)
  exact congrArg (encode ha hb hab) (Prod.ext (eq hx) (eq hy))

private theorem eq_val {T : Type} {f : T → Prop} {u v : Subtype f} :
    u = v ↔ u.val = v.val := ⟨congrArg Subtype.val,Subtype.ext⟩

theorem ticket_eq (x y x' y' : ℚ)
    (h : EveryChart α β x y) (h' : EveryChart α β x' y') :
    ticket ha hb hab x y h = ticket ha hb hab x' y' h' ↔
      IsSquare (x/x') ∧ IsSquare (y/y') := by
  rw [eq_val,ticket_val,ticket_val,(encode_bijective ha hb hab).injective.eq_iff,
    Prod.mk.injEq]
  exact and_congr (character_eq _ _) (character_eq _ _)

theorem ticket_exact (h : EveryChart α β x y) :
    SplitChart α β x y ↔ defect α β (ticket ha hb hab x y h) = 0 := by
  rw [eq_val,defect_val,ticket_val,encode_apply]
  exact split_iff_class ha hb hab (cuts_character (Units.mk0 x h.nx))
    (cuts_character (Units.mk0 y h.ny))

theorem ticket_point (h : EveryChart α β x y) :
    defect α β (ticket ha hb hab x y h) = 0 ↔
      ∃ P : Points α β, Represents P x y :=
  (ticket_exact ha hb hab h).symm.trans (point_iff ha hb hab h.nx h.ny)

include ha hb hab in
theorem card_exact :
    Nat.card (Sel α β) = Nat.card (Sha α β) * Nat.card (defect α β).ker := by
  have h := (defect α β).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
    (defect α β) (defect_surjective ha hb hab)).toEquiv] at h
  exact h

include ha hb hab in
theorem split_all_iff :
    (∀ x y : ℚ, EveryChart α β x y → SplitChart α β x y) ↔ Subsingleton (Sha α β) := by
  constructor
  · intro h
    have hzero (z : Sha α β) : z = 0 := by
      obtain ⟨s,rfl⟩ := defect_surjective ha hb hab z
      obtain ⟨x,y,t,rfl⟩ := ticket_surj ha hb hab s
      exact (ticket_exact ha hb hab t).mp (h _ _ t)
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  intro h x y t
  exact (ticket_exact ha hb hab t).mpr (h.elim _ _)

include ha hb hab in
theorem rational_torsion : Nat.card (rationalTorsion (E α β) 2) = 4 := by
  change Nat.card {P : Points α β // (2:ℕ) • P=0} = 4
  simp only [two_smul]
  exact torsion_card ha hb hab

private theorem binary_rank {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ} (h : Nat.card V = 2^n) : Module.rank (ZMod 2) V = n := by
  have hfin := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero n (by decide)))
  have he := Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V)
  rw [h,Nat.card_eq_fintype_card,ZMod.card] at he
  have hf := (Nat.pow_right_inj (by decide : 1<2)).mp he.symm
  rw [← Module.finrank_eq_rank, hf]


local instance triModule (A B : ℚ) : Module (ZMod 2) (sel (tri A B) 2) :=
  selModule (tri A B) 2

include ha hb hab in
theorem dimensions (h8 : Nat.card (Sel α β)=8) :
    Module.rank (ZMod 2) (sel (tri α β) 2) = 3 ∧
      Module.rank (ZMod 2) (rationalTorsion (E α β) 2) = 2 := by
  have hs : Nat.card (sel (tri α β) 2) = 2^3 := h8
  have ht : Nat.card (rationalTorsion (E α β) 2) = 2^2 := rational_torsion ha hb hab
  exact ⟨by exact_mod_cast binary_rank hs,by exact_mod_cast binary_rank ht⟩

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.ticket_surj
#print axioms DotsLift.CrossPrime.Triad.ticket_eq
#print axioms DotsLift.CrossPrime.Triad.ticket_exact
#print axioms DotsLift.CrossPrime.Triad.card_exact
#print axioms DotsLift.CrossPrime.Triad.split_all_iff
#print axioms DotsLift.CrossPrime.Triad.dimensions
