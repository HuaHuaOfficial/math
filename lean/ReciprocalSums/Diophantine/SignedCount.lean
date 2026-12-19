import ReciprocalSums.Diophantine.InertComparison

/-! Signed orbit counting. An x-coordinate fixed by Frobenius
has two preimages on the disjoint union of the two signs, including
the origin and all rational branch points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open scoped Classical
variable {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}

def point : A ⊕ B → G := Sum.elim Subtype.val Subtype.val
def twoOver {S : Type*} (p : S → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ ∀ s, p s ↔ s=x ∨ s=y

theorem pair_on_left {x : G} (ha : x∈A) (hb : x∈B ↔ x= -x) :
    twoOver (fun s : A ⊕ B => point s=x ∨ point s= -x) := by
  by_cases hx : x= -x
  · refine ⟨.inl ⟨x,ha⟩,.inr ⟨x,hb.mpr hx⟩,by simp,?_⟩
    rintro (a|b) <;> simp [point,←hx,Subtype.ext_iff]
  · refine ⟨.inl ⟨x,ha⟩,.inl ⟨-x,A.neg_mem ha⟩,by simp [Subtype.ext_iff,hx],?_⟩
    rintro (a|b)
    · simp [point,Subtype.ext_iff]
    · simp only [reduceCtorEq,or_self,iff_false]
      rintro (h|h)
      · have h' : b.val=x := h
        exact hx (hb.mp (by rw [←h'];exact b.property))
      · have h' : b.val= -x := h
        exact hx (hb.mp (by simpa only [h',neg_neg] using B.neg_mem b.property))

theorem signed_pair {F : G →+ G} {x : G} (hx : F x=x ∨ F x= -x) :
    twoOver (fun s : fixed F ⊕ fixed (-F) => point s=x ∨ point s= -x) := by
  rcases hx with h|h
  · exact pair_on_left (in_fixed.mpr h) (by rw [in_fixed,AddMonoidHom.neg_apply,h,eq_comm])
  · obtain ⟨u,v,huv,he⟩ := pair_on_left (A:=fixed (-F)) (B:=fixed F) (x:=x)
      (in_fixed.mpr (by rw [AddMonoidHom.neg_apply,h,neg_neg]))
      (by rw [in_fixed,h,eq_comm])
    refine ⟨u.swap,v.swap,fun h => huv ((show u=v by simpa using congrArg Sum.swap h)),?_⟩
    intro s
    have hs := he s.swap
    dsimp only at hs ⊢
    rw [show point s.swap=point s by cases s <;> rfl] at hs
    rw [hs]
    constructor
    · rintro (h|h)
      · left; rw [←h,Sum.swap_swap]
      · right; rw [←h,Sum.swap_swap]
    · rintro (h|h)
      · left; rw [h,Sum.swap_swap]
      · right; rw [h,Sum.swap_swap]

theorem twoOver.card {S : Type*} {p : S → Prop} (h : twoOver p) :
    Nat.card {s // p s}=2 := by
  obtain ⟨x,y,hxy,hh⟩ := h
  refine Nat.card_eq_two_iff.mpr
    ⟨⟨x,(hh _).mpr (Or.inl rfl)⟩,⟨y,(hh _).mpr (Or.inr rfl)⟩,
      fun h => hxy (congrArg Subtype.val h),?_⟩
  ext s
  simpa [Subtype.ext_iff] using (hh _).mp s.property

theorem count_fibers {S I : Type*} [Fintype I] (f : S → I)
    (h : ∀ i, twoOver (fun s => f s=i)) :
    Finite S ∧ Nat.card S=Fintype.card I*2 := by
  have he (i : I) : Nat.card {s // f s=i}=2 := (h i).card
  let _ : ∀ i, Finite {s // f s=i} :=
    fun i => (Nat.card_ne_zero.mp (by rw [he];decide : Nat.card {s // f s=i}≠0)).2
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv f),?_⟩
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp [he]

theorem signed_count {F : G →+ G} {I : Type*} [Fintype I]
    (f : fixed F ⊕ fixed (-F) → I) (h : ∀ i, ∃ x, (F x=x ∨ F x= -x) ∧
      ∀ s, f s=i ↔ point s=x ∨ point s= -x) :
    Finite (fixed F) ∧ Finite (fixed (-F)) ∧
      Nat.card (fixed F)+Nat.card (fixed (-F))=Fintype.card I*2 := by
  obtain ⟨hf,hc⟩ := count_fibers f (fun i => by
    obtain ⟨x,hx,he⟩ := h i
    simp_rw [he]
    exact signed_pair hx)
  have hp : Finite (fixed F) := Finite.of_injective Sum.inl
    (Sum.inl_injective (β:=↥(fixed (-F))))
  have hm : Finite (fixed (-F)) := Finite.of_injective Sum.inr
    (Sum.inr_injective (α:=↥(fixed F)))
  rw [Nat.card_sum] at hc
  exact ⟨hp,hm,hc⟩

end ReciprocalSums.EllipticCurves.Inert
