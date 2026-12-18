import AstraShearDivision

/-! The triple additive commutator retains a shear after removing
    a factor of two and a possible scalar. -/
set_option autoImplicit false
namespace G5.AstraShear
variable {M : Type*} [AddCommGroup M] {p q : M}

def lie {R : Type*} [Ring R] (A B : R) := A*B-B*A

theorem central_lie {R : Type*} [Ring R] (A B : R)
    {S T : R} (hs : S=0 ∨ S=1) (ht : T=0 ∨ T=1) :
    lie (A+S) (B+T) = lie A B := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> unfold lie <;> noncomm_ring

def Leading (p q : M) (F : End M) : Prop :=
  ∃ S : End M, (S=0 ∨ S=1) ∧ F p = q + S p ∧ F q = S q

@[simp] theorem add_eval (A B : End M) (x : M) : (A+B) x=A x+B x := rfl
@[simp] theorem sub_eval (A B : End M) (x : M) : (A-B) x=A x-B x := rfl
@[simp] theorem neg_eval (A : End M) (x : M) : (-A) x= -A x := rfl

theorem half_lie (f : Frame p q) {A B : End M}
    (hp : A p=q) (hq : A q=0) (hr : B q=p) (hs : B p=0) :
    ∃ F : End M, lie A (lie A B) = (2:ℕ) • F ∧ Leading p q F := by
  obtain ⟨D,hD,hc⟩ := four_kill f hp hq
  refine ⟨D*B+B*D-A*B*A,?_,?_⟩
  · calc
      _ = A*A*B+B*(A*A)-(A*B*A+A*B*A) := by unfold lie; noncomm_ring
      _ = _ := by rw [← hD,two_smul,two_smul]; noncomm_ring
  have hdq : D q=A (D p) := by
    rw [← hp]
    exact DFunLike.congr_fun hc p
  have hdp : D p+D p=0 := by rw [← map_add,f.p2,map_zero]
  have hn : -q=q := neg_eq_iff_add_eq_zero.mpr f.q2
  rcases f.all (D p) hdp with h|h|h|h
  · refine ⟨0,.inl rfl,?_,?_⟩ <;>
      simp [compose_apply,hp,hq,hr,hs,hdq,h,hn,sub_eq_add_neg]
  · refine ⟨0,.inl rfl,?_,?_⟩ <;>
      simp [compose_apply,hp,hq,hr,hs,hdq,h,hn,sub_eq_add_neg,f.p2]
  · refine ⟨1,.inr rfl,?_,?_⟩ <;>
      simp [compose_apply,hp,hq,hr,hs,hdq,h,hn,sub_eq_add_neg,add_comm p q]
  · refine ⟨1,.inr rfl,?_,?_⟩ <;>
      simp [compose_apply,hp,hq,hr,hs,hdq,h,hn,sub_eq_add_neg]
    · exact add_comm p q
    · rw [add_comm p q,add_assoc,f.p2,add_zero]

end G5.AstraShear
#print axioms G5.AstraShear.half_lie

