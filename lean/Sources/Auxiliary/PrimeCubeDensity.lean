import Mathlib

/-! Cardinality of the one- and two-vertex zero constraints in the
Cramér cube sieve. The underlying coefficient group can be arbitrary. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsCubeDensity
variable {I A : Type*} [Fintype I] [AddCommGroup A]

def eval (v : I→Bool) : A × (I→A) →+ A where
  toFun p := p.1+∑ j, if v j then p.2 j else 0
  map_zero' := by simp
  map_add' p q := by
    change p.1 + q.1 + (∑ j, if v j then p.2 j+q.2 j else 0) =
      p.1+(∑ j,if v j then p.2 j else 0)+(q.1+(∑ j,if v j then q.2 j else 0))
    have h : (∑ j,if v j then p.2 j+q.2 j else 0) =
        (∑ j,if v j then p.2 j else 0)+(∑ j,if v j then q.2 j else 0) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      cases v j <;> simp
    rw [h]
    abel

def pairEval (v w : I→Bool) : A × (I→A) →+ A×A :=
  (eval v).prod (eval w)

theorem eval_surj (v : I→Bool) : Function.Surjective (eval (A:=A) v) := by
  intro a
  exact ⟨(a,fun _ => 0),by simp [eval]⟩

theorem eval_one_dir [DecidableEq I] (v : I→Bool) (j : I) (a δ : A) :
    eval v (a,Function.update (fun _ : I => (0:A)) j δ) =
      a + if v j then δ else 0 := by
  unfold eval
  change a + (∑ i, if v i then Function.update (fun _ : I => (0:A)) j δ i else 0)=_
  congr 1
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [Function.update_of_ne h]
  · simp

theorem pairEval_surj (v w : I→Bool) (h : v≠w) :
    Function.Surjective (pairEval (A:=A) v w) := by
  classical
  have hd : ∃ j, v j≠w j := by
    by_contra! he
    exact h (funext he)
  obtain ⟨j,hj⟩ := hd
  rintro ⟨a,b⟩
  cases hv : v j <;> cases hw : w j
  · exact False.elim (hj (hv.trans hw.symm))
  · refine ⟨(a,Function.update (fun _ : I => (0:A)) j (b-a)),?_⟩
    change (eval v _, eval w _) = (a,b)
    rw [eval_one_dir,eval_one_dir,hv,hw]
    simp
  · refine ⟨(b,Function.update (fun _ : I => (0:A)) j (a-b)),?_⟩
    change (eval v _, eval w _) = (a,b)
    rw [eval_one_dir,eval_one_dir,hv,hw]
    simp
  · exact False.elim (hj (hv.trans hw.symm))

variable [Fintype A]

theorem single_division_count (v : I→Bool) :
    Nat.card (eval (A:=A) v).ker * Fintype.card A =
      Fintype.card A^(Fintype.card I+1) := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (eval_surj (A:=A) v)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,pow_succ'] using h

theorem pair_division_count (v w : I→Bool) (h : v≠w) :
    Nat.card (pairEval (A:=A) v w).ker * Fintype.card A^2 =
      Fintype.card A^(Fintype.card I+1) := by
  have hc := AddSubgroup.card_ker_mul_card_of_surjective (pairEval_surj (A:=A) v w h)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,pow_succ',pow_two,pow_zero,mul_one] using hc

#print axioms pairEval_surj
#print axioms single_division_count
#print axioms pair_division_count
end DotsCubeDensity
