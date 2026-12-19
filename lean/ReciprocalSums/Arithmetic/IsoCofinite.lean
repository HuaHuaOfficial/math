import ReciprocalSums.Arithmetic.IsoFormula

/-! A cofinite set of tests suffices for each translation. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve Filter

theorem add_of_cofinite {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Infinite M]
    (f : M → N) (hf : ∀ x : M, ∀ᶠ y in cofinite, f (x+y)=f x+f y) (x y : M) :
    f (x+y)=f x+f y := by
  have ht : Tendsto (fun a => y+a) cofinite cofinite :=
    (show Function.Injective (fun a => y+a) from fun _ _ h => add_left_cancel h).tendsto_cofinite
  obtain ⟨z,h₁,h₂,h₃⟩ := ((hf (x+y)).and ((hf y).and (ht.eventually (hf x)))).exists
  have he : f (x+y) + f z = (f x + f y) + f z := by
    rw [← h₁,add_assoc x,h₃,h₂,add_assoc]
  exact add_right_cancel he

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {m : k}
  (hm : m≠0) (hl : m≠1)

def coordinate : Points m → k
  | .zero => 0
  | .some x _ _ => x

include hm hl in
theorem large : Infinite (Points m) := by
  apply Infinite.of_surjective (coordinate (m:=m))
  intro x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-1)*(x-m)) (by decide : 0<2)
  exact ⟨.some x y ((smooth hm hl).mpr hy),rfl⟩

include hm hl in
theorem avoid (a : k) : ∀ᶠ Q : Points m in cofinite, coordinate Q ≠ a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a*(a-1)*(a-m)) (by decide : 0<2)
  let P : Points m := .some a b ((smooth hm hl).mpr hb)
  let R : Points m := .some a (-b) ((smooth hm hl).mpr ((neg_sq b).trans hb))
  filter_upwards [eventually_cofinite_ne P,eventually_cofinite_ne R,eventually_cofinite_ne 0]
    with Q hP hR h
  cases Q with
  | zero => exact (h rfl).elim
  | some x y hx =>
    change x≠a
    intro e
    subst x
    have hy : y^2=b^2 := (equation.mp hx.1).trans hb.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl
    · exact hP rfl
    · exact hR rfl

end ReciprocalSums.IsogenyArithmetic
