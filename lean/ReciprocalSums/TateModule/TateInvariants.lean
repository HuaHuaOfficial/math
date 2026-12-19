import ReciprocalSums.TateModule.TateAcross

/-! An equivariant pair of additive maps whose composite doubles
    preserves the actual dyadic determinant and trace. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (U : Axes M) (V : Axes N)

theorem intertwining {f : M →+ N} {x : M →+ M} {y : N →+ N}
    {A X Y : Mat} (hf : across U V f A)
    (hx : Describes U x X) (hy : Describes V y Y)
    (he : ∀ a, f (x a)=y (f a)) : A*X=Y*A := by
  have h := across_comp U U V hf hx
  rw [show f.comp x=y.comp f from AddMonoidHom.ext he] at h
  exact across_unique U V h (across_comp U V V hy hf)

theorem det_trace_of_intertwine {A X Y : Mat} (he : A*X=Y*A) (ha : A.det≠0) :
    X.det=Y.det ∧ X.trace=Y.trace := by
  have eq (B C : Mat) (h : A*B=C*A) : B.det=C.det := by
    apply mul_left_cancel₀ ha
    rw [←Matrix.det_mul,h,Matrix.det_mul,mul_comm]
  have h₁ := eq _ _ he
  have h₂ := eq (X-1) (Y-1) (by rw [mul_sub,sub_mul,mul_one,one_mul,he])
  refine ⟨h₁,?_⟩
  norm_num [Matrix.det_fin_two,Matrix.sub_apply,Matrix.one_apply,Matrix.trace,
    Fin.sum_univ_two,Matrix.diag_apply] at h₁ h₂ ⊢
  linear_combination h₁-h₂

theorem across_invariants {f : M →+ N} {g : N →+ M}
    {x : M →+ M} {y : N →+ N} {X Y : Mat}
    (hx : Describes U x X) (hy : Describes V y Y)
    (hd : ∀ a, g (f a)=a+a) (he : ∀ a, f (x a)=y (f a)) :
    X.det=Y.det ∧ X.trace=Y.trace := by
  obtain ⟨A,hA⟩ := across_exists U V f
  obtain ⟨B,hB⟩ := across_exists V U g
  apply det_trace_of_intertwine (intertwining U V hA hx hy he)
  have h : B*A=1+1 := across_unique U U (across_comp U V U hB hA)
    (across_double U _ hd)
  intro hz
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_fin_two] at hh
  norm_num [Matrix.one_apply] at hh

end ReciprocalSums.TateModule
