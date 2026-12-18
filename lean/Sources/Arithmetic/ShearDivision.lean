import Mathlib

/-! Dividing an actual endomorphism by 2 on a 2-divisible group.
    The four points in the kernel are recorded explicitly. -/
set_option autoImplicit false
namespace G5.AstraShear
abbrev End (M : Type*) [AddCommGroup M] := AddMonoid.End M

variable {M : Type*} [AddCommGroup M] {p q : M}

structure Frame (p q : M) : Prop where
  half : ∀ x : M, ∃ y, y+y=x
  p2 : p+p=0
  q2 : q+q=0
  pn : p≠0
  qn : q≠0
  ne : p≠q
  all : ∀ x : M, x+x=0 → x=0 ∨ x=p ∨ x=q ∨ x=p+q

theorem Frame.swap (f : Frame p q) : Frame q p := by
  refine ⟨f.half,f.q2,f.p2,f.qn,f.pn,f.ne.symm,?_⟩
  intro x hx
  rw [add_comm q p]
  have := f.all x hx
  tauto

theorem cancel_two (f : Frame p q) {A B : End M}
    (h : (2:ℕ) • A = (2:ℕ) • B) : A = B := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := f.half x
  rw [two_smul,two_smul] at h
  exact (map_add A y y).trans ((DFunLike.congr_fun h y).trans (map_add B y y).symm)

theorem divide (f : Frame p q) (A : End M)
    (hk : ∀ x : M, x+x=0 → A x=0) :
    ∃ B : End M, (2:ℕ) • B=A := by
  choose s hs using f.half
  have aux (x y : M) (h : x+x=y+y) : A x=A y := by
    rw [← sub_eq_zero,← map_sub]
    apply hk
    rw [sub_add_sub_comm,h,sub_self]
  let B : End M := {
    toFun := fun x => A (s x)
    map_zero' := hk _ (hs 0)
    map_add' := by
      intro x y
      rw [← map_add]
      apply aux
      rw [hs,add_add_add_comm,hs,hs] }
  refine ⟨B,?_⟩
  rw [two_smul]
  apply AddMonoidHom.ext
  intro x
  change A (s x)+A (s x)=A x
  rw [← map_add,hs]

theorem scale_apply (n : ℕ) (A : End M) (x : M) : (n • A) x = n • A x :=
  AddMonoidHom.smul_apply n A x

theorem compose_apply (A B : End M) (x : M) : (A * B) x = A (B x) := rfl

theorem four_kill (f : Frame p q) {A : End M} (hp : A p=q) (hq : A q=0) :
    ∃ D : End M, (2:ℕ) • D=A*A ∧ D*A=A*D := by
  obtain ⟨D,hD⟩ := divide f (A*A) (by
    intro x hx
    rcases f.all x hx with rfl|rfl|rfl|rfl <;> simp [compose_apply,hp,hq])
  refine ⟨D,hD,cancel_two f ?_⟩
  rw [← smul_mul_assoc,← mul_smul_comm,hD,mul_assoc]

end G5.AstraShear
#print axioms G5.AstraShear.four_kill

