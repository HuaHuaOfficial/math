import DotsIsogenyMap

/-! CP133. Extension from generic addition at each geometric point
to all pairs, without passing to a tangent by an analytic limit. -/
noncomputable section
namespace DotsCurve.Isog
open WeierstrassCurve Filter
open scoped Classical

theorem additive_of_cofinite {A B : Type} [AddCommGroup A] [AddCommGroup B] [Infinite A]
    (f : A → B) (h : ∀ x, ∀ᶠ y in cofinite, f (x+y) = f x + f y) (x y : A) :
    f (x+y) = f x + f y := by
  have hi : Function.Injective (fun z : A => y+z) := fun _ _ h => add_left_cancel h
  obtain ⟨z,h₁,h₂,h₃⟩ := ((h (x+y)).and ((h y).and (hi.tendsto_cofinite.eventually (h x)))).exists
  apply add_right_cancel (b:=f z)
  rw [←h₁,add_assoc,h₃,h₂,add_assoc]

variable {k : Type} [Field k] [CharZero k] [DecidableEq k] {m D r u v : k}

theorem map_translate (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D)
    (h₁ : (E m).Nonsingular 0 0) (h₂ : (E m).Nonsingular u v) (hu : u≠0) :
    mapPoint hm hl hd hr (.some 0 0 h₁ + .some u v h₂) = mapPoint hm hl hd hr (.some u v h₂) := by
  have hh : ¬((0:k)=u ∧ 0=(E m).negY u v) := fun h' => hu h'.1.symm
  let l := (E m).slope 0 u 0 v
  have he : l = v/u := by unfold l;rw [Affine.slope_of_X_ne hu.symm];ring
  have hx : (E m).addX 0 u l = m/u := by
    change l^2 + 0*l - (-(1+m)) - 0 - u = m/u
    rw [he]
    field_simp
    linear_combination equation.mp h₂.1
  have hy : (E m).addY 0 u 0 l = -m*v/u^2 := by
    rw [Affine.addY,neg_y,Affine.negAddY,hx,he]
    field_simp
    ring
  have hz : (E m).addX 0 u ((E m).slope 0 u 0 v) ≠ 0 := hx.trans_ne (div_ne_zero hm hu)
  rw [Affine.Point.add_some hh,map_some _ _ _ _ _ hz,map_some _ _ _ _ _ hu,Affine.Point.some.injEq]
  change U m r ((E m).addX 0 u l) = _ ∧ V m r ((E m).addX 0 u l) ((E m).addY 0 u 0 l) = _
  rw [hx,hy]
  constructor
  · unfold U;field_simp;ring
  · unfold V;field_simp;ring

def abscissa : Points m → k
  | .zero => 0
  | .some x _ _ => x

variable [IsAlgClosed k]

omit [DecidableEq k] in
theorem geometric_x (hm : m≠0) (hl : m≠1) (x : k) :
    ∃ y : k, (E m).Nonsingular x y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-1)*(x-m)) (show 0<2 by decide)
  exact ⟨y,(smooth hm hl).mpr hy⟩

omit [DecidableEq k] in
theorem geometric_infinite (hm : m≠0) (hl : m≠1) : Infinite (Points m) := by
  have hs : Function.Surjective (abscissa (m:=m)) := fun x => by
    obtain ⟨y,h⟩ := geometric_x hm hl x
    exact ⟨.some x y h,rfl⟩

  constructor
  intro hf
  exact (inferInstance : Infinite k).not_finite (Finite.of_surjective _ hs)

omit [DecidableEq k] in
theorem avoid_x (hm : m≠0) (hl : m≠1) (x : k) :
    ∀ᶠ P : Points m in cofinite, abscissa P ≠ x := by
  obtain ⟨y,h⟩ := geometric_x hm hl x
  let Q : Points m := .some x y h
  filter_upwards [eventually_cofinite_ne (0 : Points m),eventually_cofinite_ne Q,
    eventually_cofinite_ne (-Q)] with P h₀ hp hn
  cases P with
  | zero => exact (h₀ rfl).elim
  | some t s ht =>
    change t≠x
    intro he
    subst t
    have hy : s^2=y^2 := (equation.mp ht.1).trans (equation.mp h.1).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hs|hs
    · subst s; exact hp rfl
    apply hn
    rw [show Q = .some x y h from rfl,Affine.Point.neg_some,Affine.Point.some.injEq,neg_y]
    exact ⟨rfl,hs⟩

end DotsCurve.Isog
#print axioms DotsCurve.Isog.additive_of_cofinite
#print axioms DotsCurve.Isog.map_translate
#print axioms DotsCurve.Isog.avoid_x
