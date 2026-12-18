import DotsCurve

/-!
# The split two-torsion, with the character basis fixed by the roots 0 and 1

The first sign acts by translation by (1,0).  The second sign acts by
translation by (0,0).  The signed square-root formulas use this order.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] {m : k} (hm : m ≠ 0) (hl : m ≠ 1)

def T₀ : Points m := .some 0 0 ((smooth hm hl).mpr (by ring))
def T₁ : Points m := .some 1 0 ((smooth hm hl).mpr (by ring))
def Tₘ : Points m := .some m 0 ((smooth hm hl).mpr (by ring))

variable [DecidableEq k]

theorem t0_double : T₀ hm hl + T₀ hm hl = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
theorem t1_double : T₁ hm hl + T₁ hm hl = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
theorem tm_double : Tₘ hm hl + Tₘ hm hl = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem t01 : T₀ hm hl + T₁ hm hl = Tₘ hm hl := by
  rw [T₀,T₁,Tₘ,Affine.Point.add_of_X_ne zero_ne_one,Affine.Point.some.injEq,
    Affine.slope_of_X_ne zero_ne_one]
  simp [Affine.addY,E]

theorem t10 : T₁ hm hl + T₀ hm hl = Tₘ hm hl := by rw [add_comm,t01]

def bitPoint (P : Points m) (u : ℤˣ) : Points m := if u=1 then 0 else P
def torsion (u v : ℤˣ) : Points m :=
  bitPoint (T₁ hm hl) u + bitPoint (T₀ hm hl) v

@[simp] theorem tor11 : torsion hm hl 1 1 = 0 := by simp [torsion,bitPoint]
@[simp] theorem tor1n : torsion hm hl 1 (-1) = T₀ hm hl := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide]
@[simp] theorem torn1 : torsion hm hl (-1) 1 = T₁ hm hl := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide]
@[simp] theorem tornn : torsion hm hl (-1) (-1) = Tₘ hm hl := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide,t10]

omit [CharZero k] in
private theorem bitPoint_mul (P : Points m) (hp : P+P=0) (u v : ℤˣ) :
    bitPoint P (u*v) = bitPoint P u + bitPoint P v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [bitPoint,show (-1:ℤˣ) ≠ 1 by decide,hp]

theorem torsion_mul (u v a b : ℤˣ) :
    torsion hm hl (u*a) (v*b) = torsion hm hl u v + torsion hm hl a b := by
  unfold torsion
  rw [bitPoint_mul _ (t1_double hm hl),bitPoint_mul _ (t0_double hm hl)]
  abel

theorem torsion_double (u v : ℤˣ) : torsion hm hl u v + torsion hm hl u v = 0 := by
  rw [←torsion_mul,Int.units_mul_self,Int.units_mul_self,tor11]

theorem torsion_eq_zero {u v : ℤˣ} : torsion hm hl u v = 0 ↔ u=1 ∧ v=1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [T₀,T₁,Tₘ,Affine.Point.some_ne_zero,show (-1:ℤˣ) ≠ 1 by decide]

theorem torsion_injective {u v a b : ℤˣ} (h : torsion hm hl u v = torsion hm hl a b) :
    u=a ∧ v=b := by
  have hx : torsion hm hl (u*a) (v*b) = 0 := by rw [torsion_mul,h,torsion_double]
  obtain ⟨hu,hv⟩ := (torsion_eq_zero hm hl).mp hx
  exact ⟨mul_right_cancel (hu.trans (Int.units_mul_self a).symm),
    mul_right_cancel (hv.trans (Int.units_mul_self b).symm)⟩

theorem nonsingular_y_zero {x y : k} (h : (E m).Nonsingular x y)
    (he : (Affine.Point.some x y h) + (Affine.Point.some x y h) = 0) : y=0 := by
  by_cases hy : y=(E m).negY x y
  · rw [neg_y] at hy
    linear_combination hy/2
  rw [Affine.Point.add_self_of_Y_ne hy] at he
  exact (Affine.Point.some_ne_zero _ he).elim

theorem torsion_surjective (P : Points m) (hp : P+P=0) :
    ∃ u v : ℤˣ, torsion hm hl u v = P := by
  cases P with
  | zero => exact ⟨1,1,tor11 hm hl⟩
  | some x y h =>
    have hy := nonsingular_y_zero h hp
    subst y
    have hx : x=0 ∨ x=1 ∨ x=m := by
      simpa [mul_eq_zero,or_assoc,sub_eq_zero] using (equation.mp h.1).symm
    rcases hx with rfl | rfl | rfl
    · exact ⟨1,-1,tor1n hm hl⟩
    · exact ⟨-1,1,torn1 hm hl⟩
    · exact ⟨-1,-1,tornn hm hl⟩

def torsionEquiv : (ℤˣ × ℤˣ) ≃ {P : Points m // P+P=0} :=
  Equiv.ofBijective (fun z => ⟨torsion hm hl z.1 z.2,torsion_double hm hl z.1 z.2⟩)
    ⟨fun x y h => Prod.ext (torsion_injective hm hl (congrArg Subtype.val h)).1
      (torsion_injective hm hl (congrArg Subtype.val h)).2,
     fun P => by
       obtain ⟨u,v,he⟩ := torsion_surjective hm hl P.val P.property
       exact ⟨(u,v),Subtype.ext he⟩⟩

include hm hl in
theorem torsion_card : Nat.card {P : Points m // P+P=0} = 4 := by
  rw [←Nat.card_congr (torsionEquiv hm hl)]
  have hu : Nat.card ℤˣ = 2 := by
    let f : Bool → ℤˣ := fun t => if t then 1 else -1
    have hf : Function.Bijective f := by
      constructor
      · intro a b e
        cases a <;> cases b <;> simp [f,show (-1:ℤˣ) ≠ 1 by decide,show (1:ℤˣ) ≠ -1 by decide] at e ⊢
      · intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
    rw [←Nat.card_eq_of_bijective f hf]
    simp
  rw [Nat.card_prod,hu]

end AstraSelmer
#print axioms AstraSelmer.torsion_mul
#print axioms AstraSelmer.torsionEquiv
#print axioms AstraSelmer.torsion_card
