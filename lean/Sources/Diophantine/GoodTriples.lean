import DotsFrobLens
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-! Red78. A single safe addition formula, simultaneous at every field.
For two moving sections centred at O use (P+T)+(Q-T).  Only T, -T
with nonzero ordinate need be available. The YZ cross-difference is
a unit in all three genuine additions even if P=Q or P=-Q. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open WeierstrassCurve
open scoped Classical WeierstrassCurve.Projective

abbrev Coord (R : Type) := Fin 3 → R

def model {R : Type} [CommRing R] (v : R) : Projective R := ⟨0,-(1+v),0,v,0⟩

def cross {R : Type} [CommRing R] (A B : Coord R) := A 1 * B 2 - B 1 * A 2

variable {k : Type} [Field k] {m : k} {P Q : Points m} {A B : Coord k}

structure Shows (A : Coord k) (P : Points m) : Prop where
  ns : (model m).Nonsingular A
  eq : Projective.Point.toAffine (model m) A=P

lemma Shows.zero : Shows ![(0:k),1,0] (0:Points m) :=
  ⟨Projective.nonsingular_zero,Projective.Point.toAffine_zero⟩

lemma Shows.z (h : Shows A P) : A 2=0 ↔ P=0 := by
  refine ⟨fun hz => h.eq.symm.trans (Projective.Point.toAffine_of_Z_eq_zero hz),?_⟩
  intro hp
  by_contra hn
  have hh := h.eq.trans hp
  rw [Projective.Point.toAffine_of_Z_ne_zero h.ns hn] at hh
  cases hh

lemma Shows.at_zero (h : Shows A (0:Points m)) :
    A 0=0 ∧ A 1≠0 ∧ A 2=0 :=
  have hz := h.z.mpr rfl
  ⟨Projective.X_eq_zero_of_Z_eq_zero h.ns.1 hz,
    Projective.Y_ne_zero_of_Z_eq_zero h.ns hz,hz⟩

lemma Shows.read (h : Shows A P) (hp : P≠0) :
    xx P=A 0/A 2 ∧ yy P=A 1/A 2 := by
  have eq := h.eq.symm.trans (Projective.Point.toAffine_of_Z_ne_zero h.ns
    (mt h.z.mp hp))
  rw [eq]
  exact ⟨rfl,rfl⟩

lemma Shows.not_x (h : Shows A P) (hp : P ≠ 0) (hy : A 1 ≠ 0) :
    A 0 ≠ 0 := by
  intro hz
  have hxy := h.read hp
  have E₁ := DotsCurve.equation.mp (affine P hp).1
  rw [hxy.1,hxy.2,hz,zero_div,zero_mul,zero_mul] at E₁
  exact pow_ne_zero 2 (div_ne_zero hy (mt h.z.mp hp)) E₁

lemma Shows.tangent (h : Shows A P) (hy : A 1 ≠ 0) :
    tau P = -A 0/A 1 := by
  by_cases hp : P=0
  · subst P
    change -(0:k)/0 = _
    rw [h.at_zero.1,neg_zero,zero_div,zero_div]
  have hxy := h.read hp
  rw [tau,hxy.1,hxy.2,←neg_div,div_div_div_cancel_right₀ (mt h.z.mp hp)]

lemma Shows.zero_left (h : Shows A (0:Points m)) (g : Shows B Q) (hq : Q ≠ 0) :
    cross A B ≠ 0 := by
  rw [cross,h.at_zero.2.2,mul_zero,sub_zero]
  exact mul_ne_zero h.at_zero.2.1 (mt g.z.mp hq)

lemma Shows.diff (h : Shows A P) (g : Shows B Q)
    (hp : P ≠ 0) (hq : Q ≠ 0) (he : yy P ≠ yy Q) :
    cross A B ≠ 0 :=
  sub_ne_zero.mpr (fun e => he <| (h.read hp).2.trans
    (((div_eq_div_iff (mt h.z.mp hp) (mt g.z.mp hq)).mpr e).trans (g.read hq).2.symm))

lemma Shows.neg (h : Shows A P) : Shows ((model m).neg A) (-P) :=
  ⟨Projective.nonsingular_neg h.ns,
    (Projective.Point.toAffine_neg h.ns).trans (congrArg Neg.neg h.eq)⟩

lemma Shows.plus (h : Shows A P) (g : Shows B Q) (he : cross A B ≠ 0) :
    Shows ((model m).addXYZ A B) (P+Q) := by
  have e := Projective.not_equiv_of_Y_ne (P:=A) (Q:=B) (sub_ne_zero.mp he)
  rw [←Projective.add_of_not_equiv e]
  exact ⟨Projective.nonsingular_add h.ns g.ns,
    (Projective.Point.toAffine_add h.ns g.ns).trans (congrArg₂ (·+·) h.eq g.eq)⟩

section Map
variable {R : Type} [CommRing R] {K : Type} [CommRing K]
    (φ : R →+* K) (v : R) (X Y : Coord R)

lemma change_model : Projective.map (model v) φ = model (φ v) := by
  ext <;> simp [model,Projective.map,WeierstrassCurve.map]

lemma change_cross : cross (φ ∘ X) (φ ∘ Y) = φ (cross X Y) := by
  simp only [cross,map_sub,map_mul,Function.comp_apply]

lemma change_plus : (model (φ v)).addXYZ (φ ∘ X) (φ ∘ Y) =
    φ ∘ (model v).addXYZ X Y := by
  rw [←change_model,Projective.map_addXYZ]

lemma change_neg : (model (φ v)).neg (φ ∘ X) = φ ∘ (model v).neg X := by
  rw [←change_model,Projective.map_neg]
end Map
end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.Shows.plus
#print axioms DotsCurve.FrobProof.Triples.Shows.tangent
#print axioms DotsCurve.FrobProof.Triples.change_plus