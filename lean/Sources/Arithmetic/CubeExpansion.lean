import AstraIntegerMoment
import PrimeCubeDensity

/-! Exact expansion of the integer Gowers moment into the Boolean vertex
maps of DotsCubeDensity. Real weights remove conjugations. -/
open Finset AstraMean.Lattice DotsCubeDensity
open scoped Classical BigOperators
noncomputable section
namespace AstraMean.Cube

abbrev Vertex (r : ℕ) := Fin r → Bool
abbrev Point (r : ℕ) (R : Type*) := R × (Fin r → R)

variable {r : ℕ}

theorem eval_cons (b : Bool) (v : Vertex r) (x a : ℤ) (h : Fin r → ℤ) :
    eval (Fin.cons b v : Vertex (r+1)) (x,Fin.cons a h) =
      eval v (x,h) + (if b then a else 0) := by
  simp [eval,Fin.sum_univ_succ]
  ac_rfl

def directions (r X : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun _ => short X)

def ambient (r X : ℕ) : Finset (Point r ℤ) :=
  short X ×ˢ directions r (2*X)

theorem direction_card (r X : ℕ) : (directions r X).card = (2*X+1)^r := by
  simp [directions,Fintype.card_piFinset,short_card]

theorem directions_cons (X : ℕ) (g : (Fin (r+1) → ℤ) → ℝ) :
    ∑ h ∈ directions (r+1) X, g h =
      ∑ a ∈ short X, ∑ h ∈ directions r X, g (Fin.cons a h) := by
  let E := Fin.consEquiv (fun _ : Fin (r+1) => ℤ)
  have he : ∀ v : ℤ × (Fin r → ℤ),
      v ∈ short X ×ˢ directions r X ↔ E v ∈ directions (r+1) X := by
    rintro ⟨a,h⟩
    rw [mem_product,directions,directions,Fintype.mem_piFinset,Fintype.mem_piFinset]
    change a ∈ short X ∧ (∀ i, h i ∈ short X) ↔
      ∀ i, (Fin.cons a h : Fin (r+1) → ℤ) i ∈ short X
    constructor
    · intro ha i
      cases i using Fin.cases
      · simpa using ha.1
      · rename_i j
        simpa using ha.2 j
    · intro h0
      exact ⟨by simpa using h0 0,fun i => by simpa using h0 i.succ⟩
  have hh := sum_equiv (f := fun v => g (E v)) (g := g) E he (fun _ _ => rfl)
  rw [sum_product] at hh
  exact hh.symm

def cubeProd (f : ℤ → ℝ) (z : Point r ℤ) :=
  ∏ v : Vertex r, f (eval v z)

def raw (r X : ℕ) (f : ℤ → ℝ) :=
  ∑ z ∈ ambient r X, cubeProd f z

theorem cubeProd_cons (f : ℤ → ℝ) (x a : ℤ) (h : Fin r → ℤ) :
    cubeProd (r := r+1) f (x,Fin.cons a h) =
      cubeProd (fun t => f t * f (t+a)) (x,h) := by
  let E := Fin.consEquiv (fun _ : Fin (r+1) => Bool)
  let g := fun v : Vertex (r+1) => f (eval v (x,Fin.cons a h))
  have he := Fintype.prod_equiv E (fun t => g (E t)) g (fun _ => rfl)
  rw [Fintype.prod_prod_type,Fintype.prod_bool,mul_comm,← prod_mul_distrib] at he
  refine he.symm.trans (prod_congr rfl ?_)
  intro v _
  change f (eval (Fin.cons false v : Vertex (r+1)) (x,Fin.cons a h)) *
    f (eval (Fin.cons true v : Vertex (r+1)) (x,Fin.cons a h)) =
    f (eval v (x,h)) * f (eval v (x,h) + a)
  simp only [eval_cons,Bool.false_eq_true,ite_false,add_zero,ite_true]

theorem raw_succ (r X : ℕ) (f : ℤ → ℝ) :
    raw (r+1) X f = ∑ a ∈ short (2*X), raw r X (fun t => f t * f (t+a)) := by
  simp only [raw,ambient,sum_product]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [directions_cons]
  exact sum_congr rfl (fun a _ => sum_congr rfl (fun h _ => cubeProd_cons _ _ _ _))

end AstraMean.Cube
#check AstraMean.Cube.raw_succ
#print axioms AstraMean.Cube.directions_cons
#print axioms AstraMean.Cube.cubeProd_cons
#print axioms AstraMean.Cube.raw_succ
