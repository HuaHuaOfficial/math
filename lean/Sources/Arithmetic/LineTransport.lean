import AstraDilation
import AstraPacked

/-! Exact transport of uniformly bounded integral linear weights. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open GP

def evalWeights (B : List Plane) (w : Plane → ℤ → ℂ) (p : Plane) :=
  (B.map (fun r => w r (dot r p))).prod

variable {R : Type} [CommRing R] (e : ZBasis R)

def formWeight (p : Plane) (B : List Plane) (w : Plane → ℤ → ℂ)
    (f : ℤ → ℂ) (x : R) :=
  evalWeights B w (coord e x) * f (dot p (coord e x))

variable [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

def assignment (t : ℕ) (w : Plane → ℤ → ℂ)
    (b : GP.Vector (Ideal R)) :=
  dilate t (w (Function.invFun (direction e) b))

theorem direction_dot {a : Ideal R} {v : Plane} {t : ℕ} {x : R}
    (he : little e a * elem e v = (t:R)*x) (p : Plane) :
    dot (direction e p a) v = (t:ℤ)*dot p (coord e x) := by
  have h := act_dot e (little e a) (elem e v) p
  rw [coord_elem,he,coord_nat] at h
  refine h.trans ?_
  simp only [dot,Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

variable [Module.Finite ℤ R] [Module.Free ℤ R]

theorem assignment_dir (t : ℕ) (w : Plane → ℤ → ℂ) (r : Plane) :
    assignment e t w (direction e r) = dilate t (w r) := by
  unfold assignment
  rw [Function.leftInverse_invFun (direction_injective e) r]

theorem assignment_bound (t : ℕ) (B : List Plane) (w : Plane → ℤ → ℂ)
    (hw : ∀ r ∈ B, OneBound (w r)) :
    ∀ b ∈ B.map (direction e), OneBound (assignment e t w b) := by
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  rw [assignment_dir]
  exact dilate_bound _ (hw r hr)

theorem ordinary_lines (B : List Plane) (w : Plane → ℤ → ℂ)
    {a : Ideal R} {v : Plane} {t : ℕ} {x : R} (ht : 0 < t)
    (he : little e a * elem e v = (t:R)*x) :
    lineProd (single (B.map (direction e)) (assignment e t w) a) v =
      evalWeights B w (coord e x) := by
  induction B with
  | nil => simp [lineProd,single,evalWeights]
  | cons r B ih =>
    change assignment e t w (direction e r) (dot (direction e r a) v) *
        lineProd (single (B.map (direction e)) (assignment e t w) a) v =
      w r (dot r (coord e x)) * evalWeights B w (coord e x)
    rw [ih,assignment_dir,direction_dot e he,dilate_mul ht]

theorem oneSide_weight {J W : ℕ} [NeZero (modulus J (2*W+1))]
    (p : Plane) (B : List Plane) (w : Plane → ℤ → ℂ) (f : ℤ → ℂ)
    {a : Ideal R} {v : Plane} {t : ℕ} {x : R} (ht : 0 < t)
    (he : little e a * elem e v = (t:R)*x)
    (hp : height (direction e p a) ≤ J) (hv : v ∈ square (-(W:ℤ)) (2*W+1)) :
    oneSide (direction e p) (B.map (direction e)) (assignment e t w)
        (onCycle (modulus J (2*W+1)) (dilate t f)) v a =
      formWeight e p B w f x := by
  rw [oneSide,ordinary_lines e B w ht he,onCycle_proj _ hp hv,
    direction_dot e he,dilate_mul ht]
  rfl

end AstraMean.Lattice
#check AstraMean.Lattice.oneSide_weight
#print AstraMean.Lattice.formWeight
#print axioms AstraMean.Lattice.assignment_bound
#print axioms AstraMean.Lattice.oneSide_weight
