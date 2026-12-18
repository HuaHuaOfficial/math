import AstraEliminate

/-!
The directions and determinants in the Type II short-shift argument.
All remaining arguments of the distinguished function are scalar integers.
No nondegeneracy assumption is needed up to this stage.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean

variable {R : Type*} [CommRing R]

def dot (a x : R × R) : R := a.1 * x.1 + a.2 * x.2

def det (a b : R × R) : R := a.1 * b.2 - a.2 * b.1

def perp (a : R × R) (h : R) : R × R := (a.2*h, -a.1*h)

theorem dot_translate (a b x : R × R) (h : R) :
    dot a (x + perp b h) = dot a x + det a b * h := by
  simp only [dot,perp,det,Prod.fst_add,Prod.snd_add]
  ring

theorem dot_fixed (a x : R × R) (h : R) : dot a (x + perp a h) = dot a x := by
  rw [dot_translate]
  unfold det
  ring

abbrev Line (R : Type*) := (R × R) × (R → ℂ)

def lineProd (L : List (Line R)) (x : R × R) : ℂ :=
  (L.map fun t => t.2 (dot t.1 x)).prod

def steps (L : List (Line R)) := L.map (fun t => perp t.1)

theorem line_factored (L : List (Line R)) (hL : ∀ t ∈ L, OneBound t.2) :
    Factored (steps L) (lineProd L) := by
  induction L with
  | nil =>
    have h : lineProd ([] : List (Line R)) = (fun _ => 1) := by funext x; simp [lineProd]
    rw [h]
    exact Factored.nil
  | cons t L ih =>
    have h : lineProd (t::L) = (fun x => t.2 (dot t.1 x) * lineProd L x) := by
      funext x
      simp [lineProd]
    rw [h]
    exact Factored.cons (v := perp t.1) (fun _ => hL t (List.mem_cons_self ..) _)
      (fun x h => by rw [dot_fixed]) (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)))

/-- Iterated two-point differences, with no weights other than the distinguished one. -/
def scalarCube (S : Finset (R × R)) (H : Finset R) (a : R × R) :
    List R → (R → ℂ) → ℝ
  | [], f => ‖𝔼 x ∈ S, f (dot a x)‖
  | d::ds, f => 𝔼 h ∈ H, 𝔼 k ∈ H, scalarCube S H a ds (diff (d*h) (d*k) f)

theorem cube_as_scalar (S : Finset (R × R)) (H : Finset R) (a : R × R)
    (L : List (Line R)) (f : R → ℂ) :
    cubeMean S H (steps L) (fun x => f (dot a x)) =
      scalarCube S H a (L.map (fun t => det a t.1)) f := by
  induction L generalizing f with
  | nil => rfl
  | cons t L ih =>
    simp only [steps,List.map_cons,cubeMean,scalarCube]
    refine expect_congr rfl fun h _ => expect_congr rfl fun k _ => ?_
    have he : diff (perp t.1 h) (perp t.1 k) (fun x => f (dot a x)) =
      (fun x => diff (det a t.1*h) (det a t.1*k) f (dot a x)) := by
        funext x
        simp only [diff,dot_translate]
    rw [he]
    exact ih (diff (det a t.1*h) (det a t.1*k) f)

def short (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)

theorem short_nonempty (H : ℕ) : (short H).Nonempty :=
  ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩

def height (a : ℤ × ℤ) := max a.1.natAbs a.2.natAbs

theorem square_stable (l : ℤ) (n H J : ℕ) (hn : 0 < n) (L : List (Line ℤ))
    (hJ : ∀ t ∈ L, height t.1 ≤ J) :
    Stable (square l n) (short H) (steps L) (4*(J:ℝ)*H/n) := by
  intro v hv h hh F hF
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hx,hy⟩ := max_le_iff.mp (hJ t ht)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hh
  have hu : h.natAbs ≤ H := by omega
  refine (square_shift l n hn _ F hF).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [perp,Int.natAbs_mul,Int.natAbs_neg,Nat.cast_mul]
  have h1 : (t.1.1.natAbs:ℝ)*h.natAbs ≤ J*(H:ℝ) := by exact_mod_cast Nat.mul_le_mul hx hu
  have h2 : (t.1.2.natAbs:ℝ)*h.natAbs ≤ J*(H:ℝ) := by exact_mod_cast Nat.mul_le_mul hy hu
  linarith

/-- Quantitative form of the short-shift step in the integer square. -/
theorem short_shift_elimination (l : ℤ) (n H J : ℕ) (hn : 0 < n)
    (a : ℤ × ℤ) (f : ℤ → ℂ) (hf : OneBound f) (L : List (Line ℤ))
    (hL : ∀ t ∈ L, OneBound t.2) (hJ : ∀ t ∈ L, height t.1 ≤ J) :
    ‖𝔼 x ∈ square l n, lineProd L x * f (dot a x)‖^(2^L.length) ≤
      scalarCube (square l n) (short H) a (L.map (fun t => det a t.1)) f +
        8*(2^L.length - 1)*(J:ℝ)*H/n := by
  have h := eliminate (square l n) (short H) (square_nonempty l hn) (short_nonempty H)
    (line_factored L hL) (δ := 4*(J:ℝ)*H/n) (by positivity)
    (square_stable l n H J hn L hJ) (F := fun x => f (dot a x)) (fun _ => hf _)
  rw [cube_as_scalar,show (steps L).length = L.length by simp [steps]] at h
  convert h using 1
  ring

end AstraMean

#check AstraMean.short_shift_elimination
#print axioms AstraMean.cube_as_scalar
#print axioms AstraMean.square_stable
#print axioms AstraMean.short_shift_elimination
