import AstraDuplication

/-!
A binary scheduling of independent copies for a round of concatenation.
The input is partitioned into active and already convolved directions.
At a split, the other child is kept fixed while the first child is
processed. The two roles are then interchanged. No extra directions
are added by graph completion.
-/
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law

universe u
variable {I : Type u} {G : Type} [AddCommGroup G]

def Twin (I : Type u) : ℕ → Type u
  | 0 => I
  | s+1 => Twin I s × Twin I s

def treeLaw (J : Law I) : (s : ℕ) → Law (Twin I s)
  | 0 => J
  | s+1 => (treeLaw J s).both (treeLaw J s) Prod.mk

def headLaw (A : I → List (Law G)) (i : I) := (A i).headD (Law.unit 0)
def rest (A : I → List (Law G)) (i : I) := (A i).tail

def joined (A B : I → List (Law G)) (j i : I) :=
  (headLaw A i).convolve (headLaw A j) :: B i

def expand : (s : ℕ) → (I → List (Law G)) → (I → List (Law G)) → Twin I s → List (Law G)
  | 0,_,B => B
  | s+1,A,B => fun z =>
    expand s (rest A) (fun j => B j ++ expand s (rest A) (joined A B j) z.1) z.2

def width : ℕ → ℕ → ℕ
  | 0,b => b
  | s+1,b => width s (b + width s (b+1))

def depth : ℕ → ℕ → ℕ
  | 0,_ => 0
  | s+1,b => 2*(s+b) + 1 + depth s (b+1) + depth s (b+width s (b+1))

def Size (A : I → List (Law G)) (s : ℕ) : Prop := ∀ i, (A i).length = s

omit [AddCommGroup G] in
theorem Size.rest {A : I → List (Law G)} {s : ℕ} (h : Size A (s+1)) :
    Size (GP.rest A) s := by
  intro i
  simp [GP.rest,h i]

theorem Size.cons {A : I → List (Law G)} {s : ℕ} (h : Size A (s+1)) (i : I) :
    A i = headLaw A i :: GP.rest A i := by
  have hn := h i
  unfold headLaw GP.rest
  cases he : A i with
  | nil => simp [he] at hn
  | cons => rfl

omit [AddCommGroup G] in
theorem Size.append {A B : I → List (Law G)} {s t : ℕ} (h : Size A s) (k : Size B t) :
    Size (fun i => A i ++ B i) (s+t) := by intro i; simp [h i,k i]

theorem Size.joined {B : I → List (Law G)} {b : ℕ} (h : Size B b)
    (A : I → List (Law G)) (j : I) : Size (GP.joined A B j) (b+1) := by
  intro i
  simp [GP.joined,h i]

theorem expand_size (s b : ℕ) (A B : I → List (Law G)) (hA : Size A s) (hB : Size B b) :
    Size (expand s A B) (width s b) := by
  induction s generalizing b A B with
  | zero => exact hB
  | succ s ih =>
    intro z
    have h (j : I) := ih (b+1) (rest A) (joined A B j) hA.rest (hB.joined A j) z.1
    have h' := hB.append (B := fun j => expand s (rest A) (joined A B j) z.1)
      (t := width s (b+1)) h
    exact ih _ _ _ hA.rest h' z.2

theorem width_lower (s b : ℕ) : s+b ≤ width s b := by
  induction s generalizing b with
  | zero => simp [width]
  | succ s ih =>
    rw [width]
    have h := ih (b+width s (b+1))
    have h' := ih (b+1)
    omega

end AstraMean.GP
#check AstraMean.GP.expand_size
#print axioms AstraMean.GP.expand_size
#print axioms AstraMean.GP.width_lower
