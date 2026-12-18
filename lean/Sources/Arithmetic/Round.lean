import AstraFixedDirections
import AstraTree

/-! One complete round of concatenation. Every active single direction
is replaced by the convolution of two independent copies. -/
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {G : Type} [AddCommGroup G] [Fintype G]

def test (J : Law I) (A B : I → List (Law G)) (Z : List (Law G)) (f : G → ℂ) :=
  J.avg (fun i => moment ((A i ++ B i) ++ Z) f)

theorem test_nonneg (J : Law I) (A B : I → List (Law G)) (Z : List (Law G)) (f : G → ℂ) :
    0 ≤ test J A B Z f := J.nonneg fun _ => norm_nonneg _

omit [AddCommGroup G] [Fintype G] in
private theorem perm_head (d : Law G) (L R : List (Law G)) :
    (d::(L++R)).Perm (L++(d::R)) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons c L ih =>
    exact (List.Perm.swap c d _).trans (List.Perm.cons c ih)

theorem test_step (J : Law I) (s b : ℕ) (A B : I → List (Law G))
    (hA : Size A (s+1)) (hB : Size B b) (Z : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    (test J A B Z f)^(2^(2*(s+b)+1)) ≤
      J.avg (fun j => test J (rest A) (joined A B j) ((rest A j ++ B j) ++ Z) f) := by
  let T := fun i => rest A i ++ B i
  have ht := duplicate_fixed J (headLaw A) T (s+b) (hA.rest.append hB) Z f hf
  have he (i : I) : A i ++ B i = headLaw A i :: T i := by
    rw [hA.cons i]
    rfl
  unfold test
  simp_rw [he]
  refine ht.trans (le_of_eq ?_)
  rw [J.swap J]
  refine J.congr fun j => J.congr fun i => moment_perm ?_ f
  unfold T joined
  simp only [List.cons_append,List.append_assoc]
  exact perm_head _ _ _

theorem test_reorder (J : Law I) (s : ℕ) (A B : I → List (Law G))
    (Z : List (Law G)) (f : G → ℂ) :
    (J.avg (fun j => (treeLaw J s).avg (fun x =>
      moment (expand s (rest A) (joined A B j) x ++ ((rest A j ++ B j) ++ Z)) f))) =
    (treeLaw J s).avg (fun x =>
      test J (rest A) (fun j => B j ++ expand s (rest A) (joined A B j) x) Z f) := by
  rw [J.swap (treeLaw J s)]
  refine (treeLaw J s).congr fun x => J.congr fun j => moment_perm ?_ f
  let U := expand s (rest A) (joined A B j) x
  let V := rest A j ++ B j
  have h : (U++V).Perm (V++U) := List.perm_append_comm
  simpa only [U,V,List.append_assoc] using h.append_right Z

theorem tree_avg (J : Law I) (s : ℕ) (F : Twin I (s+1) → ℝ) :
    (treeLaw J (s+1)).avg F =
      (treeLaw J s).avg (fun x => (treeLaw J s).avg (fun y => F (x,y))) :=
  Law.avg_both (treeLaw J s) (treeLaw J s) Prod.mk (fun z : Twin I s × Twin I s => F z)

theorem round_aux (J : Law I) (s b : ℕ) (A B : I → List (Law G))
    (hA : Size A s) (hB : Size B b) (Z : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    (test J A B Z f)^(2^(depth s b)) ≤
      (treeLaw J s).avg (fun x => moment (expand s A B x ++ Z) f) := by
  induction s generalizing A B b Z with
  | zero =>
    have he (i : I) : A i = [] := List.length_eq_zero_iff.mp (hA i)
    simp [depth,treeLaw,expand,test,he]
    exact le_rfl
  | succ s ih =>
    let K := treeLaw J s
    let D := fun x j => B j ++ expand s (rest A) (joined A B j) x
    let m := b + width s (b+1)
    let Y := fun j => test J (rest A) (joined A B j) ((rest A j ++ B j) ++ Z) f
    have hd (x) : Size (D x) m :=
      hB.append (B := fun j => expand s (rest A) (joined A B j) x) (t := width s (b+1))
        (fun j => expand_size _ _ _ _ hA.rest (hB.joined A j) x)
    have hy : (J.avg Y)^(2^(depth s (b+1))) ≤
        K.avg (fun x => test J (rest A) (D x) Z f) := by
      refine (J.jensen _ _).trans ?_
      refine le_trans ?_ (test_reorder J s A B Z f).le
      exact J.mono fun j => ih _ _ _ hA.rest (hB.joined A j) _

    have ht := test_step J s b A B hA hB Z f hf
    have hq := (pow_le_pow_left₀ (pow_nonneg (test_nonneg _ _ _ _ _) _) ht
      (2^(depth s (b+1)))).trans hy
    rw [depth,pow_add (2:ℕ) (2*(s+b)+1+depth s (b+1)),
      pow_add (2:ℕ) (2*(s+b)+1),pow_mul,pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (test_nonneg _ _ _ _ _) _) _)
      hq (2^(depth s m))).trans ?_
    rw [tree_avg]
    refine (K.jensen _ _).trans ?_
    exact K.mono fun x => ih m _ (D x) hA.rest (hd x) Z

def roundList (s : ℕ) (A : I → List (Law G)) := expand s A (fun _ => [])

omit [Fintype G] in
theorem round_size (s : ℕ) (A : I → List (Law G)) (hA : Size A s) :
    Size (roundList s A) (width s 0) :=
  expand_size _ _ _ _ hA (fun _ => rfl)

theorem concatenate_round (J : Law I) (s : ℕ) (A : I → List (Law G)) (hA : Size A s)
    (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => moment (A i) f))^(2^(depth s 0)) ≤
      (treeLaw J s).avg (fun x => moment (roundList s A x) f) := by
  simpa only [test,roundList,List.append_nil] using
    round_aux J s 0 A (fun _ => []) hA (fun _ => rfl) [] f hf

end AstraMean.GP
#check AstraMean.GP.concatenate_round
#print axioms AstraMean.GP.test_step
#print axioms AstraMean.GP.round_aux
#print axioms AstraMean.GP.concatenate_round
