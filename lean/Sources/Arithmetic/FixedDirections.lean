import AstraDuplication

/-!
Permutation invariance and duplication while retaining fixed directions.
Treating the fixed block as outer variables avoids duplicating it.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type*}

omit [Fintype G] in
theorem diff_swap (a b c d : G) (f : G → ℂ) :
    diff a b (diff c d f) = diff c d (diff a b f) := by
  funext x
  simp only [diff,map_mul,starRingEnd_self_apply,add_right_comm x a c,
    add_right_comm x a d,add_right_comm x b c,add_right_comm x b d]
  ring

theorem raw_perm {L R : List (Law G)} (h : L.Perm R) (f : G → ℂ) :
    raw L f = raw R f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih => simp_rw [raw_cons,ih]
  | swap a b l =>
    simp only [raw_cons]
    simp_rw [Law.swap a b]
    refine b.congr fun x => b.congr fun y => a.congr fun z => a.congr fun w => ?_
    rw [diff_swap]
  | trans _ _ ih1 ih2 => exact (ih1 f).trans (ih2 f)

theorem moment_perm {L R : List (Law G)} (h : L.Perm R) (f : G → ℂ) :
    moment L f = moment R f := congrArg (‖·‖) (raw_perm h f)

theorem duplicate_fixed_left (J : Law I) (A : I → Law G) (L : I → List (Law G)) (s : ℕ)
    (hs : ∀ i, (L i).length = s) (Z : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => moment (Z ++ (A i::L i)) f))^(2^(2*s+1)) ≤
      J.avg (fun i => J.avg (fun j =>
        moment (Z ++ (((A i).convolve (A j))::(L i ++ L j))) f)) := by
  induction Z generalizing f with
  | nil => exact duplicate J A L s hs f hf
  | cons B Z ih =>
    have h (C : Law G) (R : List (Law G)) : moment ((B::Z) ++ (C::R)) f =
        B.avg (fun a => B.avg (fun b => moment (Z ++ (C::R)) (diff a b f))) := by
      rw [List.cons_append,moment_cons B _ (by simp)]
    simp_rw [h,J.swap B]
    refine (B.jensen _ _).trans (B.mono fun a => ?_)
    exact (B.jensen _ _).trans (B.mono fun b => ih (diff a b f) (hf.diff a b))

theorem duplicate_fixed (J : Law I) (A : I → Law G) (L : I → List (Law G)) (s : ℕ)
    (hs : ∀ i, (L i).length = s) (Z : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => moment ((A i::L i) ++ Z) f))^(2^(2*s+1)) ≤
      J.avg (fun i => J.avg (fun j =>
        moment ((((A i).convolve (A j))::(L i ++ L j)) ++ Z) f)) := by
  have h (R : List (Law G)) : moment (R ++ Z) f = moment (Z ++ R) f :=
    moment_perm List.perm_append_comm f
  simp_rw [h]
  exact duplicate_fixed_left J A L s hs Z f hf

end AstraMean.GP
#check AstraMean.GP.duplicate_fixed
#print axioms AstraMean.GP.raw_perm
#print axioms AstraMean.GP.duplicate_fixed
