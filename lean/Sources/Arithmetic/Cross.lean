import AstraPuncture

/-! The two punctured faces in the single-direction concatenation step.
Only one scalar Cauchy--Schwarz inequality is needed per coordinate. -/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean.GP
open Law

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem face_cs (A : Law G) (F R : G → ℂ) (hR : OneBound R) :
    ‖A.avg (fun a => A.avg (fun b => (uniform G).avg (fun x =>
      F (x+a) * conj (R (x+b)))))‖^2 ≤
    (A.avg (fun a => A.avg (fun b => (uniform G).avg (diff a b F)))).re := by
  have he : A.avg (fun a => A.avg (fun b => (uniform G).avg (fun x =>
        F (x+a) * conj (R (x+b))))) =
      (uniform G).avg (fun x => A.avg (fun b => conj (R (x+b))) *
        A.avg (fun a => F (x+a))) := by
    simp_rw [A.swap (uniform G)]
    refine (uniform G).congr fun x => ?_
    rw [mul_comm,Law.avg_prod]
  rw [he]
  have hw : A.avg (fun a => A.avg (fun b => (uniform G).avg (diff a b F))) =
      raw [A] F := by simp_rw [raw_cons,raw_nil]
  rw [hw,raw_single,Complex.ofReal_re]
  exact weighted_cs _ (uniform G).nonempty _ _ (fun x _ => A.norm_one fun b => by
    rw [RCLike.norm_conj]
    exact hR _)

def corner (p q : List G) (f g h : G → ℂ) (x : G) := f x * punct p g x * punct q h x

omit [Fintype G] in
theorem corner_diff (p q : List G) (a b : G) (f g h : G → ℂ) :
    diff a b (corner p q f g h) = corner p q (diff a b f) (diff a b g) (diff a b h) := by
  funext x
  simp only [corner,punct_diff,diff,map_mul]
  ring

theorem fixed_cs (A : Law G) (p q : List G) (f g h : G → ℂ) (hg : OneBound g) :
    ‖A.avg (fun a => A.avg (fun b =>
      (uniform G).avg (corner ((b-a)::p) q f g h)))‖^2 ≤
      (A.avg (fun a => A.avg (fun b =>
        (uniform G).avg (corner p q (diff a b f) (diff a b g) (diff a b h))))).re := by
  have he (a b : G) : (uniform G).avg (corner ((b-a)::p) q f g h) =
      (uniform G).avg (fun x => corner p q f g h (x+a) * conj (full p g (x+b))) := by
    rw [← Law.translate a (corner ((b-a)::p) q f g h)]
    refine (uniform G).congr fun x => ?_
    simp only [corner,punct,full,show x+a+(b-a) = x+b by abel]
    ring
  simp_rw [he,← corner_diff]
  exact face_cs A (corner p q f g h) (full p g) (full_bdd p hg)

def cross (L R : List (Law G)) (f g h : G → ℂ) : ℂ :=
  (chain L).avg (fun p => (chain R).avg (fun q => (uniform G).avg (corner p q f g h)))

theorem cross_nil (f g h : G → ℂ) : cross [] [] f g h = raw [] f := by
  simp only [cross,chain,avg_unit,raw_nil]
  refine (uniform G).congr fun x => ?_
  simp [corner,punct]

theorem cross_swap (L R : List (Law G)) (f g h : G → ℂ) :
    cross L R f g h = cross R L f h g := by
  unfold cross
  rw [Law.swap (chain L) (chain R)]
  refine (chain R).congr fun q => (chain L).congr fun p => (uniform G).congr fun x => ?_
  unfold corner
  ring

theorem cross_cs (A : Law G) (L R : List (Law G)) (f g h : G → ℂ) (hg : OneBound g) :
    ‖cross (A::L) R f g h‖^2 ≤
      (A.avg (fun a => A.avg (fun b =>
        cross L R (diff a b f) (diff a b g) (diff a b h)))).re := by
  unfold cross
  simp_rw [avg_chain,A.swap (chain L),A.swap (chain R)]
  rw [Law.re_avg]
  refine ((chain L).jsq _).trans ((chain L).mono fun p => ?_)
  rw [Law.re_avg]
  exact ((chain R).jsq _).trans ((chain R).mono fun q => fixed_cs A p q f g h hg)

private def Bound (L R : List (Law G)) : Prop := ∀ (f g h : G → ℂ),
    OneBound g → OneBound h →
    ‖cross L R f g h‖ ^ (2^(L.length + R.length)) ≤ moment (L ++ R) f

private theorem bound_cons (A : Law G) (L R : List (Law G)) (ih : Bound L R) :
    Bound (A::L) R := by
  intro f g h hg hh
  have hs := cross_cs A L R f g h hg
  by_cases hne : L ++ R = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hne
    simp only [cross_nil] at hs
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,pow_one,
      List.append_nil,moment,raw_cons]
    exact hs.trans (Complex.re_le_norm _)
  let n := L.length + R.length
  let F := fun a b => cross L R (diff a b f) (diff a b g) (diff a b h)
  have ht : ‖cross (A::L) R f g h‖^2 ≤
      A.avg (fun a => A.avg (fun b => ‖F a b‖)) :=
    hs.trans ((Complex.re_le_norm _).trans ((A.norm_le _).trans (A.mono fun _ => A.norm_le _)))
  rw [List.length_cons,show L.length+1+R.length = n+1 by unfold n; omega,
    pow_succ' (2:ℕ),pow_mul,List.cons_append,moment_cons A (L++R) hne]
  refine (pow_le_pow_left₀ (sq_nonneg _) ht (2^n)).trans ?_
  refine (A.jensen _ n).trans (A.mono fun a => ?_)
  exact (A.jensen _ n).trans (A.mono fun b => ih _ _ _ (hg.diff a b) (hh.diff a b))

private theorem bound_right_nil (L : List (Law G)) : Bound L [] := by
  induction L with
  | nil =>
    intro f g h _ _
    simp [cross_nil,moment]
  | cons A L ih => exact bound_cons A L [] ih

private theorem bound_all (L R : List (Law G)) : Bound L R := by
  induction L with
  | nil =>
    intro f g h hg hh
    rw [cross_swap]
    simpa only [List.length_nil,Nat.zero_add,Nat.add_zero,List.nil_append,List.append_nil]
      using bound_right_nil R f h g hh hg
  | cons A L ih => exact bound_cons A L R ih

theorem cross_le (L R : List (Law G)) (f g h : G → ℂ) (hg : OneBound g) (hh : OneBound h) :
    ‖cross L R f g h‖ ^ (2^(L.length + R.length)) ≤ moment (L ++ R) f :=
  bound_all L R f g h hg hh

end AstraMean.GP
#check AstraMean.GP.cross_le
#print axioms AstraMean.GP.cross_le
#check AstraMean.GP.cross_cs
#print axioms AstraMean.GP.fixed_cs
#print axioms AstraMean.GP.cross_cs
