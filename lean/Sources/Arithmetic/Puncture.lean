import AstraLaws

/-!
Punctured cubes and the unrooted Gowers--Peluse moment on a finite group.
The zero-dimensional convention is the mean, which can be complex.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean

namespace Law
variable {X : Type*}

theorem ofReal_avg (A : Law X) (f : X → ℝ) :
    ((A.avg f : ℝ) : ℂ) = A.avg (fun x => (f x : ℂ)) := by simp only [avg,Complex.ofReal_expect]

theorem avg_square (A : Law X) (f : X → ℂ) :
    ((‖A.avg f‖^2 : ℝ) : ℂ) = A.avg (fun a => A.avg (fun b => f a * conj (f b))) := by
  rw [Complex.sq_norm,← Complex.mul_conj,conj_avg,avg_prod]

def uniform (G : Type) [Fintype G] [Nonempty G] : Law G := ⟨G,univ,univ_nonempty,id⟩

theorem translate {G : Type} [AddCommGroup G] [Fintype G] (t : G) (f : G → ℂ) :
    (uniform G).avg (fun x => f (x+t)) = (uniform G).avg f :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

end Law

namespace GP
open Law

variable {G : Type} [AddCommGroup G]

def punct : List G → (G → ℂ) → G → ℂ
  | [], _, _ => 1
  | t::p, f, x => punct p f x * conj (f (x+t) * punct p f (x+t))

def full (p : List G) (f : G → ℂ) (x : G) := f x * punct p f x

theorem punct_bdd (p : List G) {f : G → ℂ} (hf : OneBound f) : OneBound (punct p f) := by
  induction p with
  | nil => intro x; simp [punct]
  | cons t p ih =>
    intro x
    rw [punct,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih _)).trans ((hf.mul ih) _)

theorem full_bdd (p : List G) {f : G → ℂ} (hf : OneBound f) : OneBound (full p f) :=
  hf.mul (punct_bdd p hf)

theorem punct_diff (p : List G) (a b : G) (f : G → ℂ) :
    punct p (diff a b f) = diff a b (punct p f) := by
  induction p with
  | nil => funext x; simp [punct,diff]
  | cons t p ih =>
    funext x
    simp only [punct,ih,diff,map_mul,starRingEnd_self_apply,
      add_right_comm x t a,add_right_comm x t b]
    ring

theorem punct_conj (p : List G) (f : G → ℂ) (x : G) :
    punct p (fun y => conj (f y)) x = conj (punct p f x) := by
  induction p generalizing x with
  | nil => simp [punct]
  | cons t p ih => simp only [punct,ih,map_mul,starRingEnd_self_apply]

theorem full_diff (p : List G) (a b : G) (f : G → ℂ) :
    full p (diff a b f) = diff a b (full p f) := by
  funext x
  simp only [full,punct_diff,diff,map_mul]
  ring

theorem full_cons (t : G) (p : List G) (f : G → ℂ) (x : G) :
    full (t::p) f x = full p f x * conj (full p f (x+t)) := by
  simp only [full,punct,mul_assoc]

variable [Fintype G]

def raw (L : List (Law G)) (f : G → ℂ) :=
  (chain L).avg (fun p => (uniform G).avg (full p f))

def moment (L : List (Law G)) (f : G → ℂ) := ‖raw L f‖

theorem raw_nil (f : G → ℂ) : raw [] f = (uniform G).avg f := by
  rw [raw,chain,avg_unit]
  refine (uniform G).congr fun x => ?_
  simp [full,punct]

theorem raw_cons (A : Law G) (L : List (Law G)) (f : G → ℂ) :
    raw (A::L) f = A.avg (fun a => A.avg (fun b => raw L (diff a b f))) := by
  rw [raw,avg_chain]
  refine A.congr fun a => A.congr fun b => (chain L).congr fun p => ?_
  rw [← Law.translate a (full ((b-a)::p) f)]
  refine (uniform G).congr fun x => ?_
  rw [full_cons,full_diff,diff,show x+a+(b-a)=x+b by abel]

theorem raw_single (A : Law G) (f : G → ℂ) :
    raw [A] f = (((uniform G).avg (fun x => ‖A.avg (fun a => f (x+a))‖^2) : ℝ) : ℂ) := by
  rw [raw_cons,ofReal_avg]
  simp_rw [raw_nil,avg_square]
  rw [swap (uniform G) A]
  refine A.congr fun a => ?_
  rw [swap (uniform G) A]
  rfl

theorem raw_real (L : List (Law G)) (hl : L ≠ []) (f : G → ℂ) :
    raw L f = ((moment L f : ℝ) : ℂ) := by
  induction L generalizing f with
  | nil => contradiction
  | cons A L ih =>
    unfold moment
    rcases eq_or_ne L [] with h|h
    · subst L
      rw [raw_single,Complex.norm_real,Real.norm_of_nonneg]
      exact Law.nonneg _ fun _ => sq_nonneg _
    · rw [raw_cons]
      have he (a b : G) := ih h (diff a b f)
      simp_rw [he,← ofReal_avg]
      rw [Complex.norm_real,Real.norm_of_nonneg]
      exact Law.nonneg _ fun _ => Law.nonneg _ fun _ => norm_nonneg _

theorem moment_cons (A : Law G) (L : List (Law G)) (hl : L ≠ []) (f : G → ℂ) :
    moment (A::L) f = A.avg (fun a => A.avg (fun b => moment L (diff a b f))) := by
  have h := raw_cons A L f
  rw [raw_real _ (List.cons_ne_nil _ _)] at h
  have he (a b : G) := raw_real L hl (diff a b f)
  simp_rw [he,← ofReal_avg] at h
  exact Complex.ofReal_injective h

end GP
end AstraMean
#check AstraMean.GP.raw_cons
#check AstraMean.GP.moment_cons
#print axioms AstraMean.GP.punct_diff
#print axioms AstraMean.GP.raw_cons
#print axioms AstraMean.GP.raw_real
#print axioms AstraMean.GP.moment_cons
