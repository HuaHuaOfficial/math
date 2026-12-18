import AstraCross

/-!
Single-coordinate duplication on finite groups. The independent law
of each selected direction is convolved with an independent copy,
and the remaining directions are retained in two independent lists.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical NNRat
noncomputable section
namespace AstraMean.GP
open Law
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem raw_translate (L : List (Law G)) (f : G → ℂ) (t : G) :
    raw L (fun x => f (x+t)) = raw L f := by
  induction L generalizing f with
  | nil => rw [raw_nil,raw_nil,Law.translate]
  | cons A L ih =>
    rw [raw_cons,raw_cons]
    refine A.congr fun a => A.congr fun b => ?_
    have h : diff a b (fun x => f (x+t)) = (fun x => diff a b f (x+t)) := by
      funext x
      simp only [diff,add_right_comm x a t,add_right_comm x b t]
    rw [h,ih]

omit [Fintype G] in
theorem shift_conv {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A B : Law G) (F : (G → ℂ) → M)
    (hf : ∀ f : G → ℂ, ∀ t, F (fun x => f (x+t)) = F f) (f : G → ℂ) :
    (A.convolve B).avg (fun a => (A.convolve B).avg (fun b => F (diff a b f))) =
      A.delta.avg (fun t => B.delta.avg (fun u => F (diff t u f))) := by
  let K := fun d => F (fun x => f x * conj (f (x+d)))
  have he (a b : G) : F (diff a b f) = K (b-a) := by
    have h : diff a b f = (fun x => f (x+a) * conj (f (x+a+(b-a)))) := by
      funext x
      rw [diff,show x+a+(b-a) = x+b by abel]
    rw [h]
    exact hf (fun x => f x * conj (f (x+(b-a)))) a
  simp_rw [he]
  rw [← avg_delta (A.convolve B) K,convolve_delta]

def inc (t : G) (f : G → ℂ) := diff 0 t f

def revInc (t : G) (f : G → ℂ) := fun x => conj (inc t f x)

omit [Fintype G] in
theorem punct_inc (t : G) (p : List G) (f : G → ℂ) (x : G) :
    punct (t::p) f x = conj (f (x+t)) * punct p (inc t f) x := by
  rw [punct,inc,punct_diff]
  simp only [diff,add_zero,map_mul]
  ring

def face (L : List (Law G)) (f : G → ℂ) (t x : G) : ℂ :=
  f (x+t) * (chain L).avg (fun p => conj (punct p (inc t f) x))

theorem raw_as_face (A : Law G) (L : List (Law G)) (f : G → ℂ) :
    raw (A::L) f = (uniform G).avg (fun x =>
      f x * conj (A.delta.avg (fun t => face L f t x))) := by
  rw [raw,chain,avg_both]
  simp_rw [Law.swap (chain L) (uniform G),Law.swap A.delta (uniform G)]
  refine (uniform G).congr fun x => ?_
  rw [conj_avg,mul_avg]
  refine A.delta.congr fun t => ?_
  simp_rw [face,map_mul,conj_avg,starRingEnd_self_apply]
  rw [mul_avg,mul_avg]
  refine (chain L).congr fun p => ?_
  rw [full,punct_inc]

theorem face_cross (L R : List (Law G)) (f : G → ℂ) (t u : G) :
    (uniform G).avg (fun x => face L f t x * conj (face R f u x)) =
      cross L R (diff t u f) (revInc t f) (inc u f) := by
  unfold cross
  simp_rw [Law.swap (chain R) (uniform G),Law.swap (chain L) (uniform G)]
  refine (uniform G).congr fun x => ?_
  simp_rw [face,map_mul,conj_avg,starRingEnd_self_apply,mul_avg]
  simp_rw [Law.avg_mul]
  rw [Law.swap (chain R) (chain L)]
  refine (chain L).congr fun p => (chain R).congr fun q => ?_
  unfold corner revInc
  rw [punct_conj,diff]
  ring

def link (A B : Law G) (L R : List (Law G)) (f : G → ℂ) : ℂ :=
  A.delta.avg (fun t => B.delta.avg (fun u => cross L R (diff t u f) (revInc t f) (inc u f)))

theorem link_le (A B : Law G) (L R : List (Law G)) (f : G → ℂ) (hf : OneBound f) :
    ‖link A B L R f‖ ^ (2^(L.length + R.length)) ≤
      moment ((A.convolve B)::(L++R)) f := by
  by_cases h : L ++ R = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    simp only [link,cross_nil,List.length_nil,Nat.zero_add,pow_zero,pow_one,
      List.append_nil,moment,raw_cons]
    rw [shift_conv A B (raw []) (raw_translate [])]
  · rw [moment_cons _ _ h,shift_conv A B (moment (L++R)) (fun g t => by
        unfold moment
        rw [raw_translate])]
    unfold link
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((A.delta.norm_le _).trans (A.delta.mono fun _ => B.delta.norm_le _)) _).trans ?_
    refine (A.delta.jensen _ _).trans (A.delta.mono fun t => ?_)
    refine (B.delta.jensen _ _).trans (B.delta.mono fun u => ?_)
    refine cross_le L R _ _ _ ?_ (hf.diff _ _)
    intro x
    rw [revInc,RCLike.norm_conj]
    exact (hf.diff 0 t) x

end AstraMean.GP
#check AstraMean.GP.link_le
#print axioms AstraMean.GP.face_cross
#print axioms AstraMean.GP.raw_as_face
#print axioms AstraMean.GP.link_le
