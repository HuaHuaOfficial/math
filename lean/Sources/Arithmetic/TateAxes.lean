import AstraShearDivision

/-! Construct a coherent basis of the dyadic torsion tower directly
    from two generating two-torsion points and surjective doubling. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
open AstraShear (Frame)
variable {M : Type*} [AddCommGroup M] {p q : M}

structure Tower (M : Type*) [AddCommGroup M] where
  point : ℕ → M
  origin : point 0 = 0
  step : ∀ n : ℕ, point (n+1) + point (n+1)=point n

theorem construct (f : Frame p q) : ∃ P : Tower M, P.point 1=p := by
  choose s hs using f.half
  let v : ℕ → M := fun n => (s^[n]) p
  let x : ℕ → M := fun n => Nat.casesOn n 0 v
  have h (n : ℕ) : x (n+1)+x (n+1)=x n := by
    cases n with
    | zero => exact f.p2
    | succ n =>
      change (s^[n+1]) p + (s^[n+1]) p = (s^[n]) p
      rw [Function.iterate_succ_apply',hs]
  exact ⟨⟨x,rfl,h⟩,rfl⟩

theorem reduce (P : Tower M) (n k : ℕ) :
    (2^n:ℤ) • P.point (k+n)=P.point k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← smul_smul,Nat.add_succ,two_smul,P.step,ih]

theorem kill (P : Tower M) (n : ℕ) : (2^n:ℤ) • P.point n=0 := by
  simpa only [zero_add,P.origin] using reduce P n 0

theorem top (P : Tower M) (n : ℕ) : (2^n:ℤ) • P.point (n+1)=P.point 1 := by
  simpa only [add_comm 1 n] using reduce P n 1

structure Axes (M : Type*) [AddCommGroup M] where
  P : Tower M
  Q : Tower M
  span : Frame (P.point 1) (Q.point 1)

theorem axes_of_frame (f : Frame p q) : Nonempty (Axes M) := by
  obtain ⟨P,hP⟩ := construct f
  obtain ⟨Q,hQ⟩ := construct f.swap
  exact ⟨⟨P,Q,by rw [hP,hQ];exact f⟩⟩

variable (U : Axes M)

def combine (n : ℕ) (a b : ℤ) : M := a • U.P.point n + b • U.Q.point n

theorem combine_add (n : ℕ) (a b c d : ℤ) :
    combine U n (a+c) (b+d)=combine U n a b + combine U n c d := by
  unfold combine
  rw [add_smul,add_smul,add_add_add_comm]

theorem combine_step (n : ℕ) (a b : ℤ) :
    (2:ℤ) • combine U (n+1) a b=combine U n a b := by
  unfold combine
  rw [smul_add,smul_comm (2:ℤ) a,smul_comm (2:ℤ) b,two_zsmul,two_zsmul,
    U.P.step,U.Q.step]

theorem combine_top (n : ℕ) (a b : ℤ) :
    (2^n:ℤ) • combine U (n+1) a b=combine U 1 a b := by
  unfold combine
  rw [smul_add,smul_comm (2^n:ℤ) a,smul_comm (2^n:ℤ) b,top,top]

theorem combine_mul (n : ℕ) (k a b : ℤ) :
    combine U n (k*a) (k*b)=k • combine U n a b := by
  unfold combine
  rw [smul_add,smul_smul,smul_smul]

end G5.AstraTate
#print axioms G5.AstraTate.axes_of_frame
#print axioms G5.AstraTate.combine_top

