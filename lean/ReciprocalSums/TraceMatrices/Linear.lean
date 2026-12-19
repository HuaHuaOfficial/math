import ReciprocalSums.TraceDivisibility.Absolute

/-! An even degree pencil, over an arbitrary field. No separability,
root choice, squarefree assumption, or generic-position error term. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def cubic (m : k) : k[X] := X * (X - C 1) * (X - C m)

@[simp] lemma cubic_eval (m x : k) : (cubic m).eval x = x * (x-1) * (x-m) := by
  simp [cubic]

lemma cubic_deg (m : k) : (cubic m).natDegree = 3 := by
  rw [cubic, natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
    natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C,
    natDegree_X_sub_C]

lemma cubic_ne (m : k) : cubic m ≠ 0 := by
  intro h
  have := cubic_deg m
  rw [h, natDegree_zero] at this
  contradiction

lemma reduced_line (hf : f.natDegree = 2*r + 2) (hd : f ∣ B^2 - cubic m)
    (hp : P.natDegree ≤ r+1) (hq : Q.natDegree = r) (hq0 : Q ≠ 0)
    (hc : f ∣ B*Q-P) :
    ∃ L : k[X], L.natDegree = 1 ∧ P^2 - cubic m*Q^2 = f*L := by
  have hd' : f ∣ P^2 - cubic m*Q^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left hd (Q^2))
      (dvd_mul_of_dvd_left hc (B*Q+P)) using 1
    ring
  have hx : (cubic m*Q^2).natDegree = 2*r+3 := by
    rw [natDegree_mul (cubic_ne m) (pow_ne_zero _ hq0), cubic_deg, natDegree_pow, hq]
    omega
  have ht : (P^2).natDegree < (cubic m*Q^2).natDegree := by
    rw [hx,natDegree_pow]
    omega
  have hz := (natDegree_sub_eq_right_of_natDegree_lt ht).trans hx
  obtain ⟨L,hL⟩ := hd'
  refine ⟨L,?_,hL⟩
  rw [hL] at hz
  have hfl : f*L ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hz
    omega
  rw [natDegree_mul (left_ne_zero_of_mul hfl) (right_ne_zero_of_mul hfl),hf] at hz
  omega

def Ordinary (m : k) : Prop := ∃ x y : k, y ≠ 0 ∧ y^2 = x*(x-1)*(x-m)

theorem residual (hf : f.natDegree = 2*r+2) (hd : f ∣ B^2 - cubic m)
    (hp : P.natDegree ≤ r+1) (hq : Q.natDegree = r) (hq0 : Q ≠ 0)
    (hc : f ∣ B*Q-P) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0)
    (hm : P.eval m ≠ 0) : Ordinary m := by
  obtain ⟨L,hl,hL⟩ := reduced_line hf hd hp hq hq0 hc
  obtain ⟨x,hx⟩ := L.exists_root_of_natDegree_eq_one hl
  change L.eval x = 0 at hx
  have he := congrArg (eval x) hL
  simp only [eval_sub,eval_pow,eval_mul,cubic_eval,hx,mul_zero,sub_eq_zero] at he
  have hxp : x*(x-1)*(x-m) ≠ 0 := by
    intro ht
    rw [ht,zero_mul] at he
    have hp0 : P.eval x = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h he
    rcases mul_eq_zero.mp ht with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact h₀ (h ▸ hp0)
      · exact h₁ ((sub_eq_zero.mp h) ▸ hp0)
    exact hm ((sub_eq_zero.mp h) ▸ hp0)
  suffices ∃ y, y^2=x*(x-1)*(x-m) by
    obtain ⟨y,hy⟩ := this
    exact ⟨x,y,fun h => hxp (by rw [←hy,h];simp),hy⟩
  by_cases hq' : Q.eval x = 0
  · have hp' : P.eval x = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h (by simpa [hq'] using he)
    obtain ⟨a,ha,b,hb⟩ := natDegree_eq_one.mp hl
    have hz := congrArg (eval x) (congrArg derivative hL)
    have hder : (derivative L).eval x = a := by rw [←hb];simp
    rw [derivative_sub, derivative_mul, derivative_mul] at hz
    simp only [pow_two,derivative_mul,eval_sub,eval_mul,hx,eval_add,hder,
      hq',hp',mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hz
    have hfx : f.eval x = 0 := (mul_eq_zero.mp hz.symm).resolve_right ha
    obtain ⟨q,hq''⟩ := hd
    exact ⟨B.eval x,by simpa [hfx,sub_eq_zero] using congrArg (eval x) hq''⟩
  exact ⟨P.eval x/Q.eval x,by rw [div_pow,div_eq_iff (pow_ne_zero 2 hq')]; exact he⟩

end ReciprocalSums.TraceMatrices
