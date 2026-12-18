import AstraTwistedGlobal

/-!
# A modulus ensuring splitting at all old places

Take all odd primes below an explicit bound on the two numerators and
denominators. This also allows adding any prescribed finite set of bad
primes by increasing the bound.
-/
noncomputable section
namespace AstraTwisted
open Finset

variable {B p q : ℕ} [hp : Fact p.Prime] {m : ℚ}

def bound (m : ℚ) : ℕ := m.den + m.num.natAbs + (1-m).den + (1-m).num.natAbs

def oddModulus (B : ℕ) : ℕ := ∏ i ∈ range (B+1), (2*i+1)

theorem odd_modulus (B : ℕ) : Odd (oddModulus B) := by
  unfold oddModulus
  generalize range (B+1) = A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx]
    exact (show Odd (2*x+1) from ⟨x,rfl⟩).mul ih

theorem dvd_modulus (h : Odd q) (hq : q≤B) : q ∣ oddModulus B := by
  obtain ⟨i,rfl⟩ := h
  exact dvd_prod_of_mem (fun j : ℕ => 2*j+1) (mem_range.mpr (by omega : i<B+1))

theorem unit_above (hm : 0 < m) (hd : m.den < p) (hn : m.num.natAbs < p) :
    ‖(m:ℚ_[p])‖=1 := by
  have unit (q : ℕ) (h : 0<q) (h' : q < p) : ‖(q:ℚ_[p])‖=1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
      (fun hv => h'.not_ge (Nat.le_of_dvd h hv)))
  have he : (m.num.natAbs:ℚ_[p])=(m.num:ℚ_[p]) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr hm)]
  have hu := unit _ (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hm.ne')) hn
  rw [he] at hu
  rw [Rat.cast_def,norm_div,hu,unit _ m.den_pos hd,div_one]

theorem units_above (hm : 0 < m) (hl : m<1) (hp' : bound m < p) :
    ‖(m:ℚ_[p])‖=1 ∧ ‖((1-m:ℚ):ℚ_[p])‖=1 := by
  unfold bound at hp'
  exact ⟨unit_above hm (by omega) (by omega),
    unit_above (sub_pos.mpr hl) (by omega) (by omega)⟩

theorem old_at_two (h : q%16=7) : IsSquare (-(q:ℚ_[2])) := by
  obtain ⟨a,ha⟩ := show 8∣q+1 by omega
  have he : -(q:ℚ_[2])-1= -(2^3*(a:ℚ_[2])) := by
    have hc : (q:ℚ_[2])+1=8*a := by exact_mod_cast ha
    linear_combination -hc
  have hu : ‖(a:ℚ_[2])‖≤1 := by simpa using Padic.norm_int_le_one (p:=2) (a:ℤ)
  obtain ⟨r,hr⟩ := FiveTermTwo.square_close (x:= -(q:ℚ_[2])) (by
    rw [he,norm_neg,norm_mul,norm_pow,FiveTermTwo.norm_two]
    linarith)
  exact (isSquare_iff_exists_sq _).mpr ⟨r,hr.symm⟩

theorem old_splitting (h : q%16=7) (hd : oddModulus B ∣ q+1) (hp' : p≤B) :
    IsSquare (-(q:ℚ_[p])) := by
  by_cases ho : p=2
  · subst p
    exact old_at_two h
  apply FiveTermLocal.odd_square_ball ho
  have he : -(q:ℚ_[p])-1= -((q+1:ℕ):ℚ_[p]) := by push_cast;ring
  rw [he,norm_neg,Padic.norm_natCast_lt_one_iff]
  exact (dvd_modulus (hp.out.odd_of_ne_two ho) hp').trans hd

end AstraTwisted
#print axioms AstraTwisted.units_above
#print axioms AstraTwisted.old_splitting
