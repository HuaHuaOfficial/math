import ReceiverTraceRoot
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.EuclideanDomain

/-! RR21c. Degree r+1 lower bound at a prime-level cusp.
If the top trace forced J(q^r) to be rational in J(q), the graph relation
would have to divide the original polynomial.  Its trace is again rational
and now linear over the bottom variable, contradicting the r rotations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial Polynomial.Bivariate
open scoped Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
variable {r : ℕ}

theorem pair_swap (x y : S) (p : BP) :
    pair x y (swap p) = pair y x p := by
  let t := (pair x y).comp (swap (R:=k)).toRingHom
  have he : t=pair y x := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      change pair x y (swap (C X)) = pair y x (C X)
      rw [swap_X,pair_X,pair_C,spec_X]
    change pair x y (swap X) = pair y x X
    rw [swap_Y,pair_C,spec_X,pair_X]
  exact RingHom.congr_fun he p

def line (a b : k[X]) : BP := C b * X + C a

theorem line_deg {a b : k[X]} (hb : b≠0) : (line a b).natDegree=1 := by
  rw [line,natDegree_add_C,natDegree_C_mul hb,natDegree_X]

theorem remainder (a b : k[X]) (p : BP) :
    ∃ (n : ℕ) (c : k[X]), line a b ∣ C b^n*p-C c := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0,0,by simp⟩
  | MC p d _ _ ih =>
    obtain ⟨n,c,h⟩ := ih
    refine ⟨n,c+b^n*d,?_⟩
    rw [map_add,map_mul,map_pow,mul_add,add_sub_add_right_eq_sub]
    exact h
  | MX p _ ih =>
    obtain ⟨n,c,h⟩ := ih
    refine ⟨n+1,-c*a,?_⟩
    have hd := dvd_add (dvd_mul_of_dvd_left h (C b*X)) (dvd_mul_left (line a b) (C c))
    rw [show C b^(n+1)*(p*X)-C (-c*a) =
        (C b^n*p-C c)*(C b*X)+C c*line a b by
      rw [line,map_mul,map_neg,pow_succ]; ring]
    exact hd

theorem line_dvd {x y : S} (hx : Function.Injective (spec x))
    {a b : k[X]} (hb : b≠0) (hab : IsCoprime a b)
    (hv : pair x y (line a b)=0) {p : BP} (hp : pair x y p=0) :
    line a b ∣ p := by
  obtain ⟨n,c,h⟩ := remainder a b p
  have hh := map_dvd (pair x y) h
  rw [hv,zero_dvd_iff,map_sub,map_mul,hp,mul_zero,zero_sub,neg_eq_zero,pair_C] at hh
  have hc : c=0 := hx (by rw [hh,map_zero])
  rw [hc,map_zero,sub_zero] at h
  have hu : Prime (line a b) := (irreducible_C_mul_X_add_C hb hab.symm.isRelPrime).prime
  refine (hu.dvd_or_dvd h).resolve_left ?_
  intro hd
  have he := natDegree_le_of_dvd (hu.dvd_of_dvd_pow hd) (show C b≠0 from mt C_eq_zero.mp hb)
  rw [line_deg hb,natDegree_C] at he
  exact Nat.one_le_iff_ne_zero.mp he rfl

theorem reduce {a b : k[X]} (hb : b≠0) {x y : S} (hx : Function.Injective (spec x))
    (h : spec x a + spec x b*y=0) :
    ∃ a' b' : k[X], b'≠0 ∧ IsCoprime a' b' ∧ pair x y (line a' b')=0 := by
  let d := GCDMonoid.gcd a b
  have hd : d≠0 := gcd_ne_zero_of_right hb
  have ha : d*(a/d)=a := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hb' : d*(b/d)=b := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  refine ⟨a/d,b/d,fun h0 => hb (by rw [←hb',h0,mul_zero]),
    isCoprime_div_gcd_div_gcd hb,?_⟩
  have hi : spec x d≠0 := fun hh => hd (hx (by rw [hh,map_zero]))
  apply mul_left_cancel₀ hi
  rw [mul_zero,line,map_add,map_mul,pair_C,pair_C,pair_X,add_comm,mul_add,
    ←mul_assoc,←map_mul,ha,←map_mul,hb',h]

theorem low {a b : k[X]} (i : ℕ) : ((swap (line a b)).coeff i).natDegree≤1 := by
  rw [line,map_add,map_mul,swap_C,swap_Y,swap_C,coeff_add,coeff_mul_C,coeff_map,coeff_map]
  refine natDegree_add_le_of_degree_le ?_ (by rw [natDegree_C];decide)
  simpa only [natDegree_C,natDegree_X,zero_add] using
    (natDegree_mul_le (p:=C (b.coeff i)) (q:=(X:k[X])))

theorem narrow {a b : k[X]} (ha : a.natDegree≤1) (hb : b.natDegree≤1) :
    (swap (line a b)).natDegree≤1 := by
  rw [line,map_add,map_mul,swap_C,swap_Y,swap_C]
  exact natDegree_add_le_of_degree_le
    ((natDegree_mul_C_le _ _).trans (natDegree_map_le.trans hb)) (natDegree_map_le.trans ha)

theorem above {p : BP} (hp : p≠0) (hr : r.Prime) (ho : Odd r)
    (hz : pair (col r) reducedJ p=0) : r < p.natDegree := by
  by_contra! hd
  obtain ⟨he,h⟩ := traced hp hd hr ho hz
  have hb : p.coeff r≠0 := by
    rw [←he]
    exact mt leadingCoeff_eq_zero.mp hp
  obtain ⟨a,b,hb',hab,hl⟩ := reduce hb spec_j h
  have hd' : swap (line a b) ∣ p := by
    obtain ⟨s,hs⟩ := line_dvd spec_j hb' hab hl
      ((pair_swap reducedJ (col r) p).trans hz)
    exact ⟨swap s,by rw [← map_mul,← hs,swap_swap_apply]⟩
  have hn : swap (line a b)≠0 := by
    intro e
    rw [e,zero_dvd_iff] at hd'
    exact hp hd'
  obtain ⟨he',h'⟩ := traced hn ((natDegree_le_of_dvd hd' hp).trans hd)
    hr ho ((pair_swap (col r) reducedJ _).trans hl)
  let f := swap (line a b)
  have ht : f.coeff r ≠ 0 := by
    change (swap (line a b)).coeff r ≠ 0
    rw [←he']
    exact mt leadingCoeff_eq_zero.mp hn
  have hg : swap (line (f.coeff (r-1)) (f.coeff r))≠0 := by
    intro h0
    have h1 := congrArg natDegree (swap.injective (h0.trans (map_zero swap).symm))
    rw [line_deg ht,natDegree_zero] at h1
    exact one_ne_zero h1
  have hd'' : (swap (line (f.coeff (r-1)) (f.coeff r))).natDegree≤1 :=
    narrow (low _) (low _)
  have hh := (traced hg (hd''.trans hr.one_lt.le) hr ho (by
    rw [pair_swap,line,map_add,map_mul,pair_C,pair_C,pair_X,add_comm]
    exact h')).1
  rw [hh] at hd''
  exact hr.one_lt.not_ge hd''

#print axioms line_dvd
#print axioms reduce
#print axioms above
end DotsCurve.Center.Receiver.CM.QSeries.Spoke