import ReceiverTraceDegree

/-! RR21d. The two orientations of a single bidegree (r+1,r+1) cusp
relation certify every specialization at the same characteristic-two pair.
The relation itself is not supplied by this module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial Polynomial.Bivariate
open scoped Classical
local notation "k" => ZMod 2
local notation "BP" => Polynomial (Polynomial (ZMod 2))
variable {r : ℕ} {H : BP}

structure Equation (r : ℕ) (H : BP) : Prop where
  prime : Nat.Prime r
  odd : Odd r
  nz : H ≠ 0
  lon : H.natDegree ≤ r+1
  lat : (swap H).natDegree ≤ r+1
  up : pair (col r) reducedJ H = 0
  down : pair reducedJ (col r) H = 0

namespace Equation
variable (e : Equation r H)
include e

theorem degree : H.natDegree=r+1 :=
  le_antisymm e.lon (above e.nz e.prime e.odd e.up)

theorem unit {a b : BP} (hab : H=a*b) (ha : pair (col r) reducedJ a=0) :
    IsUnit b := by
  have h : a*b ≠ 0 := hab ▸ e.nz
  have ha' := left_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul h
  have hb0 : b.natDegree=0 := by
    have hs := e.degree
    rw [hab,natDegree_mul ha' hb] at hs
    have := above ha' e.prime e.odd ha
    omega
  have hbconst := eq_C_of_natDegree_eq_zero hb0
  have hh : pair reducedJ (col r) b≠0 := by
    intro hg
    rw [hbconst,pair_C] at hg
    have h0 := spec_j (hg.trans (map_zero _).symm)
    exact hb (hbconst.trans (by rw [h0,map_zero]))
  have ht := e.down
  rw [hab,map_mul] at ht
  have hza : pair (col r) reducedJ (swap a) = 0 :=
    (pair_swap _ _ _).trans ((mul_eq_zero.mp ht).resolve_right hh)
  have hna : swap a ≠ 0 := fun h => ha' (swap.injective (h.trans (map_zero _).symm))
  have hnb : swap b ≠ 0 := fun h => hb (swap.injective (h.trans (map_zero _).symm))
  have he := e.lat
  rw [hab,map_mul,natDegree_mul hna hnb] at he
  have := above hna e.prime e.odd hza
  have hs : (swap b).natDegree=0 := by omega
  rw [hbconst,swap_C,natDegree_map_eq_of_injective C_injective] at hs
  have hbc : b.coeff 0≠0 := fun hh => hb (hbconst.trans (by rw [hh,map_zero]))
  have h0 := eq_C_of_natDegree_eq_zero hs
  rw [hbconst,isUnit_C,h0,isUnit_C]
  exact isUnit_iff_ne_zero.mpr (fun hh => hbc (h0.trans (by rw [hh,map_zero])))

theorem irreducible : Irreducible H := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [e.degree];omega),?_⟩
  intro a b hab
  have hh := e.up
  rw [hab,map_mul] at hh
  rcases mul_eq_zero.mp hh with ha|hb
  · exact Or.inr (e.unit hab ha)
  · exact Or.inl (e.unit (hab.trans (mul_comm _ _)) hb)

private theorem lower {p : BP} (hp : p≠0) (h : H.natDegree ≤ p.natDegree) :
    let d := p.natDegree-H.natDegree
    let u := C H.leadingCoeff*p
    let v := C p.leadingCoeff*(X^d*H)
    u-v ≠ 0 → (u-v).natDegree < p.natDegree := by
  intro d u v hz
  have hn : H.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp e.nz
  have hn' : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp
  have hx : (X:BP)^d ≠ 0 := pow_ne_zero _ X_ne_zero
  have hu : u ≠ 0 := mul_ne_zero (mt C_eq_zero.mp hn) hp
  have hv : v ≠ 0 := mul_ne_zero (mt C_eq_zero.mp hn') (mul_ne_zero hx e.nz)
  have he : u.natDegree = p.natDegree := natDegree_C_mul hn
  have he' : v.natDegree = p.natDegree := by
    rw [show v=C p.leadingCoeff*(X^d*H) from rfl,natDegree_C_mul hn',
      natDegree_mul hx e.nz,natDegree_X_pow,Nat.sub_add_cancel h]
  have hm : u.degree=v.degree := by
    rw [degree_eq_natDegree hu,degree_eq_natDegree hv,he,he']
  have hl : u.leadingCoeff=v.leadingCoeff := by
    simp only [u,v,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,one_mul,mul_comm]
  exact lt_of_lt_of_eq (natDegree_lt_natDegree hz (degree_sub_lt_left hm hu hl)) he

theorem divides (p : BP) (hp : pair (col r) reducedJ p=0) : H∣p := by
  have aux (t : ℕ) (u : BP) (hu : u.natDegree<t) (hz : pair (col r) reducedJ u=0) : H∣u := by
    induction t generalizing u with
    | zero => omega
    | succ n ih =>
      by_cases h0 : u=0
      · rw [h0];exact dvd_zero _
      have hh : H.natDegree≤u.natDegree := by
        rw [e.degree]
        exact above h0 e.prime e.odd hz
      let d := u.natDegree-H.natDegree
      let a := C H.leadingCoeff*u
      let b := C u.leadingCoeff*(X^d*H)
      have he : H∣a-b := by
        by_cases h : a-b=0
        · rw [h];exact dvd_zero _
        apply ih
        · exact lt_of_lt_of_le (e.lower h0 hh h) (Nat.le_of_lt_succ hu)
        · simp only [a,b,map_sub,map_mul,hz,e.up,mul_zero,sub_zero]
      have h1 : H∣b := dvd_mul_of_dvd_right (dvd_mul_left H (X^d)) _
      have h2 : H∣a := by simpa only [sub_add_cancel] using dvd_add he h1
      refine (e.irreducible.prime.dvd_or_dvd h2).resolve_left ?_
      intro h3
      have hd := natDegree_le_of_dvd h3 (mt C_eq_zero.mp (mt leadingCoeff_eq_zero.mp e.nz))
      rw [natDegree_C,e.degree] at hd
      omega
  exact aux _ _ (Nat.lt_succ_self _) hp

theorem kernel (p : BP) : pair (col r) reducedJ p=0 ↔ H ∣ p := by
  refine ⟨e.divides p,?_⟩
  rintro ⟨u,rfl⟩
  rw [map_mul,e.up,zero_mul]

theorem specialize {B : Type} [CommRing B] (F : BP →+* B) (h : F H=0)
    {p : BP} (hp : pair (col r) reducedJ p=0) : F p=0 := by
  obtain ⟨u,he⟩ := e.divides p hp
  rw [he,map_mul,h,zero_mul]

end Equation
#print axioms Equation.irreducible
#print axioms Equation.kernel
#print axioms Equation.specialize
end DotsCurve.Center.Receiver.CM.QSeries.Spoke