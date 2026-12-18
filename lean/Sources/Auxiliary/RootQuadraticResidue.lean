import RootQuadraticReciprocity
import AstraSqrtTwoPrimitive

set_option autoImplicit false
noncomputable section
namespace G5.RootQR
open scoped NumberTheorySymbols
open AstraSqrtTwo

theorem square_div_iff {F : Type*} [Field F] {x y : F} (hy : y≠0) :
    IsSquare (x/y) ↔ IsSquare (x*y) := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r*y,?_⟩
    have hx : x=(r*r)*y := (div_eq_iff hy).mp hr
    rw [hx]; ring
  · rintro ⟨r,hr⟩
    refine ⟨r/y,?_⟩
    calc
      x/y = (x*y)/(y*y) := by field_simp
      _ = (r*r)/(y*y) := by rw [hr]
      _ = (r/y)*(r/y) := by ring

theorem square_iff_of_symbols {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b : ℤ}
    (h : J(a | p)=J(b | q)) : IsSquare (a:ZMod p) ↔ IsSquare (b:ZMod q) := by
  apply not_iff_not.mp
  rw [←ZMod.nonsquare_iff_jacobiSym_eq_neg_one,←ZMod.nonsquare_iff_jacobiSym_eq_neg_one,h]

variable {d q g B E T : ℕ} {a b c e : ℤ}

theorem reduced_symbols (R : Reduced d q a b c e g B E T)
    (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (ha : a^2-2*b^2= -(d:ℤ)) (hc : c^2-2*e^2=(q:ℤ)) :
    J(-(T:ℤ)*E | q)=J((T:ℤ)*B | d) := by
  have hBa : (B:ℤ) ∣ (d:ℤ)+a^2 := by
    refine ⟨2*(g:ℤ)^2*B,?_⟩
    rw [R.beq] at ha
    linear_combination ha
  have hEc : (E:ℤ) ∣ (q:ℤ)-c^2 := by
    refine ⟨-2*(g:ℤ)^2*E,?_⟩
    rw [R.eeq] at hc
    linear_combination -hc
  have hpar : q%8=7 → Odd E ∧ Odd T ∧ (T+E)%4=0 := by
    intro hq
    obtain ⟨he,ht,hh⟩ := R.mod7 hq
    refine ⟨he,ht,?_⟩
    change (T:ℤ)%4 = (-(E:ℤ))%4 at hh
    have hx : (((T+E:ℕ):ℤ)%4)=0 := by push_cast; omega
    exact_mod_cast hx
  exact symbols_equal hd hq R.Bp.ne' R.Ep.ne' R.Tp.ne' hBa hEc R.aB R.cE R.Tdvd R.BT R.ET R.dT hpar

theorem reduced_values (R : Reduced d q a b c e g B E T)
    [Fact d.Prime] [Fact q.Prime] :
    (a:ZMod q)-(b:ZMod q)*c/e = -(T:ZMod q)/E ∧
    (c:ZMod d)-(e:ZMod d)*a/b = (T:ZMod d)/B := by
  have hgq : (g:ZMod q)≠0 := fun h => R.qg ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hgd : (g:ZMod d)≠0 := fun h => R.dg ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hEq : (E:ZMod q)≠0 := fun h => R.qE ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hBd : (B:ZMod d)≠0 := fun h => R.dB ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hbq : (b:ZMod q)=(g:ZMod q)*B := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod q)) R.beq
  have heq : (e:ZMod q)=(g:ZMod q)*E := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod q)) R.eeq
  have hbd : (b:ZMod d)=(g:ZMod d)*B := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod d)) R.beq
  have hed : (e:ZMod d)=(g:ZMod d)*E := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod d)) R.eeq
  have htq : (T:ZMod q)=(B:ZMod q)*c-a*E := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod q)) R.Teq
  have htd : (T:ZMod d)=(B:ZMod d)*c-a*E := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ => (x:ZMod d)) R.Teq
  constructor
  · rw [hbq,heq,htq]
    field_simp [hgq,hEq]
    ring
  · rw [hbd,hed,htd]
    field_simp [hgd,hBd]

theorem reduced_square (R : Reduced d q a b c e g B E T)
    [Fact d.Prime] [Fact q.Prime]
    (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (ha : a^2-2*b^2= -(d:ℤ)) (hc : c^2-2*e^2=(q:ℤ)) :
    IsSquare ((a:ZMod q)-(b:ZMod q)*c/e) ↔
    IsSquare ((c:ZMod d)-(e:ZMod d)*a/b) := by
  obtain ⟨hl,hr⟩ := reduced_values R
  have hEq : (E:ZMod q)≠0 := fun h => R.qE ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hBd : (B:ZMod d)≠0 := fun h => R.dB ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [hl,hr,square_div_iff hEq,square_div_iff hBd]
  simpa only [Int.cast_mul,Int.cast_neg,Int.cast_natCast] using
    square_iff_of_symbols (reduced_symbols R hd hq ha hc)

end G5.RootQR
#print axioms G5.RootQR.reduced_symbols
#print axioms G5.RootQR.reduced_square
