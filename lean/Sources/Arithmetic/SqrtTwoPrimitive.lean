import AstraSqrtTwo
import Mathlib.Data.Nat.Squarefree

/-! Arithmetic data for the two norm representatives used in Jacobi
reciprocity. All reductions to common odd parts retain the denominators
and the positive determinant. -/
namespace G5.AstraSqrtTwo

structure Reduced (d q : ℕ) (a b c e : ℤ) (g B E T : ℕ) : Prop where
  gp : 0 < g
  Bp : 0 < B
  Ep : 0 < E
  Tp : 0 < T
  gcd : g = b.gcd e
  beq : b = (g:ℤ)*B
  eeq : e = (g:ℤ)*E
  Teq : (T:ℤ) = (B:ℤ)*c - a*E
  Tdvd : (T:ℤ) ∣ (B:ℤ)^2*q + (E:ℤ)^2*d
  BE : B.Coprime E
  aB : a.gcd B = 1
  cE : c.gcd E = 1
  BT : (B:ℤ).gcd T = 1
  ET : (E:ℤ).gcd T = 1
  dT : (d:ℤ).gcd T = 1
  qT : (q:ℤ).gcd T = 1
  db : ¬(d:ℤ) ∣ b
  qe : ¬(q:ℤ) ∣ e
  dg : ¬d ∣ g
  qg : ¬q ∣ g
  dB : ¬d ∣ B
  qE : ¬q ∣ E
  dnT : ¬d ∣ T
  qnT : ¬q ∣ T
  mod7 : q % 8 = 7 → Odd E ∧ Odd T ∧ (T:ℤ) ≡ -(E:ℤ) [ZMOD 4]

theorem primitive {a b : ℤ} (h : Squarefree (a^2 - 2*b^2).natAbs) :
    a.gcd b = 1 := by
  let g := a.gcd b
  have ha : (g:ℤ) ∣ a := Int.gcd_dvd_left a b
  have hb : (g:ℤ) ∣ b := Int.gcd_dvd_right a b
  have hd : (g:ℤ)*g ∣ a^2 - 2*b^2 := by
    rw [sq,sq]
    exact dvd_sub (mul_dvd_mul ha ha) (dvd_mul_of_dvd_right (mul_dvd_mul hb hb) _)
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hd'
  exact Nat.isUnit_iff.mp (h g hd')

theorem primitive_part {a b : ℤ} {B : ℕ}
    (hc : a.gcd b = 1) (hB : (B:ℤ) ∣ b) : a.gcd B = 1 := by
  have h : Nat.Coprime a.natAbs b.natAbs := hc
  have hd := Int.natAbs_dvd_natAbs.mpr hB
  rw [Int.gcd_def]
  exact h.of_dvd_right hd

theorem primitive_prime {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (a^2 - 2*b^2).natAbs = p) :
    a.gcd b = 1 ∧ ¬(p:ℤ) ∣ b := by
  have hc := primitive (a:=a) (b:=b) (by rw [h]; exact hp.prime.squarefree)
  refine ⟨hc,?_⟩
  intro hb
  have hN : (p:ℤ) ∣ a^2 - 2*b^2 := by
    simp only [← Int.natAbs_dvd_natAbs,h,Int.natAbs_natCast,dvd_refl]
  have hsq : (p:ℤ) ∣ a^2 := by
    have hb2 : (p:ℤ) ∣ b^2 := by rw [sq]; exact dvd_mul_of_dvd_left hb _
    have h₁ := dvd_add hN (dvd_mul_of_dvd_right hb2 (2:ℤ))
    simpa only [sub_add_cancel] using h₁
  have ha := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hsq
  have ha' := Int.natAbs_dvd_natAbs.mpr ha
  have hb' := Int.natAbs_dvd_natAbs.mpr hb
  have hd := Nat.dvd_gcd ha' hb'
  rw [Int.natAbs_natCast,← Int.gcd_def,hc] at hd
  exact hp.not_dvd_one hd

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.primitive
#check G5.AstraSqrtTwo.primitive_prime
#print axioms G5.AstraSqrtTwo.primitive
#print axioms G5.AstraSqrtTwo.primitive_part
#print axioms G5.AstraSqrtTwo.primitive_prime
