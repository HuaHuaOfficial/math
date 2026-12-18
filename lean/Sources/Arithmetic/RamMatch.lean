import AstraTameClasses

/-!
# Matching two allowed parity coordinates by a primary integral element
-/
noncomputable section
namespace AstraTame
open Ideal IsDedekindDomain AstraScalar
open scoped Classical
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {P Q : HeightOneSpectrum A} {x y : A} {n : ℕ}

theorem elem_one (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    elem K (one_ne_zero : (1:A)≠0)=1 := by
  have h : unitOf K (one_ne_zero : (1:A)≠0)=1 := Units.ext (map_one (algebraMap A K))
  rw [elem,h,map_one]

theorem elem_mul (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hx : x≠0) (hy : y≠0) :
    elem K (mul_ne_zero hx hy)=elem K hx*elem K hy := by
  have h : unitOf K (mul_ne_zero hx hy)=unitOf K hx * unitOf K hy :=
    Units.ext (map_mul (algebraMap A K) x y)
  rw [elem,h,map_mul]

theorem primary_coordinate (hx : P.asIdeal^n=span {x}) (hn : Odd n)
    (hu : (8:A)∣x-1) (z : Classes K) :
    ∃ (a : A) (ha : a≠0), (8:A)∣a-1 ∧
      (∀ v : HeightOneSpectrum A, V v (elem K ha)=if v=P then V v z else 1) := by
  have hv := generator_val K hx hn
  have he : V P (elem K (generator_ne hx))≠1 := mt (hv P).mp (not_not.mpr rfl)
  rcases bit_other (b:=V P z) he with h|h
  · refine ⟨1,one_ne_zero,by simp,?_⟩
    intro v
    rw [elem_one,map_one]
    split
    · subst v;exact h.symm
    rfl
  refine ⟨x,generator_ne hx,hu,?_⟩
  intro v
  split
  · subst v;exact h.symm
  exact (hv v).mpr (by assumption)

theorem primary_match (hne : P≠Q)
    (hx : P.asIdeal^n=span {x}) (hy : Q.asIdeal^n=span {y}) (hn : Odd n)
    (hu : (8:A)∣x-1) (hv : (8:A)∣y-1) (z : Classes K)
    (hz : ∀ v : HeightOneSpectrum A, v≠P → v≠Q → V v z=1) :
    ∃ (a : A) (ha : a≠0), (8:A)∣a-1 ∧
      (∀ v : HeightOneSpectrum A, V v (elem K ha)=V v z) := by
  obtain ⟨a,ha,h₁,h₂⟩ := primary_coordinate hx hn hu z
  obtain ⟨b,hb,h₃,h₄⟩ := primary_coordinate hy hn hv z
  refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
  · rw [show a*b-1=(a-1)*b+(b-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h₁ b) h₃
  intro v
  rw [elem_mul K ha hb,map_mul,h₂,h₄]
  by_cases hp : v=P
  · subst v;simp [hne]
  by_cases hq : v=Q
  · subst v;simp [hne.symm]
  simp [hp,hq,hz v hp hq]

end AstraTame
#print axioms AstraTame.primary_coordinate
#print axioms AstraTame.primary_match
