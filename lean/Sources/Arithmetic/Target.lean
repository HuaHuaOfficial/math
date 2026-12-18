import AstraReparam
import AstraLatticeBox

/-! Exact weighted reindexing, including all generators and every boundary
condition. The target can be any finite set in a prescribed coordinate box. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

def targetWeight (S : Finset R) (F : R → ℂ) (c n : Ideal R) :=
  ∑ x ∈ S.filter (fun x => gen x = c*n), F x

variable [CharZero R] [Ring.HasFiniteQuotients R] (e : ZBasis R)

def liftPoint (d a : Ideal R) (x : R) :=
  coord e (up (Ideal.absNorm d:R) (little e a) x)

def decode (d a : Ideal R) (p : Plane) :=
  down (Ideal.absNorm d:R) (little e a) (elem e p)

variable {j X : ℕ} {a b c d : Ideal R}

theorem decode_spec (ha : a ≠ 0) (hd : companion e a = d) {p : Plane}
    (hp : rhs d c b (elem e p)) :
    little e a * elem e p = (Ideal.absNorm d:R) * decode e d a p ∧
    gen (decode e d a p) = c*(a*b) ∧ liftPoint e d a (decode e d a p) = p := by
  have he := companion_eq e ha
  have hn := companion_ne e ha
  rw [hd] at he hn
  obtain ⟨h1,h2,h3⟩ := drop_target hn (little_spec e a ha).1 he hp
  refine ⟨h1,?_,?_⟩
  · rw [← mul_assoc]
    exact h2
  · rw [liftPoint,decode,h3,coord_elem]

variable [Module.Finite ℤ R] [Module.Free ℤ R]

theorem Shell.lift_spec (h : Shell j a) (hd : companion e a = d) {x : R}
    (hX : height (coord e x) ≤ X) (hx : gen x = c*(a*b)) :
    liftPoint e d a x ∈ vBox e j X ∧ rhs d c b (elem e (liftPoint e d a x)) ∧
      decode e d a (liftPoint e d a x) = x := by
  subst d
  rw [← mul_assoc] at hx
  obtain ⟨h1,h2,h3⟩ := lift_target h.ne (companion_ne e h.ne)
    (little_spec e a h.ne).1 (companion_eq e h.ne) hx
  unfold decode liftPoint
  rw [elem_coord]
  exact ⟨h.vbox e hX h1,h2,h3⟩

theorem Shell.reindex (h : Shell j a) (hd : companion e a = d)
    (S : Finset R) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (F : R → ℂ) (c b : Ideal R) :
    targetWeight S F c (a*b) =
      ∑ p ∈ (vBox e j X).filter (fun p => rhs d c b (elem e p) ∧ decode e d a p ∈ S),
        F (decode e d a p) := by
  let T := S.filter (fun x => gen x = c*(a*b))
  let V := (vBox e j X).filter (fun p => rhs d c b (elem e p) ∧ decode e d a p ∈ S)
  have hl (x) (hx : x ∈ T) :=
    h.lift_spec e hd (hS x (mem_filter.mp hx).1) (mem_filter.mp hx).2
  have hr (p) (hp : p ∈ V) := decode_spec e h.ne hd (mem_filter.mp hp).2.1
  apply sum_bij (fun x _ => liftPoint e d a x)
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := hl x hx
    exact mem_filter.mpr ⟨h1,h2,by rw [h3]; exact (mem_filter.mp hx).1⟩
  · intro x hx y hy he
    calc
      x = decode e d a (liftPoint e d a x) := (hl x hx).2.2.symm
      _ = decode e d a (liftPoint e d a y) := congrArg _ he
      _ = y := (hl y hy).2.2
  · intro p hp
    exact ⟨decode e d a p,mem_filter.mpr ⟨(mem_filter.mp hp).2.2,(hr p hp).2.1⟩,
      (hr p hp).2.2⟩
  · intro x hx
    exact congrArg F (hl x hx).2.2.symm

end AstraMean.Lattice
#check AstraMean.Lattice.Shell.reindex
#print AstraMean.Lattice.targetWeight
#print axioms AstraMean.Lattice.decode_spec
#print axioms AstraMean.Lattice.Shell.reindex
