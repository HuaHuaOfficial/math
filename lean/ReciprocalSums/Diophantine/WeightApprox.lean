import ReciprocalSums.Diophantine.InertMatrices

/-! Arbitrary simultaneous finite sums with coefficients in
a ring. The same two matrices are used on every summand and there
is no division by an index or by the number of translates. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.TateModule Matrix Evaluation
open scoped Classical

variable {G : Type*} [AddCommGroup G] {U : Axes G} {a : ℕ}
    {J R : Type*} [CommRing R] {A B : M ℤ} {v w : V ℤ} {c : ℕ}

def weight (t : Finset J) (d : J → R) (x : J → V ℤ) : V R :=
  fun i => ∑ j ∈ t, d j * (x j i : R)

def Approx (a c : ℕ) (A : M R) (x y : V R) : Prop :=
  ∀ i, (2:R)^a ∣ (A *ᵥ x) i-(c:R)*y i

theorem point_dvd (h : ipoint U a (A *ᵥ v)=c • ipoint U a w) :
    Approx a c A v w := by
  rw [←Nat.cast_smul_eq_nsmul ℤ,←ipoint_zsmul] at h
  obtain ⟨h₀,h₁⟩ := (coordinates_iff U a).mp h
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

theorem Approx.cast (R : Type*) [CommRing R] (h : Approx a c A v w) :
    Approx a c (A.map (Int.castRingHom R))
      (fun i => (v i:R)) (fun i => (w i:R)) := by
  intro i
  have he := map_dvd (Int.castRingHom R) (h i)
  simpa [mulVec,dotProduct,Fin.sum_univ_two] using he

theorem Approx.weighted (t : Finset J) (d : J → R) (v w : J → V ℤ)
    (h : ∀ j∈t, Approx a c A (v j) (w j)) :
    Approx a c (A.map (Int.castRingHom R)) (weight t d v) (weight t d w) := by
  intro i
  let M' := A.map (Int.castRingHom R)
  let u (j : J) : V R := fun r => (v j r:R)
  have he : (M' *ᵥ weight t d v) i - (c:R)*weight t d w i =
      ∑ j ∈ t, d j * ((M' *ᵥ u j) i - (c:R)*(w j i:R)) := by
    simp only [weight,mulVec,dotProduct,Fin.sum_univ_two,Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_sub_distrib,u]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show A.map (Int.castRingHom R)=M' from rfl,he]
  exact Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ((h j hj).cast R i) _

theorem Reads.weighted (t : Finset J) (d : J → R) (v w : J → V ℤ)
    (h : ∀ j∈t, Reads U a A B (v j) (w j)) :
    Approx a 2 (A.map (Int.castRingHom R)) (weight t d v) (weight t d w) ∧
    Approx a 8 (B.map (Int.castRingHom R)) (weight t d w) (weight t d v) :=
  ⟨Approx.weighted t d _ _ fun j hj => point_dvd (h j hj).1,
    Approx.weighted t d _ _ fun j hj => point_dvd (h j hj).2⟩

end ReciprocalSums.EllipticCurves.Inert
