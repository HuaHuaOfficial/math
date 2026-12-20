import ReciprocalSums.Diophantine.WeightLimit

/-! Two-way integral comparison at every horizontal
specialization of the same weighted limiting vectors. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.TateModule Evaluation Horizontal Matrix Filter
open scoped Classical PowerSeries.WithPiTopology

variable {G R S I : Type*} [AddCommGroup G] [CommRing R] [CommRing S]
    {U : Axes G} {a : I → ℕ} {u : Ultrafilter I}

def Factors (x y : V R) : Prop := ∃ A : M R, A *ᵥ x=y

theorem Factors.shift {x y : V R} (h : Factors x y) (C D : M R) (hd : D*C=1) :
    Factors (C *ᵥ x) y := by
  obtain ⟨A,rfl⟩ := h
  exact ⟨A*D,by rw [←mulVec_mulVec,mulVec_mulVec x,hd,one_mulVec]⟩

theorem Factors.scale {x y : V R} (h : Factors x y) (t : R) :
    Factors x (t • y) := by
  obtain ⟨A,rfl⟩ := h
  exact ⟨t • A,smul_mulVec ..⟩

theorem Factors.of_equation (π : R →+* S) {c : R} (hc : IsUnit (π c))
    {x y : V R} {A : M R} (h : A *ᵥ x=c • y) :
    Factors (fun i => π (x i)) (fun i => π (y i)) := by
  obtain ⟨t,ht⟩ := hc
  refine ⟨(↑(t⁻¹):S) • A.map π,?_⟩
  rw [smul_mulVec]
  ext i
  have hm : (A.map π *ᵥ fun j => π (x j)) i=π ((A *ᵥ x) i) := by
    simp [mulVec,dotProduct,Fin.sum_univ_two]
  rw [Pi.smul_apply,smul_eq_mul,hm,h,Pi.smul_apply,smul_eq_mul,map_mul,←ht,
    ←mul_assoc,Units.inv_mul,one_mul]

attribute [local instance] compact_sheet

def readout (u : Ultrafilter I) (π : IntegralSheet →+* S) {J : I → Type*}
    (t : ∀ i, Finset (J i)) (d : ∀ i, J i → IntegralSheet)
    (v : ∀ i, J i → V ℤ) : V S :=
  fun r => π (limVec u (fun i => weight (t i) (d i) (v i)) r)

theorem Reads.factors (ha : Tendsto a (u:Filter I) atTop) {J : I → Type*}
    (t : ∀ i, Finset (J i)) (d : ∀ i, J i → IntegralSheet)
    (v w : ∀ i, J i → V ℤ)
    (h : ∀ i, ∃ A B : M ℤ, ∀ j∈t i, Reads U (a i) A B (v i j) (w i j))
    (π : IntegralSheet →+* S) (h₂ : IsUnit (2:S)) :
    Factors (readout u π t d v) (readout u π t d w) ∧
    Factors (readout u π t d w) (readout u π t d v) := by
  choose A B hAB using h
  have hw := fun i => Reads.weighted (t i) (d i) (v i) (w i) (hAB i)
  refine ⟨Factors.of_equation π ?_ (Approx.limit two_small ha (fun i => (hw i).1)),
    Factors.of_equation π ?_ (Approx.limit two_small ha (fun i => (hw i).2))⟩
  · simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using h₂
  · rw [map_natCast,show ((8:ℕ):S)=(2:S)^3 by norm_num]
    exact h₂.pow 3

end ReciprocalSums.EllipticCurves.Inert
