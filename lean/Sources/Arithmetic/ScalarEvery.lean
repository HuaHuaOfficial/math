import AstraScalarIso

/-!
# Scalar localization at either dyadic embedding

For any embedding into ℚ₂, the integral order lands in ℤ₂ by
Cayley-Hamilton. The reduction of ω determines which of the two
conjugate ideals supplies the odd-power generator.
-/
noncomputable section
namespace AstraScalar
open AstraQuadraticOrder
open scoped Classical
variable {A : Type*} [CommRing A] [Algebra.IsQuadraticExtension ℤ A]

theorem order_norm_le (φ : A →+* ℚ_[2]) (x : A) : ‖φ x‖≤1 := by
  by_contra! hh
  have h := congrArg φ (char_eq x)
  rw [map_pow,map_sub,map_mul,map_intCast,map_intCast,sub_eq_add_neg] at h
  have hv : ‖φ x‖^2≤‖φ x‖ := by
    rw [←norm_pow,h]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul,norm_neg]
    exact max_le (mul_le_of_le_one_left (_root_.norm_nonneg _) (Padic.norm_int_le_one _))
      ((Padic.norm_int_le_one _).trans hh.le)
  nlinarith

theorem order_factor (φ : A →+* ℚ_[2]) :
    ∃ g : A →+* ℤ_[2], ∀ x, φ x=(g x:ℚ_[2]) := by
  let g : A →+* ℤ_[2] := {
    toFun := fun x => ⟨φ x,order_norm_le φ x⟩
    map_zero' := PadicInt.ext (map_zero φ)
    map_one' := PadicInt.ext (map_one φ)
    map_mul' := fun x y => PadicInt.ext (map_mul φ x y)
    map_add' := fun x y => PadicInt.ext (map_add φ x y) }
  exact ⟨g,fun _ => rfl⟩

variable [IsDedekindDomain A] [CharZero A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {p : ℕ} {r ω : A}
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

theorem any_embedding (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p)
    (hr : r^2=-(p:A)) (hw : 2*ω=1+r) (f : K →+* ℚ_[2]) :
    Function.Bijective (localize A f) := by
  obtain ⟨g,hg⟩ := order_factor (f.comp (algebraMap A K))
  have hh := map_dvd g (omega_even (by omega : p%8=7) hr hw)
  rw [map_mul,map_ofNat] at hh
  have h2 : Prime (2:ℤ_[2]) := by simpa using (PadicInt.prime_p (p:=2))
  rcases h2.dvd_or_dvd hh with he|he
  · exact (bijective_at hp hm hp7 hr hw he f hg).2
  have hr' : (-r)^2=-(p:A) := by rw [neg_sq,hr]
  have hw' : 2*(1-ω)=1+ -r := by linear_combination -hw
  exact (bijective_at hp hm hp7 hr' hw' he f hg).2

end AstraScalar
#print axioms AstraScalar.order_factor
#print axioms AstraScalar.any_embedding
