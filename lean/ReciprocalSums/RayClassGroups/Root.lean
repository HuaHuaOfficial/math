import ReciprocalSums.RayClassGroups.Ideal
import ReciprocalSums.QuadraticOrders.OrderGenerator

/-!
# Descent from an ideal norm relation with one exceptional place

The product of conjugates of an integral eigenvector supplies I.  Only
the extension identity for I is needed below, so the same argument
applies directly to products of independent eigenvectors.
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField IsDedekindDomain ReciprocalSums.QuadraticOrders
open scoped Classical
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]
    [Fintype (ClassGroup A)]
    {R : HeightOneSpectrum A} {k : ℕ} {I J : Ideal A} {x z : B}

theorem descend_weight (hi : I≠0) (h : I.map (algebraMap A B)=(span {x})^(2^k))
    (hun : ∀ v : HeightOneSpectrum A, v≠R → Algebra.IsUnramifiedIn B v.asIdeal)
    (hR : (2^k:ℕ)∣weight R I) :
    ∃ (y : A) (w : Bˣ), x ^ Fintype.card (ClassGroup A)=algebraMap A B y*w.val := by
  obtain ⟨U,hU⟩ := root_off_pair hi h hun hR
  have hu : U≠0 := by
    intro he
    rw [he,zero_pow (by positivity : (2:ℕ)^k≠0)] at hU
    exact hi hU
  obtain ⟨y,hy⟩ := power_generator hu
  rw [hU,Ideal.map_pow] at h
  have h' := ideal_pow_cancel (by positivity : (2:ℕ)^k≠0) h
  have hx : span {algebraMap A B y}=span {x ^ Fintype.card (ClassGroup A)} := by
    have e := congrArg (fun W : Ideal A => Ideal.map (algebraMap A B) W) hy
    rw [Ideal.map_pow,h',span_singleton_pow,Ideal.map_span,Set.image_singleton] at e
    exact e.symm
  obtain ⟨w,hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hx
  exact ⟨y,w,hw.symm⟩

theorem descend_two (hi : I≠0) (hj : J≠0)
    (hx : I.map (algebraMap A B)=(span {x})^(2^k))
    (hz : J.map (algebraMap A B)=(span {z})^(2^k))
    (hun : ∀ v : HeightOneSpectrum A, v≠R → Algebra.IsUnramifiedIn B v.asIdeal)
    {a b : ℕ} (hR : (2^k:ℕ)∣a*weight R I+b*weight R J) :
    ∃ (y : A) (w : Bˣ), (x^a*z^b) ^ Fintype.card (ClassGroup A)=algebraMap A B y*w.val := by
  have hI := pow_ne_zero a hi
  have hJ := pow_ne_zero b hj
  refine descend_weight (k:=k) (mul_ne_zero hI hJ) ?_ hun ?_
  · rw [Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,hx,hz,←span_singleton_mul_span_singleton,
      ←span_singleton_pow,←span_singleton_pow,mul_pow,pow_right_comm (span {x}),
      pow_right_comm (span {z})]
  rw [weight_mul R hI hJ,weight_pow,weight_pow]
  exact hR

end ReciprocalSums.RayClassGroups
