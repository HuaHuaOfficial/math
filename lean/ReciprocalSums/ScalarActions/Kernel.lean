import ReciprocalSums.ScalarActions.Valuation
import ReciprocalSums.ScalarActions.Square
import ReciprocalSums.QuadraticOrders.OrderClass

/-!
# The unramified scalar squareclasses of the quadratic field

Integral representatives and normalized ideal factors connect Mathlib's
Selmer group to the odd class-number calculation.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open Ideal IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid
open scoped Classical
open ReciprocalSums.QuadraticOrders
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {p : ℕ} {r ω : A}

theorem signed_square (hp : p.Prime) (hp4 : 4<p) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {a : A} (ha : a≠0) (h : ∀ v : HeightOneSpectrum A,
        (2:ℕ) ∣ (normalizedFactors (span {a})).count v.asIdeal) :
    ∃ b : A, b≠0 ∧ (a=b^2 ∨ a= -(b^2)) := by
  have hi : span {a}≠0 := mt span_singleton_eq_bot.mp ha
  obtain ⟨J,hJ⟩ := ideal_square hi h
  have hj : J≠0 := by intro hz;apply hi;rw [hJ,hz,zero_pow (by decide : 2≠0)]
  have hjs : (J^2).IsPrincipal := (Submodule.isPrincipal_iff _).mpr ⟨a,hJ.symm⟩
  obtain ⟨b,hb⟩ := (Submodule.isPrincipal_iff _).mp (square_principal hp hr hw hj hjs)
  change J=span {b} at hb
  have hb0 : b≠0 := fun hz => hj (hb.trans (span_singleton_eq_bot.mpr hz))
  rw [hb,span_singleton_pow] at hJ
  obtain ⟨u,hu⟩ := span_singleton_eq_span_singleton.mp hJ.symm
  refine ⟨b,hb0,?_⟩
  rcases units_pm hp hp4 hr u.isUnit with he|he
  · left
    simpa only [he,mul_one] using hu.symm
  right
  simpa only [he,mul_neg_one] using hu.symm

theorem unramified_pm (hp : p.Prime) (hp4 : 4<p) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {x : Classes K} (h : ∀ v : HeightOneSpectrum A, v.valuationOfNeZeroMod 2 x=1) :
    x=1 ∨ x=classMap K (-1) := by
  obtain ⟨u,a,ha,hu,rfl⟩ := integral_representative A x
  obtain ⟨b,hb,he⟩ := signed_square hp hp4 hr hw ha
    (fun v => (val_even v ha hu).mp (h v))
  let w := Units.mk0 (algebraMap A K b) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)
  have hw2 : classMap K (w^2)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩
  rcases he with he|he
  · have he' : u=w^2 := by
      apply Units.ext
      rw [hu,he,map_pow,Units.val_pow_eq_pow_val]
      rfl
    exact Or.inl (he'.symm ▸ hw2)
  have he' : u=(-1)*w^2 := by
    apply Units.ext
    rw [hu,he,map_neg,map_pow,Units.val_mul,Units.val_pow_eq_pow_val]
    simp [w]
  right
  rw [he',map_mul,hw2]
  exact mul_one (classMap K (-1) : Classes K)

abbrev supported (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (S : Set (HeightOneSpectrum A)) := selmerGroup (K:=K) (S:=S) (n:=2)
abbrev valuationMap (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (S : Set (HeightOneSpectrum A)) := selmerGroup.valuation (K:=K) (S:=S) (n:=2)

theorem small_kernel (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (S : Set (HeightOneSpectrum A)) (hp : p.Prime) (hp4 : 4<p)
    (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    Finite (valuationMap K S).ker ∧ Nat.card (valuationMap K S).ker ≤ 2 := by
  let H := (valuationMap K S).ker
  have hh (x : H) : x.val.val=1 ∨ x.val.val=classMap K (-1) := by
    apply unramified_pm hp hp4 hr hw
    intro v
    by_cases hv : v ∈ S
    · have he : valuationMap K S x.val=1 := x.property
      exact congrFun he ⟨v,hv⟩
    exact x.val.property v hv
  let f : H → Bool := fun x => decide (x.val.val=1)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    by_cases hx : x.val.val=1
    · have hy : y.val.val=1 := of_decide_eq_true (he.symm.trans (decide_eq_true hx))
      exact hx.trans hy.symm
    have hy : y.val.val≠1 := fun h => hx (of_decide_eq_true (he.trans (decide_eq_true h)))
    exact ((hh x).resolve_left hx).trans ((hh y).resolve_left hy).symm
  exact ⟨Finite.of_injective f hi,
    (Nat.card_le_card_of_injective f hi).trans_eq (show Nat.card Bool=2 by simp)⟩

end ReciprocalSums.Arithmetic.Scalar
