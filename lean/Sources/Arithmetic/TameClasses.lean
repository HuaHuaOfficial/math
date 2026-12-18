import AstraTamePrime
import AstraTameSize

/-!
# A basis at the two tame places and its product

A power of each prime ideal is enough. An odd power preserves both
its valuation parity and its rational norm class.
-/
noncomputable section
namespace AstraTame
open Ideal IsDedekindDomain AstraScalar AstraSelmer
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {r n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r} {x : A}

theorem place_distinct (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hns : ¬IsSquare (f (bar A x))) : place f≠place (f.comp (bar A)) := by
  intro he
  have hm : x ∈ (place f).asIdeal := by
    change x ∈ RingHom.ker f
    rw [←Ideal.dvd_span_singleton,←hx]
    exact dvd_pow_self _ (by obtain ⟨k,hk⟩ := hn;omega)
  rw [he] at hm
  have hz : f (bar A x)=0 := hm
  exact hns (hz.symm ▸ IsSquare.zero)

omit [CharZero A] in
theorem bar_primary (hu : (8:A)∣x-1) : (8:A)∣bar A x-1 := by
  simpa only [map_ofNat,map_sub,map_one] using map_dvd (bar A) hu

omit [CharZero A] [Algebra.IsQuadraticExtension ℤ A] in
theorem strict_swap (P Q : HeightOneSpectrum A) (F : K →+* ℚ_[2]) :
    strict P Q F=strict Q P F := by
  unfold strict
  rw [Set.insert_comm]

theorem generator_pair (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (F : K →+* ℚ_[2]) :
    let P := place f
    let Q := place (f.comp (bar A))
    let a := elem K (generator_ne (P:=P) hx)
    let b := elem K (generator_ne (P:=Q) (bar_generator hx))
    a ∈ strict P Q F ∧ b ∈ strict P Q F ∧ V P a≠1 ∧ V Q a=1 ∧ V P b=1 ∧ V Q b≠1 := by
  intro P Q a b
  have he : P≠Q := place_distinct hn hx hns
  have ha := generator_val K (P:=P) hx hn
  have hb := generator_val K (P:=Q) (bar_generator hx) hn
  refine ⟨generator_strict (P:=P) (Q:=Q) hx hn hu F,?_,
    mt (ha P).mp (not_not.mpr rfl),(ha Q).mpr he.symm,
    (hb P).mpr he,mt (hb Q).mp (not_not.mpr rfl)⟩
  rw [strict_swap]
  exact generator_strict (P:=Q) (Q:=P) (bar_generator hx) hn (bar_primary hu) F

def rUnit (K : Type*) [Field K] [CharZero K] (r : ℕ) [h : Fact r.Prime] : Kˣ :=
  Units.mk0 (r:K) (Nat.cast_ne_zero.mpr h.out.ne_zero)

omit [CharZero A] in
theorem product_class (K : Type*) [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    (hx : x≠0) (hy : bar A x≠0) (hn : Odd n) (h : Algebra.norm ℤ x=(r:ℤ)^n) :
    elem K hx * elem K hy=classMap K (rUnit K r) := by
  have hu : unitOf K hx * unitOf K hy=(rUnit K r)^n := by
    apply Units.ext
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    change algebraMap A K x * algebraMap A K (bar A x) = (r:K)^n
    rw [←map_mul,norm_bar,h,Int.cast_pow,Int.cast_natCast,map_pow,map_natCast]
  obtain ⟨m,hm⟩ := hn
  have hm2 : classMap K ((rUnit K r)^2) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [elem,elem,←map_mul,hu,hm,pow_succ,pow_mul,map_mul,map_pow,hm2,one_pow]
  exact one_mul _

end AstraTame
#print axioms AstraTame.place_distinct
#print axioms AstraTame.generator_pair
#print axioms AstraTame.product_class
