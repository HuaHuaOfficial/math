import DotsScalarTame
import DotsTameNonzero
import DotsBoundedDescent

/-! CP163. Compare arithmetic height-one valuations in the bounded
ring over ℤ₂[ζ] to a measurement over larger constants. Extra
constants are allowed *after* specialization, via a nonzero free
extension of the coefficient ring. The logarithmic prefactor need
not be invertible for this direction of divisibility. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V]
    (h₂ : (2:V) ∈ maximalIdeal V) (ι : ℤ_[2] →+* V)

def arithmeticTo (n : ℕ) : ArithmeticFiber n →+* Fiber V n :=
  extendSeries (liftSpec (two_mem two_adic_irreducible) h₂ ι n)

theorem arithmetic_specialize (n : ℕ) (L : Sheet ℤ_[2]) :
    arithmeticTo h₂ ι n (sampleAt (two_mem two_adic_irreducible) n L) =
      sampleAt h₂ n (scalarSeries ι L) := by
  rw [arithmeticTo,sampleAt,sampleAt,extend_series_apply,liftSpec_tame]

omit [IsAdicComplete (maximalIdeal V) V] in
theorem scalar_nonvanishing {L : Sheet ℤ_[2]}
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0) :
    PowerSeries.map (residue V) (constantCoeff (scalarSeries ι L)) ≠ 0 := by
  intro h0
  apply hL
  apply PowerSeries.ext
  intro i
  rw [coeff_map,map_zero,residue_eq_zero_iff]
  intro h
  have he := congrArg (coeff i) h0
  rw [coeff_map,map_zero,scalarSeries,constant_map,coeff_map,residue_eq_zero_iff] at he
  exact he (h.map ι)

def AfterConstants {n : ℕ} (x b : Fiber V n) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : Nontrivial W)
    (_ : Algebra (RootRing V n) W) (_ : Module.Free (RootRing V n) W),
    ∃ ε : invertTwo (PowerSeries W),
      extendSeries (algebraMap (RootRing V n) W) b =
        ε * extendSeries (algebraMap (RootRing V n) W) x

def HorizontalD2 (L : Sheet ℤ_[2]) (B : Sheet V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, sampleAt h₂ n B ≠ 0 →
    ∃ D p₀ : ArithmeticFiber n, D2 (sampleAt (two_mem two_adic_irreducible) n L) D p₀ ∧
      AfterConstants (arithmeticTo h₂ ι n (D * p₀^2)) (sampleAt h₂ n B)

theorem horizontal_of_d2 {L : Sheet ℤ_[2]} {B : Sheet V}
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (hd : HorizontalD2 h₂ ι L B) : HorizontalDivisibility h₂ (scalarSeries ι L) B := by
  intro N
  obtain ⟨n,hn,h⟩ := hd N
  refine ⟨n,hn,?_⟩
  change sampleAt h₂ n (scalarSeries ι L) ∣ sampleAt h₂ n B
  by_cases hb : sampleAt h₂ n B = 0
  · rw [hb]
    exact dvd_zero _
  obtain ⟨D,p₀,hv,W,ww,wn,wa,wf,ε,he⟩ := h hb
  have hf := map_dvd (arithmeticTo h₂ ι n) (arithmetic_dvd hv (sample_ne two_adic_irreducible n hL))
  rw [arithmetic_specialize] at hf
  apply bounded_reflects_dvd (S:=W)
  change extendSeries (algebraMap (RootRing V n) W) (sampleAt h₂ n (scalarSeries ι L)) ∣
    extendSeries (algebraMap (RootRing V n) W) (sampleAt h₂ n B)
  rw [he]
  exact dvd_mul_of_dvd_right (map_dvd _ hf) _

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.arithmetic_specialize
#print axioms DotsCurve.Horizontal.scalar_nonvanishing
#print axioms DotsCurve.Horizontal.horizontal_of_d2