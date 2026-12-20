import ReciprocalSums.Arithmetic.CycloTower
import ReciprocalSums.Arithmetic.RamStrict

/-!
# Tame ramification is preserved on adjoining the comparison conductor
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField IsDedekindDomain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r n : ℕ} [hr : Fact r.Prime] {x : 𝓞 K} {f : 𝓞 K →+* ZMod r}

theorem only_places (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n)
    (v : HeightOneSpectrum (𝓞 K)) (hp : v≠place f)
    (hq : v≠place (f.comp (bar (𝓞 K)))) : (r:𝓞 K)∉v.asIdeal := by
  intro hv
  have hprod : x * bar (𝓞 K) x ∈ v.asIdeal := by
    rw [norm_bar,hN,Int.cast_pow,Int.cast_natCast]
    obtain ⟨k,rfl⟩ := hn
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ hv
  have aux {P : HeightOneSpectrum (𝓞 K)} {a : 𝓞 K}
      (ha : P.asIdeal^n=span {a}) (h : a∈v.asIdeal) : v=P := by
    have hd : v.asIdeal ∣ P.asIdeal :=
      v.prime.dvd_of_dvd_pow (n:=n) (by rw [ha,Ideal.dvd_span_singleton];exact h)
    exact HeightOneSpectrum.ext
      ((P.isPrime.isMaximal P.ne_bot).eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm
  rcases v.isPrime.mem_or_mem hprod with ha|ha
  · exact hp (aux hx ha)
  exact hq (aux (bar_generator hx) ha)

theorem cyclo_tame (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hun : UnramifiedTame f L) :
    UnramifiedTame f (CyclotomicField r L) := by
  intro v hp hq
  exact cyclo_tower v.ne_bot (only_places hn hx hN v hp hq) (hun v hp hq)

theorem cyclo_away (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hun : UnramifiedAway f L) :
    UnramifiedAway f (CyclotomicField r L) := by
  intro v hv
  have hp : v≠place f := fun he => hv (by simp [he])
  have hq : v≠place (f.comp (bar (𝓞 K))) := fun he => hv (by simp [he])
  exact cyclo_tower v.ne_bot (only_places hn hx hN v hp hq) (hun v hv)

end ReciprocalSums.TameSymbols
