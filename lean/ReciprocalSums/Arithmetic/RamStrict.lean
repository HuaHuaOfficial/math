import ReciprocalSums.Arithmetic.RamNegative
import ReciprocalSums.Arithmetic.RamMatch

/-!
# Tame characters unramified outside the split prime vanish at 2

No assumption on the value of a dyadic Frobenius is made. Parities fix
the primary representative up to sign, and the prime over 2 rules out
the negative sign.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain NumberField ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.Arithmetic.Scalar (Classes classMap unramified_pm classPush)
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [hr : Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x : 𝓞 K} {q : Γ K → ZMod 2} {z : Classes K}

def UnramifiedTame (f : 𝓞 K →+* ZMod r)
    (L : Type) [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v≠place f → v≠place (f.comp (bar (𝓞 K))) →
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal

theorem UnramifiedTame.away (h : UnramifiedTame f L) : UnramifiedAway f L := by
  intro v hv
  exact h v (fun he => hv (by simp [he])) (fun he => hv (by simp [he]))

theorem primary_rep (hd : d.Prime) (hd7 : 7<d) (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:𝓞 K)∣x-1) (hns : ¬IsSquare (f (bar (𝓞 K) x)))
    (hun : UnramifiedTame f L) (h2 : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hz : ∀ σ, bits (squareEquiv K z) (resGal (algebraMap K L) σ)=0) :
    ∃ (a : 𝓞 K) (ha : a≠0), (8:𝓞 K)∣a-1 ∧ z=elem K ha := by
  have hv (v : HeightOneSpectrum (𝓞 K)) (hP : v≠place f)
      (hQ : v≠place (f.comp (bar (𝓞 K)))) : V v z=1 := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (ReciprocalSums.Arithmetic.Scalar.Squares K) z
    exact prime_even v (hun v hP hQ) u (restrict_square _ u hz)
  obtain ⟨a,ha,ha8,hv'⟩ := primary_match (place_distinct hn hx hns) hx
    (bar_generator hx) hn hu (bar_primary hu) z hv
  have hh (v : HeightOneSpectrum (𝓞 K)) : V v (z/elem K ha)=1 := by
    rw [map_div,hv']
    exact div_eq_one.mpr rfl
  rcases unramified_pm hd (by omega) hδ hw hh with he|he
  · exact ⟨a,ha,ha8,div_eq_one.mp he⟩
  have ht : z=classMap K ((-1)*unitOf K ha) := by
    rw [map_mul];exact div_eq_iff_eq_mul.mp he
  rw [ht] at hz
  have hn' := restrict_square (algebraMap K L) ((-1)*unitOf K ha) hz
  rw [Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul] at hn'
  exact (no_negative h2 ha8 hn').elim

theorem ram_vanish (hd : d.Prime) (hd7 : 7<d) (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:𝓞 K)∣x-1) (hns : ¬IsSquare (f (bar (𝓞 K) x)))
    (hun : UnramifiedTame f L) (h2 : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hq : CharOn ⊤ q) (hL : ∀ σ, q (resGal (algebraMap K L) σ)=0)
    (F : K →+* ℚ_[2]) (σ : Γ ℚ_[2]) :
    q (resGal F σ)=0 := by
  obtain ⟨z,hz⟩ := bits_class hq
  obtain ⟨a,ha,ha8,he⟩ := primary_rep hd hd7 hδ hw hn hx hu hns hun h2
    (z:=z) (fun τ => (hz _).symm.trans (hL τ))
  have hh : classPush F z=1 := by
    rw [he,elem,ReciprocalSums.Arithmetic.Scalar.classPush_mk]
    apply (square_eq _ (1:ℚ_[2]ˣ)).mpr
    rw [Units.val_one,div_one]
    exact primary_square ha8 F
  rw [hz,bits_restrict]
  exact (bits_trivial _).mpr hh σ

end ReciprocalSums.TameSymbols
