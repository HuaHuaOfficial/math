import ReciprocalSums.Sieve.RootSemiEuler
import ReciprocalSums.Arithmetic.Degrees

/-! The actual quadratic number field and the elementary inert-prime obstruction. -/
noncomputable section
namespace G5.RootQuadratic
open NumberField Ideal
open scoped Classical

theorem not_square_between {d a : ℤ} (ha : 0 ≤ a)
    (hlo : a^2 < d) (hhi : d < (a+1)^2) : ¬ IsSquare d := by
  intro hd
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq d).mp hd
  have hab : 0 ≤ |z| := abs_nonneg z
  have he : d = |z|^2 := by simpa only [sq_abs] using hz
  have hl : a < |z| := by nlinarith
  have hh : |z| < a+1 := by nlinarith
  omega

theorem discriminant_nonsquare (N : ℕ) (hN : 3 ≤ N) :
    ¬ IsSquare (ReciprocalSums.Arithmetic.Local.discZ (4*(N+5) : ℤ)) := by
  by_cases hn : 8 ≤ N
  · apply not_square_between (a := (4*(N+5):ℤ)-18)
    · omega
    · unfold ReciprocalSums.Arithmetic.Local.discZ
      have hn' : (8:ℤ) ≤ N := by exact_mod_cast hn
      nlinarith
    · unfold ReciprocalSums.Arithmetic.Local.discZ
      ring_nf
      omega
  · have hn' : N ≤ 7 := by omega
    interval_cases N
    · exact not_square_between (a := 12) (by norm_num) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ]) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ])
    · exact not_square_between (a := 17) (by norm_num) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ]) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ])
    · exact not_square_between (a := 21) (by norm_num) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ]) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ])
    · exact not_square_between (a := 25) (by norm_num) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ]) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ])
    · exact not_square_between (a := 29) (by norm_num) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ]) (by norm_num [ReciprocalSums.Arithmetic.Local.discZ])

abbrev QField (D : ℤ) := QuadraticAlgebra ℚ (D:ℚ) 0

variable (D : ℤ) [Fact (¬ IsSquare (D:ℚ))]

instance : NumberField (QField D) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem degree : Module.finrank ℚ (QField D) = 2 := QuadraticAlgebra.finrank_eq_two _ _

def root : 𝓞 (QField D) :=
  ⟨QuadraticAlgebra.omega, QuadraticAlgebra.isIntegral_omega ⟨D, rfl⟩ ⟨0, by simp⟩⟩

theorem root_sq : root D ^ 2 = (D : 𝓞 (QField D)) := by
  apply Subtype.ext
  change (QuadraticAlgebra.omega : QField D)^2 = (D : QField D)
  simpa using (QuadraticAlgebra.omega_pow_two_eq_add (R := ℚ) (a := (D:ℚ)) (b := 0))

theorem norm_prime_square (P : Ideal (𝓞 (QField D))) (hP : Prime P)
    {p : ℕ} (hp : p.Prime) (hn : Ideal.absNorm P = p) : IsSquare (D : ZMod p) := by
  let _ : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  let _ : NeZero P := ⟨hP.ne_zero⟩
  let _ : Fintype ((𝓞 (QField D)) ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card ((𝓞 (QField D)) ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hP.ne_zero]
    exact hn
  let e := (ZMod.ringEquivOfPrime ((𝓞 (QField D)) ⧸ P) hp hc).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk P)
  have h := congrArg f (root_sq D)
  simp only [map_pow,map_intCast] at h
  exact (isSquare_iff_exists_sq _).mpr ⟨f (root D),h.symm⟩

end G5.RootQuadratic
