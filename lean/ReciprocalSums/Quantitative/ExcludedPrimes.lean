import ReciprocalSums.Quantitative.SemiprimeSieve
import ReciprocalSums.Quantitative.Normalization
import ReciprocalSums.NumberFields.Peak

/-! Local non-vanishing on the true semiprime fibre.  The two factors
of the moving ideal are controlled by their norms, and each new linear
prime is read in the very same residue class. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Upper
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count
open G5.RootSignedBox (red)
open G5.RootActualFibre (eligible)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)} {D : Frame κ}
variable {x y : ℤ} {p M z Z : ℕ} {c I : Ideal (𝓞 E)}
variable {g : Fin κ → ℤ → Prop} {ρ : ℝ}

theorem small_prime_fresh (h : Admissible D) (hp : p.Prime) (ho : p ∉ D.S)
    (i : Slot κ) : ¬ p ∣ G D i := by
  apply hp.coprime_iff_not_dvd.mp
  unfold ReciprocalSums.CrossPrime.G
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact ((Nat.coprime_primes hp ((h.support q).mp hq).1).mpr
    (fun he => ho (he.symm ▸ hq))).pow_right _

namespace NormPlane

variable (N : NormPlane D.forms e)

theorem excluded_divisor (hi : ¬ p ∣ N.index)
    (hb : bad D.forms (matrixPerm N.left N.right) p (coord e (N.point x y))) :
    ∃ j : Slot κ, (p:ℤ) ∣ V D.forms x y j := by
  obtain ⟨hp,j,hj⟩ := hb
  let _ : Fact p.Prime := ⟨hp⟩
  have hi' : ¬ (p:ℤ) ∣ (N.index:ℤ) := fun h => hi (Int.natCast_dvd_natCast.mp h)
  have hd : ¬ (p:ℤ) ∣ det N.left N.right := by rw [N.det_dual];exact hi'
  have hz : ((N.index:ℤ):ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hi'
  have hmat : matrixPerm N.left N.right ⟨p,hp⟩ (red p (coord e (N.point x y))) =
      red p ((N.index:ℤ)*x,(N.index:ℤ)*y) := by
    exact (matrixPerm_red N.left N.right ⟨p,hp⟩ hd _).trans (by rw [N.x_read,N.y_read])
  rw [hmat] at hj
  refine ⟨j,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rcases j with _|j
  · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    rw [mul_zero]
    simp only [red,V,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_id] at hj ⊢
    linear_combination hj
  · apply mul_left_cancel₀ hz
    rw [mul_zero]
    simp only [red,V,Int.cast_mul,Int.cast_add,Int.cast_id] at hj ⊢
    linear_combination hj

theorem avoids_small_primes (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    (hi : N.index ∣ D.modulus) (hc : Ideal.absNorm c = N.charge * G D none)
    (hx : InClass D x y) (hz : Z^2 < z)
    (hlarge : ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i))
    (hhot : rowProduct e N.rows (normalizedAtom (N.rowFactors D) g ρ theta) (N.point x y) ≠ 0)
    (hi' : I ∈ smaller (𝓞 E) M z) (he : eligible c I (N.point x y))
    (p : ℕ) (hp : p ∈ primeSet e D.forms D.S Z) :
    ¬bad D.forms (matrixPerm N.left N.right) p (coord e (N.point x y)) := by
  obtain ⟨hpr,hpZ,ho⟩ := mem_primeSet hp
  have hidx : ¬p ∣ N.index := fun hd => ho ((h.support _).mpr ⟨hpr,hd.trans hi⟩)
  intro hb
  obtain ⟨j,hj⟩ := N.excluded_divisor hidx hb
  have hv := Int.natCast_dvd.mp hj
  rcases j with _|i
  · obtain ⟨hI,hiZ,-⟩ := mem_window.mp hi'
    obtain ⟨J,hJ,hij,hgen⟩ := he
    have hpi := (Nat.pow_le_pow_left hpZ 2).trans_lt (hz.trans_le hiZ)
    have hn := N.ideal_norm x y
    rw [hgen,map_mul,hc,mul_assoc] at hn
    have hval := Nat.eq_of_mul_eq_mul_left N.pos hn.symm
    rw [hval,map_mul] at hv
    exact ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp hv).resolve_left (small_prime_fresh h hpr ho none))).elim
      (ReciprocalSums.PrimesInNumberFields.fresh_norm hE hI hpr hpi) (ReciprocalSums.PrimesInNumberFields.fresh_norm hE hJ hpr (hpi.trans_le hij)))
  · obtain ⟨q,hq,hqZ,hv'⟩ := N.prime_rows h hx hlarge hhot i
    rw [hv',Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hv
    have hdiv := (hpr.dvd_mul.mp hv).resolve_left (small_prime_fresh h hpr ho (some i))
    exact (hpZ.trans_lt hqZ).ne (((Nat.dvd_prime hq).mp hdiv).resolve_left hpr.ne_one)

end NormPlane
end ReciprocalSums.CrossKai
