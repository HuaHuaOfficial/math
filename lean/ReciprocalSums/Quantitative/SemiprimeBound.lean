import ReciprocalSums.Quantitative.WeightedCounts
import ReciprocalSums.Quantitative.ExcludedPrimes

/-! Upper bound on the original semiprime tail: all κ linear
weights and the true quadratic norm on one support, with a single
constant for all scales, all weight gates, and every ideal c. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Upper
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count
open ReciprocalSums.PrimesInNumberFields (scale theta_size)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 680000

variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
section Tail
variable {r : Fin κ → Plane} {d : Fin κ → ℕ} {v : Fin κ → ℤ → ℝ}
variable {g : Fin κ → ℤ → Prop} {X D P q Z z : ℕ}

theorem gap_to_minor_arc (hZ : 1 < Z) (hq : 8 ≤ q)
    (hp : (Z^(scaleExponent κ))^(q-2) < z^q) : Z^2 < z := by
  have h : 2*q ≤ scaleExponent κ*(q-2) := by
    have h' := Nat.mul_le_mul_right (q-2) (scaleExponent_ge κ)
    omega
  have hle : (Z^2)^q ≤ (Z^(scaleExponent κ))^(q-2) := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) h
  exact (Nat.pow_lt_pow_iff_left (by omega : q ≠ 0)).mp (hle.trans_lt hp)

theorem primeWeight_bound (hX : 1 < X) (hD : 2*D ≤ X)
    (hrows : RowControl e c S r (primeWeight d g X) v D X q P)
    (α : 𝓞 E) (hα : α ∈ S) :
    ‖rowProduct e r (primeWeight d g X) α‖ ≤ (2/Real.log X)^κ := by
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  rw [rowProduct,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin κ, 2/Real.log X := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      have hsz := (dot_size (r i) (coord e α)).trans
        (Nat.mul_le_mul ((Nat.mul_le_mul_left _ (hrows.heightRow i)).trans hD) (hrows.heightS _ hα))
      have hn : (rowEntries e r α i).toNat / d i ≤ X^2 := by
        rw [sq]
        apply (Nat.div_le_self _ _).trans
        unfold rowEntries
        omega
      obtain ⟨h0,h2⟩ := theta_size hX _ hn
      unfold primeWeight normalizedAtom scale
      split
      · rw [abs_of_nonneg (by positivity)]
        field_simp
        simpa only [mul_comm _ (2:ℝ)] using h2
      · rw [abs_zero]
        positivity
    _ = _ := by simp [div_pow]

end Tail
namespace NormPlane
variable {D : Frame κ} (N : NormPlane D.forms e)

theorem semiprime_cap (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    (hi : N.index ∣ D.modulus) :
    ∃ C₁ Z₀ : ℝ, 0 < C₁ ∧ 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      ∀ (c : Ideal (𝓞 E)) (S : Finset (𝓞 E)) (g : Fin κ → ℤ → Prop)
        (v : Fin κ → ℤ → ℝ) (D₀ q P : ℕ),
      2*D₀ ≤ Z^(scaleExponent κ) → 8 ≤ q → c ≠ 0 → Ideal.absNorm c = N.charge * G D none →
      (∀ α ∈ S, ∃ x y : ℤ, α = N.point x y ∧ InClass D x y ∧
        ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i)) →
      RowControl e c S N.rows (primeWeight (N.rowFactors D) g (Z^(scaleExponent κ))) v D₀ (Z^(scaleExponent κ)) q P →
        SemiprimeCap e S c N.rows (N.rowFactors D) g (Z^(scaleExponent κ)) q C₁ := by
  obtain ⟨G₁,W,hG,hW,hb⟩ := ReciprocalSums.Quantitative.Upper.original_upper e D.forms h.regular D.S
  have hst : 0 < scaleExponent κ := by have := (scaleExponent_ge κ); omega
  refine ⟨(2:ℝ)^κ*G₁*(scaleExponent κ:ℝ)^(κ+1),W,by positivity,hW,?_⟩
  intro Z hZ c S g v D₀ q P hD hq hc hnc hs hrows z hz hzx hpow
  have hZ' : 1 < Z := by exact_mod_cast (show (1:ℝ)<Z by linarith)
  have hX := hZ'.trans_le (Nat.le_self_pow hst.ne' _)
  have hlz : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ')
  have him := hb (Z^(scaleExponent κ)) Z (normCut e (Z^(scaleExponent κ))) z le_rfl hZ le_rfl
    (matrixPerm N.left N.right) S hrows.heightS c hc
    (rowProduct e N.rows (primeWeight (N.rowFactors D) g (Z^(scaleExponent κ)))) ((2/Real.log (Z^(scaleExponent κ):ℕ))^κ)
    (by positivity) (primeWeight_bound hX hD hrows) (by
      intro I hI α hα hhot he
      obtain ⟨x,y,rfl,hxy,hl⟩ := hs α hα
      exact N.avoids_small_primes (g:=g) (ρ:=scale (Z^(scaleExponent κ))) hE h hi hnc hxy
        (gap_to_minor_arc hZ' hq hpow) hl hhot hI he)
  refine him.trans (le_of_eq ?_)
  rw [Nat.cast_pow,Real.log_pow]
  exact row_peak_identity (κ:=κ) _ _ _ _ (by positivity) hlz

end NormPlane
end ReciprocalSums.CrossKai
