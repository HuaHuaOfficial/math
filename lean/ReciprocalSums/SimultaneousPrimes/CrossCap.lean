import ReciprocalSums.SimultaneousPrimes.CrossKeep

/-! Upper bound on the original semiprime tail: all six linear
weights and the true quadratic norm on one support, with a single
constant for all scales, all weight gates, and every ideal c. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.CrossPeak
noncomputable section
namespace ReciprocalSums.CrossKai
open ReciprocalSums.Transference ReciprocalSums.Count
open ReciprocalSums.PrimesInNumberFields (scale theta_size)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 680000

variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
section Tail
variable {r : Fin 6 → Plane} {d : Fin 6 → ℕ} {v : Fin 6 → ℤ → ℝ}
variable {g : Fin 6 → ℤ → Prop} {X D P q Z z : ℕ}

theorem gap_to_minor (hZ : 1 < Z) (hq : 8 ≤ q)
    (hp : (Z^stretch)^(q-2) < z^q) : Z^2 < z := by
  have h : 2*q ≤ stretch*(q-2) := by
    have h' := Nat.mul_le_mul_right (q-2) stretch_ge
    omega
  have hle : (Z^2)^q ≤ (Z^stretch)^(q-2) := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) h
  exact (Nat.pow_lt_pow_iff_left (by omega : q ≠ 0)).mp (hle.trans_lt hp)

theorem fine_size (hX : 1 < X) (hD : 2*D ≤ X)
    (hsix : SixControl e c S r (fine d g X) v D X q P)
    (α : 𝓞 E) (hα : α ∈ S) :
    ‖block e r (fine d g X) α‖ ≤ (2/Real.log X)^6 := by
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  rw [block,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin 6, 2/Real.log X := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      have hsz := (dot_size (r i) (coord e α)).trans
        (Nat.mul_le_mul ((Nat.mul_le_mul_left _ (hsix.heightRow i)).trans hD) (hsix.heightS _ hα))
      have hn : (entries e r α i).toNat / d i ≤ X^2 := by
        rw [sq]
        apply (Nat.div_le_self _ _).trans
        unfold entries
        omega
      obtain ⟨h0,h2⟩ := theta_size hX _ hn
      unfold fine atom scale
      split
      · rw [abs_of_nonneg (by positivity)]
        field_simp
        simpa only [mul_comm _ (2:ℝ)] using h2
      · rw [abs_zero]
        positivity
    _ = _ := by simp [div_pow]

theorem peak_identity (C x w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
    C * (2/(w*z))^6 * x^2 / z^7 =
    (64*C*w^7) * x^2 / (w*z)^13 := by
  field_simp
  ring

end Tail
namespace NormPlane
variable {D : Frame 6} (N : NormPlane D.forms e)

theorem actual_cap (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    (hi : N.index ∣ D.modulus) :
    ∃ C₁ Z₀ : ℝ, 0 < C₁ ∧ 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      ∀ (c : Ideal (𝓞 E)) (S : Finset (𝓞 E)) (g : Fin 6 → ℤ → Prop)
        (v : Fin 6 → ℤ → ℝ) (D₀ q P : ℕ),
      2*D₀ ≤ Z^stretch → 8 ≤ q → c ≠ 0 → Ideal.absNorm c = N.charge * G D none →
      (∀ α ∈ S, ∃ x y : ℤ, α = N.point x y ∧ InClass D x y ∧
        ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i)) →
      SixControl e c S N.rows (fine (N.fees D) g (Z^stretch)) v D₀ (Z^stretch) q P →
        FibreCap e S c N.rows (N.fees D) g (Z^stretch) q C₁ := by
  obtain ⟨G₁,W,hG,hW,hb⟩ := ReciprocalSums.CrossPeak.original_upper e D.forms h.regular D.S
  have hst : 0 < stretch := by have := stretch_ge; omega
  refine ⟨64*G₁*(stretch:ℝ)^7,W,by positivity,hW,?_⟩
  intro Z hZ c S g v D₀ q P hD hq hc hnc hs hsix z hz hzx hpow
  have hZ' : 1 < Z := by exact_mod_cast (show (1:ℝ)<Z by linarith)
  have hX := hZ'.trans_le (Nat.le_self_pow hst.ne' _)
  have hlz : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ')
  have him := hb (Z^stretch) Z (normCut e (Z^stretch)) z le_rfl hZ le_rfl
    (matrixPerm N.left N.right) S hsix.heightS c hc
    (block e N.rows (fine (N.fees D) g (Z^stretch))) ((2/Real.log (Z^stretch:ℕ))^6)
    (by positivity) (fine_size hX hD hsix) (by
      intro I hI α hα hhot he
      obtain ⟨x,y,rfl,hxy,hl⟩ := hs α hα
      exact N.avoids_small (g:=g) (ρ:=scale (Z^stretch)) hE h hi hnc hxy
        (gap_to_minor hZ' hq hpow) hl hhot hI he)
  refine him.trans (le_of_eq ?_)
  rw [Nat.cast_pow,Real.log_pow]
  exact peak_identity _ _ _ _ (by positivity) hlz

end NormPlane
end ReciprocalSums.CrossKai
