import ReciprocalSums.Quantitative.SemiprimeBound
import ReciprocalSums.NumberFields.Gap

open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.PrimesInNumberFields (orient smallCut)
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count
open ReciprocalSums.PrimesInNumberFields (scale)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

variable {E : Type} [Field E] [NumberField E]

theorem margin_at_common_scale (e : ZBasis (𝓞 E)) (hE : Module.finrank ℚ E = 2)
    (hκ : 2 ≤ κ) (D T : ℕ) (W C₁ : ℝ) (hW : 0 < W) :
    ∃ q : ℕ, 8 ≤ q ∧ ∃ P : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (r : Fin κ → Plane)
        (d : Fin κ → ℕ) (g : Fin κ → ℤ → Prop) (Q R : Finset ℕ)
        (w : ℝ) (J F₀ : ℕ → ℝ) (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)),
      c ≠ 0 → Ideal.absNorm c ≤ T →
      RowControl e c S r (primeWeight d g X) (modelWeight d g X R) D X q P →
      PrimeMassInput J e r d g c S (normCut e X) Q R (scale X) (W*(X:ℝ)^2) w F₀ Ω →
      SemiprimeCap e S c r d g X q C₁ → 2*D ≤ X →
      ∃ A : Finset (𝓞 E), (∀ α ∈ A, α ∈ S ∧ rowProduct e r (primeWeight d g X) α ≠ 0 ∧
        ∃ I : Ideal (𝓞 E), Prime I ∧ gen α = c * I) ∧
        (W / (216 * 2^κ)) * (X:ℝ)^2 ≤ (A.card:ℝ) * Real.log X ^ (κ+1) := by
  obtain ⟨q,hq,hgap⟩ := ReciprocalSums.PrimesInNumberFields.choose_gap (C₁:=C₁) hW
  obtain ⟨P,hcmp⟩ := uniform_comparison e hE hκ D T (2*κ+2) (q:=q) (by omega)
  have ht := ReciprocalSums.PrimesInNumberFields.log_eventually ((Real.log 2 + Real.log ((normConstant e:ℝ)+1))*q)
  have hm := ReciprocalSums.PrimesInNumberFields.log_eventually (216*(κ:ℝ)/W)
  refine ⟨q,hq,P,?_⟩
  filter_upwards [hcmp,ht,hm,eventually_ge_atTop (normConstant e),
    eventually_gt_atTop 1] with X hcmp' hlog hmain hlarge hX
  obtain ⟨z,hz,hzx,hpow,hcomp⟩ := hcmp'
  intro S c r d g Q R w J F₀ Ω hc hT hrows hprime hcap hD
  have h1 := hcomp S c hc hT r (primeWeight d g X) (modelWeight d g X R) hrows
  have h2 := model_mass_lower hprime hX (normCut_upper e hlarge) z
  have h3 := (ReciprocalSums.PrimesInNumberFields.tail_cost hE e hX hz hq hpow
    (targetWeight S (rowProduct e r (primeWeight d g X)) c) (by
      linarith [Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)])).trans
    (mul_le_mul_of_nonneg_left (hcap z hz hzx hpow) (by positivity))
  have hg : 216*(κ:ℝ) < W * Real.log X := by
    rw [mul_comm W]
    exact (div_lt_iff₀ hW).mp hmain
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hmargin := save_margin q X W C₁ _ _ _ hX hg hgap h2 h3 h1
  obtain ⟨A,hA,hsize⟩ := prime_support_count (M:=normCut e X) (z:=z)
    (S:=S) (f:=rowProduct e r (primeWeight d g X)) hc
    (by positivity : (0:ℝ) ≤ (2/Real.log X)^κ)
    (fun α hα => (Complex.re_le_norm _).trans (primeWeight_bound hX hD hrows α hα))
  refine ⟨A,hA,?_⟩
  have hineq := hmargin.trans hsize
  exact remove_logs hl hineq

end ReciprocalSums.CrossKai
