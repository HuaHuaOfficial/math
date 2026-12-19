import ReciprocalSums.NumberFields.Lower
import ReciprocalSums.NumberFields.Gap
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

/-! Quantified end-to-end result with precisely exposed upstream obligations.
    For the supplied quadratic field, quadratically many logarithmic weighted
    prime ideals with bad-residue moments suffice. Only one z is selected,
    before any telescoping; only the θ-side smaller factor is charged.
    There is no hypothesis that the target or any θ-weighted total is positive.
-/

def scale (X : ℕ) := (Real.log X)^2

def fine (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (X : ℕ) := atom d g (scale X) theta
def broad (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (X : ℕ) (R : Finset ℕ) :=
  atom d g (scale X) (cramer R)

/-- This is the actual seminorm peak, not the semiprime tail or its sign. -/
def FibreCap (e : ZBasis (𝓞 E)) (S : Finset (𝓞 E)) (c : Ideal (𝓞 E))
    (r : Fin 4 → Plane) (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop)
    (X q : ℕ) (C₁ : ℝ) :=
  ∀ z : ℕ, 1 < z → z ≤ X → X^(q-2) < z^q →
    semiPeak (normCut e X) z (targetWeight S (block e r (fine d g X)) c) ≤
      C₁ * (X:ℝ)^2 / (Real.log X)^9

def InstanceAt (K L A B C a b : ℕ) (t η : ℚ)
    (e : ZBasis (𝓞 E)) (D T X q P : ℕ) (V C₁ : ℝ) : Prop :=
  ∃ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (r : Fin 4 → Plane)
    (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (H : ℝ)
    (Q R : Finset ℕ) (w : ℝ) (F₀ : ℕ → ℝ) (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)),
  c ≠ 0 ∧ Ideal.absNorm c ≤ T ∧ (∀ i, d i ^ 2 < X) ∧
  Chart K L A B C a b t η H e c S r d ∧
  FourControl e c S r (fine d g X) (broad d g X R) D X q P ∧
  PrimeInput K e r d g c S (normCut e X) Q R (scale X) (V*(X:ℝ)^2) w F₀ Ω ∧
  FibreCap e S c r d g X q C₁

/-- In particular, C₁ does not depend on the gap q or desired log saving P.
    The cutoff w and its auxiliary residue estimates may depend on both. -/
def Family (K L A B C a b : ℕ) (t η : ℚ) (e : ZBasis (𝓞 E)) : Prop :=
  ∃ D T : ℕ, ∃ V C₁ : ℝ, 0 < V ∧
    ∀ q : ℕ, 8 ≤ q → ∀ P X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      InstanceAt K L A B C a b t η e D T X q P V C₁

theorem mass_at_common_scale (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b)
    (ha : ∀ x y : ℝ, Inside t η x y → x ≠ A*y)
    (hfam : Family K L A B C a b t η e) :
    ∃ H : ℝ, 0 < H ∧ 0 < ReciprocalSums.Count.mass K L A B C a b t η H := by
  obtain ⟨D,T,V,C₁,hV,hf⟩ := hfam
  obtain ⟨q,hq,hgap⟩ := choose_gap (C₁:=C₁) hV
  obtain ⟨P,hcmp⟩ := common_comparison e hE D T 10 (q:=q) (by omega)
  have ht := log_eventually ((Real.log 2 + Real.log ((normConstant e:ℝ)+1))*q)
  have hm := log_eventually (432/V)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    (hcmp.and (ht.and (hm.and ((eventually_ge_atTop (normConstant e)).and
      (eventually_gt_atTop 1)))))
  obtain ⟨X,hXX,S,c,r,d,g,H,Q,R,w,F₀,Ω,hc,hT,hd,hchart,hfour,hprime,hcap⟩ := hf q hq P X₀
  obtain ⟨⟨z,hz,hzx,hpow,hcomp⟩,hlog,hmain,hlarge,hX⟩ := hX₀ X hXX
  have h1 := hcomp S c hc hT r (fine d g X) (broad d g X R) hfour
  have h2 := model_lower hprime hX (normCut_upper e hlarge) z
  have h3 := (tail_cost hE e hX hz hq hpow
    (targetWeight S (block e r (fine d g X)) c) (by
      linarith [Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)])).trans
    (mul_le_mul_of_nonneg_left (hcap z hz hzx hpow) (by positivity))
  have hg : 432 < V * Real.log X := by
    rw [mul_comm]
    exact (div_lt_iff₀ hV).mp hmain
  have good := (save_tail q X V C₁ _ _ hX hg hgap h2 h3).trans_le h1
  exact ⟨H,hchart.Hpos,actual_mass (f:=fine d g X) hE hl hchart ha hd
    (fun α hh _ I hi => hfour.largeIdeal hc α hh I hi)
    (hot_prime hchart.dpos) good⟩

def GenuineFamilies (K : ℕ) : Prop :=
  ∀ N L A B C a b : ℕ, RawLocal K N L A B C a b →
  ∀ t η : ℚ, Strict K t η → (∀ x y : ℝ, Inside t η x y → x ≠ A*y) →
  ∃ (E : Type) (_e : Field E) (_n : NumberField E) (e : ZBasis (𝓞 E)),
    Module.finrank ℚ E = 2 ∧ Family K L A B C a b t η e

theorem original_of_families (h : GenuineFamilies K) : OriginalP K := by
  intro N L A B C a b hl t η ht
  obtain ⟨s,δ,hδ,hsub⟩ := strictAvoid A ht
  have ha (x y : ℝ) (hx : Inside s δ x y) := (hsub x y hx).2
  obtain ⟨E,_e,_n,e,hE,hf⟩ := h N L A B C a b hl s δ hδ ha
  obtain ⟨H,hH,hm⟩ := mass_at_common_scale hE hl ha hf
  obtain ⟨x,y,X,U,V,W,hi,hp⟩ := (positive_iff_witness hl hH).mp hm
  exact ⟨H,hH,x,y,X,U,V,W,(hsub _ _ hi).1,hp⟩

theorem selection_of_families (h : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → GenuineFamilies K) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections :=
  input_of_original (fun K hk h4 => original_of_families (h K hk h4))

theorem threshold_of_families
    (h : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → GenuineFamilies K)
    (ht : ReciprocalSums.Diophantine.Terminal.EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_original (fun K hk h4 => original_of_families (h K hk h4)) ht

end ReciprocalSums.PrimesInNumberFields
