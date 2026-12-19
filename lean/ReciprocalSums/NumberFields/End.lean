import ReciprocalSums.NumberFields.Peak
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

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

/-! A prime-ideal distribution estimate on the actual residue classes and
    the actual moment savings suffice, with all variables at one common X.
    In particular neither a separate four-prime lower bound, a norm-degree
    assumption nor a semiprime estimate is requested from the caller. -/

def ResidueFamily (K N L A B C a b : ℕ) (t η : ℚ) (e : ZBasis (𝓞 E)) : Prop :=
  ∃ (r : Fin 4 → Plane) (d : Fin 4 → ℕ) (D T : ℕ) (V : ℝ), 0<V ∧
    ∀ q : ℕ, 8 ≤ q → ∀ P Z₀ : ℕ, ∃ Z : ℕ, Z₀ ≤ Z ∧
    ∃ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (g : Fin 4 → ℤ → Prop) (H : ℝ)
      (Q R : Finset ℕ) (w ψ : ℝ) (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)),
    c ≠ 0 ∧ Ideal.absNorm c ≤ T ∧
    Chart K L A B C a b t η H e c S r d ∧
    FourControl e c S r (fine d g (Z^stretch)) (broad d g (Z^stretch) R) D (Z^stretch) q P ∧
    ClassControl K N A e r d g c S (Z^stretch) Q R
      (scale (Z^stretch)) (V*((Z^stretch:ℕ):ℝ)^2) w ψ Ω

theorem ResidueFamily.family (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (hf : ResidueFamily K N L A B C a b t η e) :
    Family K L A B C a b t η e := by
  obtain ⟨r,d,D,T,V,hV,hf⟩ := hf
  obtain ⟨C₁,Z₀,-,-,hcap⟩ := actual_cap hE hl ht e r d
  refine ⟨D,T,V,C₁,hV,?_⟩
  intro q hq P X₀
  obtain ⟨Z,hZ,S,c,g,H,Q,R,w,ψ,Ω,hc,hT,hchart,hfour,hp⟩ :=
    hf q hq P (X₀ + K*(A+B+K+1) + ⌈Z₀⌉₊ + 2*D + (∑ i, d i^2) + 1)
  have hst : stretch ≠ 0 := by have := stretch_ge; omega
  have hx := Nat.le_self_pow hst Z
  have hzz : Z₀ ≤ (Z:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Z₀⌉₊ ≤ Z by omega))
  have hd (i : Fin 4) : d i ^ 2 < Z^stretch := by
    have := Finset.single_le_sum (f:=fun j => d j^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨Z^stretch,by omega,S,c,r,d,g,H,Q,R,w,(fun m => (m:ℝ)^2 * ψ),Ω,hc,hT,hd,hchart,
    hfour,hp.input hE hl ht hchart hc hfour,hcap Z hzz (by omega) H c S g _ D q P
      (by omega) hq hc hchart hfour⟩

def Distribution (K : ℕ) : Prop :=
  ∀ N L A B C a b : ℕ, RawLocal K N L A B C a b →
  ∀ t η : ℚ, Strict K t η → (∀ x y : ℝ, Inside t η x y → x ≠ A*y) →
  ∃ (E : Type) (_e : Field E) (_n : NumberField E) (e : ZBasis (𝓞 E)),
    Module.finrank ℚ E = 2 ∧ ResidueFamily K N L A B C a b t η e

theorem original_of_distribution (h : Distribution K) : OriginalP K := by
  apply original_of_families
  intro N L A B C a b hl t η ht ha
  obtain ⟨E,_e,_n,e,hE,hf⟩ := h N L A B C a b hl t η ht ha
  exact ⟨E,_e,_n,e,hE,hf.family hE hl ht⟩

theorem selection_of_distribution (h : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → Distribution K) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections :=
  input_of_original (fun K hk h4 => original_of_distribution (h K hk h4))

theorem threshold_of_distribution
    (h : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → Distribution K)
    (ht : ReciprocalSums.Diophantine.Terminal.EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_original (fun K hk h4 => original_of_distribution (h K hk h4)) ht

end ReciprocalSums.PrimesInNumberFields
