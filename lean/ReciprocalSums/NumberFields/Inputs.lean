import ReciprocalSums.NumberFields.Join
import ReciprocalSums.PrimeValues.PrimeUniform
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

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

def HighTail : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ q : ℕ, 8 ≤ q → ∀ P : ℕ,
    ∀ᶠ X : ℕ in atTop, tests D P q X

/-- For this primitive c and the one fixed old modulus m, the required
prime ideal estimate is uniform over the large squarefree CRT factors. -/
def PrimeWindow (K : ℕ) : Prop :=
  ∀ N L A B C a b : ℕ, RawLocal K N L A B C a b →
  ∀ t η : ℚ, Strict K t η → (∀ x y : ℝ, Inside t η x y → x ≠ A*y) →
  ∀ (E : Type) [_e : Field E] [_n : NumberField E] (e : ZBasis (𝓞 E)),
  Module.finrank ℚ E = 2 → ∀ β : 𝓞 E, rootEq K β → 0 < orient e β →
  ∃ V : ℝ, 0 < V ∧ Uniform K N e β (anchor β a b C) t η (fixedMod L C e β) V

theorem family_of_inputs (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (ho : 0 < orient e β) (hβ : rootEq K β) (hV : 0 < V)
    (hπ : Uniform K N e β (anchor β a b C) t η (fixedMod L C e β) V)
    (htail : HighTail) : ResidueFamily K N L A B C a b t η e := by
  obtain ⟨x₀,y₀,hs⟩ := seed_exists hl
  have he := anchor_norm hE hl ho hβ
  have hne : anchor β a b C ≠ 0 := fun hc => hl.c0 (he.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hc))
  refine ⟨rows K e β,denoms A B e β,rowBound K e β,C,V,hV,?_⟩
  intro q hq P Z₀
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    ((htail (rowBound K e β) (Nat.succ_pos _) q hq P).and
      ((actual_control hE hl ht ho hβ P q).and (actual_class hE hl ht ho hβ hs hV hπ P)))
  let Z := max X₀ Z₀
  have hX : X₀ ≤ Z^stretch := (le_max_left X₀ Z₀).trans (Nat.le_self_pow
    (by have := stretch_ge; omega) _)
  obtain ⟨hh,hfour,hclass⟩ := hX₀ _ hX
  obtain ⟨hH,htest⟩ := hfour hh
  exact ⟨Z,le_max_right _ _,_,_,_,_,_,_,_,_,_,hne,he.le,actual_chart hE hl hβ ho ht hH,
    htest,hclass⟩

theorem of_inputs (hK : 32 ≤ K) (h4 : 4 ∣ K)
    (hπ : PrimeWindow K) (htail : HighTail) : Distribution K := by
  intro N L A B C a b hl t η ht ha
  obtain ⟨E,_e,_n,e,hE,β,hβ,ho⟩ := order_exists K hK h4
  obtain ⟨V,hV,h⟩ := hπ N L A B C a b hl t η ht ha E e hE β hβ ho
  exact ⟨E,_e,_n,e,hE,family_of_inputs hE hl ht ho hβ hV h htail⟩

theorem original_of_inputs (hK : 32 ≤ K) (h4 : 4 ∣ K)
    (hπ : PrimeWindow K) (htail : HighTail) : OriginalP K :=
  original_of_distribution (of_inputs hK h4 hπ htail)

theorem selection_of_inputs (hπ : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → PrimeWindow K)
    (htail : HighTail) : ReciprocalSums.Diophantine.Terminal.AllPrimeSelections :=
  selection_of_distribution (fun K hK h4 => of_inputs hK h4 (hπ K hK h4) htail)

theorem threshold_of_inputs (hπ : ∀ K : ℕ, 32 ≤ K → 4 ∣ K → PrimeWindow K)
    (htail : HighTail) (ht : ReciprocalSums.Diophantine.Terminal.EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_distribution (fun K hK h4 => of_inputs hK h4 (hπ K hK h4) htail) ht

open ReciprocalSums.Diophantine.PrimeProfile

theorem high_of_profile
    (hs : SiegelLower)
    (hl : ∀ D r : ℕ, 1 ≤ D → 1 ≤ r → ∃ E, Admissible D E ∧ Leng D r E ∧ CharacterPower D r E)
    : HighTail := by
  intro D hD q hq P
  have h6 : 1 ≤ responseIndex 3 q + 1 := by
    omega
  obtain ⟨f,hf,hf',hf''⟩ := hl D 6 hD (by decide)
  obtain ⟨g,hg,hg',hg''⟩ := hl D _ hD h6
  exact (gs44 hD hf hs hf' hf'' (budget P+1)).and (gs44 hD hg hs hg' hg'' (budget P+1))

end ReciprocalSums.PrimesInNumberFields
