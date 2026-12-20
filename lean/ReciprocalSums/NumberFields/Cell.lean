import ReciprocalSums.NumberFields.Window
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

/-- The ambient finite list prior to any variable-modulus test. -/
def mother (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (M m : ℕ) (ξ : 𝓞 E) :=
  ((ReciprocalSums.Buchstab.box (𝓞 E) M) ×ˢ S).filter fun z =>
    Prime z.1 ∧ gen z.2 = c*z.1 ∧ z.2 - ξ ∈ gen (m:𝓞 E)*c

theorem mother_mem {z : Ideal (𝓞 E) × 𝓞 E} :
    z ∈ mother S c M m ξ ↔
      (z.1 ∈ ReciprocalSums.Buchstab.box (𝓞 E) M ∧ z.2 ∈ S) ∧
      Prime z.1 ∧ gen z.2 = c*z.1 ∧ z.2 - ξ ∈ gen (m:𝓞 E)*c := by
  rw [mother,mem_filter,mem_product]

/-- A log prime-ideal estimate in *one* primitive class of the fixed
    ideal c, archimedean window only. The finset is quantified via its
    exact membership, without ideal height cutoffs or generator selectors. -/
def Single (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E))
    (t η : ℚ) (H V ψ : ℝ) (m : ℕ) (s : ι → Nat.Primes)
    (hi : Function.Injective s) : Prop :=
  ∀ ξ : 𝓞 E, gen ξ ⊔ gen (↑(m*modulus s):𝓞 E)*c = c →
  ∀ U : Finset (Ideal (𝓞 E) × 𝓞 E),
    (∀ z, z ∈ U ↔ Prime z.1 ∧ gen z.2 = c*z.1 ∧ Window e β t η H z.2 ∧
      z.2 - ξ ∈ gen (↑(m*modulus s):𝓞 E)*c) →
      |(∑ z ∈ U, lnWt z) - V / (unitSet s hi K).card| ≤ ψ

theorem class_lift (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β)
    (hs : Seed K N L C a b x₀ y₀) (hi : Function.Injective s)
    (hlg : Large N s) {v : ZMod (modulus s) × ZMod (modulus s)}
    (hv : v ∈ mainSet s hi K (fun _ => Finset.univ)) :
    ∃ j k : ℕ, red (modulus s) (j,k) = v ∧
      lift β (j,k) - lift β (x₀,y₀) ∈ gen (fixedMod L C e β:𝓞 E)*anchor β a b C ∧
      gen (lift β (j,k)) ⊔ gen (↑(fixedMod L C e β*modulus s):𝓞 E)*anchor β a b C =
        anchor β a b C := by
  have hc := fixed_coprime hl ho hβ hlg
  obtain ⟨j,hj,hj'⟩ := Nat.chineseRemainder hc x₀ v.1.val
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hc y₀ v.2.val
  have heq : red (modulus s) (j,k) = v :=
    Prod.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mpr hj').trans (ZMod.natCast_zmod_val _))
      (((ZMod.natCast_eq_natCast_iff _ _ _).mpr hk').trans (ZMod.natCast_zmod_val _))
  exact ⟨j,k,heq,old_part β a b C _ (lift_congr β hj hk),
    prim_of_seed hE hl ho hβ (seed_shift hs hj hk) hi (heq.symm ▸ hv)⟩

theorem cell_bridge (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β) (ht : Strict K t η) (hh : 0 < H)
    (hs : Seed K N L C a b x₀ y₀)
    (hb : ∀ α ∈ region β L C a b t η H, height (coord e α) ≤ X)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hlg : Large N (index T hp))
    (hπ : Single K e β (anchor β a b C) t η H V ψ (fixedMod L C e β)
      (index T hp) (index_inj T hp)) :
    CellEstimate K A e (rows K e β) (denoms A B e β)
      (mother (region β L C a b t η H) (anchor β a b C)
        (normCut e X) (fixedMod L C e β) (lift β (x₀,y₀))) V ψ T hp := by
  let s := index T hp
  let hi := index_inj T hp
  intro v hv
  obtain ⟨j,k,hv',hζ,hu⟩ := class_lift hE hl ho hβ hs hi hlg hv
  have hc := fixed_coprime hl ho hβ hlg
  have hco : (modulus s).Coprime (orient e β).natAbs :=
    Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hc.symm
  apply hπ _ hu
  intro z
  rw [mem_filter,mother_mem,split_residue hc hζ z.2]
  constructor
  · rintro ⟨⟨⟨-,ha⟩,hI,hgen,hseed⟩,he⟩
    refine ⟨hI,hgen,(window_region ht ho hh hs hseed).mpr ha,hseed,?_⟩
    have hg := he.trans hv'.symm
    rw [← pos_lift hl ht ho hh z ha]
    exact lift_congr β ((ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst hg))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.snd hg))
  · rintro ⟨hI,hgen,hw,hseed,hmod⟩
    have ha := (window_region ht ho hh hs hseed).mp hw
    have hb' := normCut_mem e (hb z.2 ha)
    rw [hgen,map_mul,anchor_norm hE hl ho hβ] at hb'
    refine ⟨⟨⟨ReciprocalSums.Buchstab.mem_box.mpr ⟨hI.ne_zero,
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl.c0)).trans hb'⟩,ha⟩,
      hI,hgen,hseed⟩,?_⟩
    rw [← pos_lift hl ht ho hh z ha] at hmod
    exact (mod_of_lift ho hco hmod).trans hv'

end ReciprocalSums.PrimesInNumberFields
