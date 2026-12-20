import ReciprocalSums.NumberFields.Arch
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

open MeasureTheory
variable {r₁ r₂ s₁ s₂ z₁ z₂ δ h : ℝ} {μ : Measure (ℝ × ℝ)}

variable {U : Finset (Ideal (𝓞 E) × 𝓞 E)}

variable {σ τ : E →+* ℂ}

/-- Two genuine real places. Non-real embeddings, imaginary quadratic
specializations and fake coordinate clocks cannot witness this hypothesis. -/
def PlacePair (σ τ : E →+* ℂ) : Prop :=
  σ ≠ τ ∧ (∀ f : E →+* ℂ, f = σ ∨ f = τ) ∧
    ∀ x : 𝓞 E, (σ (incl E x)).im = 0 ∧ (τ (incl E x)).im = 0

def points (σ τ : E →+* ℂ) (x : 𝓞 E) : RP :=
  ((σ (incl E x)).re,(τ (incl E x)).re)

def genBlock (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) (m : ℕ)
    (ξ : 𝓞 E) (W : Set RP) : ℝ :=
  ∑' z : Ideal (𝓞 E) × 𝓞 E,
    if Prime z.1 ∧ gen z.2=c*z.1 ∧ points σ τ z.2 ∈ W ∧ z.2-ξ ∈ gen (m:𝓞 E)*c
    then Real.log (Ideal.absNorm z.1) else 0

def principalBlock (σ τ : E →+* ℂ) (m : ℕ) (W : Set RP) : ℝ :=
  ∑' x : 𝓞 E,
    if Prime (gen x) ∧ x-1 ∈ gen (m:𝓞 E) ∧ points σ τ x ∈ W
    then Real.log (Ideal.absNorm (gen x)) else 0

def dilate (X : ℕ) (W : Set RP) := (fun z => (X:ℝ) • z) '' W

def Quadrant (W : Set RP) : Prop :=
  IsCompact W ∧ Convex ℝ W ∧ 0 < volume.real W ∧ ∀ z ∈ W, 0 < z.1 ∧ z.2 < 0

theorem target_sector (hK : 32 ≤ K) (ht : Strict K t η) (hH : 0 < H) :
    Quadrant (target K t η H) := by
  have hc : IsCompact (rect t η) := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ (rect t η) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨hc.image (LinearMap.continuous_of_finiteDimensional _),
    hv.linear_image _,?_,?_⟩
  · rw [target_vol hK hH ht.1]
    have := gap_pos hK
    have := ht.1
    positivity
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨h₁,h₂⟩ := arch_sign hK ht (mem_rect.mp hz)
    rw [planar_apply]
    dsimp only
    exact ⟨by linarith [mul_pos hH h₁],by linarith [mul_neg_of_pos_of_neg hH h₂]⟩

theorem target_hom (K X : ℕ) (t η : ℚ) (L : ℝ) :
    dilate X (target K t η (1/L)) = target K t η ((X:ℝ)/L) := by
  rw [dilate,target,target,Set.image_image]
  apply Set.image_congr
  intro z _
  simp only [planar_apply,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> ring

theorem pair_unit (hX : 0 < X)
    (hσ : ∀ α : 𝓞 E, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α : 𝓞 E, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) :
    principalBlock σ τ m (reference X) = refSum K e β X m := by
  apply tsum_congr
  intro α
  simp only [points,hσ,hτ,Complex.ofReal_re,ref_mem (by exact_mod_cast hX : (0:ℝ)<X)]

theorem pair_class (hK : 32 ≤ K) (hH : 0 < H)
    (hσ : ∀ α : 𝓞 E, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α : 𝓞 E, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) :
    genBlock σ τ c m ξ (target K t η H) = genSum e β c t η H m ξ := by
  apply tsum_congr
  intro z
  simp only [loc,lnWt,points,hσ,hτ,Complex.ofReal_re,target_mem hK hH]
  split <;> rename_i h <;> simp [h]

def Ordinary (σ τ : E →+* ℂ) (d : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
    0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    let R := reference X
    |principalBlock σ τ m R - d*volume.real R/phiE E m| ≤ errorMain C b X

def Shifted (σ τ : E →+* ℂ) (d : ℝ) (c : Ideal (𝓞 E)) (W : Set RP) : Prop :=
  ∀ j : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
    0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    let R := reference X
    let T := dilate X W
    let q := (phiE E m:ℝ)
    let n := (Ideal.absNorm c:ℝ)
    ∃ δ A u : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ (A=0 ∨ A=1) ∧ |u|=1 ∧
      |principalBlock σ τ m R - d * volume.real R / q +
        u * A * (d * normIntegral R 1 δ / q)| ≤ errorMain C b X ∧
      ∀ ξ : 𝓞 E, gen ξ ⊔ gen (m:𝓞 E)*c = c → ∃ v : ℝ, |v|=1 ∧
        |genBlock σ τ c m ξ T - d * volume.real T / (n*q) +
          v * A * (d * normIntegral T n δ / (n*q))| ≤ errorMain C b X

/-- The only external number-field prime theorem required by this path.
Two maximal-order real places and fixed bounded convex sets, without
any of the Diophantine coefficients or the four sieve forms. -/
def Mitsui : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
  ∃ d : ℝ, 0 < d ∧ ∀ σ τ : E →+* ℂ, PlacePair σ τ →
    Ordinary σ τ d ∧ ∀ (c : Ideal (𝓞 E)), c≠0 →
      ∀ W : Set RP, Quadrant W → Shifted σ τ d c W

variable {d₀ : ℝ}

theorem ordinary_real
    (hσ : ∀ α : 𝓞 E, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α : 𝓞 E, τ (incl E α) = (arch e β (minusRoot K) α:ℂ))
    (ho : Ordinary σ τ d₀) : Classic K e β d₀ := by
  intro j
  obtain ⟨C,b,hC,hb,h⟩ := ho j
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X h₀ hX
  intro m hm hu
  have hx := h₀ m hm hu
  dsimp only at hx
  rw [pair_unit hX hσ hτ,ref_vol (by exact_mod_cast hX),
    show d₀*((X:ℝ)^2/4)/(phiE E m:ℝ) = positiveMain E d₀ X m / 4 by
      unfold positiveMain; ring] at hx
  exact hx

theorem shifted_real (hK : 32 ≤ K) (ht : Strict K t η) (hc : c ≠ 0)
    (hσ : ∀ α : 𝓞 E, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α : 𝓞 E, τ (incl E α) = (arch e β (minusRoot K) α:ℂ))
    (hs : Shifted σ τ d₀ c (target K t η (1 / dilation K η e β))) :
    WithException K e β c t η d₀ := by
  intro j
  obtain ⟨C,b,hC,hb,h⟩ := hs j
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X h₀ hX
  intro m hm hu
  obtain ⟨δ,A,u,hδ,hδ',hA,hu',hr,hv⟩ := h₀ m hm hu
  let I := A * (positiveMain E d₀ X m * ((X:ℝ)^2)^(-δ))
  refine ⟨δ,I,u,hδ,hδ',?_,hu',?_,?_⟩
  · rcases hA with hA|hA
    · exact .inl (by simp [I,hA])
    · exact .inr (by simp [I,hA])
  · have hp : (0:ℝ)<X := by exact_mod_cast hX
    rw [pair_unit hX hσ hτ,ref_vol hp,ref_shift hp,
      show d₀*((X:ℝ)^2/4)/(phiE E m:ℝ) = positiveMain E d₀ X m / 4 by
        unfold positiveMain; ring,
      show u * A * (d₀ * ((X:ℝ)^2 * (((X:ℝ)^2)^(-δ)*probeJ δ)) / phiE E m)
        = u*I*probeJ δ by unfold I positiveMain; ring] at hr
    exact hr
  intro ξ hξ
  obtain ⟨v,hv',hy⟩ := hv ξ hξ
  have hH : 0 < (X:ℝ) / dilation K η e β :=
    div_pos (by exact_mod_cast hX) (dilation_pos ht e β)
  refine ⟨v,hv',?_⟩
  rw [target_hom,pair_class hK hH hσ hτ,target_volume_factor hK ht hX,
    target_shift_factor hK ht hX hc] at hy
  have he (Y : ℝ) : v*A*(positiveMain E d₀ X m * ((X:ℝ)^2)^(-δ) * Y) = v*I*Y := by
    unfold I; ring
  rw [he] at hy
  exact hy

theorem paired_mitsui (h : Mitsui) : PairedInput := by
  intro E _e _n he
  obtain ⟨d,hd,hh⟩ := h E he
  refine ⟨d,hd,?_⟩
  intro K hk _ β hβ e ho
  obtain ⟨σ,τ,hne,hall,hσ,hτ⟩ := arch_pair he hk ho hβ
  have hp : PlacePair σ τ :=
    ⟨hne,hall,by intro α; rw [hσ,hτ,Complex.ofReal_im,Complex.ofReal_im]; exact ⟨rfl,rfl⟩⟩
  obtain ⟨hr,hs⟩ := hh σ τ hp
  refine ⟨ordinary_real hσ hτ hr,?_⟩
  intro c hc t η ht
  exact shifted_real hk ht hc hσ hτ (hs c hc _
    (target_sector hk ht (one_div_pos.mpr (dilation_pos ht e β))))

theorem selection_of_mitsui (h : Mitsui) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_pair (paired_mitsui h) htail

end ReciprocalSums.PrimesInNumberFields
