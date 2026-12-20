import ReciprocalSums.NumberFields.Mitsui
import Mathlib.NumberTheory.Pell

set_option maxHeartbeats 1000000

-- KaiRatio
section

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


/-- The modulus ideal, in the maximal order. -/
abbrev modI (E : Type) [Field E] [NumberField E] (m : ℕ) := gen (m:𝓞 E)

abbrev primitive (c : Ideal (𝓞 E)) (m : ℕ) (ξ : 𝓞 E) :=
  gen ξ ⊔ modI E m*c = c

abbrev redO (E : Type) [Field E] [NumberField E] (m : ℕ) :=
  Ideal.Quotient.mk (modI E m)

variable {z z' : 𝓞 E}

theorem primitive.mem (h : primitive c m ξ) : ξ ∈ c :=
  (Ideal.span_singleton_le_iff_mem c).mp (le_sup_left.trans h.le)

theorem primitive.spans (h : primitive c m ξ) (ha : α ∈ c) :
    ∃ z : 𝓞 E, α - z*ξ ∈ modI E m*c := by
  have hu : α ∈ gen ξ ⊔ modI E m*c := h.symm ▸ ha
  obtain ⟨z,b,hb,rfl⟩ := Ideal.mem_span_singleton_sup.mp hu
  exact ⟨z,by simpa⟩

theorem primitive.kern (h : primitive c m ξ) (hc : c ≠ 0) :
    z*ξ ∈ modI E m*c ↔ z ∈ modI E m := by
  refine ⟨fun hz => ?_,fun hz => Ideal.mul_mem_mul hz h.mem⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right hc).mp
  apply Ideal.dvd_iff_le.mpr
  calc
    gen z * c = gen z * gen ξ ⊔ gen z * (modI E m*c) := by
      rw [← Ideal.mul_sup,h]
    _ ≤ modI E m*c := sup_le (by
      rw [gen,gen,Ideal.span_singleton_mul_span_singleton]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hz) Ideal.mul_le_right

def representative (c : Ideal (𝓞 E)) (m : ℕ) (ξ α : 𝓞 E) : 𝓞 E :=
  if h : ∃ z : 𝓞 E, α - z*ξ ∈ modI E m*c then h.choose else 0

def ratio (c : Ideal (𝓞 E)) (m : ℕ) (ξ α : 𝓞 E) : Fibre E m :=
  redO E m (representative c m ξ α)

theorem primitive.spec (h : primitive c m ξ) (ha : α ∈ c) :
    α - representative c m ξ α * ξ ∈ modI E m*c := by
  unfold representative
  rw [dite_eq_left (h.spans ha)]
  exact (h.spans ha).choose_spec

theorem primitive.reads (h : primitive c m ξ) (hc : c ≠ 0) (ha : α ∈ c) (z : 𝓞 E) :
    ratio c m ξ α = redO E m z ↔ α-z*ξ ∈ modI E m*c := by
  rw [ratio,redO,Ideal.Quotient.eq,← h.kern hc,sub_mul]
  have hr := h.spec ha
  constructor
  · intro hz
    rw [show α-z*ξ=α-representative c m ξ α*ξ+(representative c m ξ α*ξ-z*ξ) by ring]
    exact Ideal.add_mem _ hr hz
  · intro hz
    rw [show representative c m ξ α*ξ-z*ξ=α-z*ξ-(α-representative c m ξ α*ξ) by ring]
    exact Ideal.sub_mem _ hz hr

theorem primitive.one (h : primitive c m ξ) (hc : c ≠ 0) :
    ratio c m ξ ξ = 1 := by
  rw [← map_one (redO E m),h.reads hc h.mem]
  simp

theorem primitive.scale (h : primitive c m ξ) (hc : c ≠ 0) (ha : α ∈ c) (z : 𝓞 E) :
    ratio c m ξ (z*α) = redO E m z * ratio c m ξ α := by
  conv_rhs => rw [ratio,← map_mul]
  rw [h.reads hc (Ideal.mul_mem_left _ z ha),mul_assoc,←mul_sub]
  exact Ideal.mul_mem_left _ z (h.spec ha)

theorem primitive.congr (h : primitive c m ξ) (hc : c ≠ 0) (ha : α ∈ c) (hz : ζ ∈ c) :
    ratio c m ξ α = ratio c m ξ ζ ↔ α-ζ ∈ modI E m*c := by
  conv_lhs => rhs; rw [ratio]
  rw [h.reads hc ha]
  let b := representative c m ξ ζ * ξ
  have hb : ζ-b ∈ modI E m*c := h.spec hz
  constructor
  · intro hp
    rw [show α-ζ=(α-b)-(ζ-b) by ring]
    exact Ideal.sub_mem _ hp hb
  · intro hp
    rw [show α-representative c m ξ ζ*ξ=(α-ζ)+(ζ-b) by unfold b; ring]
    exact Ideal.add_mem _ hp hb

theorem primitive.unit (h : primitive c m ξ) (hc : c ≠ 0)
    (hz : primitive c m ζ) : IsUnit (ratio c m ξ ζ) := by
  obtain ⟨w,hw⟩ := hz.spans h.mem
  have hm := (h.congr hc h.mem (Ideal.mul_mem_left _ w hz.mem)).mpr hw
  rw [h.one hc,h.scale hc hz.mem] at hm
  exact ⟨⟨ratio c m ξ ζ, redO E m w,by rw [mul_comm,← hm],hm.symm⟩,rfl⟩

theorem primitive.unit_iff (h : primitive c m ξ) (hc : c ≠ 0)
    (hz : ζ ∈ c) : IsUnit (ratio c m ξ ζ) ↔ primitive c m ζ := by
  refine ⟨?_,h.unit hc⟩
  rintro ⟨v,hv⟩
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (↑(v⁻¹):Fibre E m)
  have hk : w*ζ-ξ ∈ modI E m*c := by
    rw [← h.congr hc (Ideal.mul_mem_left _ _ hz) h.mem,h.scale hc hz,h.one hc,← hv]
    change Ideal.Quotient.mk (modI E m) w * _ = _
    rw [hw,Units.inv_mul]
  apply le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem c).mpr hz) Ideal.mul_le_right)
  calc
    c = gen ξ ⊔ modI E m*c := h.symm
    _ ≤ gen ζ ⊔ modI E m*c := sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_sup.mpr
        ⟨w,-(w*ζ-ξ),(modI E m*c).neg_mem hk,by ring⟩)) le_sup_right


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFourier
section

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


variable {R₀ : Type} [CommRing R₀] [Finite R₀]
variable [Fintype (MulChar R₀ ℂ)]

theorem orthogonal (u : R₀ˣ) (z : R₀) :
    ∑ χ : MulChar R₀ ℂ, χ (↑(u⁻¹):R₀)*χ z =
      if z=u then (Nat.card R₀ˣ:ℂ) else 0 := by
  simp only [← map_mul]
  split
  · rename_i hz
    rw [hz,Units.inv_mul]
    simp only [map_one, Finset.sum_const, card_univ, nsmul_eq_mul,mul_one,
      ←Nat.card_eq_fintype_card,MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
  · rename_i hz
    have hne : (↑(u⁻¹):R₀)*z ≠ 1 := by
      intro h; exact hz ((u⁻¹).isUnit.mul_left_cancel (h.trans (Units.inv_mul u).symm))
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R₀ ℂ hne
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum,← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

theorem unit_norm (u : R₀ˣ) (χ : MulChar R₀ ℂ) :
    ‖χ (↑u:R₀)‖=1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α:=R₀ˣ)).ne').mp ?_
  rw [← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,norm_one]

def takeCharacter {S : Type} (f : S → R₀) (w : S → ℝ) (B : Finset S)
    (χ : MulChar R₀ ℂ) : ℂ := ∑ z ∈ B, χ (f z) * (w z:ℂ)

theorem invert_character {S : Type} (f : S → R₀) (w : S → ℝ) (B : Finset S) (u : R₀ˣ) :
    ∑ χ : MulChar R₀ ℂ, χ (↑(u⁻¹):R₀) * takeCharacter f w B χ =
      (Nat.card R₀ˣ:ℂ) * ((∑ z ∈ B with f z = u, w z:ℝ):ℂ) := by
  simp only [takeCharacter,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [←Finset.sum_mul,orthogonal]
  split <;> simp_all

def trivialMain {R : Type} [CommRing R] (M : ℝ) (χ : MulChar R ℂ) : ℂ :=
  if χ=1 then (M:ℂ) else 0

theorem sum_unit_main (M : ℝ) (u : R₀ˣ) :
    ∑ χ : MulChar R₀ ℂ, χ (↑(u⁻¹):R₀) * trivialMain M χ = (M:ℂ) := by
  simp [trivialMain,mul_ite]

theorem uniform_cell {S : Type} (f : S → R₀) (w : S → ℝ) (B : Finset S)
    {M δ : ℝ} (h : ∀ χ : MulChar R₀ ℂ,
      ‖takeCharacter f w B χ - trivialMain M χ‖ ≤ δ) (u : R₀ˣ) :
    |(∑ z ∈ B with f z = u, w z) - M/(Nat.card R₀ˣ:ℝ)| ≤ δ := by
  have he : ‖∑ χ : MulChar R₀ ℂ, χ (↑(u⁻¹):R₀) *
      (takeCharacter f w B χ - trivialMain M χ)‖ ≤ (Nat.card R₀ˣ:ℝ)*δ := by
    refine (norm_sum_le _ _).trans ?_
    have hb := Finset.sum_le_sum (s:=univ)
      (f:=fun χ : MulChar R₀ ℂ => ‖χ (↑(u⁻¹):R₀) *
        (takeCharacter f w B χ - trivialMain M χ)‖)
      (g:=fun _ => δ) (fun χ _ => by rw [norm_mul,unit_norm,one_mul]; exact h χ)
    simpa only [Finset.sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity] using hb
  have hp : 0 < (Nat.card R₀ˣ:ℝ) := by exact_mod_cast Nat.card_pos
  simp only [mul_sub,Finset.sum_sub_distrib,invert_character,sum_unit_main] at he
  have hl : |(Nat.card R₀ˣ:ℝ) * (∑ z ∈ B with f z = u, w z) - M| ≤
      (Nat.card R₀ˣ:ℝ)*δ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    exact he
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
  exact hl


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFinite
section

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


abbrev GenPair (E : Type) [Field E] [NumberField E] := Ideal (𝓞 E) × 𝓞 E

/-- All prime generators, without a congruence restriction. The ideal
component is determined by cancellation since c is nonzero. -/
def allPairs (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E))
    (t η : ℚ) (H : ℝ) : Set (GenPair E) :=
  {z | Prime z.1 ∧ gen z.2 = c*z.1 ∧ Window e β t η H z.2}

theorem finite_pairs (ho : 0 < orient e β) (hc : c≠0) (hH : 0 < H) (t η : ℚ) :
    (allPairs e β c t η H).Finite := by
  let J := (orient e β:ℝ)
  have hj : 0 < J := by unfold J; exact_mod_cast ho
  let B (s : ℝ) := Set.Icc ⌈(s-η)*H*J⌉ ⌊(s+η)*H*J⌋
  have hB (s : ℝ) (n : ℤ) (h : |(n:ℝ)/J/H - s| ≤ η) : n ∈ B s := by
    obtain ⟨hl,hh⟩ := abs_le.mp h
    refine ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩
    · rw [← le_div_iff₀ hj,← le_div_iff₀ hH]; linarith
    · rw [← div_le_iff₀ hj,← div_le_iff₀ hH]; linarith
  let f (z : GenPair E) := (dot (dualX e β) (coord e z.2),dot (dualY e) (coord e z.2))
  have hi : Set.InjOn f (allPairs e β c t η H) := by
    intro z hz y hy h
    have hz' : z.2 = y.2 := dual_unique ho (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Prod.ext (mul_left_cancel₀ hc (hz.2.1.symm.trans (by rw [hz',hy.2.1]))) hz'
  have hf : (B t ×ˢ B 1).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine Set.Finite.of_finite_image (hf.subset ?_) hi
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hB _ _ hz.2.2.1,hB _ _ hz.2.2.2⟩

theorem pair_mem_base {z : GenPair E} (hz : z ∈ allPairs e β c t η H) : z.2 ∈ c :=
  (Ideal.span_singleton_le_iff_mem c).mp (hz.2.1.le.trans Ideal.mul_le_left)

/-- Orthogonality loses no extra factor of φ. A single reference point ξ
in the rank-one module c/(m)c serves every other primitive class. -/
theorem char_transfer (hE : Module.finrank ℚ E = 2)
    (ho : 0 < orient e β) (hc : c ≠ 0) (hH : 0 < H) (hm : 0 < m)
    {M δ : ℝ} (hξ : primitive c m ξ)
    (hχ : ∀ (B : Finset (GenPair E)), (∀ z, z∈B ↔ z ∈ allPairs e β c t η H) →
      ∀ χ : MulChar (Fibre E m) ℂ,
        ‖takeCharacter (fun z : GenPair E => ratio c m ξ z.2) lnWt B χ -
          trivialMain M χ‖ ≤ δ) :
    ClassCount e β c t η H M δ m := by
  intro ζ hζ U hu
  let _ : Finite (Fibre E m) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  let B := (finite_pairs ho hc hH t η).toFinset
  have hb (z : GenPair E) : z∈B ↔ z ∈ allPairs e β c t η H :=
    Set.Finite.mem_toFinset _
  let u := (hξ.unit hc hζ).unit
  have he : U = B.filter (fun z => ratio c m ξ z.2 = (u:Fibre E m)) := by
    ext z
    rw [hu,Finset.mem_filter,hb]
    constructor
    · rintro ⟨hp,hc',hw,hg⟩
      have h₀ : z ∈ allPairs e β c t η H := ⟨hp,hc',hw⟩
      exact ⟨h₀,(hξ.congr hc (pair_mem_base h₀) (primitive.mem hζ)).mpr hg⟩
    · rintro ⟨h₀,hg⟩
      exact ⟨h₀.1,h₀.2.1,h₀.2.2,(hξ.congr hc (pair_mem_base h₀) (primitive.mem hζ)).mp hg⟩
  rw [he]
  exact uniform_cell _ _ _ (hχ B hb) u


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiChannel
section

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


/-- Uniform unmasked angular sums with a primitive-module trivialization.
No class estimate is required: one reference ξ₀ per m suffices.  Its
existence here is only requested if any primitive class is queried. -/
def ChannelSW (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E)
    (c : Ideal (𝓞 E)) (t η : ℚ) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∀ j n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    (∃ ξ : 𝓞 E, primitive c m ξ) → ∃ ξ₀ : 𝓞 E, primitive c m ξ₀ ∧
      ∀ (B : Finset (GenPair E)),
        (∀ z, z∈B ↔ z ∈ allPairs e β c t η ((X:ℝ)/dilation K η e β)) →
        ∀ χ : MulChar (Fibre E m) ℂ,
          ‖takeCharacter (fun z : GenPair E => ratio c m ξ₀ z.2) lnWt B χ -
             trivialMain (W*(X:ℝ)^2) χ‖ ≤ C*(X:ℝ)^2 / Real.log X ^ n

theorem field_of_channel (hE : Module.finrank ℚ E = 2)
    (ho : 0 < orient e β) (hc : c ≠ 0) (ht : Strict K t η)
    (h : ChannelSW K e β c t η) :
    FieldSW K e β c t η := by
  obtain ⟨W,hW,hh⟩ := h
  refine ⟨W,hW,?_⟩
  intro j n
  obtain ⟨C,hC,h⟩ := hh j n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X hv hX
  intro m hm hx ζ hz
  obtain ⟨ξ,hξ,hχ⟩ := hv m hm hx ⟨ζ,hz⟩
  have hp : (0:ℝ)<X := by exact_mod_cast hX
  exact char_transfer hE ho hc (div_pos hp (dilation_pos ht e β)) hm hξ hχ ζ hz

def ChannelInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
  ∀ (K : ℕ), 32 ≤ K → 4 ∣ K → ∀ (β : 𝓞 E), rootEq K β →
  ∀ (e : ZBasis (𝓞 E)), 0 < orient e β →
  ∀ (c : Ideal (𝓞 E)), c ≠ 0 → ∀ t η : ℚ, Strict K t η → ChannelSW K e β c t η

theorem field_of_channels (h : ChannelInput) : FieldInput := by
  intro E _e _n hE K hk h4 β hβ e ho c hc t η ht
  exact field_of_channel hE ho hc ht (h E hE K hk h4 β hβ e ho c hc t η ht)

theorem selection_of_channels (h : ChannelInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_field (field_of_channels h) htail


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPell
section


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


/-- A positive period, not assumed to be a fundamental unit. Its size can
be chosen larger than the whole target in log coordinates. -/
def Period (σ τ : E →+* ℂ) (u : (𝓞 E)ˣ) (L : ℝ) : Prop :=
  0 < L ∧ σ (incl E u) = (Real.exp L:ℂ) ∧ τ (incl E u) = (Real.exp (-L):ℂ)

theorem arch_self (ho : 0 < orient e β) (r : ℝ) : arch e β r β = r := by
  have hx : dot (dualX e β) (coord e β) = 0 := by unfold dualX dot; ring
  have hy : dot (dualY e) (coord e β) = orient e β := by
    unfold dualY dot orient det;ring
  have hj : (orient e β:ℝ)≠0 := by exact_mod_cast ho.ne'
  simp [arch,chartReal,hx,hy,hj]

theorem pell_period (hk : 32 ≤ K) (h4 : 4 ∣ K) (hβ : rootEq K β)
    (hσ : σ (incl E β) = (plusRoot K:ℂ)) (hτ : τ (incl E β) = (minusRoot K:ℂ)) :
    ∃ u : (𝓞 E)ˣ, ∃ L : ℝ, Period σ τ u L := by
  let d := ((K:ℤ)-9)*(K-25:ℤ)
  have hd : 0 < d := mul_pos (by omega) (by omega)
  have hn : ¬ IsSquare d := by
    rintro ⟨a,ha⟩
    exact norm_discriminant_rat K (by exact_mod_cast hk) (by exact_mod_cast h4)
      ⟨(a:ℚ),by exact_mod_cast (show ((K:ℤ)-9)*(K-25:ℤ) = a*a from ha)⟩
  obtain ⟨z,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd hn
  let x := z.x; let y := z.y
  let D : 𝓞 E := 2*β+K-15
  have he : D^2 = (d:𝓞 E) := by
    unfold D d
    unfold rootEq at hβ
    push_cast
    linear_combination 4*hβ
  have hp : ((x:𝓞 E)+y*D) * ((x:𝓞 E)-y*D) = 1 := by
    rw [← sq_sub_sq,mul_pow,he,mul_comm ((y:𝓞 E)^2)]
    exact_mod_cast (show x^2-d*y^2=1 from z.prop)
  let u : (𝓞 E)ˣ := ⟨(x:𝓞 E)+y*D,(x:𝓞 E)-y*D,hp,(mul_comm _ _).trans hp⟩
  let s : ℝ := (x:ℝ)+y*gap K
  have hr : (1:ℝ) < s := lt_add_of_lt_of_pos
    (by exact_mod_cast (show 1<x from hx))
    (mul_pos (by exact_mod_cast (show 0<y from hy)) (gap_pos hk))
  refine ⟨u,Real.log s,Real.log_pos hr,?_,?_⟩
  · rw [Real.exp_log (zero_lt_one.trans hr)]
    change σ (incl E ((x:𝓞 E)+y*D)) = _
    unfold D s
    simp only [map_add,map_sub,map_ofNat,map_mul,map_intCast,map_natCast,hσ]
    unfold plusRoot
    push_cast
    ring
  · have hu : τ (incl E (↑u⁻¹ : 𝓞 E)) = (s:ℂ) := by
      change τ (incl E ((x:𝓞 E)-y*D)) = _
      unfold D s
      simp only [map_add,map_sub,map_ofNat,map_mul,map_intCast,map_natCast,hτ]
      unfold minusRoot
      push_cast
      ring
    rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans hr),Complex.ofReal_inv]
    apply mul_right_cancel₀ (show (s:ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans hr).ne')
    rw [inv_mul_cancel₀ (show (s:ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans hr).ne'),← hu,
      ← map_mul,← map_mul,Units.mul_inv,map_one,map_one]

theorem large_period {u : (𝓞 E)ˣ} {L : ℝ} (hu : Period σ τ u L) (T : ℝ) :
    ∃ v : (𝓞 E)ˣ, ∃ P : ℝ, T < P ∧ Period σ τ v P := by
  obtain ⟨hL,hσ,hτ⟩ := hu
  obtain ⟨n,hn⟩ := exists_nat_gt (max T 0/L)
  have hp := (div_lt_iff₀ hL).mp hn
  refine ⟨u^n,n*L,(le_max_left _ _).trans_lt hp,(le_max_right _ _).trans_lt hp,?_,?_⟩
  · rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hσ,Real.exp_nat_mul,Complex.ofReal_pow]
  · rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hτ,←mul_neg,Real.exp_nat_mul,Complex.ofReal_pow]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiMode
section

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


def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖=1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_add (x y : ℝ) : wave (x+y)=wave x*wave y := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_sub (x y : ℝ) : wave (x-y)=wave x/wave y := by
  simp only [wave,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem wave_cycle (i : ℤ) : wave (2*Real.pi*i)=1 := by
  unfold wave
  push_cast
  rw [show (2:ℂ)*↑Real.pi*i*Complex.I=↑i*(2*↑Real.pi*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I i

def dial (P : ℝ) (x : RP) : RP :=
  (Real.log x.1/P+1/2,Real.log |x.1*x.2|/P+1/2)

def undial (P : ℝ) (t : RP) : RP :=
  (Real.exp (P*(t.1-1/2)), -Real.exp (P*(t.2-t.1)))

def pts (σ τ : E →+* ℂ) (X : ℕ) (α : 𝓞 E) : RP :=
  ((X:ℝ)⁻¹) • points σ τ α

def twist (u : (𝓞 E)ˣ) (m : ℕ) (χ : MulChar (Fibre E m) ℂ) :=
  Complex.arg (χ (redO E m u))

def packet (i j : ℤ) (θ : ℝ) (p : RP) : ℂ :=
  wave ((2*Real.pi*i-θ)*p.1+2*Real.pi*j*p.2)

theorem twist_le (a : (𝓞 E)ˣ) (m : ℕ) (χ : MulChar (Fibre E m) ℂ) :
    |twist a m χ| ≤ Real.pi := Complex.abs_arg_le_pi _

theorem twist_exp (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (a : (𝓞 E)ˣ) (χ : MulChar (Fibre E m) ℂ) :
    wave (twist a m χ) = χ (redO E m a) := by
  let _ : Finite (Fibre E m) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  have hu : ‖χ (redO E m a)‖=1 :=
    unit_norm (Units.map (redO E m).toMonoidHom a) χ
  have hh := Complex.norm_mul_exp_arg_mul_I (χ (redO E m a))
  rw [hu, Complex.ofReal_one,one_mul] at hh
  exact hh

@[simp] theorem twist_one (u : (𝓞 E)ˣ) (m : ℕ) :
    twist u m (1 : MulChar (Fibre E m) ℂ)=0 := by
  unfold twist
  have hu : IsUnit (redO E m u) := Units.isUnit (Units.map (redO E m).toMonoidHom u)
  rw [MulChar.one_apply hu,Complex.arg_one]

theorem Period.slides {u : (𝓞 E)ˣ} {P : ℝ} (hu : Period σ τ u P) (X : ℕ) (α : 𝓞 E) :
    pts σ τ X (u*α) =
      (Real.exp P*(pts σ τ X α).1,Real.exp (-P)*(pts σ τ X α).2) := by
  simp only [pts,points,map_mul,hu.2.1,hu.2.2,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,
    Prod.smul_mk,smul_eq_mul]
  ext <;> dsimp <;> ring

theorem Period.dial_slide {u : (𝓞 E)ˣ} {P : ℝ} (hu : Period σ τ u P)
    (hx : (pts σ τ X α).1 ≠ 0) :
    dial P (pts σ τ X (u*α)) =
      ((dial P (pts σ τ X α)).1+1,(dial P (pts σ τ X α)).2) := by
  rw [hu.slides]
  have ee (x y : ℝ) : Real.exp P*x*(Real.exp (-P)*y)=x*y := by
    rw [mul_mul_mul_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  simp only [dial,ee,Real.log_mul (Real.exp_pos P).ne' hx,Real.log_exp,add_div,div_self hu.1.ne']
  congr 1
  ring

theorem Period.packet_invariant {u : (𝓞 E)ˣ} {P : ℝ} (hu : Period σ τ u P)
    (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (hc : c ≠ 0) (hξ : primitive c m ξ) (ha : α ∈ c) (hx : (pts σ τ X α).1 ≠ 0)
    (i j : ℤ) (χ : MulChar (Fibre E m) ℂ) :
    χ (ratio c m ξ (u*α)) * packet i j (twist u m χ) (dial P (pts σ τ X (u*α))) =
      χ (ratio c m ξ α) * packet i j (twist u m χ) (dial P (pts σ τ X α)) := by
  have hp (x y b : ℝ) : packet i j b (x+1,y) *wave b = packet i j b (x,y) := by
    simp only [packet,←wave_add]
    rw [show (2*Real.pi*i-b)*(x+1)+2*Real.pi*j*y+b =
      (2*Real.pi*i-b)*x+2*Real.pi*j*y+2*Real.pi*i by ring,wave_add,wave_cycle,mul_one]
  rw [hξ.scale hc ha,map_mul,hu.dial_slide hx,←twist_exp hE hm]
  rw [mul_comm (wave _),mul_assoc,mul_comm (wave _),hp]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFrame
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

def tile : Set RP := Set.Ico 0 1 ×ˢ Set.Ico 0 1

def unitSquare : Set RP := Set.Icc 0 1 ×ˢ Set.Icc 0 1

def core : Set RP := Set.Icc (1/4) (3/4) ×ˢ Set.Icc (1/4) (3/4)

def sheet (P : ℝ) : Set RP := undial P '' tile

def Fits (P : ℝ) (W : Set RP) : Prop :=
  ∀ z ∈ W, 0 < z.1 ∧ z.2 < 0 ∧ dial P z ∈ core

theorem mem_core {z : RP} (hz : z ∈ core) : z ∈ tile := by
  obtain ⟨⟨a,b⟩,c,d⟩ := hz
  exact ⟨⟨by linarith,by linarith⟩, by linarith,by linarith⟩

theorem mem_tile {z : RP} (hz : z ∈ tile) : z ∈ unitSquare :=
  ⟨Set.Ico_subset_Icc_self hz.1,Set.Ico_subset_Icc_self hz.2⟩

theorem dial_back {P : ℝ} (hP : 0 < P) (z : RP) :
    dial P (undial P z) = z := by
  unfold dial undial
  simp only [mul_neg,abs_neg,← Real.exp_add,abs_of_pos (Real.exp_pos _),Real.log_exp]
  ext <;> dsimp only <;> field_simp <;> ring

theorem back_dial {P : ℝ} (hP : 0 < P) {z : RP} (hx : 0 < z.1) (hy : z.2 < 0) :
    undial P (dial P z) = z := by
  have hh : P * (Real.log |z.1*z.2| / P + 1/2 - (Real.log z.1 / P + 1/2)) =
      Real.log |z.1*z.2| - Real.log z.1 := by field_simp; ring
  unfold dial undial
  dsimp only
  rw [hh,add_sub_cancel_right,mul_div_cancel₀ _ hP.ne',Real.exp_log hx,
    Real.exp_sub,Real.exp_log hx,abs_of_neg (mul_neg_of_pos_of_neg hx hy),
    Real.exp_log (neg_pos.mpr (mul_neg_of_pos_of_neg hx hy))]
  ext <;> first | rfl | field_simp

theorem frame_iff {P : ℝ} (hP : 0 < P) (z : RP) :
    z ∈ sheet P ↔ 0 < z.1 ∧ z.2 < 0 ∧ dial P z ∈ tile := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨Real.exp_pos _, neg_neg_of_pos (Real.exp_pos _), by rwa [dial_back hP]⟩
  · rintro ⟨hx,hy,hd⟩
    exact ⟨_,hd,back_dial hP hx hy⟩

theorem Fits.subset {P : ℝ} (hf : Fits P W) (hP : 0 < P) : W ⊆ sheet P := by
  intro z hz
  obtain ⟨hx,hy,hd⟩ := hf z hz
  exact (frame_iff hP _).2 ⟨hx,hy,mem_core hd⟩

theorem fit_period {P : ℝ} (hu : Period σ τ u₀ P) (hw : Quadrant W) :
    ∃ u : (𝓞 E)ˣ, ∃ P : ℝ, Period σ τ u P ∧ Fits P W := by
  let f (z : RP) := Real.log z.1
  let g (z : RP) := Real.log |z.1*z.2|
  have hi : ContinuousOn f W :=
    continuous_fst.continuousOn.log (fun z hz => (hw.2.2.2 z hz).1.ne')
  have hj : ContinuousOn g W :=
    (continuous_fst.mul continuous_snd).abs.continuousOn.log
      (fun z hz => abs_ne_zero.mpr (mul_ne_zero (hw.2.2.2 z hz).1.ne' (hw.2.2.2 z hz).2.ne))
  obtain ⟨A,ha⟩ := hw.1.exists_bound_of_continuousOn hi
  obtain ⟨B,hb⟩ := hw.1.exists_bound_of_continuousOn hj
  obtain ⟨u,L,hL,hl⟩ := large_period hu (4 * max A B)
  refine ⟨u,L,hl,?_⟩
  have h (x : ℝ) (hx : ‖x‖ ≤ max A B) : x/L+1/2 ∈ Set.Icc (1/4) (3/4) := by
    rw [Real.norm_eq_abs] at hx
    obtain ⟨a,b⟩ := abs_le.mp hx
    rw [Set.mem_Icc,← sub_le_iff_le_add,← le_sub_iff_add_le,le_div_iff₀ hl.1,div_le_iff₀ hl.1]
    constructor <;> linarith
  intro z hz
  exact ⟨(hw.2.2.2 z hz).1,(hw.2.2.2 z hz).2,
    h (f z) ((ha z hz).trans (le_max_left A B)),h (g z) ((hb z hz).trans (le_max_right A B))⟩

theorem angle_representative (u : ℝ) : ∃! n : ℤ, u+n ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨-⌊u⌋,?_,?_⟩
  · dsimp only
    rw [Int.cast_neg,←sub_eq_add_neg]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  · rintro n ⟨h₁,h₂⟩
    have h : ⌊u⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    omega


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiBox
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

def zframe (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) (P : ℝ) (X : ℕ) : Set (GenPair E) :=
  {z | Prime z.1 ∧ gen z.2=c*z.1 ∧ pts σ τ X z.2 ∈ sheet P}

def back (K : ℕ) (z : RP) : RP :=
  ((plusRoot K*z.2-minusRoot K*z.1)/gap K,(z.1-z.2)/gap K)

theorem real_points (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) (α : 𝓞 E) :
    points σ τ α = (arch e β (plusRoot K) α,arch e β (minusRoot K) α) := by
  simp [points,hσ,hτ]

theorem back_points (hK : 32 ≤ K)
    (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) (α : 𝓞 E) :
    back K (points σ τ α) = chartReal e β α := by
  rw [real_points hσ hτ α]
  have hp := (gap_pos hK).ne'
  ext <;> unfold back arch plusRoot minusRoot <;> dsimp only <;> field_simp <;> ring

theorem undo_pts (hX : 0 < X) (σ τ : E →+* ℂ) (α : 𝓞 E) :
    (X:ℝ) • pts σ τ X α = points σ τ α :=
  smul_inv_smul₀ (show (X:ℝ)≠0 by exact_mod_cast hX.ne') _

set_option maxHeartbeats 600000 in
theorem zframe_finite {P : ℝ} (hK : 32 ≤ K) (hX : 0 < X)
    (ho : 0 < orient e β) (hc : c ≠ 0)
    (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) :
    (zframe σ τ c P X).Finite := by
  let f (z : RP) := back K ((X:ℝ) • undial P z)
  have hf : Continuous f := by
    have hb : Continuous (back K) := by unfold back; fun_prop
    apply hb.comp
    have he : Continuous (undial P) := by unfold undial; fun_prop
    exact he.const_smul (X:ℝ)
  have hu : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hc'⟩ := hu.exists_bound_of_continuousOn
    (f:=fun z => f z - (0,1)) (hf.sub continuous_const).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt C
  apply (finite_pairs ho hc zero_lt_one 0 (n:ℚ)).subset
  intro z hz
  obtain ⟨w,hw,he⟩ := hz.2.2
  have hh := (hc' _ (mem_tile hw)).trans hn.le
  rw [show f w = chartReal e β z.2 by
    unfold f;rw [he,undo_pts hX,back_points hK hσ hτ]] at hh
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  refine ⟨hz.1,hz.2.1,?_⟩
  simpa only [Window,Inside,Rat.cast_natCast,Rat.cast_zero,div_one,chartReal,
    Prod.fst_sub,Prod.snd_sub] using hh

theorem target_points (hK : 32 ≤ K) (hX : 0 < X) (ht : Strict K t η)
    (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) (α : 𝓞 E) :
    pts σ τ X α ∈ target K t η (1/dilation K η e β) ↔
      Window e β t η ((X:ℝ)/dilation K η e β) α := by
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  rw [←target_mem hK (div_pos hx (dilation_pos ht e β)) α t η,
    ←real_points hσ hτ α,← target_hom]
  constructor
  · exact fun h => ⟨_,h,undo_pts hX σ τ α⟩
  · rintro ⟨z,hz,he⟩
    unfold pts
    rwa [←he,inv_smul_smul₀ hx.ne']


theorem points_norm (hs : PlacePair σ τ) (z : 𝓞 E) :
    |(points σ τ z).1 * (points σ τ z).2| = Ideal.absNorm (gen z) := by
  have hu : (univ : Finset (E →+* ℂ)) = {σ,τ} := by
    ext f
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact hs.2.1 _
  have he : ((Algebra.norm ℤ z:ℤ):ℂ)=σ (incl E z)*τ (incl E z) := by
    have hq := Algebra.norm_eq_prod_embeddings ℚ ℂ (z:E)
    rw [eq_ratCast] at hq
    rw [← Rat.cast_intCast (α:=ℂ),Algebra.coe_norm_int,hq]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
      (fun f => f (incl E z)) (fun φ => φ (z:E)) (fun _ => rfl)]
    rw [hu,prod_pair hs.1]
  have hr := congrArg Complex.re he
  simp only [Complex.intCast_re,Complex.mul_re,(hs.2.2 z).1,zero_mul,sub_zero] at hr
  rw [gen,Ideal.absNorm_span_singleton,Nat.cast_natAbs,Int.cast_abs]
  exact congrArg abs hr.symm

theorem radial_norm {I : Ideal (𝓞 E)} (hp : PlacePair σ τ) (X : ℕ)
    (h : gen α = c*I) :
    |(pts σ τ X α).1 * (pts σ τ X α).2| =
      (Ideal.absNorm c:ℝ)*Ideal.absNorm I / (X:ℝ)^2 := by
  simp only [pts,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_mul_mul_comm,←sq,abs_mul,abs_of_nonneg (sq_nonneg _),points_norm hp,h,map_mul]
  push_cast
  ring


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiOrbit
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

theorem zaction {P : ℝ} (hu : Period σ τ u₀ P)
    (X : ℕ) (α : 𝓞 E) (n : ℤ) :
    pts σ τ X ((↑(u₀^n):𝓞 E)*α) =
      (Real.exp (n*P)*(pts σ τ X α).1,Real.exp (-(n*P))*(pts σ τ X α).2) := by
  have h₁ (f : E →+* ℂ) :
      f (incl E ((↑(u₀^n)):𝓞 E)) = (f (incl E u₀))^n := by
    let F := Units.map (f.comp (incl E)).toMonoidHom
    change ((F (u₀^n) : ℂˣ):ℂ) = ((F u₀:ℂˣ):ℂ)^n
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
  have hex (x : ℝ) : Real.exp x ^ n = Real.exp (n*x) := by
    rw [← Real.exp_log (zpow_pos (Real.exp_pos x) n),Real.log_zpow,Real.log_exp]
  simp only [pts,points,map_mul,h₁,hu.2.1,hu.2.2,←Complex.ofReal_zpow,hex,
    mul_neg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Prod.smul_mk,smul_eq_mul]
  ext <;> dsimp <;> ring

theorem angle_slide {P : ℝ} (hu : Period σ τ u₀ P) {X : ℕ}
    (hx : (pts σ τ X α).1 ≠ 0) (n : ℤ) :
    dial P (pts σ τ X ((↑(u₀^n):𝓞 E)*α)) =
      ((dial P (pts σ τ X α)).1+n,(dial P (pts σ τ X α)).2) := by
  rw [zaction hu]
  have ee (x y a : ℝ) : Real.exp a*x*(Real.exp (-a)*y)=x*y := by
    rw [mul_mul_mul_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  simp only [dial,ee,Real.log_mul (Real.exp_pos _).ne' hx,Real.log_exp,add_div,
    mul_div_cancel_right₀ _ hu.1.ne']
  congr 1
  ring

theorem frame_orbit {P : ℝ} (hu : Period σ τ u₀ P) {X : ℕ}
    (hx : 0 < (pts σ τ X α).1) (hy : (pts σ τ X α).2 < 0)
    (hs : (dial P (pts σ τ X α)).2 ∈ Set.Ico (0:ℝ) 1) :
    ∃! n : ℤ, pts σ τ X ((↑(u₀^n):𝓞 E)*α) ∈ sheet P := by
  have he (n : ℤ) : pts σ τ X ((↑(u₀^n):𝓞 E)*α) ∈ sheet P ↔
      (dial P (pts σ τ X α)).1+n ∈ Set.Ico (0:ℝ) 1 := by
    rw [frame_iff hu.1,angle_slide hu hx.ne',zaction hu]
    have h₁ := mul_pos (Real.exp_pos (n*P)) hx
    have h₂ := mul_neg_of_pos_of_neg (Real.exp_pos (-(n*P))) hy
    exact ⟨fun h => h.2.2.1,fun h => ⟨h₁,h₂,h,hs⟩⟩
  simp_rw [he]
  exact angle_representative _


theorem Period.packet_zpow {P : ℝ} (hu : Period σ τ u₀ P)
    (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (hc : c ≠ 0) (hξ : primitive c m ξ) (ha : α ∈ c) (hx : (pts σ τ X α).1 ≠ 0)
    (i j : ℤ) (χ : MulChar (Fibre E m) ℂ) (n : ℤ) :
    χ (ratio c m ξ ((↑(u₀^n):𝓞 E)*α)) *
      packet i j (twist u₀ m χ) (dial P (pts σ τ X ((↑(u₀^n):𝓞 E)*α))) =
      χ (ratio c m ξ α) * packet i j (twist u₀ m χ) (dial P (pts σ τ X α)) := by
  let g (n : ℤ) :=
    χ (ratio c m ξ ((↑(u₀^n):𝓞 E)*α)) *
      packet i j (twist u₀ m χ) (dial P (pts σ τ X ((↑(u₀^n):𝓞 E)*α)))
  have h₁ (l : ℤ) : g (l+1)=g l := by
    have h' : (pts σ τ X ((↑(u₀^l):𝓞 E)*α)).1 ≠ 0 := by
      rw [zaction hu]; exact mul_ne_zero (Real.exp_pos _).ne' hx
    unfold g
    rw [zpow_add,zpow_one,mul_comm _ u₀,Units.val_mul,mul_assoc]
    exact hu.packet_invariant hE hm hc hξ (c.mul_mem_left _ ha) h' i j χ
  change g n = _
  induction n using Int.induction_on with
  | zero => simp [g]
  | succ n ih => exact (h₁ n).trans ih
  | pred n ih =>
    have h := h₁ (-(n:ℤ)-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiTransport
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

def posUnit (σ τ : E →+* ℂ) (a : (𝓞 E)ˣ) : Prop :=
  0 < (points σ τ a).1 ∧ 0 < (points σ τ a).2

theorem points_mul (hp : PlacePair σ τ) (y z : 𝓞 E) :
    points σ τ (y*z) =
      ((points σ τ y).1*(points σ τ z).1,(points σ τ y).2*(points σ τ z).2) := by
  simp only [points,map_mul,Complex.mul_re,(hp.2.2 y).1,(hp.2.2 y).2,zero_mul,sub_zero]

theorem slide_pts (hp : PlacePair σ τ) (X : ℕ) (y z : 𝓞 E) :
    pts σ τ X (y*z) =
      ((points σ τ y).1*(pts σ τ X z).1,(points σ τ y).2*(pts σ τ X z).2) := by
  rw [pts,points_mul hp]
  simp only [pts,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ext <;> dsimp <;> ring

theorem posUnit.prod {a : (𝓞 E)ˣ} (ha : posUnit σ τ a) (hp : PlacePair σ τ) :
    (points σ τ a).1*(points σ τ a).2 = 1 := by
  have h : gen (a:𝓞 E) = 1 := by
    rw [gen,Ideal.one_eq_top]; exact Ideal.span_singleton_eq_top.mpr a.isUnit
  rw [←abs_of_pos (mul_pos ha.1 ha.2),points_norm hp,h,map_one,Nat.cast_one]

theorem posUnit.logprod {a : (𝓞 E)ˣ} (ha : posUnit σ τ a)
    (hp : PlacePair σ τ) {P : ℝ} (hx : (pts σ τ X α).1 ≠ 0) :
    dial P (pts σ τ X (a*α)) =
      ((dial P (pts σ τ X α)).1+Real.log (points σ τ a).1/P,(dial P (pts σ τ X α)).2) := by
  rw [slide_pts hp]
  have he (x y : ℝ) :
      (points σ τ a).1*x*((points σ τ a).2*y)=x*y := by
    rw [mul_mul_mul_comm,ha.prod hp,one_mul]
  simp only [dial,he,Real.log_mul ha.1.ne' hx,add_div]
  congr 1
  ring

def factor (σ τ : E →+* ℂ) (P : ℝ) (u a : (𝓞 E)ˣ) (m : ℕ)
    (χ : MulChar (Fibre E m) ℂ) (i : ℤ) :=
  χ (redO E m a) * wave ((2*Real.pi*i-twist u m χ)*(Real.log (points σ τ a).1/P))

def mode (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) (m : ℕ)
    (ξ : 𝓞 E) (χ : MulChar (Fibre E m) ℂ) (i j : ℤ) (X : ℕ) (α : 𝓞 E) :=
  χ (ratio c m ξ α) * packet i j (twist u m χ) (dial P (pts σ τ X α))

theorem posUnit.transports {a : (𝓞 E)ˣ} (ha : posUnit σ τ a) (hp : PlacePair σ τ)
    (hc : c ≠ 0) (hξ : primitive c m ξ) (hα : α ∈ c) (hx : (pts σ τ X α).1 ≠ 0)
    (P : ℝ) (u : (𝓞 E)ˣ) (i j : ℤ) (χ : MulChar (Fibre E m) ℂ) :
    mode σ τ P u c m ξ χ i j X (a*α) =
      factor σ τ P u a m χ i * mode σ τ P u c m ξ χ i j X α := by
  unfold mode factor packet
  rw [ha.logprod hp hx,hξ.scale hc hα,map_mul]
  simp only [mul_add]
  rw [show ∀ b d f : ℝ, b+d+f=d+(b+f) from fun _ _ _ => by ring,wave_add]
  ring


def act (a : (𝓞 E)ˣ) (z : GenPair E) : GenPair E := (z.1,(a:𝓞 E)*z.2)

theorem act_act (a b : (𝓞 E)ˣ) (z : GenPair E) :
    act a (act b z) = act (a*b) z := by simp [act,mul_assoc]

@[simp] theorem act_one (z : GenPair E) : act 1 z=z := by simp [act]

theorem act_gen (a : (𝓞 E)ˣ) (z : GenPair E) :
    gen (act a z).2 = gen z.2 := by
  unfold act gen
  change Ideal.span {((a:𝓞 E)*z.2)} = _
  have he : gen (a:𝓞 E) = 1 := by
    rw [gen,Ideal.one_eq_top]; exact Ideal.span_singleton_eq_top.mpr a.isUnit
  rw [←Ideal.span_singleton_mul_span_singleton,show Ideal.span {(a:𝓞 E)} = 1 from he,one_mul]

theorem sheet_unique {P : ℝ} {z : GenPair E} (hu : Period σ τ u₀ P)
    (hz : z ∈ zframe σ τ c P X) {n : ℤ}
    (he : act (u₀^n) z ∈ zframe σ τ c P X) : n=0 := by
  obtain ⟨hx,hy,h⟩ := (frame_iff hu.1 _).mp hz.2.2
  apply (frame_orbit hu hx hy h.2).unique
  · exact he.2.2
  · simpa using hz.2.2

theorem turns {P : ℝ} {z : GenPair E} {a : (𝓞 E)ˣ}
    (hp : PlacePair σ τ) (hu : Period σ τ u₀ P) (ha : posUnit σ τ a)
    (hz : z ∈ zframe σ τ c P X) :
    ∃ n : ℤ, act (u₀^n) (act a z) ∈ zframe σ τ c P X := by
  obtain ⟨hx,hy,h⟩ := (frame_iff hu.1 _).mp hz.2.2
  have hsign : 0 < (pts σ τ X ((a:𝓞 E)*z.2)).1 ∧ (pts σ τ X ((a:𝓞 E)*z.2)).2 < 0 := by
    rw [slide_pts hp]; exact ⟨mul_pos ha.1 hx,mul_neg_of_pos_of_neg ha.2 hy⟩
  have hrad : (dial P (pts σ τ X ((a:𝓞 E)*z.2))).2 ∈ Set.Ico (0:ℝ) 1 := by
    rw [ha.logprod hp hx.ne']; exact h.2
  obtain ⟨n,hn⟩ := (frame_orbit hu hsign.1 hsign.2 hrad).exists
  exact ⟨n,hz.1,by rw [act_gen,act_gen]; exact hz.2.1,hn⟩

theorem turn_inj {P : ℝ} {x y : GenPair E} {a : (𝓞 E)ˣ}
    (hu : Period σ τ u₀ P)
    (hx : x ∈ zframe σ τ c P X) (hy : y ∈ zframe σ τ c P X) {r s : ℤ}
    (he : act (u₀^r) (act a x) = act (u₀^s) (act a y)) : x=y := by
  have he' := congrArg (act (a⁻¹*(u₀^s)⁻¹)) he
  simp only [act_act] at he'
  have hr : a⁻¹ * (u₀ ^ s)⁻¹ * (u₀ ^ r * a) = u₀^(r-s) := by
    rw [zpow_sub,mul_assoc,mul_comm (u₀ ^ r) a,mul_left_comm _ a,
      inv_mul_cancel_left,mul_comm]
  have hs : a⁻¹ * (u₀ ^ s)⁻¹ * (u₀ ^ s * a) = 1 := by rw [mul_assoc,inv_mul_cancel_left,inv_mul_cancel]
  rw [hr,hs,act_one] at he'
  have hs' := sheet_unique hu hx (show act (u₀^(r-s)) x ∈ zframe σ τ c P X by rw [he']; exact hy)
  rwa [hs',zpow_zero,act_one] at he'


def admissible (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ)
    (χ : MulChar (Fibre E m) ℂ) (i : ℤ) : Prop :=
  ∀ a : (𝓞 E)ˣ, posUnit σ τ a → factor σ τ P u a m χ i = 1

theorem vanish_incompatible {P : ℝ} {i j : ℤ} (hp : PlacePair σ τ)
    (hu : Period σ τ u₀ P)
    (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (hc : c ≠ 0) (hξ : primitive c m ξ)
    {U : Finset (GenPair E)} (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P X)
    {χ : MulChar (Fibre E m) ℂ} (hx : ¬admissible σ τ P u₀ m χ i)
    (w : Ideal (𝓞 E) → ℂ) :
    ∑ z ∈ U, mode σ τ P u₀ c m ξ χ i j X z.2 * w z.1 = 0 := by
  unfold admissible at hx
  push Not at hx
  obtain ⟨a,ha,hne⟩ := hx
  have ht (z : GenPair E) : ∃ n : ℤ,
      z ∈ U → act (u₀^n) (act a z) ∈ U := by
    by_cases h : z ∈ U
    · obtain ⟨n,hn⟩ := turns hp hu ha ((hf z).mp h)
      exact ⟨n,fun _ => (hf _).mpr hn⟩
    · exact ⟨0,fun k => False.elim (h k)⟩
  choose n hn using ht
  let F (z : GenPair E) := act (u₀^(n z)) (act a z)
  have hmap : Set.MapsTo F U U := fun z hz => hn z hz
  have hi : Set.InjOn F U := fun z hz y hy h =>
    turn_inj hu ((hf _).mp hz) ((hf _).mp hy) h
  have hs := Finset.surjOn_of_injOn_of_card_le F hmap hi le_rfl
  refine eq_zero_of_mul_eq_self_left hne ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij F hmap hi hs ?_
  intro z hz
  have h := (hf _).mp hz
  have hmem : z.2 ∈ c :=
    (Ideal.span_singleton_le_iff_mem c).mp (h.2.1.le.trans Ideal.mul_le_left)
  have hz₀ := ((frame_iff hu.1 _).mp h.2.2).1
  have hv : (pts σ τ X ((a:𝓞 E)*z.2)).1 ≠ 0 := by
    rw [slide_pts hp]; exact (mul_pos ha.1 hz₀).ne'
  rw [←mul_assoc,←ha.transports hp hc hξ hmem hz₀.ne']
  unfold mode F act
  dsimp only
  rw [hu.packet_zpow hE hm hc hξ (c.mul_mem_left _ hmem) hv]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiRay
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

theorem pos_associated {P : ℝ} (hp : PlacePair σ τ) (hP : 0 < P)
    {x y : GenPair E} (hx : x ∈ zframe σ τ c P X)
    (hy : y ∈ zframe σ τ c P X) (hi : x.1=y.1) :
    ∃ a : (𝓞 E)ˣ, posUnit σ τ a ∧ (a:𝓞 E)*x.2=y.2 := by
  have he : gen x.2 = gen y.2 := by rw [hx.2.1,hy.2.1,hi]
  obtain ⟨a,ha⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  rw [mul_comm] at ha
  refine ⟨a,?_,ha⟩
  obtain ⟨xx,xy,-⟩ := (frame_iff hP _).mp hx.2.2
  obtain ⟨yx,yy,-⟩ := (frame_iff hP _).mp hy.2.2
  rw [←ha,slide_pts hp] at yx yy
  exact ⟨pos_of_mul_pos_left yx xx.le,
    pos_of_mul_pos_left (show 0 < (points σ τ a).2 * (-(pts σ τ X x.2).2) by rw [mul_neg]; exact neg_pos.mpr yy) (neg_nonneg.mpr xy.le)⟩

theorem admissible.same {P : ℝ} (hp : PlacePair σ τ) (hP : 0 < P)
    (hc : c ≠ 0) (hξ : primitive c m ξ)
    {x y : GenPair E} (hx : x ∈ zframe σ τ c P X)
    (hy : y ∈ zframe σ τ c P X) (hi : x.1=y.1) {i : ℤ} (j : ℤ)
    {χ : MulChar (Fibre E m) ℂ} (ha : admissible σ τ P u₀ m χ i) :
    mode σ τ P u₀ c m ξ χ i j X x.2 = mode σ τ P u₀ c m ξ χ i j X y.2 := by
  obtain ⟨a,hu,he⟩ := pos_associated hp hP hx hy hi
  have hmem : x.2 ∈ c :=
    (Ideal.span_singleton_le_iff_mem c).mp (hx.2.1.le.trans Ideal.mul_le_left)
  rw [← he,hu.transports hp hc hξ hmem ((frame_iff hP _).mp hx.2.2).1.ne',
    ha a hu,one_mul]

theorem admissible.sum {P : ℝ} (hp : PlacePair σ τ) (hP : 0 < P)
    (hc : c ≠ 0) (hξ : primitive c m ξ) {U : Finset (GenPair E)}
    (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P X)
    {i : ℤ} (j : ℤ) {χ : MulChar (Fibre E m) ℂ}
    (ha : admissible σ τ P u₀ m χ i)
    {I : Ideal (𝓞 E)} (α : 𝓞 E) (hz : (I,α) ∈ U) :
    ∑ z ∈ U.filter (fun z => z.1=I), mode σ τ P u₀ c m ξ χ i j X z.2 =
      ((U.filter (fun z => z.1=I)).card:ℂ) * mode σ τ P u₀ c m ξ χ i j X α := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro z hz'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz'
  exact ha.same hp hP hc hξ ((hf z).mp h₁) ((hf _).mp hz) h₂ j


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiUnitIndex
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

def basisUnits (σ τ : E →+* ℂ) (P : ℝ) :=
  {a : (𝓞 E)ˣ | posUnit σ τ a ∧ Real.log (points σ τ a).1/P ∈ Set.Ico (0:ℝ) 1}

theorem unit_zaction {P : ℝ} (hu : Period σ τ u₀ P) (a : (𝓞 E)ˣ) (n : ℤ) :
    points σ τ (↑(u₀^n*a) : 𝓞 E) =
      (Real.exp (n*P)*(points σ τ a).1,Real.exp (-(n*P))*(points σ τ a).2) := by
  simpa [pts] using zaction hu 1 a n

theorem unit_shift {P : ℝ} (hu : Period σ τ u₀ P)
    {a : (𝓞 E)ˣ} (ha : posUnit σ τ a) (n : ℤ) :
    u₀^n*a ∈ basisUnits σ τ P ↔ Real.log (points σ τ a).1/P+n ∈ Set.Ico (0:ℝ) 1 := by
  change (0 < (points σ τ (↑(u₀^n*a) : 𝓞 E)).1 ∧
    0 < (points σ τ (↑(u₀^n*a) : 𝓞 E)).2) ∧ Real.log (points σ τ (↑(u₀^n*a) : 𝓞 E)).1/P ∈ Set.Ico (0:ℝ) 1 ↔ _
  rw [unit_zaction hu]
  simp only [Real.log_mul (Real.exp_pos _).ne' ha.1.ne', Real.log_exp,add_div,
    mul_div_cancel_right₀ _ hu.1.ne',add_comm (n:ℝ),
    mul_pos (Real.exp_pos _) ha.1,mul_pos (Real.exp_pos _) ha.2,true_and]

theorem unit_unique {P : ℝ} (hu : Period σ τ u₀ P) {a : (𝓞 E)ˣ}
    (ha : posUnit σ τ a) :
    ∃! n : ℤ, u₀^n*a ∈ basisUnits σ τ P := by
  simp_rw [unit_shift hu ha]
  exact angle_representative _

theorem frame_ne {P : ℝ} (hP : 0 < P) {z : GenPair E}
    (hz : z ∈ zframe σ τ c P X) : z.2 ≠ 0 := by
  have h := ((frame_iff hP _).mp hz.2.2).1
  intro he
  simp [pts,points,he] at h

def multiplicity (σ τ : E →+* ℂ) (P : ℝ) := Nat.card (basisUnits σ τ P)

theorem count_generators {P : ℝ} (hp : PlacePair σ τ) (hu : Period σ τ u₀ P)
    {U : Finset (GenPair E)} (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P X)
    {z : GenPair E} (hz : z ∈ U) :
    (U.filter (fun x => x.1=z.1)).card = multiplicity σ τ P := by
  let V := U.filter (fun x => x.1=z.1)
  have hx := (hf z).mp hz
  have ha (a : basisUnits σ τ P) :
      ∃ n : ℤ, act (u₀^n) (act a.1 z) ∈ V := by
    obtain ⟨n,hn⟩ := turns hp hu a.2.1 hx
    exact ⟨n,mem_filter.mpr ⟨(hf _).mpr hn,rfl⟩⟩
  choose n hn using ha
  let F (a : basisUnits σ τ P) : V := ⟨_,hn a⟩
  have hh : Function.Bijective F := by
    constructor
    · intro a b h
      have he : act (u₀^(n a)) (act a.1 z) = act (u₀^(n b)) (act b.1 z) :=
        congrArg Subtype.val h
      rw [act_act,act_act] at he
      have he' : u₀^n a * a.1 = u₀^n b * b.1 :=
        Units.ext (mul_right_cancel₀ (frame_ne hu.1 hx) (congrArg Prod.snd he))
      have ht : u₀^(n a - n b)*a.1 = b.1 := by
        rw [zpow_sub,mul_comm _ ((u₀^n b)⁻¹),mul_assoc,he',inv_mul_cancel_left]
      have ht' : n a-n b = 0 :=
        (unit_unique hu a.2.1).unique (by rw [ht]; exact b.2) (by simp)
      rw [ht',zpow_zero,one_mul] at ht
      exact Subtype.ext ht
    · intro y
      obtain ⟨hy,hj⟩ := mem_filter.mp y.2
      obtain ⟨a,ha,he⟩ := pos_associated hp hu.1 hx ((hf _).mp hy) hj.symm
      have hy' : act a z = y.1 := Prod.ext hj.symm he
      obtain ⟨s,hs⟩ := (unit_unique hu ha).exists
      let b : basisUnits σ τ P := ⟨_,hs⟩
      have hb : (F b).val = act (u₀^(n b+s)) y.1 := by
        change act (u₀^n b) (act (u₀^s*a) z) = _
        rw [←hy',zpow_add,act_act,act_act,mul_assoc]
      have ht : n b+s = 0 := sheet_unique hu ((hf _).mp hy) (by
        rw [←hb]; exact (hf _).mp (mem_filter.mp (hn b)).1)
      rw [ht,zpow_zero,act_one] at hb
      exact ⟨b,Subtype.ext hb⟩
  have hd := Nat.card_congr (Equiv.ofBijective F hh)
  rw [Nat.card_eq_fintype_card (α:=V),Fintype.card_coe] at hd
  exact hd.symm


def primeRep (U : Finset (GenPair E)) (I : Ideal (𝓞 E)) :=
  if h : ∃ a : 𝓞 E, (I,a) ∈ U then h.choose else 0

theorem primeRep_mem {I : Ideal (𝓞 E)} {U : Finset (GenPair E)} (h : I ∈ U.image Prod.fst) :
    (I,primeRep U I) ∈ U := by
  have hh : ∃ a : 𝓞 E, (I,a) ∈ U := by
    obtain ⟨⟨_,a⟩,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨a,ha⟩
  rw [primeRep,dite_eq_left hh]
  exact hh.choose_spec

def primeMode (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) (m : ℕ)
    (ξ : 𝓞 E) (χ : MulChar (Fibre E m) ℂ) (i j : ℤ) (X : ℕ)
    (U : Finset (GenPair E)) : ℂ :=
  if admissible σ τ P u m χ i then
    multiplicity σ τ P * ∑ I ∈ U.image Prod.fst,
      mode σ τ P u c m ξ χ i j X (primeRep U I) * Real.log (Ideal.absNorm I)
  else 0

/-- Exact descent, including unit-index multiplicity. No requirement of a
fundamental unit, no assumption that the primitive fibre c/(m)c is the ring. -/
theorem primeMode_eq {P : ℝ} (hp : PlacePair σ τ) (hu : Period σ τ u₀ P)
    (hE : Module.finrank ℚ E = 2) (hm : 0 < m) (hc : c ≠ 0)
    (hξ : primitive c m ξ)
    {U : Finset (GenPair E)} (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P X)
    (χ : MulChar (Fibre E m) ℂ) (i j : ℤ) :
    ∑ z ∈ U, mode σ τ P u₀ c m ξ χ i j X z.2 * lnWt z =
      primeMode σ τ P u₀ c m ξ χ i j X U := by
  unfold primeMode
  split
  · rename_i ha
    rw [←sum_fiberwise_of_maps_to (s:=U) (t:=U.image Prod.fst) (g:=Prod.fst)
      (fun z hz => mem_image_of_mem _ hz),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hi
    have h := primeRep_mem hi
    have hs := ha.sum hp hu.1 hc hξ hf j _ h
    rw [count_generators hp hu hf h] at hs
    rw [←mul_assoc,←hs,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    rw [lnWt,(mem_filter.mp hz).2]
  · rename_i ha
    exact vanish_incompatible hp hu hE hm hc hξ hf ha
      (fun I => (Real.log (Ideal.absNorm I):ℂ))


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFejer
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

def trig (i : ℤ) (x : ℝ) := wave (2*Real.pi*i*x)

theorem wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,mul_neg,neg_mul]

theorem trig_add (i : ℤ) (x y : ℝ) :
    trig i (x+y) = trig i x * trig i y := by
  unfold trig
  rw [mul_add,wave_add]

theorem trig_sub (i : ℤ) (x y : ℝ) :
    trig i (x-y) = trig i x * trig (-i) y := by
  unfold trig
  rw [←wave_add,Int.cast_neg]
  congr 1
  ring

@[simp] theorem trig_zero (x : ℝ) : trig 0 x = 1 := by simp [trig]

@[simp] theorem trig_norm (i : ℤ) (x : ℝ) : ‖trig i x‖ = 1 := wave_norm _

theorem trig_cont (i : ℤ) : Continuous (trig i) := by unfold trig wave; fun_prop

theorem trig_conj (i : ℤ) (x : ℝ) : conj (trig i x) = trig (-i) x := by
  simp [trig,wave_conj]

theorem trig_freq (i j : ℤ) (x : ℝ) :
    trig (i+j) x = trig i x * trig j x := by
  unfold trig
  rw [←wave_add,Int.cast_add]
  congr 1
  ring

theorem unit_trig_int (i : ℤ) :
    ∫ x in Set.Icc (0:ℝ) 1, trig i x = if i=0 then 1 else 0 := by
  by_cases h : i=0
  · simp [h,Real.volume_real_Icc]
  rw [ite_eq_right h,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one]
  let c := (2:ℂ)*Real.pi*(i:ℂ)*Complex.I
  have hc : c ≠ 0 := by
    unfold c
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hi : (i:ℂ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hi) Complex.I_ne_zero
  have he : trig i = fun x : ℝ => Complex.exp (c*x) := by
    ext x : 1
    unfold trig wave c
    push_cast
    congr 1
    ring
  have he' : Complex.exp c = 1 := by
    simpa [wave,c] using wave_cycle i
  rw [he,integral_exp_mul_complex hc]
  simp [he']

theorem unit_trig_shift (i : ℤ) (z : ℝ) :
    ∫ x in Set.Icc (0:ℝ) 1, trig i (z-x) = if i=0 then 1 else 0 := by
  simp_rw [trig_sub]
  rw [integral_const_mul,unit_trig_int]
  by_cases h : i=0 <;> simp [h]

def dirSum (n : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range n, trig i x

def fejer (n : ℕ) (x : ℝ) : ℝ := ‖dirSum n x‖^2/n

theorem fejer_ge (n : ℕ) (x : ℝ) : 0 ≤ fejer n x := by unfold fejer; positivity

theorem fejer_cont (n : ℕ) : Continuous (fejer n) := by
  unfold fejer dirSum
  have h : Continuous (fun x => ∑ i ∈ range n, trig i x) :=
    continuous_finsetSum _ (fun i _ => trig_cont i)
  exact (h.norm.pow 2).div_const _

theorem fejer_expand (n : ℕ) (x : ℝ) :
    (fejer n x:ℂ) = ((n:ℂ)⁻¹) * ∑ i ∈ range n, ∑ j ∈ range n, trig (i-(j:ℤ)) x := by
  rw [fejer,←Complex.normSq_eq_norm_sq, Complex.ofReal_div,←Complex.mul_conj,
    Complex.ofReal_natCast,div_eq_inv_mul]
  simp only [dirSum,map_sum,trig_conj,Finset.sum_mul,Finset.mul_sum,←trig_freq,sub_eq_add_neg]
  exact Finset.sum_comm

theorem fejer_integral {n : ℕ} (hn : 0 < n) (z : ℝ) :
    ∫ x in Set.Icc (0:ℝ) 1, fejer n (z-x) = 1 := by
  have hk (i j : ℕ) : Continuous (fun x => trig (i-(j:ℤ)) (z-x)) :=
    (trig_cont _).comp (continuous_const.sub continuous_id)
  have hki (i : ℕ) : Continuous (fun x => ∑ j ∈ range n, trig (i-(j:ℤ)) (z-x)) :=
    continuous_finsetSum _ (fun _ _ => hk i _)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,←integral_complex_ofReal]
  simp_rw [fejer_expand]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hki i).continuousOn.integrableOn_Icc)]
  have hi (i : ℕ) (h : i ∈ range n) :
      ∫ x in Set.Icc (0:ℝ) 1, ∑ j ∈ range n, trig (i-(j:ℤ)) (z-x) = 1 := by
    rw [integral_finsetSum _ (fun j _ => (hk i j).continuousOn.integrableOn_Icc)]
    simp [unit_trig_shift,sub_eq_zero,h]
  rw [Finset.sum_congr rfl hi,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne')]

theorem fejer_tail (n : ℕ) (x : ℝ) :
    fejer n x * ‖trig 1 x - 1‖^2 ≤ 4 / (n:ℝ) := by
  have he (j : ℕ) : trig (j:ℤ) x = trig 1 x ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,trig_freq,ih,pow_succ]
  have hb : ‖dirSum n x * (trig 1 x - 1)‖ ≤ 2 := by
    simp_rw [dirSum,he]
    rw [geom_sum_mul]
    apply (norm_sub_le _ _).trans
    simp
    norm_num
  rw [fejer,div_mul_eq_mul_div,←mul_pow,←norm_mul]
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (dirSum n x * (trig 1 x - 1))])
    (Nat.cast_nonneg _)


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiChord
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

def chord (x : ℝ) := ‖trig 1 x - 1‖
def bend (x : ℝ) := 1/2 - |x-1/2|

theorem bend_ge {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bend x := by
  unfold bend
  exact sub_nonneg.mpr (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)

theorem bend_le_chord {x : ℝ} (hx : |x| ≤ 1) : bend |x| ≤ chord x := by
  have hp := Real.pi_pos
  have hh := bend_ge (show |x| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _,hx⟩)
  have h₁ : Real.pi * bend |x| ≤ Real.pi / 2 := by
    unfold bend
    nlinarith [mul_nonneg hp.le (abs_nonneg (|x|-1/2))]
  have hs := Real.mul_le_sin (mul_nonneg hp.le hh) h₁
  have hc : Real.sin (Real.pi * bend |x|) = Real.sin (Real.pi * |x|) := by
    unfold bend
    rw [mul_sub,mul_one_div,Real.sin_pi_div_two_sub,
      ←abs_of_pos hp, ← abs_mul,Real.cos_abs, abs_of_pos hp]
    rw [mul_sub,mul_one_div,←Real.sin_pi_div_two_sub,
      show Real.pi / 2 - (Real.pi * |x| - Real.pi / 2) = Real.pi - Real.pi * |x| by ring,
      Real.sin_pi_sub]
  have he : (2/Real.pi)*(Real.pi*bend |x|)=2*bend |x| := by field_simp
  rw [he,hc] at hs
  unfold chord trig wave
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    Int.cast_one,mul_one,show 2*Real.pi*x/2=Real.pi*x by ring,
    abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have ht : Real.sin (Real.pi * |x|) ≤ |Real.sin (Real.pi*x)| := by
    have hh' : Real.pi*|x|=|Real.pi*x| := by rw [abs_mul,abs_of_pos hp]
    rw [hh']
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (show |Real.pi*x| ≤ Real.pi by
      rw [abs_mul,abs_of_pos hp]; exact mul_le_of_le_one_right hp.le hx)]
  linarith

theorem wave_bound (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  have he : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,←wave_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,wave_norm,mul_one,wave,mul_comm _ Complex.I,←Real.norm_eq_abs]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  refine le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; linarith

def Taper (f : RP → ℂ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContinuousOn f unitSquare ∧
  (∀ z ∈ unitSquare, ‖f z‖ ≤ 1 ∧ ‖f z‖ ≤ L*bend z.1 ∧ ‖f z‖ ≤ L*bend z.2) ∧
  ∀ z ∈ unitSquare, ∀ w ∈ unitSquare, ‖f z-f w‖ ≤ L*(|z.1-w.1|+|z.2-w.2|)

theorem bend_bound {x a b L : ℝ} (hL : 0 ≤ L)
    (h₁ : a ≤ L*(b+x)) (h₂ : a ≤ L*(b+(1-x))) :
    a ≤ L*(b+bend x) := by
  unfold bend
  rw [mul_add, mul_sub, show L*|x-1/2| = |L*(x-1/2)| by rw [abs_mul,abs_of_nonneg hL]]
  have hh : |L*(x-1/2)| ≤ L*b+L*(1/2)-a := by
    rw [abs_le]; constructor <;> linarith
  linarith

theorem bend_sum (x y : ℝ) : bend x + bend y ≤ 1 - |x-y| := by
  have he : |x-y| ≤ |x-1/2|+|y-1/2| := by
    simpa using abs_sub (x-1/2) (y-1/2)
  unfold bend
  linarith

theorem Taper.chord_bound {f : RP → ℂ} {L : ℝ} (hf : Taper f L)
    {z w : RP} (hz : z ∈ unitSquare) (hw : w ∈ unitSquare) :
    ‖f z-f w‖ ≤ L*(chord (z.1-w.1)+chord (z.2-w.2)) := by
  have hx (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      |a-b| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have ht (x y : ℝ) (a : ‖f z‖ ≤ L*bend x) (b : ‖f w‖ ≤ L*bend y) :
      ‖f z-f w‖ ≤ L*(1-|x-y|) := by
    exact (norm_sub_le _ _).trans ((add_le_add a b).trans (by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (bend_sum _ _) hf.1))
  have h₁ := ht _ _ (hf.2.2.1 _ hz).2.1 (hf.2.2.1 _ hw).2.1
  have h₂ := ht _ _ (hf.2.2.1 _ hz).2.2 (hf.2.2.1 _ hw).2.2
  have he : ‖f z-f w‖ ≤ L*(|z.2-w.2|+bend |z.1-w.1|) := by
    apply bend_bound hf.1
    · rw [add_comm]; exact hf.2.2.2 z hz w hw
    · exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hf.1)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (bend_le_chord (hx _ _ hz.1 hw.1)) (bend_le_chord (hx _ _ hz.2 hw.2))) hf.1)
  apply bend_bound hf.1
  · rwa [add_comm]
  · exact h₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (bend_ge ⟨abs_nonneg _,hx _ _ hz.1 hw.1⟩)) hf.1)


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiConvolution
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

theorem cost_aux {x n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (ht : a*x^2 ≤ 4/n^2) :
    a*x ≤ 1/n*a+4/n := by
  have h₁ : x ≤ 1/n+n*x^2 := by
    field_simp
    nlinarith [sq_nonneg (n*x-1/2)]
  have h₂ := mul_le_mul_of_nonneg_left ht hn.le
  rw [show n*(4/n^2) = 4/n by field_simp] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ ha]

theorem kernel_cost (hn : 0 < n) (x : ℝ) :
    fejer (n^2) x * chord x ≤ (1/(n:ℝ))*fejer (n^2) x + 4/(n:ℝ) := by
  have ht := fejer_tail (n^2) x
  rw [Nat.cast_pow] at ht
  exact cost_aux (by exact_mod_cast hn) (fejer_ge _ _) ht

theorem square_prod (f g : ℝ → ℝ) :
    (∫ w in unitSquare, f w.1*g w.2) =
    (∫ x in Set.Icc (0:ℝ) 1, f x) * (∫ y in Set.Icc (0:ℝ) 1, g y) := by
  rw [unitSquare,Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_mul]

theorem square_compact : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
theorem square_measurable : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc

def kernel (n : ℕ) (z w : RP) := fejer (n^2) (z.1-w.1)*fejer (n^2) (z.2-w.2)

theorem kernel_cont (n : ℕ) (z : RP) : Continuous (kernel n z) :=
  ((fejer_cont _).comp (continuous_const.sub continuous_fst)).mul
    ((fejer_cont _).comp (continuous_const.sub continuous_snd))

theorem kernel_one (hn : 0 < n) (z : RP) :
    (∫ w in unitSquare, kernel n z w) = 1 := by
  unfold kernel
  rw [square_prod (fun x => fejer (n^2) (z.1-x)) (fun y => fejer (n^2) (z.2-y)),
    fejer_integral (pow_pos hn _),fejer_integral (pow_pos hn _),one_mul]

def smooth (n : ℕ) (f : RP → ℂ) (z : RP) :=
  ∫ w in unitSquare, (kernel n z w:ℂ) * f w

theorem Taper.error (hf : Taper f L₀) (hn : 0 < n) {z : RP} (hz : z∈unitSquare) :
    ‖smooth n f z-f z‖ ≤ 10*L₀/(n:ℝ) := by
  let μ := volume.restrict unitSquare
  let a (w : RP) := fejer (n^2) (z.1-w.1)
  let b (w : RP) := fejer (n^2) (z.2-w.2)
  have h₀ : ∫ w in unitSquare, (kernel n z w:ℂ)*f z = f z := by
    rw [integral_mul_const,integral_complex_ofReal,kernel_one hn,Complex.ofReal_one,one_mul]
  have hc : ContinuousOn (fun w => (kernel n z w:ℂ)) unitSquare :=
    (Complex.continuous_ofReal.comp (kernel_cont n z)).continuousOn
  have he : smooth n f z-f z = ∫ w in unitSquare, (kernel n z w:ℂ)*(f w-f z) := by
    simp_rw [mul_sub]
    rw [integral_sub,h₀]
    · rfl
    · exact (hc.mul hf.2.1).integrableOn_compact square_compact
    · exact (hc.mul continuousOn_const).integrableOn_compact square_compact
  have ha : Integrable a μ :=
    ((fejer_cont _).comp (continuous_const.sub continuous_fst)).continuousOn.integrableOn_compact
      square_compact
  have hb : Integrable b μ :=
    ((fejer_cont _).comp (continuous_const.sub continuous_snd)).continuousOn.integrableOn_compact
      square_compact
  have hk : Integrable (kernel n z) μ :=
    (kernel_cont _ _).continuousOn.integrableOn_compact square_compact
  have ha' : ∫ w in unitSquare, a w = 1 := by
    have ht := square_prod (fun x => fejer (n^2) (z.1-x)) (fun _ => 1)
    rw [fejer_integral (pow_pos hn 2)] at ht
    simpa [a,Real.volume_real_Icc] using ht
  have hb' : ∫ w in unitSquare, b w = 1 := by
    have ht := square_prod (fun _ => 1) (fun x => fejer (n^2) (z.2-x))
    rw [fejer_integral (pow_pos hn 2)] at ht
    simpa [b,Real.volume_real_Icc] using ht
  have hsum := (hk.const_mul (2/(n:ℝ))).add ((ha.add hb).const_mul (4/(n:ℝ)))
  rw [he]
  refine (norm_integral_le_of_norm_le (hsum.const_mul L₀) ?_).trans ?_
  · filter_upwards [ae_restrict_mem square_measurable] with w hw
    have hav : 0 ≤ a w := fejer_ge _ _
    have hbv : 0 ≤ b w := fejer_ge _ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernel n z w from mul_nonneg hav hbv),
      norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left (hf.chord_bound hz hw) (mul_nonneg hav hbv)).trans ?_
    change a w*b w*(L₀*_ ) ≤ L₀*(2/(n:ℝ)*(a w*b w)+4/(n:ℝ)*(a w+b w))
    rw [mul_left_comm (a w*b w)]
    apply mul_le_mul_of_nonneg_left _ hf.1
    have h₁ : a w * chord (z.1 - w.1) ≤ 1/(n:ℝ)*a w+4/(n:ℝ) := kernel_cost hn _
    have h₂ : b w * chord (z.2 - w.2) ≤ 1/(n:ℝ)*b w+4/(n:ℝ) := kernel_cost hn _
    rw [show (2:ℝ)/n=2*(1/(n:ℝ)) by ring]
    linarith only [mul_le_mul_of_nonneg_right h₁ hbv,mul_le_mul_of_nonneg_right h₂ hav]
  · change (∫ w in unitSquare, L₀*(2/(n:ℝ)*kernel n z w+4/(n:ℝ)*(a w+b w))) ≤ _
    rw [integral_const_mul,integral_add,integral_const_mul,integral_const_mul,
      integral_add ha hb,ha',hb',kernel_one hn]
    · exact le_of_eq (by ring)
    · exact hk.const_mul _
    · exact (ha.add hb).const_mul _


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPolynomial
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

abbrev FI := (ℕ × ℕ) × (ℕ × ℕ)
def freqs (n : ℕ) := range (n^2) ×ˢ range (n^2)
def fourIndex (n : ℕ) := freqs n ×ˢ freqs n
def freq (a : ℕ × ℕ) := (a.1:ℤ)-a.2

theorem four_card (n : ℕ) : (fourIndex n).card=n^8 := by
  simp only [fourIndex,freqs,card_product,card_range];ring

theorem freq_bound {a : ℕ × ℕ} (ha : a ∈ freqs n) : (freq a).natAbs ≤ n^2 := by
  rw [freqs,mem_product,mem_range,mem_range] at ha
  unfold freq
  omega

theorem packet_norm (i j : ℤ) (θ : ℝ) (z : RP) : ‖packet i j θ z‖ = 1 := wave_norm _

theorem packet_cont (i j : ℤ) (θ : ℝ) : Continuous (packet i j θ) := by
  unfold packet wave; fun_prop

def phase (a : FI) (z : RP) := trig (freq a.1) z.1 * trig (freq a.2) z.2

theorem phase_norm (a : FI) (z : RP) : ‖phase a z‖=1 := by simp [phase]

theorem phase_cont (a : FI) : Continuous (phase a) :=
  ((trig_cont _).comp continuous_fst).mul ((trig_cont _).comp continuous_snd)

theorem kernel_formula (n : ℕ) (z w : RP) :
    (kernel n z w:ℂ) =
      (1/(n:ℂ)^4)* ∑ a ∈ fourIndex n, phase a z * conj (phase a w) := by
  rw [kernel,Complex.ofReal_mul,fejer_expand,fejer_expand,
    mul_mul_mul_comm,fourIndex,sum_product]
  have h (x y : ℝ) :
      (∑ i ∈ range (n^2),∑ j ∈ range (n^2), trig (i-(j:ℤ)) (x-y)) =
        ∑ a ∈ freqs n, trig (freq a) x * conj (trig (freq a) y) := by
    simp only [freqs,sum_product,freq,trig_conj,trig_sub]
  rw [h,h]
  congr 1
  · push_cast; ring
  · rw [sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [phase,map_mul]
    ring

def coeff (n : ℕ) (f : RP → ℂ) (a : FI) : ℂ :=
  (1/(n:ℂ)^4) * ∫ w in unitSquare, (conj (phase a w))*f w

theorem smooth_expand (n : ℕ) (hf : ContinuousOn f unitSquare) (z : RP) :
    smooth n f z = ∑ a ∈ fourIndex n, coeff n f a * phase a z := by
  unfold smooth
  simp_rw [kernel_formula,mul_assoc,Finset.sum_mul,mul_assoc]
  rw [integral_const_mul,integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul,coeff]
    ring
  · intro a _
    refine ContinuousOn.integrableOn_compact square_compact ?_
    exact continuousOn_const.mul (((phase_cont a).star.continuousOn).mul hf)

theorem square_int : (∫ _w in unitSquare, (1:ℝ))=1 := by
  simpa [Real.volume_real_Icc] using square_prod (fun _ => 1) (fun _ => 1)

theorem coeff_bound (n : ℕ) (hf : Taper f L₀) (a : FI) : ‖coeff n f a‖ ≤ 1/(n:ℝ)^4 := by
  rw [coeff,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
  apply mul_le_of_le_one_right (by positivity)
  rw [←square_int]
  apply norm_integral_le_of_norm_le
  · exact continuousOn_const.integrableOn_compact square_compact
  · filter_upwards [ae_restrict_mem square_measurable] with z hz
    rw [norm_mul,RCLike.norm_conj,phase_norm,one_mul]
    exact (hf.2.2.1 _ hz).1


def rotated (θ : ℝ) (f : RP → ℂ) (z : RP) := wave (θ*z.1)*f z

theorem Taper.rotate (hf : Taper f L₀) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    Taper (rotated θ f) (L₀+Real.pi) := by
  have hp : L₀ ≤ L₀+Real.pi := le_add_of_nonneg_right Real.pi_pos.le
  refine ⟨hf.1.trans hp, ContinuousOn.mul ?_ hf.2.1,?_,?_⟩
  · unfold wave; fun_prop
  · intro z hz
    rw [rotated,norm_mul,wave_norm,one_mul]
    obtain ⟨h,ha,hb⟩ := hf.2.2.1 _ hz
    exact ⟨h,ha.trans (mul_le_mul_of_nonneg_right hp (bend_ge hz.1)),
      hb.trans (mul_le_mul_of_nonneg_right hp (bend_ge hz.2))⟩
  · intro z hz w hw
    have he : rotated θ f z-rotated θ f w =
        wave (θ*z.1)*(f z-f w)+(wave (θ*z.1)-wave (θ*w.1))*f w := by unfold rotated;ring
    rw [he,add_mul L₀]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,wave_norm,one_mul]
    refine add_le_add (hf.2.2.2 z hz w hw) ((mul_le_of_le_one_right
      (norm_nonneg _) (hf.2.2.1 _ hw).1).trans ((wave_bound _ _).trans ?_))
    rw [←mul_sub,abs_mul]
    exact mul_le_mul hθ (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) Real.pi_pos.le

def poly (n : ℕ) (θ : ℝ) (b : FI → ℂ) (z : RP) :=
  ∑ a ∈ fourIndex n, b a * packet (freq a.1) (freq a.2) θ z

theorem poly_twist (n : ℕ) (θ : ℝ) (b : FI → ℂ) (z : RP) :
    wave (θ*z.1)*poly n θ b z =
      ∑ a ∈ fourIndex n, b a * phase a z := by
  rw [poly,mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm,packet,phase,trig,trig,←wave_add,←wave_add]
  congr 2
  ring

theorem Taper.approx (hf : Taper f L₀) (hn : 0 < n) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ∃ b : FI → ℂ, (∀ i, ‖b i‖ ≤ 1/(n:ℝ)^4) ∧
      ∀ z ∈ unitSquare, ‖poly n θ b z-f z‖ ≤ 10*(L₀+Real.pi)/(n:ℝ) := by
  have hr := hf.rotate θ hθ
  refine ⟨coeff n (rotated θ f),coeff_bound n hr,?_⟩
  intro z hz
  have he := hr.error hn hz
  rw [smooth_expand n hr.2.1 z,←poly_twist] at he
  change ‖wave (θ*z.1)*poly n θ (coeff n (rotated θ f)) z-wave (θ*z.1)*f z‖ ≤ _ at he
  rwa [←mul_sub,norm_mul,wave_norm,one_mul] at he


variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

def errorFn (Ω : Finset Λ) (p : Λ → RP) (w : Λ → ℂ) (μ : Measure RP) (A : ℂ)
    (f : RP → ℂ) :=
  (∑ z ∈ Ω, w z * f (p z)) - A * ∫ z, f z ∂μ

def paid (Ω : Finset Λ) (w : Λ → ℂ) (μ : Measure RP) (A : ℂ) :=
  (∑ z ∈ Ω, ‖w z‖) + ‖A‖ * μ.real Set.univ

def packetOK (Ω : Finset Λ) (p : Λ → RP) (w : Λ → ℂ) (μ : Measure RP) (A : ℂ)
    (θ ε : ℝ) (n : ℕ) :=
  ∀ i j : ℤ, i.natAbs ≤ n^2 → j.natAbs ≤ n^2 →
    ‖errorFn Ω p w μ A (packet i j θ)‖ ≤ ε

theorem paid_ge (Ω : Finset Λ) (w : Λ → ℂ) (μ : Measure RP) (A : ℂ) :
    0 ≤ paid Ω w μ A := by
  unfold paid; positivity

theorem packed_cont (n : ℕ) (θ : ℝ) (b : FI → ℂ) :
    Continuous (poly n θ b) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (packet_cont _ _ _))

variable [IsFiniteMeasure μ]

theorem packetOK.combine (h : packetOK Ω' p₀ ω μ A₀ θ δ n)
    (hn : 0 < n) {b : FI → ℂ} (hb : ∀ i, ‖b i‖ ≤ 1/(n:ℝ)^4) :
    ‖errorFn Ω' p₀ ω μ A₀ (poly n θ b)‖ ≤ (n:ℝ)^4*δ := by
  let ψ (a : FI) := packet (freq a.1) (freq a.2) θ
  have hi (a : FI) : Integrable (ψ a) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (packet_cont _ _ _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => (packet_norm _ _ _ z).le)
  have he : errorFn Ω' p₀ ω μ A₀ (poly n θ b) =
      ∑ a ∈ fourIndex n, b a * errorFn Ω' p₀ ω μ A₀ (ψ a) := by
    unfold errorFn poly
    rw [integral_finsetSum _ (fun a _ => (hi a).const_mul (b a))]
    simp_rw [integral_const_mul,Finset.mul_sum]
    rw [Finset.sum_comm,←sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_sub,mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact mul_left_comm _ _ _
    · exact mul_left_comm _ _ _
  rw [he]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ ((1/(n:ℝ)^4)*δ) ?_).trans ?_
  · intro a ha
    rw [norm_mul]
    have hs := mem_product.mp ha
    exact mul_le_mul (hb a) (h _ _ (freq_bound hs.1) (freq_bound hs.2)) (norm_nonneg _)
      (by positivity)
  · rw [four_card,nsmul_eq_mul,Nat.cast_pow]
    exact le_of_eq (by field_simp)

theorem errorFn.diff (hp : ∀ z ∈ Ω', p₀ z ∈ unitSquare)
    (hμ : ∀ᵐ z ∂μ, z ∈ unitSquare) (hf : Integrable f μ) (hg : Integrable g₀ μ)
    (he : ∀ z ∈ unitSquare, ‖f z-g₀ z‖ ≤ δ) :
    ‖errorFn Ω' p₀ ω μ A₀ f - errorFn Ω' p₀ ω μ A₀ g₀‖ ≤ paid Ω' ω μ A₀ * δ := by
  have hi : ‖(∫ z, f z ∂μ)-(∫ z, g₀ z ∂μ)‖ ≤ μ.real Set.univ*δ := by
    rw [←integral_sub hf hg]
    have hh := norm_integral_le_of_norm_le (integrable_const (μ:=μ) δ)
      (hμ.mono (fun z hz => he z hz))
    simpa only [integral_const,smul_eq_mul] using hh
  have hs : ‖(∑ z ∈ Ω', ω z*f (p₀ z)) - (∑ z ∈ Ω', ω z*g₀ (p₀ z))‖ ≤
      (∑ z ∈ Ω', ‖ω z‖)*δ := by
    rw [←sum_sub_distrib,sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro z hz
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (he _ (hp z hz)) (norm_nonneg _)
  rw [errorFn,errorFn,sub_sub_sub_comm,←mul_sub,paid,add_mul,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add hs (by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)))

theorem poly_int (μ : Measure RP) [IsFiniteMeasure μ]
    (n : ℕ) (θ : ℝ) (b : FI → ℂ) : Integrable (poly n θ b) μ := by
  refine integrable_finsetSum _ (fun a _ => ?_)
  have h : Integrable (packet (freq a.1) (freq a.2) θ) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (packet_cont _ _ _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => (packet_norm _ _ _ z).le)
  exact h.const_mul (b a)

theorem packetOK.taper (h : packetOK Ω' p₀ ω μ A₀ θ δ n)
    (hn : 0 < n) (hθ : |θ| ≤ Real.pi)
    (hp : ∀ z ∈ Ω', p₀ z ∈ unitSquare)
    (hμ : ∀ᵐ z ∂μ, z ∈ unitSquare) (hf : Taper f L₀) (hfi : Integrable f μ) :
    ‖errorFn Ω' p₀ ω μ A₀ f‖ ≤
      (n:ℝ)^4*δ + paid Ω' ω μ A₀ * (10*(L₀+Real.pi)/(n:ℝ)) := by
  obtain ⟨b,hb,hq⟩ := hf.approx hn hθ
  have he := errorFn.diff (ω:=ω) (A₀:=A₀) hp hμ (poly_int μ n θ b) hfi hq
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (h.combine hn hb) he)


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiSandwich
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

def reTest (g : RP → ℝ) : RP → ℂ := fun z => (g z:ℂ)
def wtR (t : Λ → ℝ) : Λ → ℂ := fun z => (t z:ℂ)
def mark (Y : Set RP) (z : RP) : ℝ := Y.indicator (fun _ => (1:ℝ)) z

theorem zero_mass (h : packetOK Ω' p₀ (wtR ξ₀) μ (τ₀:ℂ) 0 δ n) :
    |(∑ z ∈ Ω', ξ₀ z)-τ₀*μ.real Set.univ| ≤ δ := by
  have he : ∀ z, packet 0 0 0 z = 1 := by simp [packet]
  have h₁ := h 0 0 (by simp) (by simp)
  simp only [errorFn,he,wtR,mul_one,integral_const,Complex.real_smul,mul_one,
    ←Complex.ofReal_sum,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at h₁
  exact h₁

theorem paid_bound
    (h : packetOK Ω' p₀ (wtR ξ₀) μ (τ₀:ℂ) 0 δ n)
    (hA : ‖A₀‖ ≤ τ₀) (hw : ∀ z ∈ Ω', ‖ω z‖ ≤ ξ₀ z) :
    paid Ω' ω μ A₀ ≤ 2*τ₀*μ.real Set.univ+δ := by
  unfold paid
  have ht := (abs_le.mp (zero_mass h)).2
  linarith only [ht,Finset.sum_le_sum hw,mul_le_mul_of_nonneg_right hA
    (measureReal_nonneg (μ:=μ) (s:=Set.univ))]

theorem mark_filter :
    ∑ z ∈ Ω', ω z*(mark Y (p₀ z):ℂ) = ∑ z ∈ Ω'.filter (fun z => p₀ z ∈ Y), ω z := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mark,Set.indicator]
  split <;> simp

theorem mark_integral (hY : MeasurableSet Y) :
    (∫ z, mark Y z ∂μ) = μ.real Y := by
  unfold mark
  rw [integral_indicator hY,setIntegral_const,smul_eq_mul,mul_one]

theorem mark_sum_error (hp : ∀ z ∈ Ω', p₀ z ∈ unitSquare)
    (hw : ∀ z ∈ Ω', ‖ω z‖ ≤ ξ₀ z)
    (hbox : ∀ z ∈ unitSquare, g₁ z ≤ mark Y z ∧ mark Y z ≤ g₂ z) :
    ‖(∑ z ∈ Ω', ω z * (g₂ (p₀ z):ℂ)) -
      (∑ z ∈ Ω'.filter (fun z => p₀ z ∈ Y), ω z)‖ ≤
      (∑ z ∈ Ω', ξ₀ z * g₂ (p₀ z)) - (∑ z ∈ Ω', ξ₀ z * g₁ (p₀ z)) := by
  rw [←mark_filter,←sum_sub_distrib,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro z hz
  have h := hbox _ (hp _ hz)
  rw [←mul_sub,←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact mul_le_mul (hw _ hz) (sub_le_sub_left h.1 _) (sub_nonneg.mpr h.2)
    ((norm_nonneg _).trans (hw _ hz))

theorem error_real :
    ‖errorFn Ω' p₀ (wtR ξ₀) μ (τ₀:ℂ) (reTest g₁)‖ =
    |(∑ z ∈ Ω', ξ₀ z*g₁ (p₀ z)) - τ₀*(∫ z, g₁ z ∂μ)| := by
  simp only [errorFn,wtR,reTest,←Complex.ofReal_mul,←Complex.ofReal_sum,
    integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem sandwich (hp : ∀ z ∈ Ω', p₀ z ∈ unitSquare)
    (hw : ∀ z ∈ Ω', ‖ω z‖ ≤ ξ₀ z) (hA : ‖A₀‖ ≤ τ₀)
    (hbox : ∀ z ∈ unitSquare, g₁ z ≤ mark Y z ∧ mark Y z ≤ g₂ z)
    (hl : 0 ≤ (∫ z, g₂ z ∂μ) - μ.real Y)
    (hh : 0 ≤ μ.real Y - (∫ z, g₁ z ∂μ))
    (hgap : (∫ z, g₂ z ∂μ) - (∫ z, g₁ z ∂μ) ≤ ε₀)
    (h₁ : ‖errorFn Ω' p₀ (wtR ξ₀) μ (τ₀:ℂ) (reTest g₁)‖ ≤ δ)
    (h₂ : ‖errorFn Ω' p₀ (wtR ξ₀) μ (τ₀:ℂ) (reTest g₂)‖ ≤ δ)
    (h₃ : ‖errorFn Ω' p₀ ω μ A₀ (reTest g₂)‖ ≤ δ) :
    ‖(∑ z ∈ Ω'.filter (fun z => p₀ z ∈ Y), ω z)-A₀*μ.real Y‖ ≤ 3*δ+2*τ₀*ε₀ := by
  have h₀ := (norm_nonneg _).trans hA
  rw [error_real] at h₁ h₂
  have hsum : ‖(∑ z ∈ Ω', ω z * (g₂ (p₀ z):ℂ)) -
      (∑ z ∈ Ω'.filter (fun z => p₀ z ∈ Y), ω z)‖ ≤ 2*δ+τ₀*ε₀ := by
    apply (mark_sum_error hp hw hbox).trans
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,
      mul_le_mul_of_nonneg_left hgap h₀]
  have hterm : ‖A₀*((∫ z, g₂ z ∂μ):ℝ)-A₀*μ.real Y‖ ≤ τ₀*ε₀ := by
    rw [←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hl]
    exact mul_le_mul hA (by linarith only [hh,hgap]) hl h₀
  simp only [errorFn,reTest,integral_complex_ofReal] at h₃
  rw [norm_sub_rev] at hsum
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ z ∈ Ω', ω z * (g₂ (p₀ z):ℂ)) _).trans
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₃ hterm)
  exact (add_le_add hsum h).trans (le_of_eq (by ring))


def Tight (μ : Measure RP) (Y : Set RP) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ᶠ a : ℝ in atTop,
    ∃ g₁ g₂ : RP → ℝ, Taper (reTest g₁) (L*a) ∧ Taper (reTest g₂) (L*a) ∧
      Integrable (reTest g₁) μ ∧ Integrable (reTest g₂) μ ∧
      (∀ z ∈ unitSquare, g₁ z ≤ mark Y z ∧ mark Y z ≤ g₂ z) ∧
      0 ≤ (∫ z, g₂ z ∂μ) - μ.real Y ∧ 0 ≤ μ.real Y - (∫ z, g₁ z ∂μ) ∧
      (∫ z, g₂ z ∂μ) - (∫ z, g₁ z ∂μ) ≤ L/a

def smoothCost (B C T L : ℝ) := 16*C+(2*B*T+C)*(10*(L+Real.pi))
def windowCost (B C T L : ℝ) := 3*smoothCost B C T L+2*B*L

theorem windowCost_nn {B C T L : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hL : 0 ≤ L) :
    0 ≤ windowCost B C T L := by unfold windowCost smoothCost;positivity

theorem price_aux {B C T L a Z M s : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (ha : 1 ≤ a) (hZ : 0 ≤ Z)
    (hm : a^2 ≤ M) (hm' : M ≤ 2*a^2)
    (hs : s ≤ 2*(B*Z)*T+C*Z/a^9) :
    M^4*(C*Z/a^9) + s * (10*(L*a+Real.pi)/M) ≤ smoothCost B C T L * Z/a := by
  have ha₀ : 0 < a := by linarith
  have hm₀ : 0 < M := (sq_pos_of_pos ha₀).trans_le hm
  have h₁ : M^4*(C*Z/a^9) ≤ 16*C*Z/a := by
    calc
      _ ≤ (2*a^2)^4*(C*Z/a^9) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀.le hm' _) (by positivity)
      _ = _ := by field_simp; ring
  have h₂ : s ≤ (2*B*T+C)*Z := by
    have he := div_le_self (mul_nonneg hC hZ) (one_le_pow₀ (n:=9) ha)
    linarith only [he,hs]
  have h₃ : 10*(L*a+Real.pi)/M ≤ 10*(L+Real.pi)/a := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hm).trans
    field_simp
    nlinarith [Real.pi_pos]
  refine (add_le_add h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))).trans ?_
  unfold smoothCost
  exact le_of_eq (by ring)

variable [IsFiniteMeasure μ]

theorem freq_choice {a : ℝ} (ha : 1 ≤ a) :
    0 < ⌈a^2⌉₊ ∧ a^2 ≤ (⌈a^2⌉₊:ℝ) ∧ (⌈a^2⌉₊:ℝ) ≤ 2*a^2 := by
  have h₀ : 0 < a := by linarith
  exact ⟨Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,(Nat.ceil_lt_add_one
    (sq_nonneg _)).le.trans (by nlinarith)⟩

theorem Tight.controls {B C L : ℝ} (ht : Tight μ Y L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hμ : ∀ᵐ z ∂μ, z ∈ unitSquare) :
    ∀ᶠ a : ℝ in atTop, ∀ Z : ℝ, 0 ≤ Z →
    ∀ (Ω : Finset Λ) (p : Λ → RP) (ω : Λ → ℂ) (ξ : Λ → ℝ) (θ : ℝ) (A : ℂ),
      (∀ z ∈ Ω, p z ∈ unitSquare) → (∀ z ∈ Ω, ‖ω z‖ ≤ ξ z) →
      ‖A‖ ≤ B*Z → |θ| ≤ Real.pi →
      packetOK Ω p (wtR ξ) μ ((B*Z:ℝ):ℂ) 0 (C*Z/a^9) ⌈a^2⌉₊ →
      packetOK Ω p ω μ A θ (C*Z/a^9) ⌈a^2⌉₊ →
      ‖(∑ z ∈ Ω.filter (fun z => p z ∈ Y), ω z) - A*μ.real Y‖ ≤
        windowCost B C (μ.real Set.univ) L * Z / a := by
  filter_upwards [ht.2,eventually_ge_atTop 1] with a hga ha
  intro Z hZ Ω p ω ξ θ A hp hw hA hθ hξ hω
  obtain ⟨g₁,g₂,hg₁,hg₂,hi₁,hi₂,hbox,h₁,h₂,hgap⟩ := hga
  obtain ⟨hn,hm,hm'⟩ := freq_choice ha
  have h₀ : ‖((B*Z:ℝ):ℂ)‖ ≤ B*Z := by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB hZ)]
  have hreal (z : Λ) (hz : z ∈ Ω) : ‖wtR ξ z‖ ≤ ξ z := by
    rw [wtR,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((norm_nonneg _).trans (hw _ hz))]
  have han := paid_bound hξ h₀ hreal
  have hau := paid_bound hξ hA hw
  have hm₁ := price_aux hB hC measureReal_nonneg ht.1 ha hZ hm hm' han
  have hm₂ := price_aux hB hC measureReal_nonneg ht.1 ha hZ hm hm' hau
  have hθ' : |(0:ℝ)| ≤ Real.pi := by simpa using Real.pi_pos.le
  refine (sandwich hp hw hA hbox h₁ h₂ hgap
    ((hξ.taper hn hθ' hp hμ hg₁ hi₁).trans hm₁)
    ((hξ.taper hn hθ' hp hμ hg₂ hi₂).trans hm₁)
    ((hω.taper hn hθ hp hμ hg₂ hi₂).trans hm₂)).trans ?_
  exact le_of_eq (by unfold windowCost;ring)


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPlane
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

def planeWeight (P : ℝ) : Measure RP := (volume.restrict (sheet P)).map (dial P)

theorem dial_meas (P : ℝ) : Measurable (dial P) := by unfold dial; fun_prop

theorem undial_cont (P : ℝ) : Continuous (undial P) := by unfold undial; fun_prop

theorem sheet_meas (hP : 0 < P₀) : MeasurableSet (sheet P₀) := by
  have he : sheet P₀ =
      (Prod.fst ⁻¹' Set.Ioi (0:ℝ)) ∩ ((Prod.snd ⁻¹' Set.Iio (0:ℝ)) ∩ (dial P₀ ⁻¹' tile)) :=
    Set.ext (frame_iff hP)
  rw [he]
  exact (measurable_fst measurableSet_Ioi).inter ((measurable_snd measurableSet_Iio).inter
    (dial_meas _ (measurableSet_Ico.prod measurableSet_Ico)))

instance planeWeight_finite (P : ℝ) : IsFiniteMeasure (planeWeight P) := by
  have hl : sheet P ⊆ undial P '' unitSquare := Set.image_mono (fun _ hz => mem_tile hz)
  have hv := (measure_mono hl).trans_lt
    ((square_compact.image (undial_cont P)).measure_lt_top (μ:=volume))
  let _ : IsFiniteMeasure (volume.restrict (sheet P)) := ⟨by simpa using hv⟩
  unfold planeWeight
  infer_instance

theorem planeWeight_ae (hP : 0 < P₀) : ∀ᵐ z ∂planeWeight P₀, z ∈ unitSquare := by
  apply (MeasureTheory.ae_map_iff (μ:=volume.restrict (sheet P₀))
    (p:=fun z => z ∈ unitSquare) (dial_meas P₀).aemeasurable square_measurable).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (sheet_meas hP)] with z hz
  exact mem_tile ((frame_iff hP z).mp hz).2.2

theorem planeWeight_value (hP : 0 < P₀) (hw : MeasurableSet W) :
    (planeWeight P₀).real (undial P₀ ⁻¹' W) = volume.real (W ∩ sheet P₀) := by
  have hy := (undial_cont P₀).measurable hw
  rw [measureReal_def,planeWeight,Measure.map_apply (dial_meas _) hy,
      Measure.restrict_apply (dial_meas _ hy)]
  have he : (dial P₀ ⁻¹' (undial P₀ ⁻¹' W)) ∩ sheet P₀ = W ∩ sheet P₀ := by
    ext z
    exact and_congr_left (fun hz => by
      obtain ⟨ha,hb,-⟩ := (frame_iff hP _).mp hz
      simp only [Set.mem_preimage,back_dial hP ha hb])
  rw [he];rfl

theorem Fits.weight (hf : Fits P₀ W) (hP : 0 < P₀) (hw : MeasurableSet W) :
    (planeWeight P₀).real (undial P₀ ⁻¹' W) = volume.real W := by
  rw [planeWeight_value hP hw, Set.inter_eq_left.mpr (hf.subset hP)]


def swollen (K : ℕ) (t : ℚ) (H r : ℝ) : Set RP :=
  planar H (H*plusRoot K) H (H*minusRoot K) ''
    (Set.Icc ((t:ℝ)-r) (t+r) ×ˢ Set.Icc (1-r) (1+r))

theorem swollen_meas (K : ℕ) (t : ℚ) (H r : ℝ) : MeasurableSet (swollen K t H r) :=
  ((isCompact_Icc.prod isCompact_Icc).image
    (LinearMap.continuous_of_finiteDimensional _)).measurableSet

theorem swollen_area {r : ℝ} (hK : 32 ≤ K) (hH : 0 < H) (hr : 0 ≤ r) (t : ℚ) :
    volume.real (swollen K t H r) = H^2 * gap K * (2*r)^2 := by
  rw [swollen, planar_area (target_regular hK hH) (measurableSet_Icc.prod measurableSet_Icc),
      target_det,neg_mul,abs_neg,abs_of_pos (mul_pos (pow_pos hH _) (gap_pos hK))]
  congr 1
  change (((volume:Measure ℝ).prod volume) _).toReal = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,
    show (t:ℝ)+r-(t-r) = 2*r by ring, show 1+r-(1-r) = 2*r by ring,
    ENNReal.toReal_ofReal (by positivity),sq]

def corner (K : ℕ) (t : ℚ) (H P : ℝ) (z : RP) :=
  H⁻¹ • back K (undial P z) - ((t:ℝ),(1:ℝ))

def gaugeR (K : ℕ) (t : ℚ) (H P : ℝ) (z : RP) := ‖corner K t H P z‖

theorem corner_smooth (K : ℕ) (t : ℚ) (H P : ℝ) :
    ContDiff ℝ 1 (corner K t H P) := by
  have hb : ContDiff ℝ 1 (back K) := by unfold back;fun_prop
  have he : ContDiff ℝ 1 (undial P) := by unfold undial;fun_prop
  exact ((hb.comp he).const_smul H⁻¹).sub contDiff_const

theorem gaugeR_cont (K : ℕ) (t : ℚ) (H P : ℝ) : Continuous (gaugeR K t H P) :=
  (corner_smooth K t H P).continuous.norm

theorem gaugeR_lip (K : ℕ) (t : ℚ) (H P : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ unitSquare, ∀ w ∈ unitSquare,
      |gaugeR K t H P z - gaugeR K t H P w| ≤ B*(|z.1-w.1|+|z.2-w.2|) := by
  obtain ⟨B,hb⟩ := (corner_smooth K t H P).contDiffOn.exists_lipschitzOnWith
    one_ne_zero ((convex_Icc (𝕜:=ℝ) _ _).prod (convex_Icc _ _)) square_compact
  refine ⟨B,B.coe_nonneg,?_⟩
  intro z hz w hw
  refine (abs_norm_sub_norm_le _ _).trans ((hb.norm_sub_le hz hw).trans ?_)
  apply mul_le_mul_of_nonneg_left _ B.coe_nonneg
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem mem_swollen (hK : 32 ≤ K) (hH : 0 < H) (P : ℝ) (t : ℚ) (r : ℝ) (z : RP) :
    z ∈ undial P ⁻¹' swollen K t H r ↔ gaugeR K t H P z ≤ r := by
  have hp := (gap_pos hK).ne'
  let F := planar H (H*plusRoot K) H (H*minusRoot K)
  have hu (u : RP) : H⁻¹ • back K (F u) = u := by
    ext <;> simp only [F,planar_apply,back,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      plusRoot,minusRoot] <;> field_simp <;> ring
  have hv (u : RP) : F (H⁻¹ • back K u) = u := by
    ext <;> simp only [F,planar_apply,back,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      plusRoot,minusRoot] <;> field_simp <;> ring
  have hw (u : RP) : u ∈ Set.Icc ((t:ℝ)-r) (t+r) ×ˢ Set.Icc (1-r) (1+r) ↔
      ‖u - ((t:ℝ),(1:ℝ))‖ ≤ r := by
    simp only [Set.mem_prod,Set.mem_Icc,Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs,max_le_iff,abs_le]
    constructor <;> intro h <;> rcases h with ⟨⟨_,_⟩,_,_⟩ <;> constructor <;>
      constructor <;> linarith
  unfold gaugeR corner
  rw [← hw]
  constructor
  · rintro ⟨u,h,h'⟩
    rw [← h',hu]
    exact h
  · intro h
    exact ⟨_,h,hv _⟩


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiTent
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

def tent (q : RP → ℝ) (a u : ℝ) (z : RP) :=
  max 0 (min (min 1 (4*bend z.1)) (min (4*bend z.2) (a*(u-q z))))

theorem tent_cont {q : RP → ℝ} (hq : Continuous q) (a u : ℝ) :
    Continuous (tent q a u) := by unfold tent bend; fun_prop

theorem tent_bounds (q : RP → ℝ) (a u : ℝ) {z : RP} (hz : z ∈ unitSquare) :
    0 ≤ tent q a u z ∧ tent q a u z ≤ 1 ∧
      tent q a u z ≤ 4*bend z.1 ∧ tent q a u z ≤ 4*bend z.2 := by
  unfold tent
  exact ⟨le_max_left _ _,max_le zero_le_one ((min_le_left _ _).trans (min_le_left _ _)),
    max_le (mul_nonneg (by norm_num) (bend_ge hz.1)) ((min_le_left _ _).trans (min_le_right _ _)),
    max_le (mul_nonneg (by norm_num) (bend_ge hz.2)) ((min_le_right _ _).trans (min_le_left _ _))⟩

theorem abs_min {x y z w r : ℝ} (hx : |x-y| ≤ r) (hz : |z-w| ≤ r) :
    |min x z - min y w| ≤ r := by
  have lm {x y z w r : ℝ} (h₁ : x-y ≤ r) (h₂ : z-w ≤ r) : min x z - min y w ≤ r := by
    rw [sub_le_comm]
    exact le_min (by linarith [min_le_left x z]) (by linarith [min_le_right x z])
  rw [abs_sub_le_iff]
  exact ⟨lm (abs_sub_le_iff.mp hx).1 (abs_sub_le_iff.mp hz).1,
    lm (abs_sub_le_iff.mp hx).2 (abs_sub_le_iff.mp hz).2⟩

theorem abs_max_zero {x y r : ℝ} (h : |x-y| ≤ r) :
    |max 0 x - max 0 y| ≤ r := by
  have lm {x y r : ℝ} (h₁ : x-y ≤ r) (h₂ : 0 ≤ r) : max 0 x - max 0 y ≤ r := by
    rw [sub_le_iff_le_add]
    exact max_le (add_nonneg h₂ (le_max_left _ _))
      ((sub_le_iff_le_add.mp h₁).trans (add_le_add_right (le_max_right _ _) _))
  have hr := (abs_nonneg _).trans h
  exact abs_sub_le_iff.mpr ⟨lm (abs_sub_le_iff.mp h).1 hr,lm (abs_sub_le_iff.mp h).2 hr⟩

theorem bend_diff (x y : ℝ) : |bend x - bend y| ≤ |x-y| := by
  unfold bend
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← show x-1/2-(y-1/2) = x-y by ring]
  exact abs_abs_sub_abs_le _ _

variable {a₁ u₁ B₀ : ℝ} {q₁ : RP → ℝ}

theorem tent_taper (hq : Continuous q₁)
    (hl : ∀ z ∈ unitSquare, ∀ w ∈ unitSquare, |q₁ z - q₁ w| ≤ B₀*(|z.1-w.1|+|z.2-w.2|))
    (hB : B₀ ≤ L₀) (hL : 4 ≤ L₀) (ha : 1 ≤ a₁) (u : ℝ) :
    Taper (reTest (tent q₁ a₁ u)) (L₀*a₁) := by
  have ha₀ : 0 ≤ a₁ := by linarith
  have hc : 4 ≤ L₀*a₁ := by nlinarith
  refine ⟨by linarith,?_,?_,?_⟩
  · exact (Complex.continuous_ofReal.comp (tent_cont hq a₁ u)).continuousOn
  · intro z hz
    obtain ⟨h,h₁,h₂,h₃⟩ := tent_bounds q₁ a₁ u hz
    simp only [reTest,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hc (bend_ge hz.1)),
      h₃.trans (mul_le_mul_of_nonneg_right hc (bend_ge hz.2))⟩
  · intro z hz w hw
    let V := |z.1-w.1|+|z.2-w.2|
    have hv : 0 ≤ V := by unfold V; positivity
    have h (x y : ℝ) (hy : |x-y| ≤ V) :
        |4*bend x - 4*bend y| ≤ L₀*a₁*V := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul hc ((bend_diff x y).trans hy) (abs_nonneg _) (by linarith)
    simp only [reTest, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,tent]
    refine abs_max_zero (abs_min (abs_min ?_ (h _ _ (le_add_of_nonneg_right (abs_nonneg _))))
      (abs_min (h _ _ (le_add_of_nonneg_left (abs_nonneg _))) ?_))
    · rw [sub_self, abs_zero]
      exact mul_nonneg (by linarith) hv
    · rw [←mul_sub,abs_mul,abs_of_nonneg ha₀,sub_sub_sub_cancel_left,abs_sub_comm,
        mul_comm L₀ a₁,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hl _ hz _ hw).trans
        (mul_le_mul_of_nonneg_right hB hv)) ha₀

theorem tent_int (hP : 0 < P₀) (hq : Continuous q₁) (a u : ℝ) :
    Integrable (tent q₁ a u) (planeWeight P₀) := by
  apply (integrable_const (1:ℝ)).mono' (tent_cont hq _ _).aestronglyMeasurable
  filter_upwards [planeWeight_ae hP] with z hz
  obtain ⟨h,h₁,-⟩ := tent_bounds q₁ a u hz
  rwa [Real.norm_eq_abs,abs_of_nonneg h]

theorem tent_bracket (h : ∀ z, q₁ z ≤ u₁ - 1/a₁ → z ∈ core)
    (ha : 0 < a₁) (z : RP) (hz : z ∈ unitSquare) :
    mark {z | q₁ z ≤ u₁ - 1/a₁} z ≤ tent q₁ a₁ u₁ z ∧
      tent q₁ a₁ u₁ z ≤ mark {z | q₁ z ≤ u₁} z := by
  have hb {x : ℝ} (hx : x ∈ Set.Icc (1/4:ℝ) (3/4)) : 1 ≤ 4*bend x := by
    obtain ⟨ha,hb⟩ := hx
    have hh : |x-1/2| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold bend; linarith
  have ht := tent_bounds q₁ a₁ u₁ hz
  constructor
  · unfold mark
    by_cases hi : z ∈ {z | q₁ z ≤ u₁ - 1/a₁}
    · rw [Set.indicator_of_mem hi]
      obtain ⟨h₁,h₂⟩ := h z hi
      have hh : 1 / a₁ ≤ u₁ - q₁ z := le_sub_comm.mp (show q₁ z ≤ u₁ - 1/a₁ from hi)
      rw [div_le_iff₀ ha,mul_comm] at hh
      exact le_max_of_le_right (le_min (le_min le_rfl (hb h₁)) (le_min (hb h₂) hh))
    · rw [Set.indicator_of_notMem hi];exact ht.1
  · unfold mark
    by_cases hi : z ∈ {z | q₁ z ≤ u₁}
    · rw [Set.indicator_of_mem hi]; exact ht.2.1
    · rw [Set.indicator_of_notMem hi]
      have hh : u₁ ≤ q₁ z := le_of_not_ge hi
      exact max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hh))))


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiTight
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

theorem Fits.congruent {r r' : ℝ} (hf : Fits P₀ (swollen K t H r))
    (hr : r' ≤ r) : Fits P₀ (swollen K t H r') := by
  intro z hz
  apply hf z
  obtain ⟨w,⟨⟨a,b⟩,c,d⟩,rfl⟩ := hz
  exact ⟨w,⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,rfl⟩

theorem fits_gauge {r : ℝ} (hK : 32 ≤ K) (hH : 0 < H) (hP : 0 < P₀)
    (hf : Fits P₀ (swollen K t H r)) :
    ∀ z, gaugeR K t H P₀ z ≤ r → z ∈ core := by
  intro z hz
  have hg := (hf _ ((mem_swollen hK hH P₀ t r z).mpr hz)).2.2
  rwa [dial_back hP] at hg

def stripTent (K : ℕ) (t : ℚ) (H P a r : ℝ) := tent (gaugeR K t H P) a r

theorem tent_area {a r : ℝ} (hK : 32 ≤ K) (hH : 0 < H) (hP : 0 < P₀)
    (ha : 0 < a) (hr : 0 ≤ r - 1/a)
    (hf : Fits P₀ (swollen K t H (r - 1/a))) :
    (H^2 * gap K * (2*(r - 1/a))^2 ≤
       ∫ z, stripTent K t H P₀ a r z ∂planeWeight P₀) ∧
    (∫ z, stripTent K t H P₀ a r z ∂planeWeight P₀) ≤ H^2 * gap K * (2*r)^2 := by
  have hg := gaugeR_cont K t H P₀
  have hh := tent_bracket (u₁:=r) (fits_gauge hK hH hP hf) ha
  have hy (r : ℝ) : MeasurableSet (undial P₀ ⁻¹' swollen K t H r) :=
    (undial_cont P₀).measurable (swollen_meas K t H r)
  have he (r : ℝ) : undial P₀ ⁻¹' swollen K t H r = {z | gaugeR K t H P₀ z ≤ r} :=
    Set.ext (mem_swollen hK hH P₀ t r)
  have hi (r : ℝ) :
      Integrable (mark (undial P₀ ⁻¹' swollen K t H r)) (planeWeight P₀) :=
    (integrable_const _).indicator (hy r)
  have hr' : 0 ≤ r := (show 0 ≤ 1 / a by positivity).trans (sub_nonneg.mp hr)
  constructor
  · rw [←swollen_area hK hH hr t,←hf.weight hP (swollen_meas _ _ _ _),
        ←mark_integral (hy _)]
    apply integral_mono_ae (hi _) (tent_int hP hg a r)
    filter_upwards [planeWeight_ae hP] with z hz
    rw [he]; exact (hh z hz).1
  · rw [←swollen_area hK hH hr' t]
    calc
      _ ≤ (∫ z, mark (undial P₀ ⁻¹' swollen K t H r) z ∂planeWeight P₀) := by
        apply integral_mono_ae (tent_int hP hg a r) (hi _)
        filter_upwards [planeWeight_ae hP] with z hz
        rw [he]; exact (hh z hz).2
      _ = volume.real (swollen K t H r ∩ sheet P₀) := by
        rw [mark_integral (hy _),planeWeight_value hP (swollen_meas _ _ _ _)]
      _ ≤ _ := measureReal_mono Set.inter_subset_left
        ((isCompact_Icc.prod isCompact_Icc).image
          (LinearMap.continuous_of_finiteDimensional _)).measure_lt_top.ne

theorem target_tight (hK : 32 ≤ K) (hH : 0 < H) (hP : 0 < P₀)
    (hη : 0 < η) (hf : Fits P₀ (target K t η H)) :
    ∃ L : ℝ, Tight (planeWeight P₀) (undial P₀ ⁻¹' target K t η H) L := by
  obtain ⟨B,hB,hl⟩ := gaugeR_lip K t H P₀
  let L := B + 4 + 16*H^2*gap K*(η:ℝ)
  have hp : 0 < (η:ℝ) := by exact_mod_cast hη
  have hd := gap_pos hK
  have hs : 0 ≤ 16*H^2*gap K*(η:ℝ) := by positivity
  have hL : 4 ≤ L := by unfold L; linarith
  refine ⟨L,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (1/(η:ℝ)),eventually_ge_atTop (1:ℝ)] with a ha ha'
  have ha₀ : 0 < a := by linarith
  have hm : 0 ≤ (η:ℝ) - 1/a :=
    sub_nonneg.mpr ((div_le_iff₀ ha₀).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp ha))
  have hi := (show Fits P₀ (swollen K t H (η:ℝ)) from hf).congruent
    (sub_le_self (η:ℝ) (show 0≤1/a by positivity))
  have ho : Fits P₀ (swollen K t H ((η:ℝ)+1/a-1/a)) := by rw [add_sub_cancel_right];exact hf
  have hu := tent_area hK hH hP ha₀ hm hi
  have hv := tent_area hK hH hP ha₀ (show 0 ≤ (η:ℝ)+1/a-1/a by simpa using hp.le) ho
  rw [add_sub_cancel_right] at hv
  have hg := gaugeR_cont K t H P₀
  have hT := tent_taper hg hl (show B ≤ L by unfold L; linarith) hL ha'
  refine ⟨stripTent K t H P₀ a η,stripTent K t H P₀ a (η+1/a),
    hT _,hT _,(tent_int hP hg a _).ofReal,(tent_int hP hg a _).ofReal,?_,?_,?_,?_⟩
  · intro z hz
    have he : undial P₀ ⁻¹' target K t η H = {z | gaugeR K t H P₀ z ≤ η} :=
      Set.ext (mem_swollen hK hH P₀ t η)
    have h₁ := tent_bracket (u₁:=(η:ℝ)) (fits_gauge hK hH hP hi) ha₀ z hz
    have h₂ := tent_bracket (u₁:=(η:ℝ)+1/a) (fits_gauge hK hH hP ho) ha₀ z hz
    rw [add_sub_cancel_right] at h₂
    rw [he]
    exact ⟨h₁.2,h₂.1⟩
  · rw [hf.weight hP (swollen_meas K t H (η:ℝ)),target_vol hK hH hη]
    exact sub_nonneg.mpr hv.1
  · rw [hf.weight hP (swollen_meas K t H (η:ℝ)),target_vol hK hH hη]
    exact sub_nonneg.mpr hu.2
  · apply (sub_le_sub hv.2 hu.1).trans
    calc
      _ = 16*H^2*gap K*(η:ℝ)/a := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold L;linarith) ha₀.le


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiWaveTest
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

def azimuth (σ τ : E →+* ℂ) (P : ℝ) (X : ℕ) (z : GenPair E) : RP :=
  dial P (pts σ τ X z.2)

def frameW (c : Ideal (𝓞 E)) (m : ℕ) (ξ : 𝓞 E)
    (χ : MulChar (Fibre E m) ℂ) (z : GenPair E) : ℂ :=
  χ (ratio c m ξ z.2) * lnWt z

theorem frameW_norm (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (c : Ideal (𝓞 E)) (ξ : 𝓞 E) (χ : MulChar (Fibre E m) ℂ) :
    wtR (fun z => ‖frameW c m ξ χ z‖) = frameW c m ξ 1 := by
  let _ : Finite (Fibre E m) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  ext1 z
  have hlog : 0 ≤ lnWt z := Real.log_natCast_nonneg _
  unfold frameW wtR
  by_cases hu : IsUnit (ratio c m ξ z.2)
  · simp only [norm_mul,show ‖χ (ratio c m ξ z.2)‖=1 from unit_norm hu.unit χ,
      MulChar.one_apply hu,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog,one_mul]
  · simp [MulChar.map_nonunit _ hu]

def ModeAt (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E))
    (m : ℕ) (ξ : 𝓞 E) (X : ℕ) (U : Finset (GenPair E))
    (A δ : ℝ) (J : ℕ) : Prop :=
  ∀ (χ : MulChar (Fibre E m) ℂ) (i j : ℤ), i.natAbs ≤ J → j.natAbs ≤ J →
    ‖primeMode σ τ P u c m ξ χ i j X U -
      trivialMain A χ * (∫ z, packet i j (twist u m χ) z ∂planeWeight P)‖ ≤ δ

theorem ModeAt.OK {A δ : ℝ} {J : ℕ}
    (hmodes : ModeAt σ τ P₀ u₀ c m ξ X U A δ J)
    (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hE : Module.finrank ℚ E = 2) (hm : 0 < m) (hc : c ≠ 0)
    (hξ : primitive c m ξ) (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X)
    (χ : MulChar (Fibre E m) ℂ) (hn : n^2 ≤ J) :
    packetOK U (azimuth σ τ P₀ X) (frameW c m ξ χ) (planeWeight P₀)
      (trivialMain A χ) (twist u₀ m χ) δ n := by
  intro i j hi hj
  have h := hmodes χ i j (hi.trans hn) (hj.trans hn)
  rw [←primeMode_eq hp hu hE hm hc hξ hf] at h
  unfold errorFn
  convert h using 4
  unfold frameW azimuth mode
  ring

theorem azimuth_mem (hP : 0 < P₀) (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X) :
    ∀ z ∈ U, azimuth σ τ P₀ X z ∈ unitSquare := by
  intro z hz
  exact mem_tile ((frame_iff hP _).mp ((hf z).mp hz).2.2).2.2

theorem main_norm {A : ℝ} (ha : 0 ≤ A) (χ : MulChar (Fibre E m) ℂ) :
    ‖trivialMain A χ‖ ≤ A := by
  unfold trivialMain
  split <;> simp [Complex.norm_real,abs_of_nonneg ha,ha]

theorem true_window (hK : 32 ≤ K) (hX : 0 < X) (ht : Strict K t η)
    (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ))
    (hP : 0 < P₀)
    (hf : Fits P₀ (target K t η (1/dilation K η e β)))
    (hz : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X)
    (hB : ∀ z, z∈Ω ↔ z ∈ allPairs e β c t η ((X:ℝ)/dilation K η e β)) :
    U.filter (fun z => azimuth σ τ P₀ X z ∈ undial P₀ ⁻¹' target K t η (1/dilation K η e β)) = Ω := by
  ext1 z
  have he := target_points hK hX ht hσ hτ z.2
  rw [mem_filter,hz,hB]
  constructor
  · rintro ⟨⟨hp,hg,hs⟩,hw⟩
    obtain ⟨ha,hb,-⟩ := (frame_iff hP _).mp hs
    exact ⟨hp,hg,he.mp (by rwa [Set.mem_preimage,azimuth,back_dial hP ha hb] at hw)⟩
  · rintro ⟨hp,hg,hw⟩
    have hh := he.mpr hw
    obtain ⟨ha,hb,-⟩ := hf _ hh
    exact ⟨⟨hp,hg,hf.subset hP hh⟩,
      by rwa [Set.mem_preimage,azimuth,back_dial hP ha hb]⟩


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiJoint
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

/-- Prime-ideal input. No window parameter, no CRT subsets, no sharp irrational polygon. -/
def ModeSW (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    (∃ ξ : 𝓞 E, primitive c m ξ) → ∃ ξ₀ : 𝓞 E, primitive c m ξ₀ ∧
      ∀ U : Finset (GenPair E), (∀ z, z∈U ↔ z ∈ zframe σ τ c P X) →
        ModeAt σ τ P u c m ξ₀ X U (B*(X:ℝ)^2) (C*(X:ℝ)^2 / Real.log X ^ (n*9))
          ⌊4*Real.log X^(n*4)⌋₊

theorem freq_le {a : ℝ} (ha : 1 ≤ a) : ⌈a^2⌉₊^2 ≤ ⌊4*a^4⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact (pow_le_pow_left₀ (by positivity) (freq_choice ha).2.2 2).trans_eq (by ring)

theorem log_pow_top (n : ℕ) : Tendsto (fun X : ℕ => Real.log X ^ (n+1)) atTop atTop := by
  exact (tendsto_pow_atTop (Nat.succ_ne_zero n)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

set_option maxHeartbeats 800000 in
theorem ModeSW.channel (hM : ModeSW σ τ P₀ u₀ c)
    (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hE : Module.finrank ℚ E = 2) (hc : c ≠ 0)
    (hK : 32 ≤ K) (ht : Strict K t η) (ho : 0 < orient e β)
    (hσ : ∀ α, σ (incl E α) = (arch e β (plusRoot K) α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β (minusRoot K) α:ℂ))
    (hf : Fits P₀ (target K t η (1/dilation K η e β))) :
    ChannelSW K e β c t η := by
  obtain ⟨B,hB,hb⟩ := hM
  have hd := one_div_pos.mpr (dilation_pos ht e β)
  obtain ⟨L,hL⟩ := target_tight hK hd hu.1 ht.1 hf
  let T := target K t η (1/dilation K η e β)
  have ht₀ := target_sector hK ht hd
  have hw : 0 < volume.real T := by
    have hη : 0 < (η:ℝ) := by exact_mod_cast ht.1
    have hg := gap_pos hK
    unfold T
    rw [target_vol hK hd ht.1];positivity
  refine ⟨B * volume.real T,mul_pos hB hw,?_⟩
  intro j n
  obtain ⟨C,hC,hc'⟩ := hb j (n+1) (Nat.succ_pos _)
  have hctrl := hL.controls (Λ:=GenPair E) hB.le hC (planeWeight_ae hu.1)
  let D := windowCost B C ((planeWeight P₀).real Set.univ) L
  have hD : 0 ≤ D := windowCost_nn hB.le hC measureReal_nonneg hL.1
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,ReciprocalSums.MeanValues.Lattice.log_eventually 1,hc',
    (log_pow_top n).eventually hctrl] with X hX hlog hi hh
  intro m hm hsize hh'
  obtain ⟨ξ,hξ,hξ'⟩ := hi m hm hsize hh'
  refine ⟨ξ,hξ,?_⟩
  intro Ω hΩ χ
  let U := (zframe_finite (P:=P₀) hK hX ho hc hσ hτ).toFinset
  have hz : ∀ z, z ∈ U ↔ z ∈ zframe σ τ c P₀ X := by
    intro z; exact Set.Finite.mem_toFinset _
  have hs := hξ' U hz
  rw [pow_mul,pow_mul] at hs
  let a := Real.log X ^ (n+1)
  have ha : 1 ≤ a := one_le_pow₀ hlog
  have hω := hs.OK hp hu hE hm hc hξ hz χ (freq_le ha)
  have hω₀ := hs.OK hp hu hE hm hc hξ hz 1 (freq_le ha)
  rw [←frameW_norm hE hm c ξ χ, twist_one,show
      trivialMain (B*(X:ℝ)^2) (1:MulChar (Fibre E m) ℂ) = ((B*(X:ℝ)^2:ℝ):ℂ) by
      simp [trivialMain]] at hω₀
  have hbound := hh ((X:ℝ)^2) (sq_nonneg _) U (azimuth σ τ P₀ X)
    (frameW c m ξ χ) (fun z => ‖frameW c m ξ χ z‖) _
    (trivialMain (B*(X:ℝ)^2) χ) (azimuth_mem hu.1 hz) (fun _ _ => le_rfl)
      (main_norm (by positivity) _) (twist_le u₀ m χ) hω₀ hω
  have he : trivialMain (B*(X:ℝ)^2) χ * (volume.real T:ℂ) =
      trivialMain (B * volume.real T * (X:ℝ)^2) χ := by
    by_cases h : χ=1 <;> simp [trivialMain,h]; ring
  rw [true_window hK hX ht hσ hτ hu.1 hf hz hΩ,
    hf.weight hu.1 ht₀.1.measurableSet,he] at hbound
  exact hbound.trans (div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg _))
    (pow_pos (by linarith : 0 < Real.log X) _) (pow_le_pow_right₀ hlog (Nat.le_succ _)))

def ModeInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
    ∀ σ τ : E →+* ℂ, PlacePair σ τ → ∀ u : (𝓞 E)ˣ, ∀ P : ℝ, Period σ τ u P →
    ∀ c : Ideal (𝓞 E), c ≠ 0 → ModeSW σ τ P u c

theorem channels_of_modes (h : ModeInput) : ChannelInput := by
  intro E _ _ he K hk h4 β hβ e ho c hc t η ht
  obtain ⟨σ,τ,hne,hall,hσ,hτ⟩ := arch_pair he hk ho hβ
  have hp : PlacePair σ τ :=
    ⟨hne,hall,by intro α; rw [hσ,hτ,Complex.ofReal_im,Complex.ofReal_im]; exact ⟨rfl,rfl⟩⟩
  obtain ⟨u,L,hu⟩ := pell_period (σ:=σ) (τ:=τ) hk h4 hβ
    (by rw [hσ,arch_self ho]) (by rw [hτ,arch_self ho])
  obtain ⟨v,P,hv,hf⟩ := fit_period hu
    (target_sector hk ht (one_div_pos.mpr (dilation_pos ht e β)))
  exact (h E he σ τ hp v P hv c hc).channel hp hv he hc hk ht ho hσ hτ hf

theorem selection_of_modes (h : ModeInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_channels (channels_of_modes h) htail


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiAngular
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

def radial (P s : ℝ) : ℝ := Real.exp (P*(s-1/2))

def jac (P : ℝ) (z : RP) : RP →L[ℝ] RP :=
  (planar (P*radial P z.1) 0 (P*Real.exp (P*(z.2-z.1)))
    (-P*Real.exp (P*(z.2-z.1)))).toContinuousLinearMap

theorem undial_fderiv (P : ℝ) (z : RP) : HasFDerivAt (undial P) (jac P z) z := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)
  have h₁ := ((hx.sub_const (1/2:ℝ)).const_mul P).exp
  have h₂ := (((hy.sub hx).const_mul P).exp).neg
  have h := h₁.prodMk h₂
  convert h using 1
  · rfl
  ext <;> simp [jac,planar_apply,radial] <;> ring

theorem jac_det (P : ℝ) (z : RP) : |(jac P z).det| = P^2*radial P z.2 := by
  change |LinearMap.det (planar _ _ _ _)| = _
  rw [planar_det,zero_mul,sub_zero]
  unfold radial
  rw [show P*(z.2-1/2) = P*(z.1-1/2)+P*(z.2-z.1) by ring,Real.exp_add]
  rw [show P*Real.exp (P*(z.1-1/2)) * (-P*Real.exp (P*(z.2-z.1))) =
    -(P^2*(Real.exp (P*(z.1-1/2))*Real.exp (P*(z.2-z.1)))) by ring,
    abs_neg,abs_of_nonneg (by positivity)]

theorem planeWeight_integral (hP : 0 < P₀) {f : RP → ℂ} (hf : Continuous f) :
    (∫ z, f z ∂planeWeight P₀) =
     ∫ z in tile, ((P₀^2 * radial P₀ z.2 : ℝ) : ℂ) * f z := by
  have hi : Function.Injective (undial P₀) := Function.LeftInverse.injective (dial_back hP)
  rw [planeWeight, integral_map (dial_meas _).aemeasurable hf.aestronglyMeasurable,sheet,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (show MeasurableSet tile from measurableSet_Ico.prod measurableSet_Ico)
      (f':=jac P₀) (fun z _ => (undial_fderiv _ z).hasFDerivWithinAt) hi.injOn]
  simp only [dial_back hP,jac_det,Complex.real_smul]

def radialMain (P : ℝ) (j : ℤ) : ℂ :=
  ∫ s in Set.Ioc (0:ℝ) 1, ((P*radial P s:ℝ):ℂ) * trig j s

theorem packet_integral (hP : 0 < P₀) (i j : ℤ) :
    (∫ z, packet i j 0 z ∂planeWeight P₀) =
      (if i = 0 then 1 else 0) * (P₀:ℂ) * radialMain P₀ j := by
  have hc : Continuous (packet i j 0) := by unfold packet wave;fun_prop
  rw [planeWeight_integral hP hc]
  have h (z : RP) : ((P₀^2 * radial P₀ z.2 : ℝ) : ℂ) * packet i j 0 z =
      (trig i z.1 * (P₀:ℂ)) * (((P₀*radial P₀ z.2:ℝ):ℂ) * trig j z.2) := by
    unfold packet trig
    rw [sub_zero,wave_add];push_cast;ring
  simp_rw [h]
  rw [tile,Measure.volume_eq_prod,←Measure.prod_restrict,
    integral_prod_mul (fun t => trig i t * (P₀:ℂ))
      (fun s => ((P₀*radial P₀ s:ℝ):ℂ) * trig j s),integral_mul_const,
    ← integral_Icc_eq_integral_Ico, unit_trig_int,← integral_Icc_eq_integral_Ico,
    integral_Icc_eq_integral_Ioc]
  rfl


def trigD (j : ℤ) (s : ℝ) := trig j s * ((2*Real.pi*(j:ℝ) : ℝ):ℂ) * Complex.I

def radialF (P s : ℝ) : ℂ := ((radial P s - radial P 0 : ℝ):ℂ)

theorem radialF_deriv (P s : ℝ) : HasDerivAt (radialF P) ((P*radial P s:ℝ):ℂ) s := by
  unfold radialF radial
  simpa only [mul_one,mul_comm] using
    (((((hasDerivAt_id' s).sub_const (1/2:ℝ)).const_mul P).exp).sub_const
      (Real.exp (P*(0-1/2)))).ofReal_comp

theorem trig_deriv (j : ℤ) (s : ℝ) : HasDerivAt (trig j) (trigD j s) s := by
  unfold trigD trig wave
  simpa only [mul_one,mul_assoc] using
    ((((hasDerivAt_id' s).const_mul (2*Real.pi*j)).ofReal_comp).mul_const Complex.I).cexp

theorem trigD_cont (j : ℤ) : Continuous (trigD j) :=
  ((trig_cont _).mul continuous_const).mul continuous_const

theorem trigD_norm (j : ℤ) (s : ℝ) : ‖trigD j s‖ = 2*Real.pi*j.natAbs := by
  simp [trigD,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem radialMain_parts (P : ℝ) (j : ℤ) :
    radialMain P j = radialF P 1 -
      ∫ s in Set.Ioc (0:ℝ) 1, radialF P s * trigD j s := by
  have hc : Continuous (fun s => ((P*radial P s:ℝ):ℂ)) := by unfold radial;fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=radialF P) (u':=fun s => ((P*radial P s:ℝ):ℂ))
    (v:=trig j) (v':=trigD j) (a:=(0:ℝ)) (b:=1) (fun s _ => radialF_deriv _ _)
    (fun s _ => trig_deriv _ _) (hc.intervalIntegrable 0 1)
    ((trigD_cont _).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    show radialF P 0 = 0 by simp [radialF],show trig j 1 = 1 by simp [trig],
    zero_mul,sub_zero,mul_one] at h
  unfold radialMain
  rw [h]
  abel


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiAbel
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

variable {y₁ : Λ → ℝ}

def prefixW (Ω : Finset Λ) (y : Λ → ℝ) (w : Λ → ℂ) (s : ℝ) :=
  ∑ z ∈ Ω.filter (fun z => y z < s), w z

theorem prefix_times (Ω : Finset Λ) (y : Λ → ℝ) (w : Λ → ℂ) (j : ℤ) (s : ℝ) :
    prefixW Ω y w s * trigD j s =
      ∑ z ∈ Ω, (Set.Ioi (y z)).indicator (fun t => w z * trigD j t) s := by
  rw [prefixW,Finset.sum_mul,Finset.sum_filter]
  rfl

theorem indicator_int (u : ℂ) (c : ℝ) (j : ℤ) :
    IntegrableOn ((Set.Ioi c).indicator (fun t => u * trigD j t)) (Set.Ioc (0:ℝ) 1) :=
  ((continuous_const.mul (trigD_cont j)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ioi

theorem prefix_parts (Ω : Finset Λ) (y : Λ → ℝ) (w : Λ → ℂ) (j : ℤ)
    (hy : ∀ z ∈ Ω, y z ∈ Set.Ico (0:ℝ) 1) :
    (∑ z ∈ Ω, w z * trig j (y z)) =
      prefixW Ω y w 1 - ∫ s in Set.Ioc (0:ℝ) 1, prefixW Ω y w s * trigD j s := by
  have he : prefixW Ω y w 1 = ∑ z ∈ Ω, w z := by
    unfold prefixW
    rw [filter_eq_self.mpr (fun z hz => (hy _ hz).2)]
  simp_rw [prefix_times]
  rw [he,integral_finsetSum _ (fun z _ => indicator_int _ _ _),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hh : (Set.Ioc (0:ℝ) 1) ∩ Set.Ioi (y z) = Set.Ioc (y z) 1 := by
    ext s
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(hy z hz).1.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ioi,hh,integral_const_mul,
    ←intervalIntegral.integral_of_le (hy _ hz).2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => trig_deriv j s)
      ((trigD_cont j).intervalIntegrable _ _),show trig j 1 = 1 by simp [trig]]
  ring

theorem prefix_bound {P : ℝ} (hy : ∀ z ∈ Ω', y₁ z ∈ Set.Ico (0:ℝ) 1)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖prefixW Ω' y₁ ω s - A₀*radialF P s‖ ≤ δ)
    (j : ℤ) :
    ‖(∑ z ∈ Ω', ω z * trig j (y₁ z)) - A₀ * radialMain P j‖ ≤
      δ * (1 + 2 * Real.pi * j.natAbs) := by
  let f := fun s => prefixW Ω' y₁ ω s * trigD j s
  let g := fun s => A₀ * (radialF P s * trigD j s)
  have hi : IntegrableOn f (Set.Ioc (0:ℝ) 1) := by
    simp only [f,prefix_times]
    exact integrable_finsetSum _ (fun z _ => indicator_int _ _ _)
  have hj : IntegrableOn g (Set.Ioc (0:ℝ) 1) := by
    have hu : Continuous (radialF P) :=
      continuous_iff_continuousAt.mpr (fun s => (radialF_deriv _ _).continuousAt)
    exact (continuous_const.mul (hu.mul (trigD_cont _))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hb : ‖∫ s in Set.Ioc (0:ℝ) 1, f s - g s‖ ≤ δ * (2 * Real.pi * j.natAbs) := by
    apply (norm_setIntegral_le_of_norm_le_const (C:=δ*(2*Real.pi*j.natAbs))
      measure_Ioc_lt_top _).trans
    · simp [Real.volume_real_Ioc]
    · intro s hs
      unfold f g
      rw [←mul_assoc,←sub_mul,norm_mul,trigD_norm]
      exact mul_le_mul_of_nonneg_right (hc s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  rw [prefix_parts Ω' y₁ ω j hy,radialMain_parts,mul_sub,←integral_const_mul,
    sub_sub_sub_comm]
  rw [integral_sub hi hj] at hb
  exact (norm_sub_le _ _).trans ((add_le_add (hc _ (Set.right_mem_Icc.mpr zero_le_one)) hb).trans_eq
    (by ring))


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiAnnulus
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

variable {I : Ideal (𝓞 E)}

def owns (σ τ : E →+* ℂ) (c I : Ideal (𝓞 E)) (α : 𝓞 E) :=
  gen α = c*I ∧ 0 < (points σ τ α).1 ∧ (points σ τ α).2 < 0

def rayPrime (σ τ : E →+* ℂ) (c I : Ideal (𝓞 E)) :=
  Prime I ∧ ∃ α : 𝓞 E, owns σ τ c I α

def coheight (P : ℝ) (c : Ideal (𝓞 E)) (X : ℕ) (I : Ideal (𝓞 E)) : ℝ :=
  Real.log ((Ideal.absNorm c:ℝ) * Ideal.absNorm I / (X:ℝ)^2) / P + 1/2

def thresholdN (P : ℝ) (c : Ideal (𝓞 E)) (X : ℕ) (s : ℝ) : ℝ :=
  (X:ℝ)^2 / Ideal.absNorm c * radial P s

theorem coheight_eq (hp : PlacePair σ τ) (P : ℝ) (X : ℕ) (h : gen α = c*I) :
    (dial P (pts σ τ X α)).2 = coheight P c X I := by
  simp only [dial,coheight,radial_norm hp X h]

theorem coheight_lt (hc : c ≠ 0) (hi : Prime I) (hX : 0 < X) (hP : 0 < P₀) (s : ℝ) :
    coheight P₀ c X I < s ↔ (Ideal.absNorm I:ℝ) < thresholdN P₀ c X s := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h1 : 0 < (Ideal.absNorm c:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  have h2 : 0 < (Ideal.absNorm I:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi.ne_zero)
  rw [coheight,thresholdN,radial,←lt_sub_iff_add_lt,div_lt_iff₀ hP,
    mul_comm (s-1/2),Real.log_lt_iff_lt_exp (by positivity : 0 <
    (Ideal.absNorm c:ℝ) * Ideal.absNorm I / (X:ℝ)^2)]
  field_simp

theorem frame_owns (hX : 0 < X) (hP : 0 < P₀)
    (hz : (I,α) ∈ zframe σ τ c P₀ X) : owns σ τ c I α := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  obtain ⟨ha,hb,-⟩ := (frame_iff hP _).mp hz.2.2
  refine ⟨hz.2.1,?_,?_⟩
  · exact pos_of_mul_pos_right ha (inv_pos.mpr hx).le
  · exact neg_of_mul_neg_right hb (inv_pos.mpr hx).le

theorem frame_ideals (hX : 0 < X) (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X) (I : Ideal (𝓞 E)) :
    I ∈ U.image Prod.fst ↔ rayPrime σ τ c I ∧ coheight P₀ c X I ∈ Set.Ico (0:ℝ) 1 := by
  constructor
  · intro h
    have hh := (hf _).mp (primeRep_mem h)
    refine ⟨⟨hh.1,_,frame_owns hX hu.1 hh⟩,?_⟩
    rw [←coheight_eq hp _ _ (frame_owns hX hu.1 hh).1]
    exact ((frame_iff hu.1 _).mp hh.2.2).2.2.2
  · rintro ⟨⟨hi,α,hα⟩,hs⟩
    have hx : 0 < (X:ℝ) := by exact_mod_cast hX
    obtain ⟨n,hn,-⟩ := frame_orbit (X:=X) (α:=α) hu
      (mul_pos (inv_pos.mpr hx) hα.2.1)
      (mul_neg_of_pos_of_neg (inv_pos.mpr hx) hα.2.2)
      (by rw [coheight_eq hp _ _ hα.1]; exact hs)
    have hh : act (u₀^n) (I,α) ∈ U :=
      (hf _).mpr ⟨hi, (act_gen _ _).trans hα.1,hn⟩
    exact mem_image.mpr ⟨_,hh,rfl⟩

theorem prime_band (hX : 0 < X) (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hc : c ≠ 0) (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (I : Ideal (𝓞 E)) :
    I ∈ (U.image Prod.fst).filter (fun I => coheight P₀ c X I < s) ↔
      rayPrime σ τ c I ∧ (Ideal.absNorm I:ℝ) ∈
        Set.Ico (thresholdN P₀ c X 0) (thresholdN P₀ c X s) := by
  rw [mem_filter,frame_ideals hX hp hu hf]
  constructor
  · rintro ⟨⟨h,h₁,-⟩,h₂⟩
    exact ⟨h,le_of_not_gt (fun he => (not_lt_of_ge h₁)
      ((coheight_lt hc h.1 hX hu.1 _).mpr he)),(coheight_lt hc h.1 hX hu.1 _).mp h₂⟩
  · rintro ⟨h,h₁,h₂⟩
    have hh := (coheight_lt hc h.1 hX hu.1 _).mpr h₂
    exact ⟨⟨h,le_of_not_gt (fun he => (not_lt_of_ge h₁)
      ((coheight_lt hc h.1 hX hu.1 _).mp he)),hh.trans_le hs.2⟩,hh⟩


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiMultiplicity
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

theorem multiplicity_pos (hp : PlacePair σ τ) (hP : 0 < P₀) :
    0 < multiplicity σ τ P₀ := by
  have h₁ : (1:(𝓞 E)ˣ) ∈ basisUnits σ τ P₀ := by
    simp [basisUnits,posUnit,points]
  let S := {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ Real.exp P₀}
  have hS : S.Finite := NumberField.Embeddings.finite_of_norm_le E ℂ _
  have h (a : basisUnits σ τ P₀) : incl E a.val ∈ S := by
    obtain ⟨ha,hg⟩ := a.property
    refine ⟨(a.val:𝓞 E).property,?_⟩
    have h₁ : 1 ≤ (points σ τ a.val).1 := by
      have hhs := (le_div_iff₀ hP).mp hg.1
      rw [zero_mul] at hhs
      exact (Real.one_le_exp hhs).trans_eq (Real.exp_log ha.1)
    have hx := (Real.log_lt_iff_lt_exp ha.1).mp
      (show Real.log (points σ τ a.val).1 < P₀ by
        simpa using (div_lt_iff₀ hP).mp hg.2)
    have hy : (points σ τ a.val).2 ≤ 1 := by
      calc
        _ = 1*(points σ τ a.val).2 := (one_mul _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ ha.2.le).trans_eq (ha.prod hp)
    have hnorm (z : ℂ) (hz : z.im=0) (hz' : 0 < z.re) : ‖z‖ = z.re := by
      have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
      calc
        _ = ‖(z.re:ℂ)‖ := by rw [he]
        _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz']
    intro φ
    rcases hp.2.1 φ with rfl|rfl
    · rw [hnorm _ (hp.2.2 a.val).1 ha.1]
      exact hx.le
    · rw [hnorm _ (hp.2.2 a.val).2 ha.2]
      exact hy.trans (Real.one_le_exp hP.le)
  let _ : Finite S := hS.to_subtype
  let f : basisUnits σ τ P₀ → S := fun a => ⟨_,h a⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv : incl E a.val = incl E b.val := congrArg (fun z : S => z.val) hab
    exact Subtype.ext (Units.ext (IsFractionRing.injective (𝓞 E) E hv))
  exact Nat.card_pos_iff.mpr ⟨⟨⟨_,h₁⟩⟩,Finite.of_injective f hf⟩

def angleW (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E))
    (m : ℕ) (ξ : 𝓞 E) (χ : MulChar (Fibre E m) ℂ) (i : ℤ) (α : 𝓞 E) :=
  χ (ratio c m ξ α) *
   wave ((2*Real.pi*i-twist u m χ)*(Real.log (points σ τ α).1/P))

def leadPhase (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ) (χ : MulChar (Fibre E m) ℂ) (i : ℤ)
    (X : ℕ) :=
  wave ((2*Real.pi*i-twist u m χ)*(1/2-Real.log X/P))

theorem mode_angle {I : Ideal (𝓞 E)} (hX : 0 < X) (hp : PlacePair σ τ)
    (ha : owns σ τ c I α) (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ) (ξ : 𝓞 E)
    (χ : MulChar (Fibre E m) ℂ) (i j : ℤ) :
    mode σ τ P u c m ξ χ i j X α =
      leadPhase P u m χ i X * angleW σ τ P u c m ξ χ i α * trig j (coheight P c X I) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hz : (dial P (pts σ τ X α)).1 =
      1/2-Real.log X/P+Real.log (points σ τ α).1/P := by
    simp only [dial,pts,Prod.smul_fst,smul_eq_mul]
    rw [Real.log_mul (inv_pos.mpr hx).ne' ha.2.1.ne',Real.log_inv]
    ring
  unfold mode packet leadPhase angleW trig
  rw [hz,coheight_eq hp _ _ ha.1,mul_add,wave_add,wave_add]
  ring

theorem unit_admissible (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ) :
    admissible σ τ P u m 1 0 := by
  intro a _
  have hu : IsUnit (redO E m a) := Units.isUnit (Units.map (redO E m).toMonoidHom a)
  simp [factor,MulChar.one_apply hu]


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiAngle
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

def angularRate (G : ℝ) (χ : MulChar (Fibre E m) ℂ) (i : ℤ) :=
  if i=0 then trivialMain G χ else 0

def arcW (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) (m : ℕ)
    (ξ : 𝓞 E) (χ : MulChar (Fibre E m) ℂ) (i : ℤ) (α : Ideal (𝓞 E) → 𝓞 E)
    (I : Ideal (𝓞 E)) : ℂ :=
  angleW σ τ P u c m ξ χ i (α I) * Real.log (Ideal.absNorm I)

/-- One angular character on primes of a real, signed principal class.
The first and second bounds are both strict on the right (the top face is not counted). -/
def AngleAt (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) (m : ℕ)
    (ξ : 𝓞 E) (X : ℕ) (G δ : ℝ) (J : ℕ) : Prop :=
  ∀ (χ : MulChar (Fibre E m) ℂ) (i : ℤ), i.natAbs ≤ J → admissible σ τ P u m χ i →
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ T : Finset (Ideal (𝓞 E)),
    (∀ I, I∈T ↔ rayPrime σ τ c I ∧ (Ideal.absNorm I:ℝ) ∈
       Set.Ico (thresholdN P c X 0) (thresholdN P c X s)) →
  ∀ α : Ideal (𝓞 E) → 𝓞 E, (∀ I ∈ T, owns σ τ c I (α I)) →
    ‖∑ I ∈ T, arcW σ τ P u c m ξ χ i α I -
      angularRate G χ i * ((thresholdN P c X s - thresholdN P c X 0:ℝ):ℂ)‖ ≤ δ

def massUnit (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E)) (G : ℝ) :=
  (multiplicity σ τ P:ℝ) * G / (P * Ideal.absNorm c)

def arcTotal (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E))
    (m : ℕ) (χ : MulChar (Fibre E m) ℂ) (i : ℤ) (X : ℕ) (G : ℝ) :=
  (multiplicity σ τ P:ℂ) * leadPhase P u m χ i X *
    (angularRate G χ i * (((X:ℝ)^2 / Ideal.absNorm c:ℝ):ℂ))

theorem angular_main (hP : 0 < P₀) (hc : c ≠ 0)
    (σ τ : E →+* ℂ) (u : (𝓞 E)ˣ) (m : ℕ) (χ : MulChar (Fibre E m) ℂ)
    (i j : ℤ) (X : ℕ) (G : ℝ) :
    trivialMain (massUnit σ τ P₀ c G * (X:ℝ)^2) χ *
      (∫ z, packet i j (twist u m χ) z ∂planeWeight P₀) =
      arcTotal σ τ P₀ u c m χ i X G * radialMain P₀ j := by
  by_cases hχ : χ=1
  · subst χ
    rw [twist_one,packet_integral hP]
    by_cases hi : i=0
    · subst i
      have hp : (P₀:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      have hn : (Ideal.absNorm c:ℂ) ≠ 0 := by
        exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp hc)
      simp [arcTotal,leadPhase,angularRate,trivialMain,massUnit]
      field_simp
    · simp [arcTotal,angularRate,hi]
  · simp [arcTotal,angularRate,trivialMain,hχ]

theorem angular_sum (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hX : 0 < X) (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X)
    {χ : MulChar (Fibre E m) ℂ} {i : ℤ} (ha : admissible σ τ P₀ u₀ m χ i)
    (ξ : 𝓞 E) (j : ℤ) :
    primeMode σ τ P₀ u₀ c m ξ χ i j X U =
      ∑ I ∈ U.image Prod.fst,
        ((multiplicity σ τ P₀:ℂ) * leadPhase P₀ u₀ m χ i X *
         arcW σ τ P₀ u₀ c m ξ χ i (primeRep U) I) * trig j (coheight P₀ c X I) := by
  rw [primeMode,ite_eq_left ha,Finset.mul_sum]
  apply sum_congr rfl
  intro I hi
  have hs := frame_owns hX hu.1 ((hf _).mp (primeRep_mem hi))
  rw [mode_angle hX hp hs,arcW]
  ring

variable {G : ℝ} {J : ℕ}

theorem AngleAt.modes (hh : AngleAt σ τ P₀ u₀ c m ξ X G δ J)
    (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hX : 0 < X) (hc : c ≠ 0) (hδ : 0 ≤ δ)
    (hf : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X) :
    ModeAt σ τ P₀ u₀ c m ξ X U (massUnit σ τ P₀ c G * (X:ℝ)^2)
      ((multiplicity σ τ P₀:ℝ)*δ*(1+2*Real.pi*J)) J := by
  intro χ i j hi hj
  rw [angular_main hu.1 hc]
  by_cases ha : admissible σ τ P₀ u₀ m χ i
  · rw [angular_sum hp hu hX hf ha]
    let w := arcW σ τ P₀ u₀ c m ξ χ i (primeRep U)
    let q := (multiplicity σ τ P₀:ℂ) * leadPhase P₀ u₀ m χ i X
    have hs (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) :
        ‖prefixW (U.image Prod.fst) (coheight P₀ c X) (fun I => q * w I) s -
          arcTotal σ τ P₀ u₀ c m χ i X G * radialF P₀ s‖ ≤ (multiplicity σ τ P₀:ℝ)*δ := by
      have hf' := hh χ i hi ha s h _ (prime_band hX hp hu hc hf h) (primeRep U)
        (fun I hI => frame_owns hX hu.1 ((hf _).mp (primeRep_mem (mem_filter.mp hI).1)))
      have he : arcTotal σ τ P₀ u₀ c m χ i X G * radialF P₀ s =
          q * (angularRate G χ i * ((thresholdN P₀ c X s - thresholdN P₀ c X 0:ℝ):ℂ)) := by
        unfold arcTotal q thresholdN radialF
        push_cast; ring
      rw [he,prefixW,←Finset.mul_sum,←mul_sub,norm_mul]
      have hq : ‖q‖=(multiplicity σ τ P₀:ℝ) := by simp [q,leadPhase]
      rw [hq]
      exact mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _)
    apply (prefix_bound (fun I hI => ((frame_ideals hX hp hu hf _).mp hI).2) hs j).trans
    gcongr
  · have h0 : angularRate G χ i = 0 := by
      by_cases h : i=0
      · have hχ : χ≠1 := by rintro rfl;subst i;exact ha (unit_admissible _ _ _ _ _)
        simp [angularRate,trivialMain,hχ]
      · simp [angularRate,h]
    rw [primeMode,ite_eq_right ha,arcTotal,h0,zero_mul,mul_zero,zero_mul,sub_zero,norm_zero]
    positivity


def AngularSW (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ j n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    (∃ ξ : 𝓞 E, primitive c m ξ) → ∃ ξ₀ : 𝓞 E, primitive c m ξ₀ ∧
      AngleAt σ τ P u c m ξ₀ X G (C*(X:ℝ)^2 / Real.log X ^ (n*13))
        ⌊4*Real.log X^(n*4)⌋₊

theorem angular_loss {x F D : ℝ} (hx : 1 ≤ x) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (n X : ℕ) :
    F * (D * (X:ℝ)^2 / x^(n*13)) * (1+2*Real.pi*⌊4*x^(n*4)⌋₊) ≤
      F * D * (1+8*Real.pi) * (X:ℝ)^2 / x^(n*9) := by
  have hx' : 0 < x := by linarith
  have hh : 1+2*Real.pi*⌊4*x^(n*4)⌋₊ ≤ (1+8*Real.pi)*x^(n*4) :=
    calc
      _ ≤ 1+2*Real.pi*(4*x^(n*4)) := by gcongr;exact Nat.floor_le (by positivity)
      _ ≤ _ := by linarith [one_le_pow₀ (n:=n*4) hx]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ F*(D*(X:ℝ)^2/x^(n*13)))).trans
  rw [show n*13=n*9+n*4 by omega,pow_add]
  apply le_of_eq
  field_simp

theorem AngularSW.modes (h : AngularSW σ τ P₀ u₀ c) (hp : PlacePair σ τ)
    (hu : Period σ τ u₀ P₀) (hc : c ≠ 0) :
    ModeSW σ τ P₀ u₀ c := by
  obtain ⟨G,hG,H⟩ := h
  have hs := multiplicity_pos hp hu.1
  have hP := hu.1
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  refine ⟨massUnit σ τ P₀ c G,by unfold massUnit;positivity,?_⟩
  intro j n hn'
  obtain ⟨C,hC,hh⟩ := H j n hn'
  refine ⟨(multiplicity σ τ P₀:ℝ)*C*(1+8*Real.pi),by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0,ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hx hX hl
  intro m hm hsize hξ
  obtain ⟨ξ,he,hr⟩ := hx m hm hsize hξ
  refine ⟨ξ,he,?_⟩
  intro U hf χ i l hi hl'
  have hd : 0 < Real.log X := by linarith
  exact (hr.modes hp hu hX hc (by positivity) hf χ i l hi hl').trans
    (angular_loss hl (Nat.cast_nonneg _) hC n X)

def AngularInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
    ∀ σ τ : E →+* ℂ, PlacePair σ τ → ∀ u : (𝓞 E)ˣ, ∀ P : ℝ, Period σ τ u P →
    ∀ c : Ideal (𝓞 E), c ≠ 0 → AngularSW σ τ P u c

theorem modes_of_angular (h : AngularInput) : ModeInput := by
  intro E _ _ he σ τ hp u P hu c hc
  exact (h E he σ τ hp u P hu c hc).modes hp hu hc

theorem selection_of_angular (h : AngularInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_modes (modes_of_angular h) htail


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiLift
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

theorem circle_extension {G : Type} [CommGroup G] (H : Subgroup G) (f : H →* Circle) :
    ∃ g : G →* Circle, ∀ h : H, g h.1 = f h := by
  let _ : DivisibleBy (Additive Circle) ℤ :=
    divisibleByOfSMulRightSurj _ _ (by
      intro n hn x
      obtain ⟨t,ht⟩ := Circle.exp_surjective x.toMul
      refine ⟨Additive.ofMul (Circle.exp (t/n)),?_⟩
      change Additive.ofMul (Circle.exp (t/n) ^ n) = Additive.ofMul (x.toMul)
      rw [←Circle.exp_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hn),ht])
  have hi : Module.Injective.{0} ℤ (Additive Circle) :=
    (Module.Baer.of_divisible _).injective
  obtain ⟨g,hg⟩ := hi.out ((MonoidHom.toAdditive H.subtype).toIntLinearMap)
    (show Function.Injective _ from fun a b h => Subtype.ext h)
    (MonoidHom.toAdditive f).toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom,fun h => hg (Additive.ofMul h)⟩

section
variable {G : Type} [CommGroup G] [Finite G]

theorem dual_card : Nat.card (G →* ℂˣ) = Nat.card G :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

@[instance_reducible] def dualFintype (G : Type) [CommGroup G] [Finite G] : Fintype (G →* ℂˣ) :=
  let _ : Finite (G →* ℂˣ) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (G →* ℂˣ) by
      rw [dual_card]; exact Nat.card_pos)).2
  Fintype.ofFinite _

theorem dual_norm (χ : G →* ℂˣ) (x : G) : ‖(χ x:ℂ)‖ = 1 := by
  have hh : 0 < Nat.card G := Nat.card_pos
  apply (pow_left_strictMonoOn₀ hh.ne').injOn (norm_nonneg _) zero_le_one
  dsimp only
  rw [←norm_pow,←Units.val_pow_eq_pow_val,←map_pow,pow_card_eq_one',map_one,Units.val_one,
    norm_one,one_pow]

theorem dual_sum [Fintype (G →* ℂˣ)] (x : G) :
    ∑ χ : G →* ℂˣ, (χ x:ℂ) = if x=1 then (Nat.card G:ℂ) else 0 := by
  by_cases hx : x=1
  · simp [hx,←Nat.card_eq_fintype_card,dual_card]
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  have hh : (φ x:ℂ) ≠ 1 := fun h => hφ (Units.ext h)
  rw [ite_eq_right hx]
  refine eq_zero_of_mul_eq_self_left hh ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft φ) _ _ (fun χ => rfl)

end


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiNarrow
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

abbrev IFI (E : Type) [Field E] [NumberField E] := (FractionalIdeal (𝓞 E)⁰ E)ˣ
abbrev princip (E : Type) [Field E] [NumberField E] := toPrincipalIdeal (𝓞 E) E

variable {F G : E →+* ℝ}

theorem embed_real (h : ∀ a : 𝓞 E, (σ (incl E a)).im=0) (x : E) :
    (σ x).im=0 := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [map_div₀,Complex.div_im,h a,h b]
  ring

def realSite (σ : E →+* ℂ) (h : ∀ a : 𝓞 E, (σ (incl E a)).im=0) : E →+* ℝ where
  toFun x := (σ x).re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [Complex.mul_re,embed_real h]

theorem real_sites (hp : PlacePair σ τ) :
    ∃ F G : E →+* ℝ, F ≠ G ∧ ∀ a : 𝓞 E, points σ τ a = (F (incl E a), G (incl E a)) := by
  let F := realSite σ (fun a => (hp.2.2 a).1)
  let G := realSite τ (fun a => (hp.2.2 a).2)
  refine ⟨F,G,?_,fun _ => rfl⟩
  intro he
  apply hp.1
  apply RingHom.ext
  intro x
  exact Complex.ext (congrArg (fun f : E →+* ℝ => f x) he)
    ((embed_real (fun a => (hp.2.2 a).1) x).trans (embed_real (fun a => (hp.2.2 a).2) x).symm)

theorem mixed_sign (h : F ≠ G) : ∃ x : Eˣ, 0 < F (x:E) ∧ G (x:E) < 0 := by
  have hh {A B : E →+* ℝ} {x : E} (hl : B x < A x) :
      ∃ y : E, 0 < A y ∧ B y < 0 := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    refine ⟨x-(q:E),?_,?_⟩
    · simpa using sub_pos.mpr hq'
    · simpa using sub_neg.mpr hq
  have hu : ∃ x : E, F x ≠ G x := by
    by_contra! hh
    exact h (RingHom.ext hh)
  obtain ⟨x,hx⟩ := hu
  have hx' : ∃ y : E, 0 < F y ∧ G y < 0 := by
    rcases lt_or_gt_of_ne hx with hi|hi
    · obtain ⟨y,hy,hz⟩ := hh hi
      exact ⟨-y,by simpa using hz,by simpa using hy⟩
    · exact hh hi
  obtain ⟨y,hy,hz⟩ := hx'
  have hne : y≠0 := by rintro rfl;simp at hy
  exact ⟨Units.mk0 y hne,hy,hz⟩

def posGrp (F G : E →+* ℝ) : Subgroup Eˣ where
  carrier := {u | 0 < F (u:E) ∧ 0 < G (u:E)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change 0 < F ((a*b:Eˣ):E) ∧ _
    rw [Units.val_mul,map_mul,map_mul]
    exact ⟨mul_pos ha.1 hb.1,mul_pos ha.2 hb.2⟩
  inv_mem' {a} ha := by
    change 0 < F ((a⁻¹:Eˣ):E) ∧ _
    rw [Units.val_inv_eq_inv_val,map_inv₀,map_inv₀]
    exact ⟨inv_pos.mpr ha.1,inv_pos.mpr ha.2⟩

def signs (F G : E →+* ℝ) (a : Eˣ) : Bool × Bool :=
  (decide (0 < F (a:E)),decide (0 < G (a:E)))

theorem same_sign {a b : Eˣ} (h : signs F G a = signs F G b) : a/b ∈ posGrp F G := by
  have aux {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (he : decide (0<x) = decide (0<y)) :
      0 < x / y := by
    simp only [decide_eq_decide] at he
    rcases lt_or_gt_of_ne hx with h'|h'
    · exact div_pos_of_neg_of_neg h' (lt_of_le_of_ne
        (le_of_not_gt (mt he.mpr (not_lt_of_ge h'.le))) hy)
    · exact div_pos h' (he.mp h')
  have hn (f : E →+* ℝ) (u : Eˣ) : f (u:E) ≠ 0 := (map_ne_zero_iff f f.injective).mpr u.ne_zero
  change 0 < F ((a/b:Eˣ):E) ∧ 0 < G ((a/b:Eˣ):E)
  simp only [Units.val_div_eq_div_val,map_div₀]
  exact ⟨aux (hn _ _) (hn _ _) (congrArg Prod.fst h),
    aux (hn _ _) (hn _ _) (congrArg Prod.snd h)⟩


def plusPrin (F G : E →+* ℝ) := (posGrp F G).map (princip E)
abbrev NC (F G : E →+* ℝ) := IFI E ⧸ plusPrin F G

def narrowMk (F G : E →+* ℝ) := QuotientGroup.mk' (plusPrin F G)

theorem principal_sign {x y : Eˣ} (he : signs F G x = signs F G y) :
    narrowMk F G (princip E x) = narrowMk F G (princip E y) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact ⟨x/y,same_sign he,map_div _ _ _⟩

instance NC_finite (F G : E →+* ℝ) : Finite (NC F G) := by
  let A := (princip E).range
  let M := QuotientGroup.mk' A
  let _ : Finite (IFI E ⧸ A) := Finite.of_surjective
    (ClassGroup.equiv (R:=𝓞 E) E) (ClassGroup.equiv (R:=𝓞 E) E).surjective
  choose r hr using QuotientGroup.mk'_surjective A
  let S := Set.range (signs F G)
  choose t ht using (fun s : S => s.property)
  let f : (IFI E ⧸ A) × S → NC F G :=
    fun z => narrowMk F G (princip E (t z.2) * r z.1)
  refine Finite.of_surjective f ?_
  intro z
  obtain ⟨I,rfl⟩ := QuotientGroup.mk'_surjective (plusPrin F G) z
  have he : I / r (M I) ∈ A := QuotientGroup.eq_iff_div_mem.mp (hr (M I)).symm
  obtain ⟨u,hu⟩ := he
  let s : S := ⟨signs F G u, u, rfl⟩
  refine ⟨(M I,s),?_⟩
  change narrowMk F G (princip E (t s) * r (M I)) = narrowMk F G I
  rw [map_mul,principal_sign (show signs F G (t s) = signs F G u from ht s),←map_mul,
    show princip E u = I/r (M I) from hu,div_mul_cancel]

abbrev iUnit (E : Type) [Field E] [NumberField E] := FractionalIdeal.mk0 (R:=𝓞 E) E

def iLift {I : Ideal (𝓞 E)} (hI : I≠0) : IFI E :=
  iUnit E ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩

theorem iLift_coe {I : Ideal (𝓞 E)} (hI : I≠0) :
    (iLift hI).val = (I : FractionalIdeal (𝓞 E)⁰ E) := rfl

theorem iLift_mul {I J : Ideal (𝓞 E)} (hI : I≠0) (hJ : J≠0) :
    iLift (mul_ne_zero hI hJ) = iLift hI * iLift hJ := by
  apply Units.ext
  rw [iLift_coe,Units.val_mul,iLift_coe,iLift_coe,FractionalIdeal.coeIdeal_mul]

theorem iLift_exists {I : Ideal (𝓞 E)} (hI : I≠0) {x : Eˣ}
    (he : iLift hI = princip E x) :
    ∃ a : 𝓞 E, gen a = I ∧ incl E a = (x:E) := by
  have hc : (I : FractionalIdeal (𝓞 E)⁰ E) = FractionalIdeal.spanSingleton (𝓞 E)⁰ (x:E) := by
    rw [← iLift_coe hI,he];rfl
  have hm : (x:E) ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [hc,FractionalIdeal.mem_spanSingleton]
    exact ⟨1,one_smul _ _⟩
  obtain ⟨a,_,ha⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 E)⁰).mp hm
  refine ⟨a,?_,ha⟩
  apply FractionalIdeal.coeIdeal_injective (K:=E)
  unfold gen
  dsimp only
  rw [FractionalIdeal.coeIdeal_span_singleton,hc,ha]


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiClass
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

def narrowClass (F G : E →+* ℝ) (I : Ideal (𝓞 E)) : NC F G :=
  if h : I ≠ 0 then narrowMk F G (iLift h) else 1

theorem narrowClass_mul (F G : E →+* ℝ) (hc : c ≠ 0) (hi : I ≠ 0) :
    narrowClass F G (c*I) = narrowClass F G c * narrowClass F G I := by
  simp only [narrowClass,dite_eq_left (mul_ne_zero hc hi),dite_eq_left hc,
    dite_eq_left hi]
  rw [iLift_mul hc hi,map_mul]

def rayClass (F G : E →+* ℝ) (c : Ideal (𝓞 E)) (v : Eˣ) : NC F G :=
  narrowMk F G (princip E v) / narrowClass F G c

theorem owns_class (h : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hv : 0 < F (v₀:E)) (hv' : G (v₀:E) < 0)
    (hc : c ≠ 0) (hi : I ≠ 0) :
    (∃ α, owns σ τ c I α) ↔ narrowClass F G I = rayClass F G c v₀ := by
  rw [rayClass]
  refine Iff.trans ?_ (eq_div_iff_mul_eq'' (a:=narrowClass F G I)
    (b:=narrowMk F G (princip E v₀)) (c:=narrowClass F G c)).symm
  rw [←narrowClass_mul _ _ hc hi,
    narrowClass,dite_eq_left (mul_ne_zero hc hi)]
  constructor
  · rintro ⟨a,hg,h₁,h₂⟩
    rw [h] at h₁ h₂
    have hp : incl E a ≠ 0 := by
      change 0 < F (incl E a) at h₁
      intro hs
      rw [hs,map_zero] at h₁
      exact lt_irrefl _ h₁
    let u := Units.mk0 (incl E a) hp
    have he : iLift (mul_ne_zero hc hi) = princip E u := by
      apply Units.ext
      rw [iLift_coe,←hg]
      exact FractionalIdeal.coeIdeal_span_singleton a
    rw [he]
    apply principal_sign
    have hx : 0 < F (u:E) := h₁
    have hy : G (u:E) < 0 := h₂
    simp [signs,hx,not_lt_of_ge hy.le,hv,not_lt_of_ge hv'.le]
  · intro he
    obtain ⟨u,hu,hs⟩ := QuotientGroup.eq_iff_div_mem.mp he
    have hprin : iLift (mul_ne_zero hc hi) = princip E (u*v₀) := by
      rw [map_mul,hs,div_mul_cancel]
    obtain ⟨a,hg,ha⟩ := iLift_exists _ hprin
    refine ⟨a,hg,?_⟩
    rw [h,ha,Units.val_mul,map_mul,map_mul]
    exact ⟨mul_pos hu.1 hv,mul_neg_of_pos_of_neg hu.2 hv'⟩

theorem narrow_criterion (h : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hv : 0 < F (v₀:E)) (hv' : G (v₀:E) < 0)
    (hc : c ≠ 0) (I : Ideal (𝓞 E)) :
    rayPrime σ τ c I ↔ Prime I ∧ narrowClass F G I = rayClass F G c v₀ :=
  and_congr_right (fun hi => owns_class h hv hv' hc hi.ne_zero)


section
variable {M H : Type} [CommMonoid M] [CommGroup H]

theorem monoid_circle_extension (g : M →* H) (η : M →* Circle)
    (hi : ∀ a b, g a = g b → η a = η b) :
    ∃ f : H →* Circle, ∀ x : M, f (g x) = η x := by
  let U : Subgroup H :=
    { carrier := {x | ∃ a b : M, x = g a / g b}
      one_mem' := ⟨1,1,(div_self' _).symm⟩
      inv_mem' := by
        rintro x ⟨a,b,rfl⟩
        exact ⟨b,a,inv_div _ _⟩
      mul_mem' := by
        rintro x y ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        exact ⟨a*c,b*d,by rw [map_mul,map_mul,div_mul_div_comm]⟩ }
  choose a b h using (show ∀ x : U, ∃ a b : M, x.val = g a / g b from fun x => x.property)
  let h₀ (x : U) := η (a x) / η (b x)
  have ind (x : U) (s t : M) (he : x.val = g s / g t) : h₀ x = η s / η t := by
    apply div_eq_div_iff_mul_eq_mul.mpr
    rw [←map_mul,←map_mul]
    exact hi _ _ (by rw [map_mul,map_mul]; exact div_eq_div_iff_mul_eq_mul.mp ((h x).symm.trans he))
  let f : U →* Circle :=
    { toFun := h₀
      map_one' := by rw [ind 1 1 1 ((div_self' _).symm),div_self']
      map_mul' := by
        intro x y
        rw [ind _ (a x*a y) (b x*b y) (by rw [Subgroup.coe_mul,h x,h y,map_mul,map_mul,
          div_mul_div_comm]),map_mul,map_mul]
        exact (div_mul_div_comm _ _ _ _).symm }
  obtain ⟨φ,hφ⟩ := circle_extension U f
  refine ⟨φ,fun s => ?_⟩
  let u : U := ⟨g s,s,1,by rw [map_one,div_one]⟩
  calc
    φ (g s) = h₀ u := hφ u
    _ = η s / η 1 := ind u s 1 (by rw [map_one,div_one])
    _ = η s := by rw [map_one,div_one]
end


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiHecke
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}

def admissibleElt (σ τ : E →+* ℂ) (m : ℕ) (a : 𝓞 E) :=
  0 < (points σ τ a).1 ∧ 0 < (points σ τ a).2 ∧ IsUnit (redO E m a)

theorem admissibleElt.mul (hp : PlacePair σ τ)
    (ha : admissibleElt σ τ m α) (hb : admissibleElt σ τ m ζ) :
    admissibleElt σ τ m (α*ζ) := by
  rw [admissibleElt,points_mul hp,map_mul]
  exact ⟨mul_pos ha.1 hb.1,mul_pos ha.2.1 hb.2.1,ha.2.2.mul hb.2.2⟩

theorem admissibleElt.gen_ne (ha : admissibleElt σ τ m α) : gen α ≠ 0 := by
  intro h
  have he : α = 0 := Ideal.span_singleton_eq_bot.mp h
  simpa [he,points] using ha.1

def rayKernel (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ)
    (χ : MulChar (Fibre E m) ℂ) (i : ℤ) (a : 𝓞 E) : ℂ :=
  χ (redO E m a) * wave ((2*Real.pi*i-twist u m χ)*(Real.log (points σ τ a).1/P))

theorem rayKernel_mul (hp : PlacePair σ τ)
    (ha : admissibleElt σ τ m α) (hb : admissibleElt σ τ m ζ) :
    rayKernel σ τ P₀ u₀ m χ i (α*ζ) =
      rayKernel σ τ P₀ u₀ m χ i α * rayKernel σ τ P₀ u₀ m χ i ζ := by
  simp only [rayKernel,points_mul hp,Real.log_mul ha.1.ne' hb.1.ne',map_mul,add_div,
    mul_add,wave_add]
  ring

theorem rayKernel_norm (hE : Module.finrank ℚ E = 2) (hm : 0 < m)
    (ha : admissibleElt σ τ m α) :
    ‖rayKernel σ τ P₀ u₀ m χ i α‖ = 1 := by
  let _ : Finite (Fibre E m) := (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := ha.2.2
  rw [rayKernel,norm_mul,wave_norm,mul_one,←hv,unit_norm]

def IsHecke (σ τ : E →+* ℂ) (P : ℝ) (u : (𝓞 E)ˣ) (m : ℕ)
    (χ : MulChar (Fibre E m) ℂ) (i : ℤ) (Ψ : IFI E →* Circle) : Prop :=
  ∀ a : 𝓞 E, ∀ ha : admissibleElt σ τ m a, (Ψ (iLift ha.gen_ne):ℂ) =
    rayKernel σ τ P u m χ i a

theorem rayKernel_congr (hp : PlacePair σ τ)
    (had : admissible σ τ P₀ u₀ m χ i)
    (ha : admissibleElt σ τ m α) (hb : admissibleElt σ τ m ζ)
    (he : gen α = gen ζ) :
    rayKernel σ τ P₀ u₀ m χ i α = rayKernel σ τ P₀ u₀ m χ i ζ := by
  obtain ⟨a,h⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  have hba := hb
  rw [mul_comm] at h
  rw [←h,admissibleElt,points_mul hp] at hba
  have hp₁ : posUnit σ τ a := ⟨pos_of_mul_pos_left hba.1 ha.1.le,
    pos_of_mul_pos_left hba.2.1 ha.2.1.le⟩
  have hp₂ : admissibleElt σ τ m a :=
    ⟨hp₁.1,hp₁.2,Units.isUnit (Units.map (redO E m).toMonoidHom a)⟩
  have hu : rayKernel σ τ P₀ u₀ m χ i a = 1 := had _ hp₁
  rw [←h,rayKernel_mul hp hp₂ ha,hu,one_mul]

theorem hecke_exists (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hm : 0 < m) (had : admissible σ τ P₀ u₀ m χ i) :
    ∃ Ψ, IsHecke σ τ P₀ u₀ m χ i Ψ ∧ (χ=1 ∧ i=0 → Ψ=1) := by
  by_cases h : χ=1 ∧ i=0
  · obtain ⟨rfl,rfl⟩ := h
    refine ⟨1,fun a ha => ?_, fun _ => rfl⟩
    simp [rayKernel, MulChar.one_apply ha.2.2]
  let R : Submonoid (𝓞 E) :=
    { carrier := {x | admissibleElt σ τ m x}
      one_mem' := by simp [admissibleElt,points]
      mul_mem' := fun ha hb => admissibleElt.mul hp ha hb }
  have hR (x : R) : admissibleElt σ τ m x.val := x.property
  let g : R →* IFI E :=
    { toFun := fun x => iLift (hR x).gen_ne
      map_one' := by
        apply Units.ext
        rw [iLift_coe,Units.val_one]
        simp [gen]
      map_mul' := by
        intro x y
        apply Units.ext
        rw [iLift_coe,Units.val_mul,iLift_coe,iLift_coe,←FractionalIdeal.coeIdeal_mul]
        rw [gen,gen,gen,Ideal.span_singleton_mul_span_singleton]
        rfl }
  let η : R →* Circle :=
    { toFun := fun x => ⟨rayKernel σ τ P₀ u₀ m χ i x.val,
        (mem_sphere_zero_iff_norm).mpr (rayKernel_norm hE hm (hR x))⟩
      map_one' := by
        apply Subtype.ext
        change rayKernel σ τ P₀ u₀ m χ i 1 = 1
        simp [rayKernel,points]
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact rayKernel_mul (P₀:=P₀) (u₀:=u₀) (χ:=χ) (i:=i) hp (hR x) (hR y) }
  obtain ⟨Ψ,hΨ⟩ := monoid_circle_extension g η (by
    intro x y hxy
    apply Subtype.ext
    apply rayKernel_congr hp had (hR x) (hR y)
    exact FractionalIdeal.coeIdeal_injective (K:=E) (congrArg Units.val hxy))
  exact ⟨Ψ,fun a ha => congrArg (fun z : Circle => (z:ℂ)) (hΨ ⟨a,ha⟩),
    fun h' => (h h').elim⟩


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiLink
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}

def primeTo (m : ℕ) (I : Ideal (𝓞 E)) : Prop := I ⊔ modI E m = 1

theorem admitted_iff (h : primitive c m ξ) (hc : c ≠ 0)
    (ha : gen α = c*I) :
    IsUnit (ratio c m ξ α) ↔ primeTo m I := by
  have hx : α ∈ c := (Ideal.span_singleton_le_iff_mem _).mp (ha.le.trans Ideal.mul_le_left)
  rw [h.unit_iff hc hx,primitive,ha,mul_comm c I,←Ideal.sup_mul,primeTo]
  constructor
  · intro he
    exact mul_right_cancel₀ hc (he.trans (one_mul _).symm)
  · intro he; rw [he,one_mul]

theorem primeTo.positiveRep
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hm : 0 < m) (hi : I ≠ 0) (h : primeTo m I) :
    ∃ b ∈ I, admissibleElt σ τ m b := by
  have h1 : (1:𝓞 E) ∈ I ⊔ modI E m := by rw [show I ⊔ modI E m = 1 from h];simp
  obtain ⟨z,hz,w,hw,heq⟩ := Submodule.mem_sup.mp h1
  have hz₁ : redO E m z = 1 := by
    have hh := congrArg (redO E m) heq
    rw [map_add,(Ideal.Quotient.eq_zero_iff_mem).mpr hw,add_zero,map_one] at hh
    exact hh
  have h2 : redO E m (m:𝓞 E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (m:𝓞 E))
  let n := Ideal.absNorm I
  have hn : 0 < n := (Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩)
  refine ⟨z*z+((m:𝓞 E)*n)^2,I.add_mem (Ideal.mul_mem_left _ z hz)
    (I.pow_mem_of_mem (Ideal.mul_mem_left _ _ I.absNorm_mem) 2 (by norm_num)),?_⟩
  rw [admissibleElt,he]
  simp only [map_pow,map_add,map_mul,map_natCast]
  refine ⟨add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by positivity),
    add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by positivity),?_⟩
  rw [map_natCast] at h2
  simp [h2,hz₁]

theorem owns.trivial (ha : owns σ τ c I α)
    (hc : c ≠ 0) (h : primitive c m ξ) (hi : primeTo m I) :
    angleW σ τ P₀ u₀ c m ξ 1 0 α = 1 := by
  simp [angleW,MulChar.one_apply ((admitted_iff h hc ha.1).mpr hi)]

theorem owns.norm (hE : Module.finrank ℚ E = 2) (hm : 0 < m) (ha : owns σ τ c I α)
    (hc : c ≠ 0) (h : primitive c m ξ) (hi : primeTo m I) :
    ‖angleW σ τ P₀ u₀ c m ξ χ i α‖ = 1 := by
  let _ : Finite (Fibre E m) := (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := (admitted_iff h hc ha.1).mpr hi
  rw [angleW,norm_mul,wave_norm,mul_one,←hv,unit_norm]

theorem owns.mem (ha : owns σ τ c I α) : α ∈ c :=
  (Ideal.span_singleton_le_iff_mem _).mp (ha.1.le.trans Ideal.mul_le_left)

variable {J : Ideal (𝓞 E)}

theorem link (hp : PlacePair σ τ) (hm : 0 < m)
    (hc : c ≠ 0) (h : primitive c m ξ)
    (ha : owns σ τ c I α) (hb : owns σ τ c J ζ)
    (hI : primeTo m I) (hJ : primeTo m J) (hj : J≠0) :
    ∃ a b : 𝓞 E, admissibleElt σ τ m a ∧ admissibleElt σ τ m b ∧
      b*α = a*ζ ∧ gen b*I = gen a*J := by
  obtain ⟨_,_,_,he⟩ := real_sites hp
  obtain ⟨b,hb₀,hb'⟩ := hJ.positiveRep he hm hj
  have hh : b*α ∈ gen ζ := by
    rw [hb.1,mul_comm]
    exact Ideal.mul_mem_mul hb₀ ha.mem
  obtain ⟨a,heq⟩ := Ideal.mem_span_singleton.mp hh
  rw [mul_comm ζ] at heq
  have ha₁ := congrArg (points σ τ) heq
  rw [points_mul hp,points_mul hp,Prod.mk.injEq] at ha₁
  have ha₂ := congrArg (ratio c m ξ) heq
  rw [h.scale hc ha.mem,h.scale hc hb.mem] at ha₂
  have hu : IsUnit (redO E m a * ratio c m ξ ζ) :=
    ha₂ ▸ hb'.2.2.mul ((admitted_iff h hc ha.1).mpr hI)
  refine ⟨a,b,⟨pos_of_mul_pos_left (ha₁.1 ▸ mul_pos hb'.1 ha.2.1) hb.2.1.le,
    ?_,isUnit_of_mul_isUnit_left hu⟩,hb',heq,?_⟩
  · by_contra! hn
    exact not_le.mpr (mul_neg_of_pos_of_neg hb'.2.1 ha.2.2)
      (ha₁.2.symm ▸ mul_nonneg_of_nonpos_of_nonpos hn hb.2.2.le)
  · apply mul_right_cancel₀ hc
    rw [mul_assoc,mul_assoc,mul_comm I c,mul_comm J c,←ha.1,←hb.1]
    simp only [gen,Ideal.span_singleton_mul_span_singleton,heq]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPhase
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle} {J : Ideal (𝓞 E)}

def lifted (Ψ : IFI E →* Circle) (I : Ideal (𝓞 E)) : ℂ :=
  if h : I≠0 then (Ψ (iLift h):ℂ) else 0

theorem lifted_mul (Ψ : IFI E →* Circle) (hi : I≠0) (hj : J≠0) :
    lifted Ψ (I*J) = lifted Ψ I * lifted Ψ J := by
  simp only [lifted,dite_eq_left (mul_ne_zero hi hj),dite_eq_left hi,dite_eq_left hj]
  rw [iLift_mul hi hj,map_mul,Circle.coe_mul]

theorem lifted_norm (Ψ : IFI E →* Circle) (hi : I≠0) :
    ‖lifted Ψ I‖ = 1 := by
  rw [lifted,dite_eq_left hi,Circle.norm_coe]

theorem angleW_scale (hp : PlacePair σ τ)
    (hc : c ≠ 0) (h : primitive c m ξ)
    (ha : owns σ τ c I α) (hb : admissibleElt σ τ m ζ) :
    angleW σ τ P₀ u₀ c m ξ χ i (ζ*α) =
      rayKernel σ τ P₀ u₀ m χ i ζ * angleW σ τ P₀ u₀ c m ξ χ i α := by
  simp only [angleW,rayKernel,points_mul hp,Real.log_mul hb.1.ne' ha.2.1.ne',
    h.scale hc ha.mem,map_mul,add_div,mul_add,wave_add]
  ring

theorem IsHecke.cross (hΨ : IsHecke σ τ P₀ u₀ m χ i Ψ)
    (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ) (hm : 0 < m)
    (hc : c ≠ 0) (h : primitive c m ξ)
    (ha : owns σ τ c I α) (hb : owns σ τ c J ζ)
    (hI : primeTo m I) (hJ : primeTo m J) (hi : I≠0) (hj : J≠0) :
    angleW σ τ P₀ u₀ c m ξ χ i α * lifted Ψ J =
    angleW σ τ P₀ u₀ c m ξ χ i ζ * lifted Ψ I := by
  obtain ⟨a,b,ha',hb',heq,he⟩ := link hp hm hc h ha hb hI hJ hj
  have hx := congrArg (angleW σ τ P₀ u₀ c m ξ χ i) heq
  rw [angleW_scale hp hc h ha hb',angleW_scale hp hc h hb ha'] at hx
  have hy := congrArg (lifted Ψ) he
  have ht (a : 𝓞 E) (hu : admissibleElt σ τ m a) :
      lifted Ψ (gen a) = rayKernel σ τ P₀ u₀ m χ i a := by
    rw [lifted,dite_eq_left hu.gen_ne,hΨ a hu]
  rw [lifted_mul Ψ hb'.gen_ne hi,lifted_mul Ψ ha'.gen_ne hj,ht a ha',ht b hb'] at hy
  have hn : rayKernel σ τ P₀ u₀ m χ i b ≠ 0 := norm_ne_zero_iff.mp
    (by rw [rayKernel_norm hE hm hb'];norm_num)
  apply mul_left_cancel₀ hn
  rw [←mul_assoc,hx,mul_right_comm,←hy]
  ring

theorem IsHecke.phase (hΨ : IsHecke σ τ P₀ u₀ m χ i Ψ)
    (h0 : χ=1 ∧ i=0 → Ψ=1)
    (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ) (hm : 0 < m)
    (hc : c ≠ 0) (h : primitive c m ξ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (χ=1 ∧ i=0 → z=1) ∧
      ∀ (I : Ideal (𝓞 E)) (α : 𝓞 E), I≠0 → owns σ τ c I α →
       angleW σ τ P₀ u₀ c m ξ χ i α =
        if primeTo m I then z * lifted Ψ I else 0 := by
  have hn (I : Ideal (𝓞 E)) (α : 𝓞 E) (ha : owns σ τ c I α)
      (hi : ¬primeTo m I) : angleW σ τ P₀ u₀ c m ξ χ i α = 0 := by
    rw [angleW,MulChar.map_nonunit χ (mt (admitted_iff h hc ha.1).mp hi),zero_mul]
  by_cases hd : ∃ (J : Ideal (𝓞 E)) (ζ : 𝓞 E), J ≠ 0 ∧ owns σ τ c J ζ ∧ primeTo m J
  · obtain ⟨J,ζ,hj,hb,hJ⟩ := hd
    refine ⟨angleW σ τ P₀ u₀ c m ξ χ i ζ / lifted Ψ J,?_,?_,?_⟩
    · rw [norm_div,hb.norm hE hm hc h hJ,lifted_norm Ψ hj,div_one]
    · intro hχ
      have q := h0 hχ
      obtain ⟨rfl,rfl⟩ := hχ
      rw [hb.trivial hc h hJ,q,lifted,dite_eq_left hj]
      simp
    · intro I α hi ha
      split_ifs with hI
      · rw [div_mul_eq_mul_div,eq_div_iff
          (norm_ne_zero_iff.mp (by rw [lifted_norm Ψ hj];norm_num))]
        exact hΨ.cross hE hp hm hc h ha hb hI hJ hi hj
      · exact hn _ _ ha hI
  · refine ⟨1,norm_one,fun _ => rfl,?_⟩
    intro I α hi ha
    have hh : ¬primeTo m I := fun hI => hd ⟨I,α,hi,ha,hI⟩
    rw [ite_eq_right hh,hn I α ha hh]


theorem narrow_project {D : Type} [CommGroup D] [Finite D]
    (T : Finset Λ) (C : Λ → D) (f : Λ → ℂ) (c : D) (M : ℂ) (δ : ℝ)
    (h : ∀ ψ : D →* ℂˣ,
      ‖∑ x ∈ T, (ψ (C x):ℂ) * f x - (if ψ=1 then M else 0)‖ ≤ δ) :
    ‖∑ x ∈ T with C x = c, f x - M/(Nat.card D:ℂ)‖ ≤ δ := by
  let _ := dualFintype D
  have hp : 0 < Nat.card D := Nat.card_pos
  have hp' : (Nat.card D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he :
      (∑ ψ : D →* ℂˣ, (ψ c⁻¹:ℂ) *
        ((∑ x ∈ T, (ψ (C x):ℂ) * f x) - (if ψ=1 then M else 0))) =
      (Nat.card D:ℂ) * ((∑ x ∈ T with C x=c, f x) - M/(Nat.card D:ℂ)) := by
    rw [mul_sub,mul_div_cancel₀ _ hp']
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,MonoidHom.one_apply,Units.val_one,one_mul]
    rw [Finset.sum_comm,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [←mul_assoc,←Units.val_mul,←map_mul,←Finset.sum_mul,dual_sum]
    by_cases hx : C x=c
    · simp [hx]
    · rw [ite_eq_right (show c⁻¹*C x≠1 from fun hg => hx (inv_mul_eq_one.mp hg).symm)]
      simp [hx]
  apply le_of_mul_le_mul_left _ (show 0 < (Nat.card D:ℝ) by positivity)
  rw [←Complex.norm_natCast (Nat.card D),←norm_mul,←he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ψ : D →* ℂˣ, δ := Finset.sum_le_sum fun φ _ => by
      rw [norm_mul,dual_norm,one_mul]
      exact h φ
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,dual_card,nsmul_eq_mul,
        Complex.norm_natCast]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPrime
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}

theorem prime_below_finite (E : Type) [Field E] [NumberField E] (x : ℝ) :
    { I : Ideal (𝓞 E) | Prime I ∧ (Ideal.absNorm I:ℝ)<x }.Finite := by
  apply (Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).subset
  intro I hi
  exact Nat.le_floor hi.2.le

def primeBelow (E : Type) [Field E] [NumberField E] (x : ℝ) :=
  (prime_below_finite E x).toFinset

theorem primeBelow_iff (x : ℝ) (I : Ideal (𝓞 E)) :
    I ∈ primeBelow E x ↔ Prime I ∧ (Ideal.absNorm I:ℝ)<x := by
  exact Set.Finite.mem_toFinset _

theorem primeBelow_mono {x y : ℝ} (hxy : x ≤ y) : primeBelow E x ⊆ primeBelow E y := by
  intro I hi
  rw [primeBelow_iff] at hi ⊢
  exact ⟨hi.1,lt_of_lt_of_le hi.2 hxy⟩

def pureW (m : ℕ) (Ψ : IFI E →* Circle) (I : Ideal (𝓞 E)) : ℂ :=
  if primeTo m I then lifted Ψ I * Real.log (Ideal.absNorm I) else 0

def HeckeAt (σ τ : E →+* ℂ) (F G : E →+* ℝ)
    (P : ℝ) (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) (X m : ℕ) (δ : ℝ) (J : ℕ) : Prop :=
  ∀ (χ : MulChar (Fibre E m) ℂ) (i : ℤ), i.natAbs ≤ J → admissible σ τ P u m χ i →
  ∀ Ψ, IsHecke σ τ P u m χ i Ψ → (χ=1 ∧ i=0 → Ψ=1) →
  ∀ ρ : NC F G →* ℂˣ, ∀ s ∈ Set.Icc (0:ℝ) 1,
     ‖(∑ I ∈ primeBelow E (thresholdN P c X s),
          (ρ (narrowClass F G I):ℂ) * pureW m Ψ I) -
       (if ρ=1 then angularRate 1 χ i * (thresholdN P c X s:ℂ) else 0)‖ ≤ δ

theorem ray_cut
    (h : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hv : 0 < F (v₀:E)) (hv' : G (v₀:E) < 0) (hc : c ≠ 0)
    {x y : ℝ} (hxy : x ≤ y) (T : Finset (Ideal (𝓞 E)))
    (ht : ∀ I, I ∈ T ↔ rayPrime σ τ c I ∧ (Ideal.absNorm I:ℝ) ∈ Set.Ico x y)
    (f : Ideal (𝓞 E) → ℂ) :
    ∑ I ∈ T, f I =
      (∑ I ∈ primeBelow E y with narrowClass F G I=rayClass F G c v₀, f I) -
      ∑ I ∈ primeBelow E x with narrowClass F G I=rayClass F G c v₀, f I := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.filter_subset_filter _ (primeBelow_mono hxy))]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext I
  rw [ht,narrow_criterion h hv hv' hc I,Set.mem_Ico,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_filter,primeBelow_iff,primeBelow_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hs,he⟩
    exact ⟨⟨⟨ha,he⟩,hb⟩,fun hk => not_lt_of_ge hs hk.1.2⟩
  · rintro ⟨⟨⟨ha,he⟩,hb⟩,hh⟩
    exact ⟨⟨ha,hb⟩,le_of_not_gt (fun hs => hh ⟨⟨ha,hs⟩,hb⟩),he⟩

set_option maxHeartbeats 700000 in
theorem HeckeAt.angular
    {J : ℕ} (h : HeckeAt σ τ F G P₀ u₀ c X m δ J)
    (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ) (hP : 0 < P₀) (hm : 0 < m)
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hne : F ≠ G) (hc : c ≠ 0) (hξ : primitive c m ξ) :
    AngleAt σ τ P₀ u₀ c m ξ X (1/(Nat.card (NC F G):ℝ)) (2*δ) J := by
  obtain ⟨v₀,hv,hv'⟩ := mixed_sign hne
  intro χ i hi had s hs T ht α ha
  obtain ⟨Ψ,hΨ,h₀⟩ := hecke_exists hE hp hm had
  obtain ⟨z,hz,hz₀,hz'⟩ := hΨ.phase h₀ hE hp hm hc hξ
  let b (s:ℝ) := thresholdN P₀ c X s
  let A (s:ℝ) := ∑ I ∈ primeBelow E (b s) with narrowClass F G I=rayClass F G c v₀, pureW m Ψ I
  let r := angularRate (1/(Nat.card (NC F G):ℝ)) χ i
  have hb : b 0 ≤ b s := by
    unfold b thresholdN radial
    have hs' := hs.1
    gcongr
  have hT : ∑ I ∈ T, arcW σ τ P₀ u₀ c m ξ χ i α I = z * (A s - A 0) := by
    unfold A
    rw [← ray_cut he hv hv' hc hb T ht,Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hi' => ?_
    rw [arcW,hz' I _ ((ht I).mp hi').1.1.ne_zero (ha I hi'),pureW]
    split <;> simp [mul_assoc]
  have hu (t:ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖A t-r*b t‖ ≤ δ := by
    have hw : r*b t = (angularRate 1 χ i * b t)/(Nat.card (NC F G):ℂ) := by
      by_cases hx : i=0 <;> by_cases hy : χ=1 <;>
        simp [r,angularRate,trivialMain,hx,hy,div_eq_mul_inv,mul_comm]
    rw [hw]
    have hproj := narrow_project (D:=NC F G) (primeBelow E (b t)) (narrowClass F G) (pureW m Ψ)
      (rayClass F G c v₀) (angularRate 1 χ i * b t) δ
      (fun ρ => h χ i hi had Ψ hΨ h₀ ρ t ht)
    unfold A
    convert hproj using 5
  have hr : z*r=r := by
    by_cases hx : χ=1 ∧ i=0
    · rw [hz₀ hx,one_mul]
    by_cases hi₀ : i=0
    · simp [r,angularRate,trivialMain,hi₀,show χ≠1 from fun h' => hx ⟨h',hi₀⟩]
    · simp [r,angularRate,hi₀]
  rw [hT]
  change ‖z*(A s-A 0) - r*((b s - b 0:ℝ):ℂ)‖ ≤ _
  rw [Complex.ofReal_sub,show z*(A s-A 0)-r*((b s:ℂ)-b 0) =
      z*((A s-r*b s)-(A 0-r*b 0)) by
        simp only [mul_sub,←mul_assoc,hr]
        ring,norm_mul,hz,one_mul,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu s hs) (hu 0 (by simp)))


def HeckeSW (σ τ : E →+* ℂ) (F G : E →+* ℝ) (P : ℝ)
    (u : (𝓞 E)ˣ) (c : Ideal (𝓞 E)) : Prop :=
  ∀ j n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    HeckeAt σ τ F G P u c X m (C*(X:ℝ)^2 / Real.log X ^ (n*13))
      ⌊4*Real.log X^(n*4)⌋₊

def HeckeInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
    ∀ σ τ : E →+* ℂ, PlacePair σ τ →
    ∀ F G : E →+* ℝ, F ≠ G → (∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a))) →
    ∀ u : (𝓞 E)ˣ, ∀ P : ℝ, Period σ τ u P →
    ∀ c : Ideal (𝓞 E), c ≠ 0 → HeckeSW σ τ F G P u c

theorem angular_of_hecke (h : HeckeInput) : AngularInput := by
  intro E _ _ he σ τ hp u P hu c hc
  obtain ⟨F,G,hg,hx⟩ := real_sites hp
  have hh := h E he σ τ hp F G hg hx u P hu c hc
  have hN : 0 < Nat.card (NC F G) := Nat.card_pos
  refine ⟨1/(Nat.card (NC F G):ℝ),by positivity,?_⟩
  intro j n hn
  obtain ⟨C,hC,hj⟩ := hh j n hn
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hj] with X hX
  intro m hm hs hξ
  obtain ⟨ξ,hξ⟩ := hξ
  refine ⟨ξ,hξ,?_⟩
  rw [mul_assoc,mul_div_assoc]
  exact (hX m hm hs).angular he hp hu.1 hm hx hg hc hξ

theorem selection_of_hecke (h : HeckeInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_angular (angular_of_hecke h) htail


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFrequency
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


theorem wave_eq_zero_small {t : ℝ} (ht : |t| < 1) (he : wave t = 1) : t=0 := by
  have hi : Real.sin t = 0 := by
    simpa [wave,Complex.exp_ofReal_mul_I_im] using
      congrArg Complex.im he
  have hh := abs_lt.mp (ht.trans (show 1 < Real.pi by linarith [Real.one_le_pi_div_two]))
  exact (Real.sin_eq_zero_iff_of_lt_of_lt hh.1 hh.2).mp hi

theorem ap_zero {a x y : ℝ} (hxy : y < x) (hm : 0 < m)
    (he : ∀ n : ℕ, 0 < y+m*(n:ℝ) →
        wave (a*(Real.log (x+m*n) - Real.log (y+m*n))) = 1) : a=0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|a| *(x-y)-y)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ m*(n:ℝ) := by nlinarith
  have h0 : 0 ≤ |a| *(x-y) := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hxy.le)
  have hy : 0 < y+m*n := by linarith
  have hx : y+m*(n:ℝ) < x+m*n := by linarith
  have hlog : 0 < Real.log (x+m*n) - Real.log (y+m*n) :=
    sub_pos.mpr (Real.log_lt_log hy hx)
  have ha : |a*(Real.log (x+m*n) - Real.log (y+m*n))| < 1 := by
    rw [abs_mul,abs_of_pos hlog,←Real.log_div (hy.trans hx).ne' hy.ne']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hy.trans hx) hy)) (abs_nonneg _)) ?_
    rw [div_sub_one hy.ne',add_sub_add_right_eq_sub,←mul_div_assoc,div_lt_one hy]
    linarith
  exact (mul_eq_zero.mp (wave_eq_zero_small ha (he n hy))).resolve_right hlog.ne'

theorem distinct_sites (h : F ≠ G) : ∃ a : 𝓞 E, G (incl E a) < F (incl E a) := by
  by_contra! hd
  have he (a : 𝓞 E) : F (incl E a) = G (incl E a) := by
    apply le_antisymm (hd a)
    simpa using hd (-a)
  apply h
  apply RingHom.ext
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [map_div₀,map_div₀,he a,he b]

theorem lift_positive
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hm : 0 < m) (z : Fibre E m) (hz : IsUnit z) :
    ∃ a : 𝓞 E, admissibleElt σ τ m a ∧ redO E m a = z := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n,hn⟩ := exists_nat_gt (max (-F (incl E x)) (-G (incl E x)))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (n:ℝ) ≤ m*(n:ℝ) := by nlinarith
  have hr : redO E m (m:𝓞 E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hz' : redO E m (x+(m:𝓞 E)*n) = z := by
    rw [map_add,map_mul,hr,zero_mul,add_zero]
    exact hx
  refine ⟨_,?_,hz'⟩
  rw [admissibleElt,hz',he]
  simp only [map_add,map_mul,map_natCast]
  exact ⟨by linarith [le_max_left (-F (incl E x)) (-G (incl E x))],
    by linarith [le_max_right (-F (incl E x)) (-G (incl E x))],hz⟩

theorem no_pure_type {r s : ℝ} (hp : PlacePair σ τ) (hm : 0 < m)
    (ht : ∀ a : 𝓞 E, admissibleElt σ τ m a →
      χ (redO E m a) * wave (r*Real.log (points σ τ a).1+s*Real.log (points σ τ a).2) = 1) :
    χ=1 ∧ r=0 ∧ s=0 := by
  obtain ⟨F,G,hfg,he⟩ := real_sites hp
  have hr : redO E m (m:𝓞 E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have shift (z : 𝓞 E) (hz : redO E m z = 1) (n : ℕ)
      (hx : 0 < F (incl E z)+m*n) (hy : 0 < G (incl E z)+m*n) :
      wave (r*Real.log (F (incl E z)+m*n)+s*Real.log (G (incl E z)+m*n)) = 1 := by
    have hz' : redO E m (z+(m:𝓞 E)*n) = 1 := by
      rw [map_add,map_mul,hr,hz,zero_mul,add_zero]
    have ht' := ht (z+(m:𝓞 E)*n) (by
      rw [admissibleElt,hz',he]
      simp only [map_add,map_mul,map_natCast]
      exact ⟨hx,hy,isUnit_one⟩)
    rw [hz',map_one,one_mul,he] at ht'
    simpa only [map_add,map_mul,map_natCast] using ht'
  have hd (n : ℕ) : wave ((r+s)*Real.log (1+m*(n:ℝ))) = 1 := by
    have h' := shift 1 (map_one _) n (by simp; positivity) (by simp; positivity)
    simpa only [map_one,add_mul] using h'
  have hrs : r+s=0 := by
    apply ap_zero (show (1:ℝ)<1+m by linarith [(show (0:ℝ) < m by exact_mod_cast hm)]) hm
    intro n _
    rw [mul_sub,wave_sub,hd,←show 1+(m:ℝ)*((n+1:ℕ):ℝ) = 1+m+m*n by push_cast;ring,
      hd,div_one]
  obtain ⟨a,ha⟩ := distinct_sites hfg
  let z := (1:𝓞 E)+m*a
  have hz : redO E m z = 1 := by
    rw [show z=(1:𝓞 E)+m*a from rfl,map_add,map_mul,hr,map_one,zero_mul,add_zero]
  have hxy : G (incl E z) < F (incl E z) := by
    simp only [z,map_add,map_one,map_mul,map_natCast]
    gcongr
  have hr' : r=0 := by
    apply ap_zero hxy hm
    intro n hn
    have hs := shift z hz n (by linarith) hn
    rw [show s = -r by linarith,neg_mul,←sub_eq_add_neg,←mul_sub] at hs
    exact hs
  have hs' : s=0 := by linarith
  refine ⟨?_,hr',hs'⟩
  ext v
  obtain ⟨a,hg,hz⟩ := lift_positive he hm (v:Fibre E m) v.isUnit
  simpa [hr',hs',hz,MulChar.one_apply v.isUnit] using ht a hg


theorem narrow_pos
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (h : 0 < (points σ τ α).1) (h' : 0 < (points σ τ α).2) :
    narrowClass F G (gen α) = 1 := by
  have hn : incl E α ≠ 0 := by
    rw [he] at h
    intro ha; simp [ha] at h
  have ha : gen α ≠ 0 := fun hm => hn (by rw [Ideal.span_singleton_eq_bot.mp hm,map_zero])
  let v := Units.mk0 (incl E α) hn
  have hv : v ∈ posGrp F G := by
    rw [he] at h h'
    exact ⟨h,h'⟩
  have h0 : iLift ha = princip E v := by
    apply Units.ext
    rw [iLift_coe]
    exact FractionalIdeal.coeIdeal_span_singleton α
  rw [narrowClass,dite_eq_left ha,h0,←map_one (narrowMk F G)]
  exact QuotientGroup.eq_iff_div_mem.mpr ⟨v,hv,(div_one _).symm⟩

theorem primeTo_gen (α : 𝓞 E) :
    primeTo m (gen α) ↔ IsUnit (redO E m α) := by
  have h : primitive (1:Ideal (𝓞 E)) m 1 := by simp [primitive,gen,Ideal.one_eq_top]
  rw [←admitted_iff h one_ne_zero (show gen α=1*gen α by rw [one_mul]),
    (h.reads one_ne_zero (show α ∈ (1:Ideal (𝓞 E)) by simp) α).mpr (by simp)]

theorem coprime_class_inv
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hm : 0 < m) (hc : c ≠ 0) :
    ∃ I : Ideal (𝓞 E), I ≠ 0 ∧ primeTo m I ∧ narrowClass F G c * narrowClass F G I=1 := by
  have hm₀ : modI E m ≠ 0 := fun h => hm.ne' (Nat.cast_eq_zero.mp
    (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_right
    (mul_ne_zero hm₀ hc)
  have ha' : primitive c m a := by
    rw [primitive,sup_comm];exact ha
  let n := Ideal.absNorm c
  have hn : 0 < n := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  obtain ⟨l,hl⟩ := exists_nat_gt (max (-F (incl E a)) (-G (incl E a)))
  let z := a + l*((m:𝓞 E)*n)
  have hz : z ∈ c := c.add_mem ha'.mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ c.absNorm_mem))
  have hp : primitive c m z := by
    apply (ha'.unit_iff hc hz).mp
    rw [show ratio c m a z = ratio c m a a from (ha'.congr hc hz ha'.mem).mpr (by
      simp only [z,add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) c.absNorm_mem)),
      ha'.one hc]
    exact isUnit_one
  have h0 : (1:ℝ) ≤ (m:ℝ)*n := by exact_mod_cast Nat.mul_pos hm hn
  have hl' : (l:ℝ) ≤ l*((m:ℝ)*n) := by nlinarith
  have h1 : 0 < (points σ τ z).1 ∧ 0 < (points σ τ z).2 := by
    rw [he]
    simp only [z,map_add,map_mul,map_natCast]
    exact ⟨by linarith [le_max_left (-F (incl E a)) (-G (incl E a))],
      by linarith [le_max_right (-F (incl E a)) (-G (incl E a))]⟩
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  have hi : I ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hI
    have hz0 : z=0 := Ideal.span_singleton_eq_bot.mp hI
    simpa [hz0,points] using h1.1
  exact ⟨I,hi,(admitted_iff hp hc hI).mp (hp.unit hc hp),by
    rw [←narrowClass_mul F G hc hi,←hI]; exact narrow_pos he h1.1 h1.2⟩

theorem iLift_fraction (J : IFI E) :
    ∃ a c : Ideal (𝓞 E), ∃ ha : a≠0, ∃ hc : c≠0,
      iLift ha * J = iLift hc := by
  let z := (J.val.den:𝓞 E)
  have hz : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp J.val.den.2
  have hza : gen z ≠ 0 := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
  have hn : J.val.num ≠ 0 := fun h => J.ne_zero (FractionalIdeal.num_eq_zero_iff.mp h)
  refine ⟨gen z,J.val.num,hza,hn,?_⟩
  apply Units.ext
  rw [Units.val_mul,iLift_coe,iLift_coe,gen,FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.den_mul_self_eq_num' (𝓞 E)⁰ E J.val

theorem narrow_separates
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hm : 0 < m) {ρ : NC F G →* ℂˣ}
    (h : ∀ I : Ideal (𝓞 E), I ≠ 0 → primeTo m I → ρ (narrowClass F G I) = 1) :
    ρ=1 := by
  have hh (c : Ideal (𝓞 E)) (hc : c ≠ 0) :
      ρ (narrowMk F G (iLift hc)) = 1 := by
    obtain ⟨I,hi,hu,h₀⟩ := coprime_class_inv he hm hc
    have hr := congrArg ρ h₀
    rw [map_mul,map_one,h I hi hu,mul_one,narrowClass,dite_eq_left hc] at hr
    exact hr
  apply MonoidHom.ext
  intro x
  obtain ⟨J,rfl⟩ := QuotientGroup.mk'_surjective (plusPrin F G) x
  obtain ⟨a,c,ha,hc,hJ⟩ := iLift_fraction J
  have hr := congrArg (fun t => ρ (narrowMk F G t)) hJ
  rw [map_mul,map_mul,hh a ha,hh c hc,one_mul] at hr
  exact hr


variable {Ψ : IFI E →* Circle} {ρ₀ : NC F G →* ℂˣ}

def unitTwist {D A : Type} [CommGroup D] [Finite D] [CommGroup A]
    (g : A →* D) (ρ : D →* ℂˣ) (Ψ : A →* Circle) : A →* Circle where
  toFun J := ⟨(ρ (g J):ℂ)*(Ψ J:ℂ),mem_sphere_zero_iff_norm.mpr
    (by rw [norm_mul,dual_norm,Circle.norm_coe,one_mul])⟩
  map_one' := by
    apply Subtype.ext
    change (ρ (g 1):ℂ)*(Ψ 1:ℂ)=1
    simp
  map_mul' a b := by
    apply Subtype.ext
    change (ρ (g (a*b)):ℂ)*(Ψ (a*b):ℂ) = (ρ (g a):ℂ)*(Ψ a:ℂ)*((ρ (g b):ℂ)*(Ψ b:ℂ))
    simp only [Circle.coe_mul,map_mul,Units.val_mul]
    ring

def narrowTwist (ρ : NC F G →* ℂˣ) (Ψ : IFI E →* Circle) : IFI E →* Circle :=
  unitTwist (D:=NC F G) (narrowMk F G) ρ Ψ

theorem twisted_law (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hΨ : IsHecke σ τ P₀ u₀ m χ i Ψ) (ρ : NC F G →* ℂˣ) :
    IsHecke σ τ P₀ u₀ m χ i (narrowTwist ρ Ψ) := by
  intro a ha
  have hC := narrow_pos he ha.1 ha.2.1
  rw [narrowClass,dite_eq_left ha.gen_ne] at hC
  change (ρ (narrowMk F G (iLift ha.gen_ne)):ℂ) * (Ψ (iLift ha.gen_ne):ℂ) = _
  rw [hC,map_one,Units.val_one,one_mul,hΨ a ha]

def IsNormType (m : ℕ) (Ψ : IFI E →* Circle) (t : ℝ) : Prop :=
  ∀ I : Ideal (𝓞 E), I ≠ 0 → primeTo m I →
    lifted Ψ I = wave (t * Real.log (Ideal.absNorm I))

theorem IsHecke.rigid (hΨ : IsHecke σ τ P₀ u₀ m χ i Ψ)
    (hp : PlacePair σ τ) (hP : 0 < P₀) (hm : 0 < m)
    {t : ℝ} (h : IsNormType m Ψ t) : χ=1 ∧ i=0 ∧ t=0 := by
  let ω := (2*Real.pi*i-twist u₀ m χ) / P₀
  have hu (a : 𝓞 E) (ha : admissibleElt σ τ m a) :
      χ (redO E m a) * wave ((ω-t)*Real.log (points σ τ a).1+(-t)*Real.log (points σ τ a).2) = 1 := by
    have hx := h (gen a) ha.gen_ne ((primeTo_gen _).mpr ha.2.2)
    rw [lifted,dite_eq_left ha.gen_ne,hΨ a ha,rayKernel,
      ←points_norm hp,abs_of_pos (mul_pos ha.1 ha.2.1),Real.log_mul ha.1.ne' ha.2.1.ne'] at hx
    rw [show (ω-t)*Real.log (points σ τ a).1+(-t)*Real.log (points σ τ a).2 =
      (2*Real.pi*i-twist u₀ m χ)*(Real.log (points σ τ a).1/P₀) -
        t*(Real.log (points σ τ a).1+Real.log (points σ τ a).2) by unfold ω; ring]
    rw [wave_sub,←mul_div_assoc,hx,div_self (by exact Complex.exp_ne_zero _)]
  obtain ⟨hχ,h₁,h₂⟩ := no_pure_type hp hm hu
  refine ⟨hχ,?_,by linarith⟩
  have hω : ω = 0 := by linarith
  rw [show ω = (2*Real.pi*i-twist u₀ m χ)/P₀ from rfl,hχ,twist_one,sub_zero,
    div_eq_zero_iff] at hω
  have hi : (i:ℝ)=0 := (mul_eq_zero.mp (hω.resolve_right hP.ne')).resolve_left (by positivity)
  exact_mod_cast hi

theorem norm_type_iff (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hp : PlacePair σ τ) (hP : 0 < P₀) (hm : 0 < m)
    (hΨ : IsHecke σ τ P₀ u₀ m χ i Ψ) (h0 : χ=1 ∧ i=0 → Ψ=1)
    (ρ : NC F G →* ℂˣ) (t : ℝ) :
    IsNormType m (narrowTwist ρ Ψ) t ↔ χ=1 ∧ i=0 ∧ ρ=1 ∧ t=0 := by
  constructor
  · intro h
    obtain ⟨hχ,hi,ht⟩ := (twisted_law he hΨ ρ).rigid hp hP hm h
    refine ⟨hχ,hi,narrow_separates he hm ?_,ht⟩
    intro I hn hI
    have hj := h I hn hI
    rw [ht,zero_mul,wave_zero,lifted,dite_eq_left hn,h0 ⟨hχ,hi⟩] at hj
    rw [narrowClass,dite_eq_left hn]
    apply Units.ext
    change (ρ (narrowMk F G (iLift hn)):ℂ) * ((1 : IFI E →* Circle) (iLift hn):ℂ) = 1 at hj
    simpa using hj
  · rintro ⟨hχ,hi,rfl,rfl⟩ I hn _
    rw [h0 ⟨hχ,hi⟩,lifted,dite_eq_left hn]
    change ((1:NC F G →* ℂˣ) (narrowMk F G (iLift hn)):ℂ)*((1:IFI E →* Circle) (iLift hn):ℂ)=_
    simp


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFull
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}

def HasRayType (σ τ : E →+* ℂ) (m : ℕ) (Ψ : IFI E →* Circle)
    (χ : MulChar (Fibre E m) ℂ) (r : ℝ) : Prop :=
  ∀ a : 𝓞 E, ∀ ha : admissibleElt σ τ m a,
    (Ψ (iLift ha.gen_ne):ℂ) = χ (redO E m a) * wave (r * Real.log (points σ τ a).1)

def PrimeAngleSW (E : Type) [Field E] [NumberField E] (σ τ : E →+* ℂ) : Prop :=
  ∀ j k n : ℕ, 0 < n → ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    ∀ Y : ℝ, 0 ≤ Y → Y ≤ B * (X:ℝ)^2 →
    ∀ χ : MulChar (Fibre E m) ℂ, ∀ r : ℝ, |r| ≤ B * Real.log X ^ k →
    ∀ Ψ, HasRayType σ τ m Ψ χ r →
     ‖(∑ I ∈ primeBelow E Y, pureW m Ψ I) -
       (if IsNormType m Ψ 0 then (Y:ℂ) else 0)‖ ≤ C * (X:ℝ)^2 / Real.log X^n

def PrimeAngleInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
    ∀ σ τ : E →+* ℂ, PlacePair σ τ → PrimeAngleSW E σ τ

theorem ray_freq_bound (hP : 0 < P₀) {x : ℝ} (hx : 1 ≤ x)
    (k : ℕ) (hi : i.natAbs ≤ ⌊4*x^k⌋₊) (χ : MulChar (Fibre E m) ℂ) (u : (𝓞 E)ˣ) :
    |(2*Real.pi*i-twist u m χ) / P₀| ≤ (9*Real.pi/P₀)*x^k := by
  have hx' : 0 < x := by linarith
  have hi' : |(i:ℝ)| ≤ 4*x^k := by
    have hj : (i.natAbs:ℝ) ≤ 4*x^k := (Nat.cast_le.mpr hi).trans
      (Nat.floor_le (by positivity))
    simpa using hj
  rw [abs_div,abs_of_pos hP,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hP]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  have hz := mul_le_mul_of_nonneg_left hi' (by positivity : 0≤2*Real.pi)
  have ht := (twist_le u m χ).trans
    (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (n:=k) hx))
  linarith

theorem thresholdN_le (hP : 0 < P₀) (hc : c ≠ 0) (X : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    thresholdN P₀ c X s ≤ Real.exp P₀ * (X:ℝ)^2 := by
  have hn : (1:ℝ) ≤ (Ideal.absNorm c:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  rw [thresholdN,radial,mul_comm]
  have hh : P₀*(s-1/2) ≤ P₀ := mul_le_of_le_one_right hP.le (by linarith [hs.2])
  exact mul_le_mul (Real.exp_le_exp.mpr hh)
    (div_le_self (by positivity) hn) (by positivity) (by positivity)

theorem twist_sum (ρ : NC F G →* ℂˣ) (Ψ : IFI E →* Circle) (m : ℕ) (Y : ℝ) :
    (∑ I ∈ primeBelow E Y, pureW m (narrowTwist ρ Ψ) I) =
    (∑ I ∈ primeBelow E Y, (ρ (narrowClass F G I):ℂ) * pureW m Ψ I) := by
  refine Finset.sum_congr rfl fun I hi => ?_
  have hn := ((primeBelow_iff Y _).mp hi).1.ne_zero
  simp only [pureW,narrowClass,lifted,dite_eq_left hn]
  split_ifs
  · change (ρ (narrowMk F G (iLift hn)):ℂ) * (Ψ (iLift hn):ℂ) * _ = _
    rw [mul_assoc]
  · rw [mul_zero]

theorem angle_sw (ha : PrimeAngleInput) : HeckeInput := by
  intro E _ _ he σ τ hp F G hfg hx u P hu c hc j n hn
  have hP := hu.1
  let B := max (9*Real.pi/P) (Real.exp P)
  obtain ⟨C,hC,h⟩ := ha E he σ τ hp j (n*4) (n*13) (by positivity)
    B (by unfold B; positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hX hl
  intro m hm hsize χ i hi _ Ψ hΨ h0 ρ s hs
  have hT := twisted_law hx hΨ ρ
  let r := (2*Real.pi*i-twist u m χ)/P
  have ht : HasRayType σ τ m (narrowTwist ρ Ψ) χ r := by
    intro a hq
    rw [hT a hq,rayKernel]
    congr 2
    unfold r
    ring
  have hh := hX m hm hsize (thresholdN P c X s) (by unfold thresholdN radial; positivity)
    ((thresholdN_le hP hc X hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) χ r
    ((ray_freq_bound hP hl (n*4) hi χ u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)))
    (narrowTwist ρ Ψ) ht
  rw [twist_sum] at hh
  have hm' := norm_type_iff hx hp hP hm hΨ h0 ρ 0
  have hm₀ : (if IsNormType m (narrowTwist ρ Ψ) 0 then (thresholdN P c X s:ℂ) else 0) =
      (if ρ=1 then angularRate 1 χ i * (thresholdN P c X s:ℂ) else 0) := by
    rw [hm']
    by_cases ha' : χ=1 <;> by_cases hb : i=0 <;> by_cases hd : ρ=1 <;>
      simp [angularRate,trivialMain,ha',hb,hd]
  rw [hm₀] at hh
  exact hh

theorem selection_of_prime_angle (h : PrimeAngleInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_hecke (angle_sw h) htail


variable {r t : ℝ}

theorem HasRayType.rigid (hΨ : HasRayType σ τ m Ψ χ r)
    (hp : PlacePair σ τ) (hm : 0 < m) (h : IsNormType m Ψ t) :
    χ=1 ∧ r=0 ∧ t=0 := by
  have hu (a : 𝓞 E) (ha : admissibleElt σ τ m a) :
      χ (redO E m a) * wave ((r-t)*Real.log (points σ τ a).1+(-t)*Real.log (points σ τ a).2) = 1 := by
    have hx := h (gen a) ha.gen_ne ((primeTo_gen _).mpr ha.2.2)
    rw [lifted,dite_eq_left ha.gen_ne,hΨ a ha,←points_norm hp,abs_of_pos (mul_pos ha.1 ha.2.1),
      Real.log_mul ha.1.ne' ha.2.1.ne'] at hx
    rw [show (r-t)*Real.log (points σ τ a).1+(-t)*Real.log (points σ τ a).2 =
      r*Real.log (points σ τ a).1 - t*(Real.log (points σ τ a).1+Real.log (points σ τ a).2) by ring]
    rw [wave_sub,←mul_div_assoc,hx,div_self (by exact Complex.exp_ne_zero _)]
  obtain ⟨hχ,h₁,h₂⟩ := no_pure_type hp hm hu
  exact ⟨hχ,by linarith,by linarith⟩

theorem HasRayType.squared (hΨ : HasRayType σ τ m Ψ χ r) :
    HasRayType σ τ m (Ψ^2) (χ^2) (2*r) := by
  intro a ha
  rw [sq,sq,MonoidHom.mul_apply,Circle.coe_mul,hΨ a ha,MulChar.mul_apply,
    two_mul,add_mul,wave_add]
  ring

theorem HasRayType.quadratic (hΨ : HasRayType σ τ m Ψ χ r)
    (hp : PlacePair σ τ) (hm : 0 < m) (h : IsNormType m (Ψ^2) t) :
    χ^2=1 ∧ r=0 ∧ t=0 := by
  obtain ⟨hχ,h₁,h₂⟩ := hΨ.squared.rigid hp hm h
  exact ⟨hχ,by linarith,h₂⟩


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiPowers
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Y₀ : ℝ} {Ψ : IFI E →* Circle}

def exponentCap (Y : ℝ) : ℕ := ⌊Real.log Y / Real.log 2⌋₊

def ppRange (E : Type) [Field E] [NumberField E] (Y : ℝ) :
    Finset (Ideal (𝓞 E) × ℕ) :=
  ((primeBelow E Y) ×ˢ Finset.range (exponentCap Y)).filter
    (fun z => (Ideal.absNorm z.1:ℝ)^(z.2+1)<Y)

theorem norm_prime (hi : Prime I) : (2:ℝ) ≤ (Ideal.absNorm I:ℝ) := by
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi.ne_zero)
  have h1 : Ideal.absNorm I ≠ 1 := fun h => hi.not_isUnit
    (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  exact_mod_cast (show 2 ≤ Ideal.absNorm I by omega)

theorem ppRange_iff (I : Ideal (𝓞 E)) (k : ℕ) (Y : ℝ) :
    (I,k) ∈ ppRange E Y ↔ Prime I ∧ (Ideal.absNorm I:ℝ)^(k+1)<Y := by
  simp only [ppRange,Finset.mem_filter,Finset.mem_product,primeBelow_iff,Finset.mem_range]
  refine ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h => ⟨⟨⟨h.1,?_⟩,?_⟩,h.2⟩⟩
  · exact lt_of_le_of_lt (le_self_pow₀ (by linarith [norm_prime h.1]) (by omega)) h.2
  · apply Nat.le_floor
    have h1 : (1:ℝ)<2 := by norm_num
    rw [le_div_iff₀ (Real.log_pos h1),←Real.log_pow]
    exact Real.log_le_log (by positivity)
      ((pow_le_pow_left₀ (by norm_num) (norm_prime h.1) _).trans h.2.le)

def ppWeight (m : ℕ) (Ψ : IFI E →* Circle) (z : Ideal (𝓞 E) × ℕ) : ℂ :=
  if primeTo m z.1 then (lifted Ψ z.1)^(z.2+1)*Real.log (Ideal.absNorm z.1) else 0

def mangoldtSum (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) : ℂ :=
  ∑ z ∈ ppRange E Y, ppWeight m Ψ z

theorem prime_diff (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) :
    mangoldtSum m Ψ Y - ∑ I ∈ primeBelow E Y, pureW m Ψ I =
      ∑ z ∈ ppRange E Y with z.2 ≠ 0, ppWeight m Ψ z := by
  have h0 : (∑ z ∈ ppRange E Y with z.2 = 0, ppWeight m Ψ z) =
      ∑ I ∈ primeBelow E Y, pureW m Ψ I := by
    refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
    · rintro ⟨I,k⟩ h
      simp only [Finset.mem_filter,ppRange_iff] at h
      rw [primeBelow_iff]
      simpa [h.2] using h.1
    · intro x hx y hy h
      exact Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro I hi
      refine ⟨(I,0),?_,rfl⟩
      simpa [Finset.mem_filter,ppRange_iff,primeBelow_iff] using hi
    · intro z hz
      simp [ppWeight,pureW,(Finset.mem_filter.mp hz).2]
  rw [←h0,mangoldtSum,sub_eq_iff_eq_add']
  exact (Finset.sum_filter_add_sum_filter_not (ppRange E Y) (fun z => z.2 = 0) _).symm

theorem ppWeight_le (m : ℕ) (Ψ : IFI E →* Circle)
    {z : Ideal (𝓞 E) × ℕ} (hz : z ∈ ppRange E Y₀) :
    ‖ppWeight m Ψ z‖ ≤ Real.log Y₀ := by
  have hh := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [primeBelow_iff] at hh
  have h1 : (1:ℝ) ≤ Ideal.absNorm z.1 := by linarith [norm_prime hh.1]
  have hl := Real.log_le_log (by linarith : 0 < (Ideal.absNorm z.1:ℝ)) hh.2.le
  have h0 := Real.log_nonneg h1
  rw [ppWeight]
  split
  · rw [norm_mul,norm_pow,lifted_norm Ψ hh.1.ne_zero,one_pow,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact hl
  · rw [norm_zero];exact h0.trans hl

theorem second_pp_subset {x y : ℝ} (hx : 0 < x) (hy : y ≤ x^2) :
    {z ∈ ppRange E y | z.2 ≠ 0} ⊆ (primeBelow E x) ×ˢ Finset.range (exponentCap y) := by
  rintro ⟨I,k⟩ hz
  obtain ⟨hh,hk⟩ := Finset.mem_filter.mp hz
  have he := (ppRange_iff I k y).mp hh
  change k ≠ 0 at hk
  have h2 : (Ideal.absNorm I:ℝ)^2 < x^2 :=
    lt_of_lt_of_le (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith [norm_prime he.1] : (1:ℝ) ≤ Ideal.absNorm I)
        (by omega : 2 ≤ k+1)) he.2) hy
  exact Finset.mem_product.mpr ⟨(primeBelow_iff _ _).mpr ⟨he.1,by nlinarith⟩,
    (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).2⟩


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiHigher
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


theorem primeBelow_card (E : Type) [Field E] [NumberField E] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ((primeBelow E x).card:ℝ) ≤ C*x := by
  obtain ⟨y,hy⟩ : ∃ y : ℝ, Tendsto (fun x : ℝ =>
      (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I ≤ x}:ℝ)/x) atTop (nhds y) :=
    ⟨_,NumberField.Ideal.tendsto_norm_le_div_atTop E⟩
  refine ⟨|y|+1,by positivity,?_⟩
  filter_upwards [hy.eventually (gt_mem_nhds (show y < |y| + 1 by linarith [le_abs_self y])),
    eventually_gt_atTop 0] with x he hx
  have hfin : Finite {I : Ideal (𝓞 E) // Ideal.absNorm I ≤ x} := by
    have hf : {I : Ideal (𝓞 E) | (Ideal.absNorm I:ℝ) ≤ x}.Finite := by
      apply (Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).subset
      intro I h
      exact Nat.le_floor h
    exact hf.to_subtype
  let f : ↥(primeBelow E x) → {I : Ideal (𝓞 E) // Ideal.absNorm I ≤ x} :=
    fun I => ⟨I.val,((primeBelow_iff x _).mp I.property).2.le⟩
  have hb := Nat.card_le_card_of_injective f
    (show Function.Injective f from fun u v h => Subtype.ext (show u.val = v.val from congrArg (fun z : {I : Ideal (𝓞 E) // Ideal.absNorm I ≤ x} => z.val) h))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hb
  exact (Nat.cast_le.mpr hb).trans ((div_lt_iff₀ hx).mp he).le

theorem proper_pp_bound (m : ℕ) (Ψ : IFI E →* Circle) {x Y : ℝ}
    (hx : 0<x) (hy : 1 ≤ Y) (hxy : Y ≤ x^2) :
    ‖mangoldtSum m Ψ Y - ∑ I ∈ primeBelow E Y, pureW m Ψ I‖ ≤
      ((primeBelow E x).card:ℝ) * (Real.log Y / Real.log 2) * Real.log Y := by
  rw [prime_diff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z hz =>
    ppWeight_le m Ψ (Finset.mem_filter.mp hz).1).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hy)
  have hh := Finset.card_le_card (second_pp_subset (E:=E) hx hxy)
  rw [Finset.card_product,Finset.card_range] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,exponentCap]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (Real.log_nonneg hy)
    (Real.log_nonneg (by norm_num)))) (by positivity)

theorem higher_small (E : Type) [Field E] [NumberField E] (B : ℝ)
    (hB : 0<B) (n : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ), Y ≤ B*(X:ℝ)^2 →
    ‖mangoldtSum m Ψ Y - ∑ I ∈ primeBelow E Y, pureW m Ψ I‖ ≤
      (X:ℝ)^2/Real.log X^n := by
  obtain ⟨C,hC,hcnt⟩ := primeBelow_card E
  have hB1 : 0 < B+1 := by linarith
  have he : Tendsto (fun X : ℕ => (B+1)*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hB1
  filter_upwards [he.eventually hcnt, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B),
    ReciprocalSums.MeanValues.Lattice.log_eventually 1,
    log_power_small (C*(B+1)*9/Real.log 2) (n+2)] with X hc hBX hl hsm
  change ((primeBelow E ((B+1)*X)).card:ℝ) ≤ C*((B+1)*X) at hc
  change B ≤ (X:ℝ) at hBX
  have hX : 0 < (X:ℝ) := hB.trans_le hBX
  have hx : 0 < Real.log X := by linarith
  intro m Ψ Y hY
  have hy : Y ≤ ((B+1)*X)^2 := by
    rw [mul_pow]
    exact hY.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _))
  by_cases he : (ppRange E Y).Nonempty
  · obtain ⟨z,hz⟩ := he
    have hp := (primeBelow_iff Y z.1).mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    have h₁ : 1 ≤ Y := by linarith [hp.2,norm_prime hp.1]
    have h₂ : Real.log Y ≤ 3*Real.log X := by
      have hd : Y ≤ (X:ℝ)^3 := hY.trans (by rw [pow_succ' (X:ℝ) 2];gcongr)
      simpa [Real.log_pow] using Real.log_le_log (by linarith : 0<Y) hd
    have hlY := Real.log_nonneg h₁
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (proper_pp_bound m Ψ (by positivity) h₁ hy).trans ?_
    calc
      _ ≤ C*((B+1)*X) * (3*Real.log X/Real.log 2) * (3*Real.log X) := by gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity : 0 < Real.log X ^ n)]
        refine le_trans ?_ (show (C*(B+1)*9/Real.log 2*Real.log X^(n+2))*X ≤ (X:ℝ)^2 by
          rw [sq];exact mul_le_mul_of_nonneg_right hsm hX.le)
        rw [pow_add];exact le_of_eq (by ring)
  · rw [prime_diff,not_nonempty_iff_eq_empty.mp he,Finset.filter_empty,Finset.sum_empty,norm_zero]
    positivity


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiLambda
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}

def LambdaSW (E : Type) [Field E] [NumberField E] (σ τ : E →+* ℂ) : Prop :=
  ∀ j k n : ℕ, 0 < n → ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    ∀ Y : ℝ, 0 ≤ Y → Y ≤ B * (X:ℝ)^2 →
    ∀ χ : MulChar (Fibre E m) ℂ, ∀ r : ℝ, |r| ≤ B * Real.log X ^ k →
    ∀ Ψ, HasRayType σ τ m Ψ χ r →
     ‖mangoldtSum m Ψ Y -
       (if IsNormType m Ψ 0 then (Y:ℂ) else 0)‖ ≤ C * (X:ℝ)^2 / Real.log X^n

def LambdaInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
    ∀ σ τ : E →+* ℂ, PlacePair σ τ → LambdaSW E σ τ

theorem prime_angle_of_lambda (hl : LambdaInput) : PrimeAngleInput := by
  intro E _ _ hE σ τ hp j k n hn B hB
  obtain ⟨C,hC,h⟩ := hl E hE σ τ hp j k n hn B hB
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h,higher_small E B hB n] with X hX hc
  intro m hm hs Y hy hb χ r hr Ψ hψ
  rw [←sub_add_sub_cancel (∑ I ∈ primeBelow E Y, pureW m Ψ I) (mangoldtSum m Ψ Y)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev _ (mangoldtSum m Ψ Y)]
  refine (add_le_add (hc m Ψ Y hb) (hX m hm hs Y hy hb χ r hr Ψ hψ)).trans ?_
  exact le_of_eq (by ring)

theorem selection_of_lambda (h : LambdaInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_prime_angle (prime_angle_of_lambda h) htail


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiWeights
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


open Asymptotics NumberField.Units NumberField.InfinitePlace

def idealsOf (E : Type) [Field E] [NumberField E] (n : ℕ) : ℝ :=
  Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = n}

theorem idealsOf_bound (E : Type) [Field E] [NumberField E] :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, idealsOf E k) =O[atTop] fun n => (n:ℝ) ^ (1:ℝ) := by
  obtain ⟨y,hy⟩ : ∃ y : ℝ, Tendsto (fun n : ℕ =>
      (∑ k ∈ Icc 1 n, idealsOf E k) / (n:ℝ)) atTop (nhds y) := by
    refine ⟨_,((NumberField.Ideal.tendsto_norm_le_div_atTop₀ E).comp
      tendsto_natCast_atTop_atTop).congr ?_⟩
    intro n
    simp only [idealsOf,Function.comp_apply,Nat.cast_le,←Nat.cast_sum]
    congr
    rw [←add_left_inj 1,←Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = 0} by simp,
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ←Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa)

theorem all_ideals_summable (E : Type) [Field E] [NumberField E] {x : ℝ} (hx : 1<x) :
    Summable (fun I : Ideal (𝓞 E) => ((Ideal.absNorm I:ℝ)^x)⁻¹) := by
  have hs : LSeriesSummable (fun n => (idealsOf E n:ℂ)) (x:ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (idealsOf_bound E)
      (fun _ => Nat.cast_nonneg _) zero_le_one (by simpa)
  let s : ℕ → Set (Ideal (𝓞 E)) := fun n => {I | Ideal.absNorm I=n}
  have hi (I : Ideal (𝓞 E)) : ∃! n, I∈s n := ⟨Ideal.absNorm I,rfl,fun _ h => h.symm⟩
  have hfin (n : ℕ) : Fintype (s n) := (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  rw [summable_partition (by intro;dsimp;positivity) hi]
  refine ⟨(fun _ => (hasSum_fintype _).summable),?_⟩
  refine (Summable.norm hs).congr (fun n => ?_)
  rw [LSeries.norm_term_eq,tsum_fintype]
  have hns (I : s n) : Ideal.absNorm I.val = n := I.property
  simp_rw [hns]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ idealsOf E n by unfold idealsOf; positivity),
    idealsOf,Nat.card_eq_fintype_card]
  by_cases hn : n=0
  · simp [hn,Real.zero_rpow (by linarith : x≠0)]
  · rw [ite_eq_right hn,div_eq_mul_inv]
    rfl

end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiFields
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}

def fm (m : ℕ) (Ψ : IFI E →* Circle) (I : Ideal (𝓞 E)) : ℂ :=
  if primeTo m I then lifted Ψ I else 0

def logN (I : Ideal (𝓞 E)) : ℂ := (Real.log (Ideal.absNorm I):ℂ)

def wgt (m : ℕ) (Ψ : IFI E →* Circle) (I : Ideal (𝓞 E)) (s : ℂ) : ℂ :=
  fm m Ψ I * Complex.exp (-logN I*s)

def HL (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) : ℂ := ∑' I, wgt m Ψ I s

@[simp] theorem wgt_zero (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) :
    wgt m Ψ 0 s = 0 := by simp [wgt,fm,lifted]

@[simp] theorem wgt_one (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) :
    wgt m Ψ 1 s = 1 := by
  have hi : iLift (E:=E) (I:=1) one_ne_zero = 1 := by
    apply Units.ext
    rw [iLift]
    simp
  have hp : primeTo m (1 : Ideal (𝓞 E)) := by simp [primeTo,Ideal.one_eq_top]
  rw [wgt,fm,ite_eq_left hp,lifted,dite_eq_left one_ne_zero,hi,map_one]
  simp [logN]

theorem primeTo_mul : primeTo m (I*J) ↔ primeTo m I ∧ primeTo m J := by
  simp only [primeTo,Ideal.one_eq_top]
  constructor
  · intro h
    exact ⟨top_unique (h.symm.le.trans (sup_le_sup_right Ideal.mul_le_left _)),
      top_unique (h.symm.le.trans (sup_le_sup_right Ideal.mul_le_right _))⟩
  · rintro ⟨hi,hj⟩
    rw [sup_comm,Ideal.sup_mul_eq_of_coprime_left ((sup_comm _ _).trans hi),sup_comm,hj]

theorem wgt_mul (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (I J : Ideal (𝓞 E)) :
    wgt m Ψ (I*J) s = wgt m Ψ I s * wgt m Ψ J s := by
  by_cases hi : I=0
  · simp only [hi,zero_mul,wgt_zero]
  by_cases hj : J=0
  · simp only [hj,mul_zero,wgt_zero]
  have hI : (Ideal.absNorm I:ℝ)≠0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hJ : (Ideal.absNorm J:ℝ)≠0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hj)
  simp only [wgt,fm,primeTo_mul,lifted_mul Ψ hi hj,logN,map_mul,Nat.cast_mul,
    Real.log_mul hI hJ,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]
  by_cases ha : primeTo m I <;> by_cases hb : primeTo m J <;> simp [ha,hb]; ring

theorem wgt_norm (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (I : Ideal (𝓞 E)) :
    ‖wgt m Ψ I s‖ ≤ ((Ideal.absNorm I:ℝ)^s.re)⁻¹ := by
  by_cases hi : I=0
  · rw [hi,wgt_zero,norm_zero];positivity
  have hI : 0<(Ideal.absNorm I:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  rw [wgt,fm]
  split
  · rw [norm_mul,lifted_norm Ψ hi,one_mul,Complex.norm_exp,Real.rpow_def_of_pos hI,←Real.exp_neg]
    simp only [logN,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,neg_mul,le_refl]
  · simp only [zero_mul,norm_zero];positivity

theorem wgt_summable (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    Summable (fun I => wgt m Ψ I s₀) :=
  Summable.of_norm ((all_ideals_summable E hs).of_nonneg_of_le
    (fun _ => norm_nonneg _) (wgt_norm m Ψ s₀))

theorem wgt_deriv (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (I : Ideal (𝓞 E)) :
    HasDerivAt (wgt m Ψ I) (-logN I*wgt m Ψ I s) s := by
  change HasDerivAt (fun z => wgt m Ψ I z) _ _
  simpa only [wgt,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using
    (((hasDerivAt_id' s).const_mul (-logN I)).cexp.const_mul (fm m Ψ I))

theorem wgt_local {x y : ℝ} (_h : 1<x) (hy : x<y)
    (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (hs : y ≤ s.re) (I : Ideal (𝓞 E)) :
    ‖-logN I*wgt m Ψ I s‖ ≤ (y-x)⁻¹*((Ideal.absNorm I:ℝ)^x)⁻¹ := by
  by_cases hi : I=0
  · rw [hi,wgt_zero,mul_zero,norm_zero];positivity
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hI : (1:ℝ)≤Ideal.absNorm I := by exact_mod_cast hn
  have hI' : 0<(Ideal.absNorm I:ℝ) := by linarith
  have hv : 0 < y-x := by linarith
  rw [norm_mul,norm_neg,logN,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hI)]
  have hc : ‖wgt m Ψ I s‖ ≤ ((Ideal.absNorm I:ℝ)^y)⁻¹ :=
    (wgt_norm m Ψ s I).trans (inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hI hs))
  refine (mul_le_mul (Real.log_le_rpow_div hI'.le hv) hc (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.rpow_sub hI']
  exact le_of_eq (by field_simp)


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiDirichlet
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}


def vSum (m : ℕ) (Ψ : IFI E →* Circle) (A : Ideal (𝓞 E) → Prop) (s : ℂ) : ℂ :=
  ∑' I, if A I then wgt m Ψ I s else 0

theorem logN_summable (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1<s₀.re) :
    Summable (fun I => ‖-logN I*wgt m Ψ I s₀‖) := by
  obtain ⟨x,hx,hxs⟩ := exists_between hs
  exact ((all_ideals_summable E hx).mul_left ((s₀.re-x)⁻¹)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (wgt_local hx hxs m Ψ s₀ le_rfl)

theorem vSum_summable (m : ℕ) (Ψ : IFI E →* Circle) (A : Ideal (𝓞 E) → Prop)
    (hs : 1 < s₀.re) :
    Summable (fun I => if A I then wgt m Ψ I s₀ else 0) := by
  refine Summable.of_norm ((wgt_summable m Ψ hs).norm.of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_)
  intro I
  split
  · exact le_rfl
  · simp

theorem vSum_deriv (m : ℕ) (Ψ : IFI E →* Circle) (A : Ideal (𝓞 E) → Prop)
    (hs : 1 < s₀.re) :
    HasDerivAt (vSum m Ψ A)
      (∑' I, if A I then -logN I*wgt m Ψ I s₀ else 0) s₀ := by
  obtain ⟨y,hy,hys⟩ := exists_between hs
  obtain ⟨x,hx,hxy⟩ := exists_between hy
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun I s => if A I then wgt m Ψ I s else 0)
    (g':=fun I s => if A I then -logN I*wgt m Ψ I s else 0)
    ((all_ideals_summable E hx).mul_left ((y-x)⁻¹)) (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt y).isPreconnected ?_ ?_ hys (vSum_summable m Ψ A hs) hys
  · intro I s h
    by_cases hi : A I
    · simpa only [ite_eq_left hi] using wgt_deriv m Ψ s I
    · simp only [ite_eq_right hi]
      exact hasDerivAt_const _ _
  · intro I s h
    by_cases hi : A I
    · rw [ite_eq_left hi];exact wgt_local hx hxy m Ψ s (le_of_lt h) I
    · rw [ite_eq_right hi,norm_zero];positivity

theorem HL_deriv (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    HasDerivAt (HL m Ψ) (∑' I, -logN I*wgt m Ψ I s₀) s₀ := by
  have h : vSum m Ψ (fun _ => True) = HL m Ψ := by funext; simp [vSum,HL]
  simpa only [h,ite_true] using vSum_deriv m Ψ (fun _ => True) hs


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiSkip
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}


abbrev IP (E : Type) [Field E] [NumberField E] := {P : Ideal (𝓞 E) // Prime P}

def skips (R : Finset (IP E)) (I : Ideal (𝓞 E)) : Prop :=
  ∀ P ∈ R, ¬P.val ∣ I

theorem skips_mul {R : Finset (IP E)} {P : IP E} (hp : P ∉ R) :
    skips R (P.val*I) ↔ skips R I := by
  constructor
  · intro h Q hQ hd;exact h Q hQ (dvd_mul_of_dvd_right hd _)
  · intro h Q hQ hd
    rcases Q.2.dvd_or_dvd hd with h₁|h₂
    · have he : Q=P := Subtype.ext ((prime_dvd_prime_iff_eq Q.2 P.2).mp h₁)
      exact hp (he ▸ hQ)
    · exact h Q hQ h₂

theorem skip_insert {R : Finset (IP E)} {P : IP E} :
    skips (insert P R) I ↔ ¬P.val∣I ∧ skips R I := by simp [skips]

theorem skip_tendsto {f : Ideal (𝓞 E) → ℂ} (hs : Summable f) (hf : f 0=0) :
    Tendsto (fun R : Finset (IP E) => ∑' I, if skips R I then f I else 0) atTop
      (nhds (f 1)) := by
  let b := fun I : Ideal (𝓞 E) => if I=1 then f 1 else 0
  have hlim : ∑' I,b I = f 1 := by simp [b]
  rw [←hlim]
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun R I => if skips R I then f I else 0) hs.norm ?_ ?_
  · intro I
    apply tendsto_nhds_of_eventually_eq
    by_cases hi : I=1
    · subst I
      refine Eventually.of_forall (fun R => ?_)
      have h1 : skips R 1 := fun p _ hd => p.2.not_isUnit (isUnit_of_dvd_one hd)
      rw [ite_eq_left h1]
      simp [b]
    · rw [show b I=0 from ite_eq_right hi]
      by_cases hz : I=0
      · subst I; exact Eventually.of_forall (fun R => by rw [hf,ite_self])
      obtain ⟨p,hh,hd⟩ := WfDvdMonoid.exists_irreducible_factor (fun h => hi ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm)) hz
      let P : IP E := ⟨p,irreducible_iff_prime.mp hh⟩
      filter_upwards [eventually_ge_atTop ({P} : Finset (IP E))] with R hr
      exact ite_eq_right (fun h => h P (hr (Finset.mem_singleton_self _)) hd)
  · exact Eventually.of_forall (fun R I => by
      split
      · exact le_rfl
      · simp)

def cutL (m : ℕ) (Ψ : IFI E →* Circle) (R : Finset (IP E)) (s : ℂ) : ℂ :=
  vSum m Ψ (skips R) s

theorem cutL_empty (m : ℕ) (Ψ : IFI E →* Circle) :
    cutL m Ψ ∅ = HL m Ψ := by
  funext s
  simp [cutL,vSum,skips,HL]

theorem cutL_lim (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    Tendsto (fun R => cutL m Ψ R s₀) atTop (nhds 1) := by
  simpa only [cutL,vSum,wgt_one] using skip_tendsto (wgt_summable m Ψ hs) (wgt_zero m Ψ s₀)

theorem cutL_deriv_lim (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    Tendsto (fun R => deriv (cutL m Ψ R) s₀) atTop (nhds 0) := by
  have h0 : -logN (0:Ideal (𝓞 E))*wgt m Ψ 0 s₀=0 := by rw [wgt_zero,mul_zero]
  have h1 : -logN (1:Ideal (𝓞 E))*wgt m Ψ 1 s₀=0 := by simp [logN]
  have hh (R:Finset (IP E)) : deriv (cutL m Ψ R) s₀ = (∑' I, if skips R I then -logN I*wgt m Ψ I s₀ else 0) := (vSum_deriv m Ψ (skips R) hs).deriv
  simpa only [hh,h1] using
    skip_tendsto (Summable.of_norm (logN_summable m Ψ hs)) h0


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiProduct
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}


variable {R₀ : Finset (IP E)} {P₁ : IP E}

theorem cutL_insert (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re)
    (hp : P₁ ∉ R₀) :
    cutL m Ψ (insert P₁ R₀) s₀ = (1-wgt m Ψ P₁.val s₀)*cutL m Ψ R₀ s₀ := by
  let a : Ideal (𝓞 E) → ℂ :=
    fun I => if P₁.val∣I ∧ skips R₀ I then wgt m Ψ I s₀ else 0
  have hb : Function.support a ⊆ Set.range (fun I => P₁.val*I) := by
    intro I hi
    change a I ≠ 0 at hi
    dsimp only [a] at hi
    split at hi
    · rename_i h; obtain ⟨z,hz⟩ := h.1;exact ⟨z,hz.symm⟩
    · exact (hi rfl).elim
  have hc : Function.Injective (fun I => P₁.val*I) :=
    fun _ _ he => mul_left_cancel₀ P₁.2.ne_zero he
  have ht : ∑' I, a I = wgt m Ψ P₁.val s₀*cutL m Ψ R₀ s₀ := by
    rw [←hc.tsum_eq hb,cutL,vSum,←tsum_mul_left]
    exact tsum_congr fun I => by
      simp only [a,dvd_mul_right,true_and,skips_mul hp,wgt_mul,mul_ite,mul_zero]
  rw [sub_mul,one_mul,←ht,eq_sub_iff_add_eq,cutL,cutL,vSum,vSum]
  have ha : Summable a := by
    refine Summable.of_norm ((wgt_summable m Ψ hs).norm.of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_)
    intro I
    unfold a
    split
    · exact le_rfl
    · exact norm_zero.le.trans (norm_nonneg _)
  rw [←(vSum_summable m Ψ (skips (insert P₁ R₀)) hs).tsum_add ha]
  apply tsum_congr
  intro I
  by_cases hd : P₁.val∣I <;> simp [a,skip_insert,hd]

theorem cutL_factor (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re)
    (R : Finset (IP E)) :
    cutL m Ψ R s₀ = (∏ P ∈ R, (1-wgt m Ψ P.val s₀))*HL m Ψ s₀ := by
  induction R using Finset.induction_on with
  | empty => rw [cutL_empty,Finset.prod_empty,one_mul]
  | @insert P R hp ih => rw [cutL_insert m Ψ hs hp,ih,Finset.prod_insert hp,mul_assoc]

theorem HL_ne (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) : HL m Ψ s₀≠0 := by
  intro h
  have hh : (fun R => cutL m Ψ R s₀) = fun _ => 0 := by
    funext R;rw [cutL_factor m Ψ hs R,h,mul_zero]
  have ht := cutL_lim m Ψ hs
  rw [hh] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

theorem wgt_lt (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re)
    (P : IP E) : ‖wgt m Ψ P.val s₀‖ < 1 := by
  refine (wgt_norm m Ψ s₀ _).trans_lt (inv_lt_one_of_one_lt₀ ?_)
  exact Real.one_lt_rpow (by linarith [norm_prime P.2]) (by linarith)

theorem cutL_ne (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re)
    (R : Finset (IP E)) : cutL m Ψ R s₀ ≠ 0 := by
  rw [cutL_factor m Ψ hs]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (HL_ne m Ψ hs)
  intro p _
  apply sub_ne_zero.mpr
  intro he
  have ht := wgt_lt m Ψ hs p
  rw [←he,norm_one] at ht
  exact lt_irrefl _ ht


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiLog
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}


def eTerm (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (P : IP E) : ℂ :=
  logN P.val*wgt m Ψ P.val s/(1-wgt m Ψ P.val s)

theorem cutL_log (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) (R : Finset (IP E)) :
    logDeriv (cutL m Ψ R) s₀ = (∑ P ∈ R, eTerm m Ψ s₀ P) + logDeriv (HL m Ψ) s₀ := by
  induction R using Finset.induction_on with
  | empty => rw [cutL_empty,Finset.sum_empty,zero_add]
  | @insert P R hp ih =>
    let g : ℂ → ℂ := fun s => 1-wgt m Ψ P.val s
    have hne : g s₀ ≠ 0 := by
      intro he
      have hh := sub_eq_zero.mp he
      have ht := wgt_lt m Ψ hs P
      rw [←hh,norm_one] at ht
      exact lt_irrefl _ ht
    have hd : HasDerivAt g (logN P.val*wgt m Ψ P.val s₀) s₀ := by
      simpa only [neg_mul,neg_neg] using (wgt_deriv m Ψ s₀ P.val).const_sub (1:ℂ)
    have heq : cutL m Ψ (insert P R) =ᶠ[nhds s₀] g * cutL m Ψ R := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with s h
      exact cutL_insert m Ψ h hp
    rw [(logDeriv_congr_nhds heq).eq_of_nhds,logDeriv_mul s₀ hne (cutL_ne m Ψ hs R)
      hd.differentiableAt (vSum_deriv m Ψ (skips R) hs).differentiableAt,
      ih,Finset.sum_insert hp,←add_assoc]
    rw [logDeriv_apply,hd.deriv]
    rfl

theorem HL_log (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    HasSum (eTerm m Ψ s₀) (-logDeriv (HL m Ψ) s₀) := by
  have ht := (cutL_deriv_lim m Ψ hs).div (cutL_lim m Ψ hs) one_ne_zero
  rw [zero_div] at ht
  have hd := ht.sub_const (logDeriv (HL m Ψ) s₀)
  rw [zero_sub] at hd
  apply hd.congr
  intro R
  rw [Pi.div_apply,←logDeriv_apply,cutL_log m Ψ hs,add_sub_cancel_right]


end ReciprocalSums.PrimesInNumberFields
end

end

-- KaiLogPower
section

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


variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}


variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}


def seriesTerm (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (z : IP E × ℕ) : ℂ :=
  logN z.1.val * wgt m Ψ z.1.val s ^ (z.2+1)

theorem eTerm_series (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1<s₀.re) (P : IP E) :
    HasSum (fun n : ℕ => seriesTerm m Ψ s₀ (P,n)) (eTerm m Ψ s₀ P) := by
  have h := (hasSum_geometric_of_norm_lt_one (wgt_lt m Ψ hs P)).mul_left
    (logN P.val*wgt m Ψ P.val s₀)
  simpa only [seriesTerm,eTerm,pow_succ',mul_assoc,div_eq_mul_inv] using h

theorem seriesTerm_norm (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1<s₀.re) (P : IP E) :
    ∑' n : ℕ, ‖seriesTerm m Ψ s₀ (P,n)‖ ≤ 2*‖-logN P.val*wgt m Ψ P.val s₀‖ := by
  have h := (hasSum_geometric_of_lt_one (norm_nonneg _) (wgt_lt m Ψ hs P)).mul_left
    (‖logN P.val‖*‖wgt m Ψ P.val s₀‖)
  have hw : ‖wgt m Ψ P.val s₀‖ ≤ (2:ℝ)⁻¹ := by
    refine (wgt_norm m Ψ _ _).trans (inv_anti₀ (by norm_num) ?_)
    exact (norm_prime P.2).trans (Real.self_le_rpow_of_one_le
      (by linarith [norm_prime P.2]) hs.le)
  have hb : (1-‖wgt m Ψ P.val s₀‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [norm_mul,norm_neg,mul_comm (2:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖logN P.val‖*‖wgt m Ψ P.val s₀‖))
  apply le_of_eq
  rw [←h.tsum_eq]
  exact tsum_congr fun n => by rw [seriesTerm,norm_mul,norm_pow,pow_succ',←mul_assoc]

theorem HL_powers (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1<s₀.re) :
    HasSum (seriesTerm m Ψ s₀) (-logDeriv (HL m Ψ) s₀) := by
  have hsum : Summable (seriesTerm m Ψ s₀) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun P => (eTerm_series m Ψ hs P).summable.norm,?_⟩)
    exact (((logN_summable m Ψ hs).subtype (fun I => Prime I)).mul_left 2).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) (seriesTerm_norm m Ψ hs)
  have he : ∑' i,seriesTerm m Ψ s₀ i = -logDeriv (HL m Ψ) s₀ := by
    rw [hsum.tsum_prod]
    exact (tsum_congr fun P => (eTerm_series m Ψ hs P).tsum_eq).trans (HL_log m Ψ hs).tsum_eq
  exact he ▸ hsum.hasSum


end ReciprocalSums.PrimesInNumberFields
end

end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
