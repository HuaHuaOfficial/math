import ReciprocalSums.NumberFields.Field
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

/-- Fixed coordinate rectangles; all integrals here are after the
Archimedean determinant has been factored out. -/
def rect (t η : ℚ) : Set (ℝ × ℝ) :=
  Set.Icc ((t:ℝ)-η) ((t:ℝ)+(η:ℝ)) ×ˢ Set.Icc (1-(η:ℝ)) (1+η:ℝ)
def probe : Set (ℝ × ℝ) := Set.Icc (1/2:ℝ) 1 ×ˢ Set.Icc (1/2:ℝ) 1

theorem mem_rect {u : ℝ × ℝ} : u ∈ rect t η ↔ Inside t η u.1 u.2 := by
  simp only [rect,Set.mem_prod,Set.mem_Icc,Inside,abs_le]
  constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

theorem rect_area (hη : 0 < η) : volume.real (rect t η) = (2*(η:ℝ))^2 := by
  have hp : 0 < (η:ℝ) := by exact_mod_cast hη
  have h1 : (t:ℝ)+η-(t-η:ℝ) = 2*η := by ring
  have h2 : (1:ℝ)+η-(1-η:ℝ) = 2*η := by ring
  change (((volume:Measure ℝ).prod volume) (rect t η)).toReal = _
  rw [rect, Measure.prod_prod,Real.volume_Icc, Real.volume_Icc,ENNReal.toReal_mul,h1,h2,
    ENNReal.toReal_ofReal (by positivity),sq]

theorem probe_area : volume.real probe = 1/4 := by
  change (((volume:Measure ℝ).prod volume) probe).toReal = _
  rw [probe,Measure.prod_prod,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by norm_num)]
  norm_num

def probeJ (δ : ℝ) : ℝ := ∫ z in probe, (z.1*z.2:ℝ) ^ (-δ)
def targetJ (K : ℕ) (t η : ℚ) (D δ : ℝ) : ℝ :=
  ∫ z in rect t η, (RF K z.1 z.2 / D) ^ (-δ)

theorem probe_lower (hd : 0 ≤ δ) : 1/4 ≤ probeJ δ := by
  have hc : IsCompact probe := isCompact_Icc.prod isCompact_Icc
  have hp (z : ℝ × ℝ) (h : z ∈ probe) : 0 < z.1*z.2 ∧ z.1*z.2 ≤ 1 :=
    ⟨mul_pos ((by norm_num : (0:ℝ)<1/2).trans_le h.1.1)
      ((by norm_num : (0:ℝ)<1/2).trans_le h.2.1),
      (mul_le_mul h.1.2 h.2.2 ((by norm_num : (0:ℝ)≤1/2).trans h.2.1) zero_le_one).trans
        (one_mul _).le⟩
  have hi : ContinuousOn (fun z : ℝ × ℝ => (z.1*z.2)^(-δ)) probe :=
    (show Continuous (fun z : ℝ × ℝ => z.1*z.2) by fun_prop).continuousOn.rpow_const
      (fun z hz => .inl (hp z hz).1.ne')
  have he := setIntegral_mono_on
    (μ:=volume) (continuousOn_const (c:=(1:ℝ)) |>.integrableOn_compact hc)
    (hi.integrableOn_compact hc) hc.measurableSet
    (fun z hz => Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp z hz).1 (hp z hz).2
      (neg_nonpos.mpr hd))
  rwa [setIntegral_const,probe_area,smul_eq_mul,mul_one] at he

theorem target_upper (ht : Strict K t η) {D : ℝ} (hD : 0 < D) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      0 ≤ targetJ K t η D δ ∧ targetJ K t η D δ ≤ R := by
  obtain ⟨m,hm,hmin⟩ := strict_min ht
  let b := min (m/D) 1
  have hb : 0 < b := lt_min (div_pos hm hD) zero_lt_one
  have hb' : b ≤ 1 := min_le_right _ _
  have hv : (0:ℝ)<η := by exact_mod_cast ht.1
  refine ⟨(2*(η:ℝ))^2*b⁻¹,by positivity,?_⟩
  intro δ hd hu
  have hc : IsCompact (rect t η) := isCompact_Icc.prod isCompact_Icc
  have hl (z : ℝ × ℝ) (h : z ∈ rect t η) : b ≤ RF K z.1 z.2 / D :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (hmin _ _ (mem_rect.mp h)) hD.le)
  have hi : ContinuousOn (fun z : ℝ × ℝ => (RF K z.1 z.2 / D)^(-δ)) (rect t η) :=
    (show Continuous (fun z : ℝ × ℝ => RF K z.1 z.2 / D) by
      unfold RF; fun_prop).continuousOn.rpow_const
        (fun z hz => .inl (hb.trans_le (hl z hz)).ne')
  refine ⟨setIntegral_nonneg hc.measurableSet
    (fun z hz => Real.rpow_nonneg (hb.le.trans (hl z hz)) _),?_⟩
  have he := setIntegral_mono_on (μ:=volume) (hi.integrableOn_compact hc)
    ((continuousOn_const (c:=b⁻¹)).integrableOn_compact hc) hc.measurableSet
    (fun z hz => (Real.rpow_le_rpow_of_nonpos hb (hl z hz) (neg_nonpos.mpr hd)).trans
      ((Real.rpow_le_rpow_of_exponent_ge hb hb' (neg_le_neg hu)).trans
        (Real.rpow_neg_one b).le))
  rwa [setIntegral_const,rect_area ht.1,smul_eq_mul] at he

end ReciprocalSums.PrimesInNumberFields
