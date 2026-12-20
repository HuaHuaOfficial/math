import ReciprocalSums.NumberFields.Jac
import ReciprocalSums.NumberFields.Pair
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

/-- Domain in the two Archimedean embeddings. -/
def target (K : ℕ) (t η : ℚ) (H : ℝ) : Set RP :=
  (planar H (H*plusRoot K) H (H*minusRoot K)) '' (rect t η)
def reference (H : ℝ) : Set RP := planar H 0 0 H '' probe

theorem target_det (K : ℕ) (H : ℝ) :
    H*(H*minusRoot K)-H*plusRoot K*H = -H^2*gap K := by
  unfold plusRoot minusRoot; ring

theorem target_regular (hK : 32 ≤ K) (hH : 0 < H) :
    H*(H*minusRoot K)-H*plusRoot K*H ≠ 0 := by
  rw [target_det]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hH.ne')) (gap_pos hK).ne'

theorem target_vol (hK : 32 ≤ K) (hH : 0 < H) (hη : 0 < η) (t : ℚ) :
    volume.real (target K t η H) = H^2 * gap K * (2*(η:ℝ))^2 := by
  rw [target,planar_area (R:=rect t η) (target_regular hK hH) (measurableSet_Icc.prod measurableSet_Icc),
      target_det,neg_mul,abs_neg,abs_of_pos (mul_pos (pow_pos hH _) (gap_pos hK)),rect_area hη]

theorem ref_vol (hH : 0 < H) :
    volume.real (reference H) = H^2 / 4 := by
  have h : H*H-0*0 ≠ 0 := by simpa using mul_ne_zero hH.ne' hH.ne'
  rw [reference,planar_area (R:=probe) h (measurableSet_Icc.prod measurableSet_Icc),
    zero_mul,sub_zero,abs_of_pos (mul_pos hH hH),probe_area]
  ring

theorem ref_mem (hH : 0 < H) (x y : ℝ) :
    (x,y) ∈ reference H ↔ (x/H,y/H) ∈ probe := by
  unfold reference
  constructor
  · rintro ⟨z,hz,h⟩
    simp only [planar_apply,zero_mul,add_zero,zero_add,Prod.mk.injEq] at h
    rw [← h.1,← h.2,mul_div_cancel_left₀ _ hH.ne',mul_div_cancel_left₀ _ hH.ne']
    exact hz
  · intro h
    exact ⟨_,h,by rw [planar_apply];simp [mul_div_cancel₀ _ hH.ne']⟩

theorem target_mem (hK : 32 ≤ K) (hH : 0 < H) (α : 𝓞 E) (t η : ℚ) :
    (arch e β (plusRoot K) α,arch e β (minusRoot K) α) ∈ target K t η H ↔
    Window e β t η H α := by
  let z := ((chartReal e β α).1/H,(chartReal e β α).2/H)
  let g := planar H (H*plusRoot K) H (H*minusRoot K)
  have hz : (arch e β (plusRoot K) α,arch e β (minusRoot K) α) = g z := by
    rw [show g = _ from rfl,planar_apply]
    unfold arch z
    apply Prod.ext <;> dsimp only <;> field_simp
  rw [hz,target]
  change g z ∈ g '' (rect t η) ↔ z ∈ {x : RP | Inside t η x.1 x.2}
  have h : Function.Injective g := planar_inj (target_regular hK hH)
  constructor
  · rintro ⟨w,hw,hwz⟩
    exact mem_rect.mp (h hwz ▸ hw : z ∈ rect t η)
  · exact fun h' => ⟨z,mem_rect.mpr h',rfl⟩

def normIntegral (U : Set RP) (a δ : ℝ) :=
  ∫ z in U, (|z.1*z.2| / a) ^ (-δ)

theorem ref_shift (hH : 0 < H) (δ : ℝ) :
    normIntegral (reference H) 1 δ = H^2 * ((H^2)^(-δ)*probeJ δ) := by
  have h : H*H-0*0 ≠ 0 := by simpa using mul_ne_zero hH.ne' hH.ne'
  rw [normIntegral,reference,planar_int (R:=probe) h (measurableSet_Icc.prod measurableSet_Icc),
    zero_mul,sub_zero,abs_of_pos (mul_pos hH hH),←sq,probeJ,← integral_const_mul ((H^2)^(-δ))]
  apply congrArg ((HMul.hMul) (H^2) : ℝ → ℝ)
  apply setIntegral_congr_fun (show MeasurableSet probe from measurableSet_Icc.prod measurableSet_Icc)
  intro z hz
  have hp : 0 ≤ z.1*z.2 := mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hz.1.1)
    ((by norm_num : (0:ℝ)≤1/2).trans hz.2.1)
  simp only [planar_apply,zero_mul,add_zero,zero_add,div_one]
  rw [
      show H*z.1*(H*z.2) = H^2 * (z.1*z.2) by ring,
      abs_of_nonneg (mul_nonneg (sq_nonneg H) hp),Real.mul_rpow (sq_nonneg _) hp]

theorem target_shift (hK : 32 ≤ K) (ht : Strict K t η)
    (hX : 0 < X) (hc : c ≠ 0) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (δ : ℝ) :
    let H := (X:ℝ)/dilation K η e β
    normIntegral (target K t η H) (Ideal.absNorm c:ℝ) δ =
      H^2*gap K * (((X:ℝ)^2)^(-δ)*targetJ K t η (volumeScale K e β c η) δ) := by
  intro H
  have hd := dilation_pos ht e β
  have hH : 0 < H := div_pos (by exact_mod_cast hX) hd
  have hp : 0 < Ideal.absNorm c := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  have hD : 0 < volumeScale K e β c η :=
    mul_pos (by exact_mod_cast hp) (pow_pos hd _)
  rw [normIntegral,target,planar_int (R:=rect t η) (target_regular hK hH)
    (measurableSet_Icc.prod measurableSet_Icc),target_det,neg_mul,abs_neg,
    abs_of_pos (mul_pos (pow_pos hH _) (gap_pos hK)),targetJ,← integral_const_mul (((X:ℝ)^2)^(-δ))]
  apply congrArg ((HMul.hMul) (H^2*gap K) : ℝ → ℝ)
  apply setIntegral_congr_fun (show MeasurableSet (rect t η) from measurableSet_Icc.prod measurableSet_Icc)
  intro z hz
  have hf := (ht.2 _ _ (mem_rect.mp hz)).2.2.2
  simp only [planar_apply]
  have hg : (H*z.1+H*plusRoot K*z.2)*(H*z.1+H*minusRoot K*z.2) =
      -(H^2*RF K z.1 z.2) := by
    linear_combination H^2 * folded_arch hK z.1 z.2
  rw [hg,abs_neg,abs_of_pos (mul_pos (pow_pos hH _) hf),
    show H^2*RF K z.1 z.2 / (Ideal.absNorm c:ℝ) =
      (X:ℝ)^2*(RF K z.1 z.2 / volumeScale K e β c η) by
        unfold H volumeScale
        simp only [div_eq_mul_inv,mul_inv_rev]; ring,
    Real.mul_rpow (sq_nonneg _) (div_pos hf hD).le]

theorem target_volume_factor {d : ℝ} (hK : 32 ≤ K) (ht : Strict K t η) (hX : 0 < X)
    (m : ℕ) (c : Ideal (𝓞 E)) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :
    let H := (X:ℝ)/dilation K η e β
    d * volume.real (target K t η H) / (Ideal.absNorm c * (phiE E m:ℝ)) =
      positiveMain E d X m * (gap K/volumeScale K e β c η) * (2*(η:ℝ))^2 := by
  intro H
  have hH : 0 < H := div_pos (by exact_mod_cast hX) (dilation_pos ht e β)
  rw [target_vol hK hH ht.1]
  simp only [positiveMain,H,volumeScale,div_eq_mul_inv,mul_inv_rev]
  ring

theorem target_shift_factor {d δ : ℝ} (hK : 32 ≤ K) (ht : Strict K t η)
    (hX : 0 < X) (hc : c ≠ 0) (m : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :
    let H := (X:ℝ)/dilation K η e β
    let D := volumeScale K e β c η
    d * normIntegral (target K t η H) (Ideal.absNorm c) δ /
        (Ideal.absNorm c * (phiE E m:ℝ)) =
      positiveMain E d X m * ((X:ℝ)^2)^(-δ) * (gap K / D * targetJ K t η D δ) := by
  intro H D
  rw [target_shift hK ht hX hc e β]
  simp only [positiveMain,D,volumeScale,div_eq_mul_inv,mul_inv_rev]
  ring

end ReciprocalSums.PrimesInNumberFields
