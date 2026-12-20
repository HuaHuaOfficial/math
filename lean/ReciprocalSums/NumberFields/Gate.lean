import ReciprocalSums.NumberFields.Boundary
import ReciprocalSums.Arithmetic.ThetaTransfer
import ReciprocalSums.Arithmetic.ProfileScale
import ReciprocalSums.PrimeValues.PrimeLocal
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

/-- Exactly the uncut theta-minus-Cramér residual from the external comparison. -/
def tail (D X r : ℕ) := profileMoment D X r
  (ReciprocalSums.CramerModel.residual ReciprocalSums.CramerModel.theta (ReciprocalSums.CramerModel.upper (2*D*X)))

def bare (T X w : ℕ) : ℤ → ℂ :=
  scaled T ((scale X:ℂ)⁻¹) (ReciprocalSums.CramerModel.residual ReciprocalSums.CramerModel.theta w)

theorem model_nat (w n : ℕ) :
    ReciprocalSums.CramerModel.model w n = cramer w.primesLE n := by
  unfold ReciprocalSums.CramerModel.model ReciprocalSums.CramerModel.cramer cramer
  by_cases h : ∀ p ∈ w.primesLE, ¬p ∣ n
  · rw [ite_eq_left h]
    refine prod_congr rfl fun p hp => ?_
    rw [ReciprocalSums.CramerModel.oneFactor,ite_eq_right (by exact_mod_cast h p hp)]
    rfl
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p,hp,hn⟩ := h
    exact prod_eq_zero hp (ite_eq_left (by exact_mod_cast hn))

theorem bare_eq (T X w : ℕ) :
    bare T X w = ReciprocalSums.Diophantine.PrimeProfile.support T (ReciprocalSums.Diophantine.PrimeProfile.centered
      ReciprocalSums.CramerModel.theta (ReciprocalSums.CramerModel.model w) (scale X)) := by
  funext n
  change ((scale X:ℂ)⁻¹) *
    clip T (ReciprocalSums.CramerModel.residual ReciprocalSums.CramerModel.theta w) n = _
  simp only [clip,ReciprocalSums.CramerModel.residual,ReciprocalSums.CramerModel.positive,ReciprocalSums.Diophantine.PrimeProfile.support,
    ReciprocalSums.MeanValues.Cube.realWeight,ReciprocalSums.MeanValues.Cube.restrict,ReciprocalSums.Diophantine.PrimeProfile.centered]
  by_cases h : 1 ≤ n ∧ n ≤ (T:ℤ)
  · rw [ite_eq_left h,ite_eq_left h.1,ite_eq_left (show n.natAbs ≤ T by omega),
      Complex.ofReal_div,inv_mul_eq_div]
  · rw [ite_eq_right h,Complex.ofReal_zero]
    by_cases h' : n.natAbs ≤ T
    · rw [ite_eq_left h',ite_eq_right (by omega : ¬ 1 ≤ n),mul_zero]
    · rw [ite_eq_right h',mul_zero]


def gated (d : Fin 4 → ℕ) (A L C a b T X w : ℕ) (t η : ℚ) (H : ℝ)
    (i : Fin 4) : ℤ → ℂ :=
  changeRow (fine d (fixedGate d A L C a b T t η H) X)
    (broad d (fixedGate d A L C a b T t η H) X w.primesLE) i

variable {T w₀ : ℕ} {i : Fin 4}

theorem gate_eq (hd : 0 < d i) :
    gated d A L C a b T X w₀ t η H i =
      dilate (d i) (VdC.restrict (axis d A L C a b T t η H i) (bare T X w₀)) := by
  funext k
  unfold gated changeRow fine broad atom
  by_cases hg : fixedGate d A L C a b T t η H i k
  · rw [ite_eq_left hg,ite_eq_left hg]
    obtain ⟨m,hm,hm',rfl,hg⟩ := hg
    have hmT := (Nat.le_mul_of_pos_left _ hd).trans hm'
    have ha : axis d A L C a b T t η H i (m:ℤ) := ⟨m,hm,hm',rfl,hg⟩
    rw [Int.toNat_natCast,Nat.mul_div_cancel_left _ hd,Nat.cast_mul,dilate_mul hd,
      VdC.restrict,ite_eq_left ha,bare,scaled,clip,Int.natAbs_natCast,ite_eq_left hmT,
      ReciprocalSums.CramerModel.residual,ReciprocalSums.CramerModel.positive,ite_eq_left (by omega : 1 ≤ (m:ℤ)),
      model_nat,← sub_div,Complex.ofReal_div,inv_mul_eq_div]
    simp [ReciprocalSums.CramerModel.theta,theta]
  · rw [ite_eq_right hg,ite_eq_right hg,sub_self,Complex.ofReal_zero,dilate]
    split
    · rename_i hdiv
      have hn : ¬axis d A L C a b T t η H i (k / (d i:ℤ)) := by
        rintro ⟨m,hm,hm',he,hs⟩
        apply hg
        exact ⟨m,hm,hm',by rw [Nat.cast_mul,← he,Int.mul_ediv_cancel' hdiv],hs⟩
      rw [VdC.restrict,ite_eq_right hn]
    · rfl

theorem gate_confined (X w₀ : ℕ) :
    confined T (gated d A L C a b T X w₀ t η H i) := by
  intro k hk
  by_cases hg : fixedGate d A L C a b T t η H i k
  · obtain ⟨m,-,hm,rfl,-⟩ := hg
    rwa [Int.natAbs_natCast]
  · exact False.elim (hk (by simp [gated,changeRow,broad,fine,atom,hg]))

theorem gate_moment (hd : 0 < d i) (j : ℕ) :
    profileMoment D X j (gated d A L C a b (2*D*X) X w₀ t η H i) =
    profileMoment D X j (VdC.restrict (axis d A L C a b (2*D*X) t η H i)
      (bare (2*D*X) X w₀)) := by
  let F := VdC.restrict (axis d A L C a b (2*D*X) t η H i) (bare (2*D*X) X w₀)
  have hs : confined (2*D*X) F := by
    intro k hk
    by_cases hg : axis d A L C a b (2*D*X) t η H i k
    · obtain ⟨hx,hy⟩ := axis_small hd _ hg
      omega
    · exact False.elim (hk (by simp [F,VdC.restrict,hg]))
  have hc : confined (2*D*X) (dilate (d i) F) := by
    unfold F
    rw [← gate_eq hd]
    apply gate_confined
  have eq {f : ℤ → ℂ} (h : confined (2*D*X) f) : clip (2*D*X) f = f := by
    funext k
    by_cases hx : f k = 0
    · simp [clip,hx]
    · exact ite_eq_left (h k hx)
  rw [gate_eq hd,profileMoment,profileMoment,eq hc,eq hs,moment_dilate hs hd hc]


def budget (P : ℕ) := 3*(P+1)
def smallCut (P X : ℕ) := ReciprocalSums.CramerModel.lower (budget P+2) X

theorem gate_transfer (hD : 1 ≤ D) (hl : 0 < L*C) (j P : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    tail D X (j+1) ≤ 1/(Real.log X)^(budget P+1) →
    ∀ (A a b : ℕ) (t η : ℚ) (H : ℝ), 0<H → ∀ (d : Fin 4 → ℕ) (i : Fin 4), 0<d i →
    profileMoment D X j (gated d A L C a b (2*D*X) X (smallCut P X) t η H i)
      ≤ 1/(Real.log X)^P := by
  filter_upwards [VdC.eventual_transfer hD hl (2*(L*C)) j P,
    ReciprocalSums.CramerModel.theta_transfer hD (j+1) (budget P) (budget P+2),
    ReciprocalSums.CramerModel.lower_le_upper (budget P+2),ReciprocalSums.Diophantine.PrimeProfile.normalized_inputs hD,
    ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hvd hprime hq hnorm hlX
  intro hx A a b t η H hH d i hd
  rw [gate_moment hd]
  refine hvd _ ?_ ?_ _ (boundary_axis hd hH)
  · rw [bare_eq]
    exact hnorm _ (hq _ (Nat.le_mul_of_pos_left X (by omega)))
  · have hnorm : ‖(scale X:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_real,scale,Real.norm_of_nonneg (sq_nonneg _)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hlX)
    exact (profile_scaled_le D X (j+1) hnorm _).trans (hprime (smallCut P X) le_rfl le_rfl hx)

def tests (D P q X : ℕ) : Prop :=
  tail D X 6 ≤ 1/(Real.log X)^(budget P+1) ∧
  tail D X (responseIndex 3 q + 1) ≤ 1/(Real.log X)^(budget P+1)

theorem atom_units (hD : 1 ≤ D) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    ∀ (d : Fin 4 → ℕ) (A L C a b : ℕ) (t η : ℚ) (H : ℝ) (i : Fin 4) (k : ℤ),
      let G := fixedGate d A L C a b (2*D*X) t η H
      let s := fine d G X i k
      let z := broad d G X (smallCut P X).primesLE i k
      |s| ≤ 1 ∧ |z| ≤ 1 ∧ |s-z| ≤ 1 := by
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2,ReciprocalSums.CramerModel.theta_interval hD,
    ReciprocalSums.Diophantine.PrimeProfile.small_normalizer (budget P+2)] with X hL hθ hw
  intro d A L C a b t η H i k
  dsimp only
  unfold fine broad atom
  split
  · rename_i hg
    have hsize : k.toNat / d i ≤ 2*D*X := by
      apply (Nat.div_le_self _ _).trans
      obtain ⟨n,-,hn,rfl,-⟩ := hg
      rwa [Int.toNat_natCast]
    have hth : |theta (k.toNat / d i)| ≤ 2*Real.log X := by
      have h := hθ ((k.toNat / d i:ℕ):ℤ) (by rwa [Int.natAbs_natCast])
      simpa only [ReciprocalSums.CramerModel.theta,Int.toNat_natCast,theta] using h
    have hcr : cramer (smallCut P X).primesLE (k.toNat / d i) ≤ Real.log X := by
      unfold cramer
      split
      · exact hw
      · linarith
    have hp : 0 < scale X := by unfold scale; nlinarith
    have hs := div_nonneg (theta_nonneg (k.toNat / d i)) hp.le
    have hz := div_nonneg (cr_nonneg (smallCut P X).primesLE (k.toNat / d i)) hp.le
    have hs' : theta (k.toNat / d i) / scale X ≤ 1 :=
      (div_le_one hp).mpr ((le_abs_self _).trans (hth.trans (by unfold scale; nlinarith)))
    have hz' : cramer (smallCut P X).primesLE (k.toNat / d i) / scale X ≤ 1 :=
      (div_le_one hp).mpr (hcr.trans (by unfold scale; nlinarith))
    exact ⟨by rwa [abs_of_nonneg hs],by rwa [abs_of_nonneg hz],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · norm_num

end ReciprocalSums.PrimesInNumberFields
