import ReciprocalSums.Quantitative.PrimeMainTerm
import ReciprocalSums.SimultaneousPrimes.CrossTail
import ReciprocalSums.NumberFields.Gate

/-! The κ rows have separate positive divisors, real windows and
progression classes. Each row is pulled by dilation inside a single
Van der Corput calculation, not by subdividing a physical domain. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count
open ReciprocalSums.PrimesInNumberFields (bare model_nat boundary_of_between bare_eq scale budget smallCut tail moment_dilate cr_nonneg)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {D X T P M w₀ : ℕ} {d : Fin κ → ℕ} {i : Fin κ}
variable {u : Fin κ → ℕ → Prop}
def primeWeight (d : Fin κ → ℕ) (g : Fin κ → ℤ → Prop) (X : ℕ) := normalizedAtom d g (scale X) ReciprocalSums.Count.theta
def modelWeight (d : Fin κ → ℕ) (g : Fin κ → ℤ → Prop) (X : ℕ) (R : Finset ℕ) :=
  normalizedAtom d g (scale X) (cramer R)

def RowIntervals (M : ℕ) (u : Fin κ → ℕ → Prop) : Prop :=
  ∀ i x y z, x ≤ y → y ≤ z → u i x → u i z →
    (y ≡ x [MOD M] ∨ y ≡ z [MOD M]) → u i y

def rowGate (d : Fin κ → ℕ) (u : Fin κ → ℕ → Prop) (T : ℕ)
    (i : Fin κ) (k : ℤ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ d i*n ≤ T ∧ k = ((d i*n:ℕ):ℤ) ∧ u i n

def rowAxis (d : Fin κ → ℕ) (u : Fin κ → ℕ → Prop) (T : ℕ) (i : Fin κ) (k : ℤ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ d i*n ≤ T ∧ k = (n:ℤ) ∧ u i n

theorem rowAxis_small (hd : 0 < d i) (k : ℤ)
    (hk : rowAxis d u X i k) : 1 ≤ k ∧ k ≤ X := by
  obtain ⟨n,hn,hn',rfl,-⟩ := hk
  have hnx := (Nat.le_mul_of_pos_left _ hd).trans hn'
  omega

theorem boundary_rowAxis (hd : 0 < d i) (hu : RowIntervals M u) :
    ReciprocalSums.PrimesInNumberFields.VdC.Boundary M (2*M) (rowAxis d u X i) := by
  apply boundary_of_between (X:=X)
  · intro k hk
    obtain ⟨hx,hy⟩ := rowAxis_small hd _ hk
    exact mem_Icc.mpr ⟨by omega,hy⟩
  intro l s z hs hs' hl hz hm
  obtain ⟨x,hx,-,rfl,hxg⟩ := hl
  obtain ⟨y,-,hy,rfl,hyg⟩ := hz
  have hs₀ : ((s.toNat:ℕ):ℤ) = s := by omega
  have hx' : x ≤ s.toNat := by omega
  have hy' : s.toNat ≤ y := by omega
  have hc : s.toNat ≡ x [MOD M] ∨ s.toNat ≡ y [MOD M] := by
    rcases hm with hm | hm
    · left
      symm
      rwa [Nat.modEq_iff_dvd, hs₀]
    · right
      rwa [Nat.modEq_iff_dvd, hs₀]
  exact ⟨s.toNat,by omega,(Nat.mul_le_mul_left _ hy').trans hy,hs₀.symm,
    hu i x s.toNat y hx' hy' hxg hyg hc⟩

def gatedRow (d : Fin κ → ℕ) (u : Fin κ → ℕ → Prop) (T X w : ℕ)
    (i : Fin κ) : ℤ → ℂ :=
  rowDifference (primeWeight d (rowGate d u T) X) (modelWeight d (rowGate d u T) X w.primesLE) i

theorem rowGate_eq (hd : 0 < d i) :
    gatedRow d u T X w₀ i =
      dilate (d i) (ReciprocalSums.PrimesInNumberFields.VdC.restrict (rowAxis d u T i) (bare T X w₀)) := by
  funext k
  unfold gatedRow rowDifference primeWeight modelWeight normalizedAtom
  by_cases hg : rowGate d u T i k
  · rw [ite_eq_left hg,ite_eq_left hg]
    obtain ⟨m,hm,hm',rfl,hg⟩ := hg
    have hmT := (Nat.le_mul_of_pos_left _ hd).trans hm'
    have ha : rowAxis d u T i (m:ℤ) := ⟨m,hm,hm',rfl,hg⟩
    rw [Int.toNat_natCast,Nat.mul_div_cancel_left _ hd,Nat.cast_mul,dilate_mul hd,
      ReciprocalSums.PrimesInNumberFields.VdC.restrict,ite_eq_left ha,bare,scaled,clip,Int.natAbs_natCast,ite_eq_left hmT,
      ReciprocalSums.CramerModel.residual,ReciprocalSums.CramerModel.positive,ite_eq_left (by omega : 1 ≤ (m:ℤ)),
      model_nat,← sub_div,Complex.ofReal_div,inv_mul_eq_div]
    simp [ReciprocalSums.CramerModel.theta,ReciprocalSums.Count.theta]
  · rw [ite_eq_right hg,ite_eq_right hg,sub_self,Complex.ofReal_zero,dilate]
    split
    · rename_i hdiv
      have hn : ¬rowAxis d u T i (k / (d i:ℤ)) := by
        rintro ⟨m,hm,hm',he,hs⟩
        apply hg
        exact ⟨m,hm,hm',by rw [Nat.cast_mul,← he,Int.mul_ediv_cancel' hdiv],hs⟩
      rw [ReciprocalSums.PrimesInNumberFields.VdC.restrict,ite_eq_right hn]
    · rfl

theorem rowGate_confined (X w₀ : ℕ) :
    confined T (gatedRow d u T X w₀ i) := by
  intro k hk
  by_cases hg : rowGate d u T i k
  · obtain ⟨m,-,hm,rfl,-⟩ := hg
    rwa [Int.natAbs_natCast]
  · exact False.elim (hk (by simp [gatedRow,rowDifference,modelWeight,primeWeight,normalizedAtom,hg]))

theorem rowGate_moment (hd : 0 < d i) (j : ℕ) :
    profileMoment D X j (gatedRow d u (2*D*X) X w₀ i) =
    profileMoment D X j (ReciprocalSums.PrimesInNumberFields.VdC.restrict (rowAxis d u (2*D*X) i)
      (bare (2*D*X) X w₀)) := by
  let F := ReciprocalSums.PrimesInNumberFields.VdC.restrict (rowAxis d u (2*D*X) i) (bare (2*D*X) X w₀)
  have hs : confined (2*D*X) F := by
    intro k hk
    by_cases hg : rowAxis d u (2*D*X) i k
    · obtain ⟨hx,hy⟩ := rowAxis_small hd _ hg
      omega
    · exact False.elim (hk (by simp [F,ReciprocalSums.PrimesInNumberFields.VdC.restrict,hg]))
  have hc : confined (2*D*X) (dilate (d i) F) := by
    unfold F
    rw [← rowGate_eq hd]
    apply rowGate_confined
  have eq {f : ℤ → ℂ} (h : confined (2*D*X) f) : clip (2*D*X) f = f := by
    funext k
    by_cases hx : f k = 0
    · simp [clip,hx]
    · exact ite_eq_left (h k hx)
  rw [rowGate_eq hd,profileMoment,profileMoment,eq hc,eq hs,moment_dilate hs hd hc]

theorem rowGate_transfer (hD : 1 ≤ D) (hl : 0 < M) (j P : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    tail D X (j+1) ≤ 1/(Real.log X)^(budget P+1) →
    ∀ u : Fin κ → ℕ → Prop, RowIntervals M u → ∀ (d : Fin κ → ℕ) (i : Fin κ), 0<d i →
    profileMoment D X j (gatedRow d u (2*D*X) X (smallCut P X) i)
      ≤ 1/(Real.log X)^P := by
  filter_upwards [ReciprocalSums.PrimesInNumberFields.VdC.eventual_transfer hD hl (2*(M)) j P,
    ReciprocalSums.CramerModel.theta_transfer hD (j+1) (budget P) (budget P+2),
    ReciprocalSums.CramerModel.lower_le_upper (budget P+2),ReciprocalSums.Diophantine.PrimeProfile.normalized_inputs hD,
    ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hvd hprime hq hnorm hlX
  intro hx u hu d i hd
  rw [rowGate_moment hd]
  refine hvd _ ?_ ?_ _ (boundary_rowAxis hd hu)
  · rw [bare_eq]
    exact hnorm _ (hq _ (Nat.le_mul_of_pos_left X (by omega)))
  · have hnorm : ‖(scale X:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_real,scale,Real.norm_of_nonneg (sq_nonneg _)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hlX)
    exact (profile_scaled_le D X (j+1) hnorm _).trans (hprime (smallCut P X) le_rfl le_rfl hx)

theorem normalizedAtom_units (hD : 1 ≤ D) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    ∀ (d : Fin κ → ℕ) (u : Fin κ → ℕ → Prop) (i : Fin κ) (k : ℤ),
      let G := rowGate d u (2*D*X)
      let s := primeWeight d G X i k
      let z := modelWeight d G X (smallCut P X).primesLE i k
      |s| ≤ 1 ∧ |z| ≤ 1 ∧ |s-z| ≤ 1 := by
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2,ReciprocalSums.CramerModel.theta_interval hD,
    ReciprocalSums.Diophantine.PrimeProfile.small_normalizer (budget P+2)] with X hL hθ hw
  intro d u i k
  dsimp only
  unfold primeWeight modelWeight normalizedAtom
  split
  · rename_i hg
    have hsize : k.toNat / d i ≤ 2*D*X := by
      apply (Nat.div_le_self _ _).trans
      obtain ⟨n,-,hn,rfl,-⟩ := hg
      rwa [Int.toNat_natCast]
    have hth : |ReciprocalSums.Count.theta (k.toNat / d i)| ≤ 2*Real.log X := by
      have h := hθ ((k.toNat / d i:ℕ):ℤ) (by rwa [Int.natAbs_natCast])
      simpa only [ReciprocalSums.CramerModel.theta,Int.toNat_natCast,ReciprocalSums.Count.theta] using h
    have hcr : cramer (smallCut P X).primesLE (k.toNat / d i) ≤ Real.log X := by
      unfold cramer
      split
      · exact hw
      · linarith
    have hp : 0 < scale X := by unfold scale; nlinarith
    have hs := div_nonneg (theta_nonneg (k.toNat / d i)) hp.le
    have hz := div_nonneg (cr_nonneg (smallCut P X).primesLE (k.toNat / d i)) hp.le
    have hs' : ReciprocalSums.Count.theta (k.toNat / d i) / scale X ≤ 1 :=
      (div_le_one hp).mpr ((le_abs_self _).trans (hth.trans (by unfold scale; nlinarith)))
    have hz' : cramer (smallCut P X).primesLE (k.toNat / d i) / scale X ≤ 1 :=
      (div_le_one hp).mpr (hcr.trans (by unfold scale; nlinarith))
    exact ⟨by rwa [abs_of_nonneg hs],by rwa [abs_of_nonneg hz],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · norm_num

/-- All controls are evaluated at the same X; the gate may depend on X. -/
theorem row_controls {E : Type} [Field E] [NumberField E] (e : ZBasis (𝓞 E))
    (hD : 1 ≤ D) (hm : 0 < M) (q P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (c : Ideal (𝓞 E)) (S : Finset (𝓞 E)) (r : Fin κ → Plane)
      (d : Fin κ → ℕ) (u : Fin κ → ℕ → Prop), RowIntervals M u →
      (∀ i, 0 < d i) → (∀ i j, i ≠ j → det (r i) (r j) ≠ 0) →
      (∀ i, height (r i) ≤ D) →
      (∀ α ∈ S, height (coord e α) ≤ X) →
      (∀ α : 𝓞 E, (∀ i, rowGate d u (2*D*X) i (rowEntries e r α i)) → α ∈ S) →
      (∀ α ∈ S, Ideal.absNorm c * X ≤ Ideal.absNorm (gen α)) →
      RowControl e c S r (primeWeight d (rowGate d u (2*D*X)) X)
        (modelWeight d (rowGate d u (2*D*X)) X (smallCut P X).primesLE) D X q P := by
  filter_upwards [tests D (κ-1) q P hD, normalizedAtom_units (κ:=κ) hD P, rowGate_transfer (κ:=κ) hD hm (1+(κ-1+1)) P,
    rowGate_transfer (κ:=κ) hD hm (responseIndex (κ-1) q) P] with X hx ha hb hc
  intro c S r d u hu hd hs hr hh hsup hl
  exact ⟨hs,hr,fun i n => (ha d u i n).1,fun i n => (ha d u i n).2.1,
    fun i n => (ha d u i n).2.2,hh,
    fun α h => hsup α (fun i => by
      by_contra hi
      have hh := h i
      simp [primeWeight,modelWeight,normalizedAtom,hi] at hh),
    hl,fun i => hb hx.1 u hu d i (hd i),fun i => hc hx.2 u hu d i (hd i)⟩

end ReciprocalSums.CrossKai
