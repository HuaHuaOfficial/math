import ReciprocalSums.AnalyticNumberTheory.Overlap
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.CyclicTransfer ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem
set_option autoImplicit false
set_option maxHeartbeats 550000

def limit (H : ℕ) := ⌊Real.sqrt (width H / 4)⌋₊
def modAll (H : ℕ) := (limit H).factorial
theorem limit_top : Tendsto limit atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [large_width (4*(b:ℝ)^2)] with H h
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  linarith [h H le_rfl]

theorem modAll_ok (H : ℕ) : 0 < modAll H ∧ (modAll H:ℝ)^4 ≤ R H := by
  let b := limit H
  have hw : 0 ≤ width H := by unfold width; positivity
  have hsq : (b:ℝ)^2 ≤ width H/4 := by
    have h : (b:ℝ) ≤ Real.sqrt (width H/4) := Nat.floor_le (Real.sqrt_nonneg _)
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ width H/4)] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  have h1 : (modAll H:ℝ) ≤ Real.exp ((b:ℝ)^2) := by
    calc
      _ ≤ (b:ℝ)^b := by exact_mod_cast Nat.factorial_le_pow b
      _ ≤ (Real.exp b)^b :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by linarith [Real.add_one_le_exp (b:ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul,sq]
  refine ⟨Nat.factorial_pos _,(pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4).trans ?_⟩
  rw [←Real.exp_nat_mul, R, Real.exp_le_exp]
  norm_num
  linarith

theorem kills_low {M : ℕ} [NeZero M] {H d : ℕ} (hd : 0 < d) (hle : d ≤ limit H)
    {k : ZMod M} (hk : (d:ZMod M)*k = 0) : (modAll H:ZMod M)*k = 0 := by
  obtain ⟨t,ht⟩ := (show d ∣ modAll H from Nat.dvd_factorial hd hle)
  rw [ht,Nat.cast_mul,mul_comm (d:ZMod M),mul_assoc,hk,mul_zero]

theorem exact_low {M : ℕ} [NeZero M] {H d : ℕ} (hd : 0 < d) (hle : d ≤ limit H)
    {k : ZMod M} (hk : (d:ZMod M)*k = 0) :
    ZMod.dft (packet M H (center H (modAll H) (ReciprocalSums.Analysis.InverseTheorem.F H))) k = 0 :=
  dft_vanish (modAll_ok H).1 _ _ _ (kills_low hd hle hk)

def Away (H : ℕ) {M : ℕ} (k : ZMod M) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ limit H → (d:ZMod M)*k ≠ 0

def bandSum (H M : ℕ) [NeZero M] (g : ZMod (6*H+1) → ℂ) :=
  ∑ k : ZMod M with Away H k,
    ZMod.dft (packet M H (center H (modAll H) (ReciprocalSums.Analysis.InverseTheorem.F H))) k *
      star (ZMod.dft (pullTest (M:=M) g) k)

theorem overlap_band (H M : ℕ) [NeZero M] (g : ZMod (6*H+1) → ℂ) :
    overlap H (modAll H) M g = bandSum H M g := by
  unfold overlap bandSum
  apply sum_subset
  · exact fun k hk => mem_filter.mpr ⟨mem_univ _, fun d hd hl he =>
      (mem_filter.mp hk).2 (kills_low hd hl he)⟩
  · intro k _ hk
    have he : (modAll H:ZMod M)*k = 0 := by simpa using hk
    rw [dft_vanish (modAll_ok H).1 _ _ _ he, zero_mul]

def Band (r C : ℕ) (tests : Family) : Prop :=
  ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∃ (M : ℕ) (_ : NeZero M), H < M ∧ modAll H ∣ M ∧ M ≤ H+modAll H ∧
    ∀ g ∈ tests (6*H+1) (loss r A C H), ‖bandSum H M g‖ <
        (M:ℝ) * ((((6*H+1:ℕ):ℝ) * (Real.log H)^10) * Real.exp (-loss r A C H))

theorem band_route {r C : ℕ} {tests : Family}
    (hi : Inverse r C tests) (hb : Band r C tests) : SpectralRoute r := by
  refine ⟨C,tests,hi,?_⟩
  intro A
  filter_upwards [hb A] with H h
  obtain ⟨M,hm,hlo,hdiv,hup,hs⟩ := h
  exact ⟨modAll H,(modAll_ok H).1,(modAll_ok H).2,M,hm,hlo,hdiv,hup,
    fun g hg => by rw [overlap_band];exact hs g hg⟩

def Need (r : ℕ) : Prop :=
  r = 6 ∨ ∃ q : ℕ, 8 ≤ q ∧ r = responseIndex 3 q + 1

theorem high_band (C : ℕ → ℕ) (T : ℕ → Family)
    (hi : ∀ r, Need r → Inverse r (C r) (T r))
    (hb : ∀ r, Need r → Band r (C r) (T r)) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  have aux : ∀ r, Need r → SpectralRoute r := fun r hr => band_route (hi r hr) (hb r hr)
  exact high_spectral (aux 6 (.inl rfl)) (fun q hq => aux _ (.inr ⟨q,hq,rfl⟩))

end ReciprocalSums.Analysis.InverseTheorem
end
