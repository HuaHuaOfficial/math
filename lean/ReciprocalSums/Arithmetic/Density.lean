import ReciprocalSums.Arithmetic.Lattice

/-! Uniform bounds for both precise fractions under the old support condition.
The prime cut starts at seven. The support does not need to be enlarged. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Density
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Lattice
variable {K N L A B C a b p : ℕ}

theorem fresh_seven (h : RawLocal K N L A B C a b)
    (hp : p.Prime) (hd : ¬p∣N) : 7≤p := by
  have ho : ¬ p∣30 := by
    intro he
    apply hd
    apply h.cover p hp
    unfold ReciprocalSums.Diophantine.Plan.old
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left he _
  by_contra! hl
  interval_cases p <;> norm_num at hp <;> norm_num at ho

theorem chi_bound (p : ℕ) [Fact p.Prime] (d : ℤ) : (legendreSym p d:ℝ) ≤ 1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.trichotomy d p with e|e|e <;> rw [e] <;> norm_num

def lineDensity (K p : ℕ) [Fact p.Prime] (s : Finset (Fin 4)) : ℝ :=
  ((ReciprocalSums.Arithmetic.Local.lineBad (K:ZMod p) s).card:ℝ) / (ReciprocalSums.Arithmetic.Local.normUnit (K:ZMod p)).card

def semiDensity (K p : ℕ) [Fact p.Prime] (s : Finset (Fin 4)) : ℝ :=
  ((ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) s).card:ℝ) / (p:ℝ)^2

theorem linear_bound (h : RawLocal K N L A B C a b)
    [hp : Fact p.Prime] (hd : ¬p∣N) (s : Finset (Fin 4)) :
    0 ≤ lineDensity K p s ∧ lineDensity K p s ≤ 6/(p:ℝ) := by
  have hp7 : (7:ℝ)≤p := by exact_mod_cast fresh_seven h hp.out hd
  have hp0 : (0:ℝ)<p := by linarith
  have hc := chi_bound p (ReciprocalSums.Arithmetic.Local.discZ K)
  have hs : (s.card:ℝ)≤4 := by exact_mod_cast (show s.card≤4 by
    simpa using Finset.card_le_univ s)
  have hg : 0 < (p:ℝ) - (legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ) := by linarith
  unfold lineDensity
  rw [(local_densities h hd s).1]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hg.le, (div_le_div_iff₀ hg hp0).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hs hp0.le]

theorem semi_bound (h : RawLocal K N L A B C a b)
    [hp : Fact p.Prime] (hd : ¬p∣N) (s : Finset (Fin 4)) :
    0 ≤ semiDensity K p s ∧ semiDensity K p s ≤ 6/(p:ℝ) := by
  have hp7 : (7:ℝ)≤p := by exact_mod_cast fresh_seven h hp.out hd
  have hp0 : (0:ℝ)<p := by linarith
  have hc := chi_bound p (ReciprocalSums.Arithmetic.Local.discZ K)
  have hs : (s.card:ℝ)≤4 := by exact_mod_cast (show s.card≤4 by
    simpa using Finset.card_le_univ s)
  unfold semiDensity
  refine ⟨by positivity, (div_le_iff₀ (pow_pos hp0 2)).mpr ?_⟩
  rw [(local_densities h hd s).2,show 6/(p:ℝ)*p^2=6*p by field_simp]
  have hx : (s.card:ℝ) + 1 + (legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ) ≤6 := by linarith
  linarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ (p:ℝ)-1)]

theorem safe (h : RawLocal K N L A B C a b)
    [hp : Fact p.Prime] (hd : ¬p∣N) (s : Finset (Fin 4)) :
    (0 ≤ lineDensity K p s ∧ lineDensity K p s ≤ 1 - 1/7) ∧
    (0 ≤ semiDensity K p s ∧ semiDensity K p s ≤ 1 - 1/7) := by
  have hp7 : (7:ℝ)≤p := by exact_mod_cast fresh_seven h hp.out hd
  have he : 6/(p:ℝ)≤1-1/7 := (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)
  obtain ⟨hl,hu⟩ := linear_bound h hd s
  obtain ⟨hl',hu'⟩ := semi_bound h hd s
  exact ⟨⟨hl,hu.trans he⟩,hl',hu'.trans he⟩

end ReciprocalSums.Density
end
