import ReciprocalSums.Sieve.RootBoxSieve

/-! Actual box bounds with constants chosen before every scale and subset pattern. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootBoxUniform
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle G5.RootBoxSieve G5.RootNormEuler G5.RootMixedEuler

theorem original_uniform {K N L A B C a b : ℕ} {t η : ℚ}
    (n : ℕ) (hn : 3≤n) (hK : (K:ℤ)=4*(n+5)) (O : Finset ℕ)
    (h : RawLocal K N L A B C a b) (ht : Strict K t η) :
    ∃ E Z₀ : ℝ, 0<E ∧ 2≤Z₀ ∧ ∀ H : ℝ, 0<H → ∀ Z : ℕ, Z₀≤Z →
      (∀ p ∈ goodPrimes K Z\O, ¬p∣N) →
      ∀ j : ℕ, j≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p ∈ goodPrimes K Z, j≤(s p).card) →
      (count L a b t η H K A B C (goodPrimes K Z\O) s:ℝ)*
        normalizing (goodPrimes K Z\O) s j ≤
      E*H^2/(Real.log Z)^(j+1) +
        remainder L η H Z*normalizing (goodPrimes K Z\O) s j := by
  obtain ⟨E,Z₀,hE,hZ₀,hEuler⟩ := G5.RootOldEuler.original_family_without n hn O
  rw [← hK] at hEuler
  have hη : (0:ℝ)<η := by exact_mod_cast ht.1
  have hL : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero h.l0
  refine ⟨2*(2*(η:ℝ)/L)^2*E,max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro H hH Z hZ hFresh j hj s hs
  have hz : (2:ℝ)≤Z := (le_max_left _ _).trans hZ
  have hz' : Z₀≤(Z:ℝ) := (le_max_right _ _).trans hZ
  have hS : ∀ p ∈ goodPrimes K Z\O, p.Prime ∧ 19≤p ∧ (p:ℝ)≤Z ∧ ¬p∣N := by
    intro p hp
    obtain ⟨hpZ,hgood⟩ := mem_goodPrimes.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨hgood.1,hgood.2.1,by exact_mod_cast hpZ,hFresh p hp⟩
  calc
    _ ≤ 2*(2*(η:ℝ)*H/L)^2*mixed K (goodPrimes K Z\O) s j +
        remainder L η H Z*normalizing (goodPrimes K Z\O) s j :=
      normalized_upper h ht hH Z hz _ hS s j
    _ ≤ 2*(2*(η:ℝ)*H/L)^2*(E/(Real.log Z)^(j+1)) +
        remainder L η H Z*normalizing (goodPrimes K Z\O) s j :=
      add_le_add (mul_le_mul_of_nonneg_left (hEuler Z hz' j hj s hs) (by positivity)) le_rfl
    _ = _ := by ring

end G5.RootBoxUniform
