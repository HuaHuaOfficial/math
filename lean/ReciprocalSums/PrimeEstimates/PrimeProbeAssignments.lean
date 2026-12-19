import ReciprocalSums.PrimeEstimates.PrimeSignedSupport
import ReciprocalSums.PrimeEstimates.PrimeSigns
import ReciprocalSums.PrimeEstimates.PrimeJacobiSelection
open scoped NumberTheorySymbols BigOperators

namespace ReciprocalSums.Diophantine.FiveTerm

/-- One actual prime for the nontrivial pair and an independent +1 character. -/
theorem choose_jacobi_minus_minus_plus (u k Δ : ℤ) (M : ℕ) (hM : 0 < M)
    (hu : u≠0) (hk : k≠0) (hΔ : Δ≠0)
    (huN : ¬IsSquare (u:ℚ)) (hkN : ¬IsSquare (k:ℚ))
    (pivot : ℤ)
    (hpu : pivot ∉ signedPrimeSupport u) (hpk : pivot ∉ signedPrimeSupport k)
    (hpΔ : pivot ∈ signedPrimeSupport Δ) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ ¬q∣M ∧ J(u|q)= -1 ∧ J(k|q)= -1 ∧ J(Δ|q)=1 := by
  classical
  obtain ⟨s,hs,hsu,hsk⟩ := two_probe_characters_negative
    (signedPrimeSupport u) (signedPrimeSupport k)
    (signed_support_nonempty_of_nonsquare u hu huN)
    (signed_support_nonempty_of_nonsquare k hk hkN)
  obtain ⟨r,hr,hrΔ,hrKeep⟩ := adjust_probe_character s hs (signedPrimeSupport Δ)
    pivot hpΔ 1 (Or.inl rfl)
  let S : Finset ℤ := {u,k,Δ}
  have hS : ∀ z ∈ S, z≠0 := by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hu
    · exact hk
    · exact hΔ
  obtain ⟨q,hq,hq₂,hqM,hreal⟩ := select_prime_realizing_generator_signs S hS M hM r hr
  have hread (z : ℤ) (hz : z ∈ S) : J(z|q) = ∏ t ∈ signedPrimeSupport z, r t :=
    (hreal z hz).trans (predicted_support_product r z)
  refine ⟨q,hq,hq₂,hqM,?_,?_,?_⟩
  · exact (hread u (by simp [S])).trans ((hrKeep _ hpu).trans hsu)
  · exact (hread k (by simp [S])).trans ((hrKeep _ hpk).trans hsk)
  · exact (hread Δ (by simp [S])).trans hrΔ

/-- One actual prime for a −1 character and two independently correctable +1 characters.
    The second pivot need not be independent of the second target's *first* pivot;
    it only has to leave the already imposed characters fixed. -/
theorem choose_jacobi_minus_plus_plus (u Δ h : ℤ) (M : ℕ) (hM : 0 < M)
    (hu : u≠0) (hΔ : Δ≠0) (hh : h≠0) (huN : ¬IsSquare (u:ℚ))
    (p₁ p₂ : ℤ)
    (hpu₁ : p₁ ∉ signedPrimeSupport u) (hpΔ₁ : p₁ ∈ signedPrimeSupport Δ)
    (hpu₂ : p₂ ∉ signedPrimeSupport u) (hpΔ₂ : p₂ ∉ signedPrimeSupport Δ)
    (hph₂ : p₂ ∈ signedPrimeSupport h) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ ¬q∣M ∧ J(u|q)= -1 ∧ J(Δ|q)=1 ∧ J(h|q)=1 := by
  classical
  have hU := signed_support_nonempty_of_nonsquare u hu huN
  obtain ⟨s,hs,hsu,_⟩ := two_probe_characters_negative
    (signedPrimeSupport u) (signedPrimeSupport u) hU hU
  obtain ⟨r,hr,hrΔ,hrKeep⟩ := adjust_probe_character s hs (signedPrimeSupport Δ)
    p₁ hpΔ₁ 1 (Or.inl rfl)
  obtain ⟨v,hv,hvh,hvKeep⟩ := adjust_probe_character r hr (signedPrimeSupport h)
    p₂ hph₂ 1 (Or.inl rfl)
  let S : Finset ℤ := {u,Δ,h}
  have hS : ∀ z ∈ S, z≠0 := by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hu
    · exact hΔ
    · exact hh
  obtain ⟨q,hq,hq₂,hqM,hreal⟩ := select_prime_realizing_generator_signs S hS M hM v hv
  have hread (z : ℤ) (hz : z ∈ S) : J(z|q) = ∏ t ∈ signedPrimeSupport z, v t :=
    (hreal z hz).trans (predicted_support_product v z)
  refine ⟨q,hq,hq₂,hqM,?_,?_,?_⟩
  · exact (hread u (by simp [S])).trans ((hvKeep _ hpu₂).trans ((hrKeep _ hpu₁).trans hsu))
  · exact (hread Δ (by simp [S])).trans ((hvKeep _ hpΔ₂).trans hrΔ)
  · exact (hread h (by simp [S])).trans hvh

end ReciprocalSums.Diophantine.FiveTerm
