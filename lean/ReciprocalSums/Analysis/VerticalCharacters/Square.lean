import ReciprocalSums.Analysis.VerticalCharacters.Bridge
open Finset Polynomial ReciprocalSums.ReturnTimes ReciprocalSums.StrictRecurrence
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

/-- A dense square suffices. No lower cutoff on either coordinate is used. -/
theorem right {N k D : ℕ} {α β ε : ℝ} {S : Pairs}
    (hk : 0 < k) (hD : 0 < D) (hn : rate k D ≤ N)
    (hs : S ⊆ Ioc 0 N ×ˢ Ioc 0 N) (hd : N*N ≤ D*S.card)
    (he : 0 ≤ ε) (ht : (rate k D:ℝ)*ε ≤ 1)
    (h : Relation S k α β 0 ε) : Close N k (rate k D) β ε := by
  let I := Ioc 0 N
  have hp := (rate_pos k D).trans_le hn
  have hex : ∃ a ∈ I, N ≤ D*(row I S a).card := by
    by_contra! ha
    have hc : I.card = N := by simp [I]
    have hi : I.Nonempty := card_pos.mp (hc.symm ▸ hp : 0 < I.card)
    have hlt : ∑ a ∈ I, (D:ℝ)*(row I S a).card < ∑ _a ∈ I, (N:ℝ) :=
      sum_lt_sum_of_nonempty hi (fun a h => by exact_mod_cast ha a h)
    rw [← mul_sum, ← sum_rows I S hs, sum_const, nsmul_eq_mul,hc] at hlt
    exact (not_lt_of_ge hd) (by exact_mod_cast hlt)
  obtain ⟨a,ha,hsize⟩ := hex
  let A := (row I S a).image (fun b : ℕ => (b:ℤ))
  have hac : A.card = (row I S a).card := card_image_of_injective _ (Nat.cast_injective (R:=ℤ))
  have hA : A ⊆ Icc 1 (N:ℤ) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have h1 := mem_Ioc.mp (mem_filter.mp hb).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  let P : ℝ[X] := C (α*(a:ℝ)^k) + C β * X^k
  have hdeg : P.natDegree ≤ k := by unfold P; compute_degree!
  have htop : P.coeff k = β := by
    unfold P
    rw [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    simp [hk.ne',Ne.symm hk.ne']
  have hu : ReciprocalSums.ReturnTimes.near A P ε := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm⟩ := h (a,b) (mem_filter.mp hb).2
    exact ⟨m,by simpa [P] using hm⟩
  exact htop ▸ recurrence k hD hn hA (by rw [hac]; exact hsize) hdeg he ht hu

theorem square_return {N k D : ℕ} {α β ε : ℝ} {S : Pairs}
    (hk : 0 < k) (hD : 0 < D) (hn : rate k D ≤ N)
    (hs : S ⊆ Ioc 0 N ×ˢ Ioc 0 N) (hd : N*N ≤ D*S.card)
    (he : 0 ≤ ε) (ht : (rate k D:ℝ)*ε ≤ 1)
    (h : Relation S k α β 0 ε) :
    Close N k (rate k D) α ε ∧ Close N k (rate k D) β ε := by
  refine ⟨right (S:=swapped S) (α:=β) hk hD hn ?_ ?_ he ht ?_, right hk hD hn hs hd he ht h⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp (hs hp)
    exact mem_product.mpr ⟨h2,h1⟩
  · rwa [swapped,card_image_of_injective _ Prod.swap_injective]
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    simpa only [Prod.fst_swap,Prod.snd_swap,add_comm (β * (p.2:ℝ)^k)] using h p hp

theorem square_size {H j : ℕ} {B : ℝ} {S : Pairs}
    (hc : ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ)) :
    (H/2^j)*(H/2^j) ≤ ⌈Real.exp B⌉₊*S.card := by
  have h1 : ((H/2^j:ℕ):ℝ) ≤ (H:ℝ)/2^j := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self H (2^j)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,← sq]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity), mul_comm] at hc
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans (hc.trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)))

end ReciprocalSums.Analysis.VerticalCharacters
