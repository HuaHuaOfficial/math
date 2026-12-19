import ReciprocalSums.Analysis.VerticalCharacters.Square
open Finset Polynomial ReciprocalSums.ReturnTimes
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Single-variable recovery covers both a dense long dyadic interval and a
short interval where one positive sample can be absorbed into q. -/
theorem recoverI {M H k D : ℕ} {α X : ℝ} {S : Finset ℕ}
    (hk : 0 < k) (hD : 0 < D) (hM : 0 < M) (hH : 0 < H)
    (hs : S ⊆ Ioc 0 M) (hd : M ≤ D*S.card)
    (he : 0 ≤ X) (ht : (rate k D:ℝ)*(X/((H:ℝ)/M)^k) ≤ 1)
    (h : ∀ a ∈ S, ∃ m : ℤ, |α*(a:ℝ)^k - m| ≤ X/((H:ℝ)/M)^k) :
    Close H k ((rate k D)^k) α X := by
  let Q := rate k D
  have hq : 0 < Q := rate_pos _ _
  by_cases hn : Q ≤ M
  · let A := S.image (fun b : ℕ => (b:ℤ))
    have hac : A.card = S.card := card_image_of_injective _ (Nat.cast_injective (R:=ℤ))
    have hA : A ⊆ Icc 1 (M:ℤ) := by
      intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      have h1 := mem_Ioc.mp (hs hb)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    let P : ℝ[X] := C α * Polynomial.X^k
    have hdeg : P.natDegree ≤ k := (natDegree_mul_le).trans (by simp)
    have htop : P.coeff k = α := by simp [P, coeff_X_pow]
    have hu : ReciprocalSums.ReturnTimes.near A P (X/((H:ℝ)/M)^k) := by
      intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      simpa [P] using h b hb
    have hr := recurrence k hD hn hA (by rw [hac]; exact hd) hdeg (by positivity) ht hu
    rw [htop] at hr
    obtain ⟨q,hq0,hq1,p,hp⟩ := hr
    have hle : Q ≤ Q^k := le_self_pow₀ hq hk.ne'
    refine ⟨q,hq0,hq1.trans hle,p,hp.trans ?_⟩
    calc
      _ = (Q:ℝ)*X/(H:ℝ)^k := by unfold Q; rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hM.trans_le hd))
    obtain ⟨ha0,ha1⟩ := mem_Ioc.mp (hs ha)
    obtain ⟨p,hp⟩ := h a ha
    have hle : M ≤ rate k D := le_of_not_ge hn
    refine ⟨a^k,by positivity,Nat.pow_le_pow_left (ha1.trans hle) _,p,?_⟩
    rw [Nat.cast_pow,mul_comm _ α]
    exact hp.trans (calc
      _ = (M:ℝ)^k*X/(H:ℝ)^k := by rw [div_pow]; field_simp
      _ ≤ _ := by rw [Nat.cast_pow]; gcongr)

end ReciprocalSums.Analysis.VerticalCharacters
