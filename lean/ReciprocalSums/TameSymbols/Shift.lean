import ReciprocalSums.TameSymbols.Factor
import ReciprocalSums.TameSymbols.Transverse

/-!
# Moving a field-of-definition condition through finite division

Any coefficient witness of degree j detects the action with loss j.
In particular the dyadic nonzero second digit suffices even if the
linear term of the original cocycle vanishes.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K M : Type} [Field K] [Field M] {P c c' : Γ K → PS} {n k : ℕ}
    {A : K →+* M} {F : K →+* ℚ_[2]}

theorem factor_lower (hf : FactorsTo n A c) (hk : k ≤ n) : FactorsTo k A c :=
  fun σ τ i hi => hf σ τ i (hi.trans hk)

theorem factor_divide (hf : FactorsTo (n+k) A c) (he : ∀ σ, c σ=X^k*c' σ) :
    FactorsTo n A c' := by
  intro σ τ i hi
  have h := hf σ τ (i+k) (by omega)
  rwa [he,he,coeff_X_pow_mul,coeff_X_pow_mul] at h

theorem coeff_cancel_low {u v : PS} (hv : coeff k v≠0)
    (h : ∀ i ≤ n+k, coeff i (u*v)=0) (i : ℕ) (hi : i ≤ n) : coeff i u=0 := by
  have ht : ∃ j, coeff j v≠0 := ⟨k,hv⟩
  let j := Nat.find ht
  have hj : j ≤ k := Nat.find_min' ht hv
  have hw : X^j ∣ v := X_pow_dvd_iff.mpr fun l hl =>
    not_not.mp (Nat.find_min ht hl)
  obtain ⟨w,hw⟩ := hw
  have hw0 : coeff 0 w=1 := by
    apply (by decide : ∀ x : ZMod 2, x≠0 → x=1) _
    have he : coeff j v≠0 := Nat.find_spec ht
    have hh := coeff_X_pow_mul w j 0
    rw [zero_add] at hh
    rwa [hw,hh] at he
  refine coeff_cancel hw0 ?_ i hi
  intro l hl
  have hh := h (l+j) (by omega)
  rwa [hw,mul_left_comm u,coeff_X_pow_mul] at hh

theorem factor_action_low (hp : ∀ σ, coeff 0 (P σ)=1)
    (hc : CocTo (n+k) P c) (hf : FactorsTo (n+k) A c) {τ : Γ K} (ht : coeff k (c τ)≠0)
    (σ : Γ M) (i : ℕ) (hi : i ≤ n) : coeff i (P (resGal A σ))=coeff i 1 := by
  rw [←sub_eq_zero,←map_sub]
  refine coeff_cancel_low ht ?_ i hi
  intro j hj
  have he := hf σ τ j hj
  rw [(hc j hj).2,map_add,factor_zero hp hc hf σ j hj,zero_add] at he
  rw [sub_mul,one_mul,map_sub,he,sub_self]

theorem ur_nonzero : ∃ σ, bits urFive σ≠0 := by
  by_contra! h
  have hu : urFive=1 := bits_ext h
  have h₁ := five_slot (z:=1) (by rw [hu,map_one])
  rw [map_one] at h₁
  exact (by decide : (1:ReciprocalSums.Arithmetic.Scalar.Slots) ≠ ReciprocalSums.Arithmetic.Scalar.slot 0 0 1) h₁

theorem local_witness (hp : ∀ σ, coeff 0 (P σ)=1) (hdy : DyadicAction P F)
    {b : PS} (hb : ∀ σ, coeff 2 (c (resGal F σ))=coeff 2 ((P (resGal F σ)-1)*b))
    (hb0 : coeff 0 b≠0) : ∃ τ, coeff 2 (c τ)≠0 := by
  obtain ⟨σ,hσ⟩ := ur_nonzero
  refine ⟨resGal F σ,?_⟩
  rw [hb,mul2,map_sub,map_sub,map_sub,hp,hdy.1,hdy.2]
  simpa [coeff_one] using mul_ne_zero hσ hb0

end ReciprocalSums.TameSymbols
