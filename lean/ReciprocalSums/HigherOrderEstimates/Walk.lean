import ReciprocalSums.HigherOrderEstimates.Step
import ReciprocalSums.LocalEstimates.Bill

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.ReturnTimes ReciprocalSums.StrictRecurrence ReciprocalSums.Analysis.Factorization Filter
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 4800


theorem stage_step_le {H R C : ℕ} {Z T : ℝ} (h : ReciprocalSums.LocalEstimates.Stage R C H Z T) : Z ≤ T := by
  obtain ⟨_,_,hZ,_,_,hT,_⟩ := h
  exact hZ.trans hT

theorem stage_mono {H R C : ℕ} {Y : ℕ → ℝ}
    (h : ∀ t < R, ReciprocalSums.LocalEstimates.Stage R C H (Y t) (Y (t+1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ R) : Y i ≤ Y j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih => exact (ih (by omega)).trans (stage_step_le (h j (by omega)))

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


/-- Use only numerical data that ReciprocalSums.LocalEstimates.Stage actually proves. All bounds
and the two-axis density estimate refer to the same initial S. -/
theorem stage_step {H j k r m C N : ℕ} {B Z J : ℝ} {S : Pairs}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {X₀ X : Sym D.filtration}
    (hC : MulRoom s C) (hH : 0 < H) (hs : 1 ≤ s) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp Z)
    (hj : H.sqrt.sqrt+1 < 2^(j+1)) (hv : H.sqrt.sqrt < H/2^j)
    (hB : B ≤ Z) (hd : (d:ℝ) ≤ Z) (hn : (Fintype.card ι:ℝ) ≤ Z)
    (hbas : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (hbr : ∀ i j k, rationalLogHeight (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ≤ Z)
    (hbc : ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ Z)
    (hrows : Rows ((pairF D).associatedGradedBasis c ν hc) W.toSubmodule χ
      (height B (Fintype.card ι)))
    (hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j))
    (hdens : ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ))
    (hX : Good D.filtration D.basis w hf (pull D W) k X)
    (hfac : Carry w hf c ν hc S W H j X₀ X Z m)
    (hstage : ReciprocalSums.LocalEstimates.Stage N C H Z J) :
    spanCost B (Fintype.card ι) r ≤ J ∧
      ∃ (m' : ℕ) (X' : Sym D.filtration), 0 < m' ∧ (m':ℝ) ≤ Real.exp J ∧ m ∣ m' ∧
        Good D.filtration D.basis w hf (pull D W) (k+1) X' ∧
        Carry w hf c ν hc S W H j X₀ X' J m' := by
  obtain ⟨T,_,hZ,hpay,ha,hT,hcst,_,hroom⟩ := hstage
  have hD : ⌈Real.exp B⌉₊ ≤ ⌈2*Real.exp Z⌉₊ :=
    Nat.ceil_mono (by linarith [Real.exp_pos Z, Real.exp_le_exp.mpr hB])
  obtain ⟨hsmall,hN,ht⟩ := hroom hk hkN hj hv (le_refl Z) hn hm'
    (by unfold height; positivity : 0 ≤ height Z (Fintype.card ι)) le_rfl hD
  apply step w hf c ν hc (C := C) hC hH hs hk hm hB hZ hT ha hcst hd hn hbas hbr hbc hrows
    hS hdens hX hfac hsmall hN ht
  intro q hq hq'
  have hp := hpay.2 hkN hD hn hd hrows.1 (le_refl Z) hm hm' hq hq'
    (by unfold budget height; positivity :
      0 ≤ budget m (Fintype.card ι) Z (height Z (Fintype.card ι))) le_rfl
  exact hp.2.2.2.2

/-- Induct over the genuine filtration, not over points or pieces of S.
At t=s all coefficients are in the target. Only the *bound* is padded
to N to make the final price uniform over all s ≤ N. -/
theorem walk {H j r m C N : ℕ} {B : ℝ} {S : Pairs} {Y : ℕ → ℝ}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {X₀ : Sym D.filtration}
    (hC : MulRoom s C) (hH : 0 < H) (hs : 1 ≤ s) (hsN : s ≤ N)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp B)
    (hj : H.sqrt.sqrt+1 < 2^(j+1)) (hv : H.sqrt.sqrt < H/2^j)
    (hB : B ≤ Y 0) (hd : (d:ℝ) ≤ Y 0) (hn : (Fintype.card ι:ℝ) ≤ Y 0)
    (hbas : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (hbr : ∀ i j k, rationalLogHeight (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ≤ Y 0)
    (hbc : ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ Y 0)
    (hrows : Rows ((pairF D).associatedGradedBasis c ν hc) W.toSubmodule χ
      (height B (Fintype.card ι)))
    (hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j))
    (hdens : ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ))
    (hfac : Carry w hf c ν hc S W H j X₀ X₀ B m)
    (hstage : ∀ t < N, ReciprocalSums.LocalEstimates.Stage N C H (Y t) (Y (t+1))) :
    spanCost B (Fintype.card ι) r ≤ Y N ∧
      ∃ (m' : ℕ) (X' : Sym D.filtration), 0 < m' ∧ (m':ℝ) ≤ Real.exp (Y N) ∧ m ∣ m' ∧
        Good D.filtration D.basis w hf (pull D W) (s+1) X' ∧
        Carry w hf c ν hc S W H j X₀ X' (Y N) m' := by
  have hwalk : ∀ t ≤ s, (0 < t → spanCost B (Fintype.card ι) r ≤ Y t) ∧
      ∃ (m' : ℕ) (X' : Sym D.filtration), 0 < m' ∧ (m':ℝ) ≤ Real.exp (Y t) ∧ m ∣ m' ∧
        Good D.filtration D.basis w hf (pull D W) (t+1) X' ∧
        Carry w hf c ν hc S W H j X₀ X' (Y t) m' := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by omega,m,X₀,hm,hm'.trans (Real.exp_le_exp.mpr hB),dvd_refl _,?_,
        carry_mono w hf c ν hc hH hB hfac⟩
      apply initial
      intro i hi
      have hw := D.filtration.adaptedBasis_weight_pos D.basis w hf i
      omega
    | succ t ih =>
      intro ht
      have hY := stage_mono hstage (Nat.zero_le t) (by omega)
      obtain ⟨_,a,X,ha,ha',hma,hX,hfX⟩ := ih (by omega)
      obtain ⟨hspan,b,X',hb,hb',hab,hX',hfX'⟩ := stage_step w hf c ν hc (C := C) hC hH hs
        (Nat.succ_pos t) (ht.trans hsN) ha ha' hj hv (hB.trans hY) (hd.trans hY) (hn.trans hY)
        hbas (fun i j k => (hbr i j k).trans hY) (fun i j k => (hbc i j k).trans hY)
        hrows hS hdens hX hfX (hstage t (by omega))
      exact ⟨fun _ => hspan,b,X',hb,hb',hma.trans hab,hX',hfX'⟩
  have hY := stage_mono hstage hsN le_rfl
  obtain ⟨hspan,a,X,ha,ha',hma,hX,hfX⟩ := hwalk s le_rfl
  exact ⟨(hspan hs).trans hY,a,X,ha,ha'.trans (Real.exp_le_exp.mpr hY),hma,hX,
    carry_mono w hf c ν hc hH hY hfX⟩

end ReciprocalSums.Diophantine.High
