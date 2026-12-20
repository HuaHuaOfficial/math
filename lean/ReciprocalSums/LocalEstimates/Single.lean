import ReciprocalSums.LocalEstimates.SingleCost
import ReciprocalSums.LocalEstimates.SingleCarry

/-! Assemble the original GradeI branch without losing its top vertical
restriction. Everything is done at the same S, W, T, η and H. -/

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization ReciprocalSums.Diophantine.High Filter
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.LocalEstimates.Single
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem step {R C H i k D m : ℕ} {S : Finset ℕ} {Z J : ℝ} {X₀ X : Sym F}
    {u : Fin d → F.AssociatedGraded}
    (hC : MulRoom s C) (hH : 4 ≤ H) (hi : i ≤ Nat.log 2 H.sqrt)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hkR : k ≤ R)
    (hD : 0 < D) (hDZ : D ≤ ⌈2*Real.exp Z⌉₊)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp Z) (hd : (d:ℝ) ≤ Z)
    (hbr : ∀ i j k, rationalLogHeight (b.repr ⁅b i,b j⁆ k) ≤ Z)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    (hheight : ∀ i j, rationalLogHeight ((F.associatedGradedBasis b w hf).repr (u i) j) ≤ Z)
    (hS : S ⊆ Ioc 0 (2^(i+1))) (hdens : 2^(i+1) ≤ D*S.card)
    (hgood : Good F b w hf W k X)
    (hstate : State F b w hf W S H (2^(i+1)) X₀ X Z m)
    (hg : Gate R C H Z J) :
    ∃ (m' : ℕ) (X' : Sym F), 0 < m' ∧ (m':ℝ) ≤ Real.exp J ∧ m ∣ m' ∧
      Good F b w hf W (k+1) X' ∧ State F b w hf W S H (2^(i+1)) X₀ X' J m' := by
  have hcard : (Fintype.card (Fin d):ℝ) ≤ Z := by rwa [Fintype.card_fin]
  obtain ⟨r,χ,hχ⟩ := ReciprocalSums.Analysis.Factorization.rows (F.associatedGradedBasis b w hf) W.toSubmodule u hu hcard hheight
  have hr : r ≤ d := by simpa only [Fintype.card_fin] using hχ.1
  have hr' : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ (height Z d) := by
    rw [height,max_eq_left hd]
    exact hχ
  obtain ⟨T,hZ,hT,_,hc,hpay⟩ := hg
  obtain ⟨hsmall,ht,hp⟩ := hpay hk hkR hi hd hr hm hm' hDZ
  obtain ⟨q,hq,hq',hnear⟩ := common_rows F b w hf W hs hk hm (by positivity : 0 < 2^(i+1))
    hD (real_scale hH hi) (by unfold height; positivity) hr' hS hdens hsmall ht hgood hstate.2
  obtain ⟨hP,hE⟩ := hp q hq hq'
  have hH' : 0 < H := by omega
  let V := (rate k D)^k
  let U := budget m d Z (height Z d)
  have hM : 0 ≤ (V:ℝ)^(r+1)*U := by unfold U budget height; positivity
  obtain ⟨l,E,N,hl,hlP,hql,hsE,hgN,hnext⟩ :=
    repair F b w hf W (H := (H:ℝ)) (l:=q*m) (k:=k) hs (by positivity)
      (Nat.mul_pos hq hm) hM hr' X hgood hnear
  have hsE' := F.symbolSlowBound_mono b w hf (fun _ => 1) (fun _ : Unit => (H:ℝ))
    (fun _ => by positivity) hE E hsE
  have hml : m ∣ l := (dvd_mul_left m q).trans hql
  obtain ⟨g,hg,hgp,hlg,hnew⟩ := update F b w hf W hC hH' (by positivity : 0 < 2^(i+1))
    hS hm hl hml (hlP.trans (Real.exp_le_exp.mpr hP)) hT hZ (hd.trans hZ) hc
    (fun i j k => (hbr i j k).trans hZ) hstate hsE' hgN
  exact ⟨g,_,hg,hgp,hml.trans hlg,hnext,hnew⟩

theorem close {R C H i D m : ℕ} {S : Finset ℕ} {B : ℝ} {Y : ℕ → ℝ} {X : Sym F}
    {u : Fin d → F.AssociatedGraded} {η : L →ₗ[ℚ] ℚ}
    (hC : MulRoom s C) (hH : 4 ≤ H) (hi : i ≤ Nat.log 2 H.sqrt)
    (hs : 1 ≤ s) (hsR : s ≤ R)
    (hD : 0 < D) (hDZ : D ≤ ⌈2*Real.exp B⌉₊)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp B)
    (hB : B ≤ Y 0) (hd : (d:ℝ) ≤ Y 0)
    (hbr : ∀ i j k, rationalLogHeight (b.repr ⁅b i,b j⁆ k) ≤ Y 0)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b w hf) w W.toSubmodule)
    (hheight : ∀ i j, rationalLogHeight ((F.associatedGradedBasis b w hf).repr (u i) j) ≤ B)
    (htop : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b w hf) w s x = x →
      F.gradedFrequency b w hf η x = 0)
    (hS : S ⊆ Ioc 0 (2^(i+1))) (hdens : 2^(i+1) ≤ D*S.card)
    (hx : ∀ a ∈ S, F.SymbolFactorizationIn b w hf (fun _ : Unit => (H:ℝ)/((2^(i+1):ℕ):ℝ))
      (dilHom F a X) B m W)
    (hg : ∀ t < R, Gate R C H (Y t) (Y (t+1))) :
    F.ControlledSymbolFactorization b w hf η (fun _ : Unit => (H:ℝ)) X (Y R) := by
  have hH' : 0 < H := by omega
  have iter (t : ℕ) (ht : t ≤ s) :
      ∃ (l : ℕ) (Z : Sym F), 0 < l ∧ (l:ℝ) ≤ Real.exp (Y t) ∧ m ∣ l ∧
        Good F b w hf W (t+1) Z ∧ State F b w hf W S H (2^(i+1)) X Z (Y t) l := by
    induction t with
    | zero =>
      refine ⟨m,X,hm,hm'.trans (Real.exp_le_exp.mpr hB),dvd_refl _,?_,
        start F b w hf W hH' (by positivity) hB hx⟩
      apply initial
      intro i' hi'
      have hw := F.adaptedBasis_weight_pos b w hf i'
      omega
    | succ t ih =>
      obtain ⟨l,Z,hl,hl',hml,hgood,hstate⟩ := ih (by omega)
      have hY := chain hg (Nat.zero_le t) (by omega)
      have hBY := hB.trans hY
      have hD' := hDZ.trans (Nat.ceil_mono
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBY) (by norm_num)))
      obtain ⟨l',Z',hp,hp',hll',hgood',hstate'⟩ :=
        step F b w hf W (C:=C) hC hH hi hs (Nat.succ_pos t) (ht.trans hsR) hD hD'
          hl hl' (hd.trans hY) (fun x y z => (hbr x y z).trans hY) hu
          (fun x y => (hheight x y).trans hBY) hS hdens hgood hstate (hg t (by omega))
      exact ⟨l',Z',hp,hp',hml.trans hll',hgood',hstate'⟩
  obtain ⟨l,Z,hl,hl',_,hgood,hstate⟩ := iter s le_rfl
  exact finish F b w hf W hH' hl hl' (chain hg hsR le_rfl) hu hW
    (fun x y => (hheight x y).trans (hB.trans (chain hg (Nat.zero_le _) le_rfl)))
    htop hstate hgood

/-- Type I for the native, unaltered test at the true ambient scale.
The integer exponent is chosen before H, the dimension, the model, and S. -/
theorem typeI_controlled (R A c₀ : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ), ∀ B : ℝ, s ≤ R →
    D.GeometryComplexityLE (envelope R A c₀ H) → B ≤ envelope R A c₀ H →
    GradeI T ω hω η H B →
    D.filtration.ControlledSymbolFactorization D.basis ω hω η
      (fun _ : Unit => (H:ℝ)) (T.symbol D.basis ω hω) (envelope R A t H) := by
  obtain ⟨C,_,hC⟩ := uniform_room R
  obtain ⟨u,hu,hsched⟩ := schedule R A c₀ C
  refine ⟨u R,?_⟩
  filter_upwards [hsched,eventually_ge_atTop (4:ℕ)] with H hstage hH
  intro V _ _ s d _ _ _ _ D T ω hω η B hsR hG hB hg
  let Y := fun t => envelope R A (u t) H
  have hY : envelope R A c₀ H = Y 0 := by unfold Y; rw [hu]
  rw [hY] at hG hB
  obtain ⟨i,S,m,W,v,hi,hs,hS,hc,hm,hm',hv,hW,hh,htop,⟨k,ψ,hk,hks,_⟩,hx⟩ := hg
  have hsub : S ⊆ Ioc 0 (2^(i+1)) := fun a ha =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (hs ha)).1,(hS a ha).2.le⟩
  have hd : 2^(i+1) ≤ ⌈2*Real.exp B⌉₊*S.card := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hc
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    exact le_trans (b:=(2*Real.exp B)*(S.card:ℝ)) (by rw [pow_succ]; linarith)
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  apply close D.filtration D.basis ω hω W (Y:=Y) (C:=C) (hC s hsR) hH hi
    (hk.trans hks) hsR (Nat.ceil_pos.mpr (by positivity)) le_rfl hm hm' hB hG.1
    hG.2.2.1 hv hW hh htop hsub hd _ hstage
  intro a ha
  have h := hx a ha
  rw [dil_scalar,Niltest.scalarAffinePullback_symbol] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end ReciprocalSums.LocalEstimates.Single
end
