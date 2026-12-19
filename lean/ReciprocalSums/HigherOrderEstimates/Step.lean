import ReciprocalSums.HigherOrderEstimates.End

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.Analysis.Factorization ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


theorem rows_mono {B Z : ℝ} {r : ℕ}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ}
    (hr : Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height B (Fintype.card ι)))
    (hb : B ≤ Z) :
    Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height Z (Fintype.card ι)) := by
  have hh : height B (Fintype.card ι) ≤ height Z (Fintype.card ι) := by
    unfold height
    have hm : (0:ℝ) ≤ max B (Fintype.card ι:ℝ) :=
      (Nat.cast_nonneg _).trans (le_max_right _ _)
    gcongr
  refine ⟨hr.1,?_,hr.2.2⟩
  intro t i
  obtain ⟨z,hz,hz'⟩ := hr.2.1 t i
  exact ⟨z,hz,hz'.trans hh⟩

theorem span_le_price {B Z : ℝ} {r n d l : ℕ} (hB : B ≤ Z) :
    spanCost B n r ≤ (price Z n d r l + 2)^36 := by
  have hn : 0 ≤ max B (n:ℝ) := (Nat.cast_nonneg _).trans (le_max_right _ _)
  have h1 : sliceCost B n ≤ sliceCost Z n := by
    unfold sliceCost
    gcongr
  have h2 : ((r*2:ℕ):ℝ) ≤ ((r*2+d:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have h3 : max (sliceCost B n) ((r*2:ℕ):ℝ) ≤ price Z n d r l :=
    max_le (h1.trans (le_max_left _ _)) (h2.trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have h4 : 0 ≤ max (sliceCost B n) ((r*2:ℕ):ℝ) :=
    (Nat.cast_nonneg _).trans (le_max_right _ _)
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ max (sliceCost B n) ((r*2:ℕ):ℝ) + 2)
    (add_le_add h3 (le_refl (2:ℝ))) 7).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ price Z n d r l + 2) (by decide : 7 ≤ 36))

/-- One complete step, with the only scalar side conditions being the return
window, prices of two linear corrections, and the universal BCH cost. No loss
or change of S, W, or rows is allowed between transitions. -/
theorem step {H j k r m C : ℕ} {B Z T J : ℝ} {S : Pairs}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {X₀ X : Sym D.filtration}
    (hC : MulRoom s C) (hH : 0 < H) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 0 < m)
    (hB : B ≤ Z) (hZ : Z ≤ T) (hT : T ≤ J) (ha : (Z+2)^5 ≤ T)
    (hcst : nextCost C T ≤ J)
    (hd : (d:ℝ) ≤ Z) (hn : (Fintype.card ι:ℝ) ≤ Z)
    (hbas : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (hbr : ∀ i j k, rationalLogHeight (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ≤ Z)
    (hbc : ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ Z)
    (hrows : Rows ((pairF D).associatedGradedBasis c ν hc) W.toSubmodule χ
      (height B (Fintype.card ι)))
    (hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j))
    (hdens : ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ))
    (hX : Good D.filtration D.basis w hf (pull D W) k X)
    (hfac : Carry w hf c ν hc S W H j X₀ X Z m) :
    let n := Fintype.card ι
    let U := budget m n Z (height Z n)
    let Q := rate k ⌈Real.exp B⌉₊
    U/(2:ℝ)^j < 1 → Q ≤ H/2^j → (Q:ℝ)*(U/(2:ℝ)^(j*k)) ≤ 1 →
    (∀ q : ℕ, 0 < q → q ≤ Q^(r*2) →
      let P := price Z n d r (q*m)
      let M := (Q:ℝ)^(r*2+1)*(2^k*U)
      (P+2)^36 ≤ T ∧ Real.exp ((P+2)^18)*(M/((q*m:ℕ):ℝ)) ≤ Real.exp T) →
    spanCost B n r ≤ J ∧
      ∃ (m' : ℕ) (X' : Sym D.filtration), 0 < m' ∧ (m':ℝ) ≤ Real.exp J ∧ m ∣ m' ∧
        Good D.filtration D.basis w hf (pull D W) (k+1) X' ∧
        Carry w hf c ν hc S W H j X₀ X' J m' := by
  intro n U Q hsmall hN ht hpay
  have hrow := rows_mono c ν hc hrows hB
  have hbas' := fun i j => (hbas i j).trans hB
  obtain ⟨q,hq,hq',hnear⟩ :=
    corrected_common w hf c ν hc hs hk hm (by unfold height; positivity : 0 ≤ height Z n) hrow hsmall hS hdens hX
      hfac.2 hN ht
  obtain ⟨hP,hE⟩ := hpay q hq hq'
  let M := (Q:ℝ)^(r*2+1)*(2^k*U)
  have hM : 0 ≤ M := by unfold M U budget height; positivity
  obtain ⟨l,E,R,hl,hlp,hql,_,_,hsE,hgR,hgood⟩ :=
    repair w hf c ν hc (H := (H:ℝ)) (l := q*m) (k := k) hs (by positivity)
      (Nat.mul_pos hq hm) hM hbas' hrow X hX hnear
  have hsE' := D.filtration.symbolSlowBound_mono D.basis w hf (fun _ => 1)
    (fun _ : Unit => (H:ℝ)) (fun _ => by positivity) hE E hsE
  have hml : m ∣ l := (dvd_mul_left m q).trans hql
  have haxis : (max Z (Fintype.card ι:ℝ) + 2)^5 ≤ T := by rw [max_eq_left hn]; exact ha
  obtain ⟨m',hm',hmJ,hlm,hnext⟩ := carry_update w hf c ν hc hC hH hS hm hl hml
    (hlp.trans (Real.exp_le_exp.mpr hP)) hZ (hd.trans hZ) (hn.trans hZ) hbas' haxis
    (fun i j k => (hbr i j k).trans hZ) (fun i j k => (hbc i j k).trans hZ) hfac hsE' hgR
  exact ⟨(span_le_price (n := n) (r := r) (d := d) (l := q*m) hB).trans (hP.trans hT),m',_,hm',
    hmJ.trans (Real.exp_le_exp.mpr hcst),hml.trans hlm,hgood,
    carry_mono w hf c ν hc hH hcst hnext⟩

end ReciprocalSums.Diophantine.High
