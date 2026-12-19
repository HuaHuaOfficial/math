import ReciprocalSums.HigherOrderEstimates.Pair
import Conjectures.Erdos.ProgressionsPort.G0082

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


section Original
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem pairX_eq (T : Test D) (z : ℕ × ℕ) :
    pairX T c ν hc z = paired w hf z (T.symbol D.basis w hf) := by
  let b := (pairF D).associatedGradedBasis c ν hc
  have he (i : ι) (x : ℝ ⊗[ℚ] (pairF D).AssociatedGraded) :
      (b.baseChange ℝ).repr x i = realifyFunctional (b.coord i) x := by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      rw [Basis.baseChange_repr_tmul,realifyFunctional_tmul]
      simp [Basis.coord_apply, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  apply NilpotentLieBCHGroup.ext
  rw [← ReciprocalSums.Analysis.Factorization.sum_grades (b.baseChange ℝ) ν (pairX T c ν hc z).coord,
      ← ReciprocalSums.Analysis.Factorization.sum_grades (b.baseChange ℝ) ν (paired w hf z (T.symbol D.basis w hf)).coord]
  apply sum_congr rfl
  intro k _
  unfold b
  rw [← ReciprocalSums.Analysis.Factorization.grade_eq, ← ReciprocalSums.Analysis.Factorization.grade_eq]
  apply (b.baseChange ℝ).repr.injective
  ext i
  rw [he,he,hdil,paired_row w hf,amplitude_eq_slice w hf,amplitude_eq_slice w hf]
  simp [singleAmp,atGrade,Finsupp.weight_single]

end Original

def fromAxis (D : RationalFilteredNilmanifold L s d) (t : Fin 2) (a : ℕ) :
    Sym D.filtration →* Sym (pairF D) :=
  (D.filtration.realFilteredSymbolGroupMap (pairF D)
    (liePiSingle (M := fun _ : Fin 2 => L) t) (axis_filtered D t) (fun _ : Unit => 1)).comp
    (D.filtration.realPolynomialSymbolDilationHom (fun _ : Unit => 1) (a:ℚ))

theorem paired_axes (z : ℕ × ℕ) (X : Sym D.filtration) :
    (paired w hf z X).coord = (fromAxis D 0 z.1 X).coord + (fromAxis D 1 z.2 X).coord :=
  paired_coord w hf z X

/-- The denominator of a dilated axis is independent of its integer dilation.
The slow norm is measured at the true shell, using a*2^j ≤ H. -/
theorem axis_bounds (t : Fin 2) {B p : ℝ}
    (hb : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (ha : (max B (Fintype.card ι:ℝ) + 2)^5 ≤ p)
    (hd : (d:ℝ) ≤ p) (hn : (Fintype.card ι:ℝ) ≤ p)
    {l : ℕ} (hl : 0 < l) (hlp : (l:ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp ((p+2)^4) ∧ l ∣ m ∧
      (∀ a : ℕ, ∀ R : Sym D.filtration, D.filtration.SymbolRationalGrid D.basis w hf
        (fun _ => 1) l R → (pairF D).SymbolRationalGrid c ν hc (fun _ => 1) m
          (fromAxis D t a R)) ∧
      (∀ H j a : ℕ, 0 < H → 0 < a → a ≤ H/2^j →
        ∀ E : Sym D.filtration, D.filtration.SymbolSlowBound D.basis w hf
          (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp p) E →
        (pairF D).SymbolSlowBound c ν hc (fun _ => 1) (fun _ => (2:ℝ)^j)
          (Real.exp ((p+2)^3) * Real.exp p) (fromAxis D t a E)) := by
  let : Fintype (SymbolBasisIndex (fun _ : Unit => 1) w) :=
    Fintype.ofEquiv (Fin d) (associatedGradedIndexEquiv w).symm
  let : Fintype (SymbolBasisIndex (fun _ : Unit => 1) ν) :=
    Fintype.ofEquiv ι (associatedGradedIndexEquiv ν).symm
  have hsrc : (Fintype.card (SymbolBasisIndex (fun _ : Unit => 1) w):ℝ) ≤ p := by
    rwa [Fintype.card_congr (associatedGradedIndexEquiv w),Fintype.card_fin]
  have htgt : (Fintype.card (SymbolBasisIndex (fun _ : Unit => 1) ν):ℝ) ≤ p := by
    rwa [Fintype.card_congr (associatedGradedIndexEquiv ν)]
  let h := ⌊Real.exp p⌋₊
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hd
  have hh : 1 ≤ h := Nat.le_floor (by simpa using Real.one_le_exp hp)
  have he : (h:ℝ) ≤ Real.exp p := Nat.floor_le (Real.exp_pos _).le
  let f := liePiSingle (M := fun _ : Fin 2 => L) t
  have hx : ∀ i j, RationalHeightLE (c.repr (f (D.basis j)) i) h := by
    intro i j
    obtain ⟨hx,hy⟩ := (rationalLogHeight_le_iff _ _).mp ((axis_height c hb t j i).trans ha)
    exact ⟨Nat.le_floor hx,Nat.le_floor hy⟩
  obtain ⟨m,hm,hmp,hlm,hgrid⟩ := D.filtration.exists_realFilteredSymbolGroupMap_grid
    (pairF D) D.basis w hf c ν hc f (axis_filtered D t) (fun _ : Unit => 1)
    hh hx hp hsrc htgt he l hl hlp
  refine ⟨m,hm,hmp,hlm,?_,?_⟩
  · intro a R hR
    apply hgrid
    simpa using D.filtration.symbolRationalGrid_dilation_ratio D.basis w hf
      (fun _ : Unit => 1) l 1 (a:ℤ) (by decide) R hR
  · intro H j a hH hpos hsmall E hE
    apply D.filtration.realFilteredSymbolGroupMap_slow_exp (pairF D) D.basis w hf c ν hc f
      (axis_filtered D t) (fun _ : Unit => 1) hh hx hp hsrc he (fun _ => (2:ℝ)^j)
      (fun _ => by positivity) (Real.exp_pos p).le
    have hphys : ∀ _ : Unit, Real.exp (-(0:ℝ)) * (|((a:ℚ):ℝ)| * (2:ℝ)^j) ≤ H := by
      intro _
      simp only [neg_zero,Real.exp_zero,one_mul,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mp hsmall
    simpa only [mul_zero,add_zero] using D.filtration.symbolSlowBound_dilation_physical
      D.basis w hf (fun _ : Unit => (H:ℝ)) (fun _ => (2:ℝ)^j)
      (fun _ => by positivity) (fun _ => by positivity) p 0 le_rfl (a:ℚ)
      (by positivity) hphys E hE

def liftCost (p : ℝ) := 2*(p+2)^4 + (1+((p+2)^3+p))

theorem paired_bounds {B p : ℝ}
    (hb : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (ha : (max B (Fintype.card ι:ℝ) + 2)^5 ≤ p)
    (hd : (d:ℝ) ≤ p) (hn : (Fintype.card ι:ℝ) ≤ p)
    {l : ℕ} (hl : 0 < l) (hlp : (l:ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp (liftCost p) ∧ l ∣ m ∧
      (∀ z : ℕ × ℕ, ∀ R : Sym D.filtration, D.filtration.SymbolRationalGrid D.basis w hf
        (fun _ => 1) l R → (pairF D).SymbolRationalGrid c ν hc (fun _ => 1) m
          (paired w hf z R)) ∧
      (∀ H j : ℕ, ∀ z : ℕ × ℕ, 0 < H → 0 < z.1 → z.1 ≤ H/2^j → 0 < z.2 → z.2 ≤ H/2^j →
        ∀ E : Sym D.filtration, D.filtration.SymbolSlowBound D.basis w hf
          (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp p) E →
        (pairF D).SymbolSlowBound c ν hc (fun _ => 1) (fun _ => (2:ℝ)^j)
          (Real.exp (liftCost p)) (paired w hf z E)) := by
  obtain ⟨m,hm,hmp,hlm,hmgrid,hmslow⟩ := axis_bounds w hf c ν hc 0 hb ha hd hn hl hlp
  obtain ⟨n,hn',hnp,_,hngrid,hnslow⟩ := axis_bounds w hf c ν hc 1 hb ha hd hn hl hlp
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hd
  refine ⟨m*n, Nat.mul_pos hm hn', ?_,dvd_mul_of_dvd_left hlm n,?_,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul hmp hnp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, ← two_mul]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  · intro z R hR
    obtain ⟨x,hx⟩ := (pairF D).symbolRationalGrid_mono c ν hc (fun _ : Unit => 1)
      hm (dvd_mul_right _ n) _ (hmgrid z.1 R hR)
    obtain ⟨y,hy⟩ := (pairF D).symbolRationalGrid_mono c ν hc (fun _ : Unit => 1)
      hn' (dvd_mul_left _ m) _ (hngrid z.2 R hR)
    refine ⟨fun i => x i + y i, ?_⟩
    funext i
    have hx' := congrFun hx i
    have hy' := congrFun hy i
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_add] at hx' hy' ⊢
    rw [paired_axes w hf,map_add,Finsupp.add_apply,mul_add,hx',hy']
  · intro H j z hH h1 h1' h2 h2' E hE i
    have hA := hmslow H j z.1 hH h1 h1' E hE i
    have hB := hnslow H j z.2 hH h2 h2' E hE i
    rw [paired_axes w hf,map_add,Finsupp.add_apply]
    apply (abs_add_le _ _).trans
    apply (add_le_add hA hB).trans
    rw [← add_div, ← two_mul, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => by positivity) _).le
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    apply (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))

end ReciprocalSums.Diophantine.High
