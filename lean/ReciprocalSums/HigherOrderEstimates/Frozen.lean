import ReciprocalSums.HigherOrderEstimates.Orbit
import ReciprocalSums.Analysis.VerticalCharacters.Frozen

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 4800


/-- One common period and a family over the entire [0,1]. No partition,
integer-time rounding, or dependence of the period on the frozen time. -/
def Frozen (s H : ℕ) (B : ℝ) (f : (Unit → ℤ) → ℂ) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (u : ZMod q → Set.Icc (0:ℝ) 1 → (Unit → ℤ) → ℂ),
    (q:ℝ) ≤ Real.exp B ∧ (∀ a x, ReciprocalSums.Analysis.VerticalCharacters.Realized s B (u a x)) ∧
    ∀ n ∈ Finset.Ioc 0 H, ∀ x : Set.Icc (0:ℝ) 1,
      ‖f (fun _ => (n:ℤ)) - u (n:ZMod q) x (fun _ => (n:ℤ))‖ ≤
        Real.exp B * |(n:ℝ)/H - (x:ℝ)|

theorem realized_mono {s : ℕ} {f : (Unit → ℤ) → ℂ} {p B : ℝ}
    (hf : Realized s p f) (hp : p ≤ B) : Realized s B f := by
  obtain ⟨L,l,a,t,g,c,h,d,D,T,hn,hc,he⟩ := hf
  exact ⟨L,l,a,t,g,c,h,d,D,T,hn,hc.mono hp,he⟩

theorem Frozen.mono {s H : ℕ} {p B : ℝ} {f : (Unit → ℤ) → ℂ}
    (hf : Frozen s H p f) (hp : p ≤ B) : Frozen s H B f := by
  obtain ⟨q,hq,u,hm,hr,h⟩ := hf
  exact ⟨q,hq,u,hm.trans (Real.exp_le_exp.mpr hp),fun a x => realized_mono (hr a x) hp,
    fun n hn x => (h n hn x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp) (abs_nonneg _))⟩

theorem residue_dvd (q : ℕ) [NeZero q] (n : ℕ) :
    (q:ℤ) ∣ (n:ℤ) - ((n:ZMod q).val:ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]

theorem ratio_distance {n H : ℕ} (hH : 0 < (H:ℝ)) (t : ℝ) :
    |((n:ℤ):ℝ) - (H:ℝ)*t| ≤ (H:ℝ) * |(n:ℝ)/H-t| := by
  rw [Int.cast_natCast]
  have h : (n:ℝ) - (H:ℝ)*t = (H:ℝ) * ((n:ℝ)/H-t) := by
    field_simp
  rw [h,abs_mul,abs_of_pos hH]

/-- Every frozen orbit descends in step, with no use of a cancellation
hypothesis. Only original verticality and the exact G0091 model are used. -/
theorem middle_drop (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L (s+1) d} (T : Test D)
      {η : L →ₗ[ℚ] ℚ} {H p : ℝ} (R : NativePolynomialOrbitFactors D (orig T) η (fun _ => H) p),
      Vert T η → (∀ x, ‖T.observable x‖ ≤ 1) → 0 ≤ p → T.ComplexityLE p →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p → ∀ a r : D.RealGroup,
      (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp p) →
      (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
      Realized s ((p+C)^C)
        (fun x => T.observable (QuotientGroup.mk (R.frozenMiddleValue a r x))) := by
  obtain ⟨a,_,hmodel⟩ := exists_native_frozen_middle_realization.{0,0} (s+1)
  let b := Classical.choose (exists_topInvariant_niltest_budget.{0,0} s)
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + Polynomial.C a)^a + 4
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget (((Y+3)^11 + Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T η H p R hv hcap hp hc m hm hmb l r hl hr
  let S := D.filtration.gradedRefiltrationSubalgebra R.subalgebra
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let : TopologicalSpace (ℝ ⊗[ℚ] S) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] S) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] S) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] S) := realification_moduleTopology_t2 (Module.finBasis ℚ S)
  obtain ⟨M⟩ := hmodel D R hp hc.1 m hm hmb l r hl hr
  apply realized_mono (frozen_drop R M T hv hcap hp (by positivity) hc)
  simpa [X,Y,b,quotientCost,Polynomial.eval₂_pow] using hcost p hp


/-- Freeze the original ordered product at every real time, with one true
period for the right factor. Neither the middle orbit nor its input is
translated or shortened. -/
theorem freeze_outer (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L (s+1) d} (T : Test D)
      {η : L →ₗ[ℚ] ℚ} {H : ℕ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D (orig T) η (fun _ => (H:ℝ)) p),
      Vert T η → (∀ x, ‖T.observable x‖ ≤ 1) → 1 ≤ p → T.ComplexityLE p →
      0 < (H:ℝ) → Outer R → Frozen s H ((p+C)^C) T.eval := by
  obtain ⟨a,_,hperiod⟩ := exists_native_rational_period.{0,0} (s+1)
  obtain ⟨b,_,hdrop⟩ := middle_drop s
  obtain ⟨c,_,hfreeze⟩ := Niltest.exists_slow_factor_freezing.{0,0} (s+1) 1
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a)^a + (X + Polynomial.C b)^b + (X + Polynomial.C c)^c)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T η H p R hv hcap hp hc hH houter
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hs : (p+a)^a + (p+b)^b + (p+c)^c ≤ (p+C)^C := by
    simpa [X,Polynomial.eval₂_pow] using hcost p hp0
  have hpr : (p+a)^a ≤ (p+C)^C := by
    linarith [show 0 ≤ (p+b)^b by positivity, show 0 ≤ (p+c)^c by positivity]
  have hmd : (p+b)^b ≤ (p+C)^C := by
    linarith [show 0 ≤ (p+a)^a by positivity, show 0 ≤ (p+c)^c by positivity]
  have hfr : (p+c)^c ≤ (p+C)^C := by
    linarith [show 0 ≤ (p+a)^a by positivity, show 0 ≤ (p+b)^b by positivity]
  have hcard : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨m,hm,hmb,hgrid,hslow,hvalue⟩ := houter
  let w := fun _ : Unit => 1
  let A := fun _ : Unit => (H:ℝ)
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  have hA : ∀ i, 0 < A i := fun _ => hH
  obtain ⟨q,hq,hqb,hmod⟩ := hperiod D w hw p hp0 hc.1 hcard m hm hmb
  letI : NeZero q := ⟨hq.ne'⟩
  let z := fun t : Set.Icc (0:ℝ) 1 => fun _ : Unit => (H:ℝ)*(t:ℝ)
  have hz (t : Set.Icc (0:ℝ) 1) : ∀ i, |z t i| ≤ (H:ℝ) := by
    intro i
    dsimp [z]
    rw [abs_of_nonneg (mul_nonneg hH.le t.2.1)]
    exact mul_le_of_le_one_right hH.le t.2.2
  let l := fun t => D.filtration.adaptedPolynomialRealValueHom w (z t) R.slow
  let y := fun j : ZMod q => fun _ : Unit => (j.val:ℤ)
  let r := fun j => R.rationalValue (y j)
  let u := fun j t x => T.observable (QuotientGroup.mk (R.frozenMiddleValue (l t) (r j) x))
  refine ⟨q, inferInstance, u, hqb.trans (Real.exp_le_exp.mpr hpr), ?_, ?_⟩
  · intro j t
    exact realized_mono (hdrop T R hv hcap hp0 hc m hm hmb (l t) (r j)
      (hvalue (z t) (hz t))
      (D.filtration.polynomialRationalGrid_value D.basis w m R.rational hgrid (y j))) hmd
  · intro n hn t
    let x := fun _ : Unit => (n:ℤ)
    have hx : ∀ i, |(x i:ℝ)| ≤ (H:ℝ) := by
      intro i
      dsimp [x]
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n)]
      exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have hR := (hmod R.rational hgrid x (y (n:ZMod q)) (fun _ => residue_dvd q n)).1
    have he := D.filtration.polynomialSlowBound_mono D.basis w A hA
      (show Real.exp p ≤ Real.exp ((p+2)^1) by rw [pow_one]; exact Real.exp_le_exp.mpr (by linarith))
      R.slow hslow
    have h := hfreeze D w hw p hp0 hcard T hc R.slow R.middle R.rational
      R.latticeConstant R.latticeConstant_mem R.product A hA he x (z t) (r (n:ZMod q))
      |(n:ℝ)/H - (t:ℝ)| (abs_nonneg _) hx (hz t)
      (fun _ => ratio_distance (n := n) hH (t:ℝ)) hR
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hfr) (abs_nonneg _))

/-- Freeze directly from the actual single controlled symbol. All constants
precede dimension, model and length. -/
theorem controlled_frozen (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L (s+1) d} (T : Test D) (w : Fin d → ℕ)
      (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (η : L →ₗ[ℚ] ℚ) {H : ℕ} {p : ℝ}, Vert T η → (∀ x, ‖T.observable x‖ ≤ 1) →
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
      D.filtration.ControlledSymbolFactorization D.basis w hf η
        (fun _ : Unit => (H:ℝ)) (T.symbol D.basis w hf) p → Frozen s H ((p+C)^C) T.eval := by
  obtain ⟨a,ha,horbit⟩ := orbit_factors (s+1)
  obtain ⟨b,_,hfreeze⟩ := freeze_outer s
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget (Y + (Y + Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T w hf η H p hv hcap hp hc hH hsym
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have ha' : p ≤ (p+a)^a := (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans
    (le_self_pow₀ (by linarith) (by omega))
  have hs : (p+a)^a + ((p+a)^a+b)^b ≤ (p+C)^C := by
    simpa [Y,Polynomial.eval₂_pow] using hcost p hp0
  have hpa : (p+a)^a ≤ (p+C)^C :=
    (le_add_of_nonneg_right (by positivity)).trans hs
  have hpb : ((p+a)^a+b)^b ≤ (p+C)^C :=
    (le_add_of_nonneg_left (by positivity)).trans hs
  obtain ⟨R,hout⟩ := horbit T w hf η hp hc.1 ((Real.exp_le_exp.mpr hpa).trans hH) hsym
  exact (hfreeze T R hv hcap (hp.trans ha') (hc.mono ha') ((Real.exp_pos _).trans_le hH) hout).mono hpb

end ReciprocalSums.Diophantine.High
end
