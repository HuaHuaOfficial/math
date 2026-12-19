import ReciprocalSums.HigherOrderEstimates.Lift

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4800


def logBound (C : ℕ) (p : ℝ) := (p + (C:ℝ))^C

def MulRoom (s C : ℕ) : Prop :=
  ∀ {ι L : Type} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i})),
    ∀ p : ℝ, 1 ≤ p → (Fintype.card ι:ℝ) ≤ p →
    (∀ i j k, rationalLogHeight (b.repr ⁅b i,b j⁆ k) ≤ p) →
    ∀ l : ℕ, 0 < l → (l:ℝ) ≤ Real.exp p →
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp (logBound C p) ∧ l ∣ m ∧
      (∀ A B : Sym F, F.SymbolRationalGrid b w hf (fun _ => 1) l A →
        F.SymbolRationalGrid b w hf (fun _ => 1) l B →
        F.SymbolRationalGrid b w hf (fun _ => 1) m (A*B)) ∧
      (∀ T : Unit → ℝ, (∀ i, 0 < T i) →
        ∀ A B : Sym F, F.SymbolSlowBound b w hf (fun _ => 1) T (Real.exp p) A →
          F.SymbolSlowBound b w hf (fun _ => 1) T (Real.exp p) B →
          F.SymbolSlowBound b w hf (fun _ => 1) T (Real.exp (logBound C p)) (A*B))

/-- The product exponent is chosen once per nilpotency step, before any
choice of H, rational lattice, test, shell, or basis. -/
theorem mul_room (s : ℕ) : ∃ C, 2 ≤ C ∧ MulRoom s C := by
  obtain ⟨C,hC,hR⟩ := exists_symbol_rational_product_bound s 2
  obtain ⟨D,hD,hS⟩ := exists_symbol_slow_product_bound s 1 2
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro ι L _ _ _ F b w hf p hp hcard hbr l hl hlp
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let H := ⌊Real.exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp hp0)
  have hHp : (H:ℝ) ≤ Real.exp p := Nat.floor_le (Real.exp_pos _).le
  have hbr' : ∀ i j k, RationalHeightLE (b.repr ⁅b i,b j⁆ k) H := by
    intro i j k
    obtain ⟨hx,hy⟩ := (rationalLogHeight_le_iff _ _).mp (hbr i j k)
    exact ⟨Nat.le_floor hx,Nat.le_floor hy⟩
  have hunit : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨m,hm,hmp,hlm,hgrid⟩ := hR F b w hf (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one)
    H p hH hp0 hcard hunit hHp hbr' l hl hlp
  refine ⟨m,hm,hmp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono hp0 (by omega : 1 ≤ C) (le_max_left C D))),hlm,?_,?_⟩
  · intro A B hA hB
    simpa only [List.prod_cons,List.prod_nil,mul_one] using hgrid [A,B] (by simp) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> assumption)
  · intro T hT A B hA hB
    have hslow := hS F b w hf (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one)
      H p hH hp0 hcard hunit hHp hbr' T hT [A,B] (by simp) (by
        intro x hx
        apply F.symbolSlowBound_mono b w hf (fun _ => 1) T hT
          (Real.exp_le_exp.mpr (by rw [pow_one]; linarith : p ≤ (p+2)^1))
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> assumption)
    simp only [List.prod_cons,List.prod_nil,mul_one] at hslow
    exact F.symbolSlowBound_mono b w hf (fun _ => 1) T hT
      (Real.exp_le_exp.mpr (shifted_power_self_mono hp0 (by omega : 1 ≤ D)
        (le_max_right C D))) _ hslow
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


/-- The moving state keeps a factorization of the original X₀ and simultaneous
paired factorizations of the residual X. A single denominator m works everywhere. -/
def Carry (S : Pairs) (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
    (H j : ℕ) (X₀ X : Sym D.filtration) (B : ℝ) (m : ℕ) : Prop :=
  (∃ E R : Sym D.filtration, E * X * R = X₀ ∧
     D.filtration.SymbolSlowBound D.basis w hf (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp B) E ∧
     D.filtration.SymbolRationalGrid D.basis w hf (fun _ => 1) m R) ∧
  ∀ z ∈ S, (pairF D).SymbolFactorizationIn c ν hc (fun _ : Unit => (2:ℝ)^j)
    (paired w hf z X) B m W

def nextCost (C : ℕ) (p : ℝ) := 2 * logBound C (p + liftCost p + 2)

/-- Two simultaneous BCH products per side suffice. In particular there is
no multiplication of denominators indexed by the cardinality of S. -/
theorem carry_update {C : ℕ} (hC : MulRoom s C)
    {m l H j : ℕ} {S : Pairs} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {B p : ℝ} {X₀ X E R : Sym D.filtration}
    (hH : 0 < H) (hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j))
    (hm : 0 < m) (hl : 0 < l) (hml : m ∣ l) (hlp : (l:ℝ) ≤ Real.exp p)
    (hBp : B ≤ p) (hd : (d:ℝ) ≤ p) (hn : (Fintype.card ι:ℝ) ≤ p)
    (hbas : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (ha : (max B (Fintype.card ι:ℝ) + 2)^5 ≤ p)
    (hbr : ∀ i j k, rationalLogHeight (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ≤ p)
    (hbc : ∀ i j k, rationalLogHeight (c.repr ⁅c i,c j⁆ k) ≤ p)
    (hOld : Carry w hf c ν hc S W H j X₀ X B m)
    (hE : D.filtration.SymbolSlowBound D.basis w hf (fun _ => 1)
      (fun _ => (H:ℝ)) (Real.exp p) E)
    (hR : D.filtration.SymbolRationalGrid D.basis w hf (fun _ => 1) l R) :
    ∃ m' : ℕ, 0 < m' ∧ (m':ℝ) ≤ Real.exp (nextCost C p) ∧ l ∣ m' ∧
      Carry w hf c ν hc S W H j X₀ (E⁻¹*X*R⁻¹) (nextCost C p) m' := by
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hd
  have hlift : 0 ≤ liftCost p := by unfold liftCost; positivity
  let u := p + liftCost p + 2
  have hpu : p ≤ u := by unfold u; linarith
  have hlu : liftCost p ≤ u := by unfold u; linarith
  have hu : 1 ≤ u := by unfold u; linarith
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hfin : Real.exp (logBound C u) ≤ Real.exp (nextCost C p) := by
    apply Real.exp_le_exp.mpr
    change logBound C u ≤ 2 * logBound C u
    have hd0 : 0 ≤ logBound C u := by unfold logBound; positivity
    linarith
  obtain ⟨a,hapos,haexp,hla,hGrid,hSlow⟩ := paired_bounds w hf c ν hc hbas ha hd hn hl hlp
  have hau := haexp.trans (Real.exp_le_exp.mpr hlu)
  obtain ⟨g,hg,hge,hag,hggrid,hgslow⟩ := hC D.filtration D.basis w hf u hu
    (by rw [Fintype.card_fin]; exact hd.trans hpu)
    (fun i j k => (hbr i j k).trans hpu) a hapos hau
  obtain ⟨e,he,hee,hae,hegrid,heslow⟩ := hC (pairF D) c ν hc u hu (hn.trans hpu)
    (fun i j k => (hbc i j k).trans hpu) a hapos hau
  have hbase := Real.exp_le_exp.mpr (hBp.trans hpu)
  refine ⟨g*e,Nat.mul_pos hg he,?_,hla.trans (hag.trans (dvd_mul_right _ e)),?_,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul hge hee (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← two_mul]
    exact le_rfl
  · obtain ⟨A,B',hAB,hA,hB'⟩ := hOld.1
    refine ⟨A*E,R*B',?_,?_,?_⟩
    · rw [← hAB]
      group
    · have ht : ∀ _ : Unit, (0:ℝ) < H := fun _ => by positivity
      apply D.filtration.symbolSlowBound_mono D.basis w hf (fun _ => 1) _ ht hfin
      exact hgslow _ ht A E
        (D.filtration.symbolSlowBound_mono D.basis w hf (fun _ => 1) _ ht hbase _ hA)
        (D.filtration.symbolSlowBound_mono D.basis w hf (fun _ => 1) _ ht
          (Real.exp_le_exp.mpr hpu) _ hE)
    · apply D.filtration.symbolRationalGrid_mono D.basis w hf (fun _ => 1) hg (dvd_mul_right _ e)
      exact hggrid R B'
        (D.filtration.symbolRationalGrid_mono D.basis w hf (fun _ => 1) hl hla R hR)
        (D.filtration.symbolRationalGrid_mono D.basis w hf (fun _ => 1) hm (hml.trans hla) B' hB')
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (hS hz)
    obtain ⟨a1,b1⟩ := mem_Ioc.mp h1
    obtain ⟨a2,b2⟩ := mem_Ioc.mp h2
    obtain ⟨A,P,B',hAB,hA,hB',hP⟩ := hOld.2 z hz
    refine ⟨(paired w hf z E)⁻¹*A,P,B'*(paired w hf z R)⁻¹,?_,?_,?_,hP⟩
    · rw [map_mul,map_mul,map_inv,map_inv,←hAB]
      simp only [mul_assoc]
    · have ht : ∀ _ : Unit, (0:ℝ) < 2^j := fun _ => by positivity
      apply (pairF D).symbolSlowBound_mono c ν hc (fun _ => 1) _ ht hfin
      apply heslow _ ht
      · rw [(pairF D).symbolSlowBound_inv_iff]
        exact (pairF D).symbolSlowBound_mono c ν hc (fun _ => 1) _ ht
          (Real.exp_le_exp.mpr hlu) _ (hSlow H j z hH a1 b1 a2 b2 E hE)
      · exact (pairF D).symbolSlowBound_mono c ν hc (fun _ => 1) _ ht hbase _ hA
    · apply (pairF D).symbolRationalGrid_mono c ν hc (fun _ => 1) he (dvd_mul_left _ g)
      exact hegrid B' _
        ((pairF D).symbolRationalGrid_mono c ν hc (fun _ => 1) hm (hml.trans hla) B' hB')
        ((pairF D).symbolRationalGrid_inv c ν hc (fun _ => 1) a (hGrid z R hR))

end ReciprocalSums.Diophantine.High
