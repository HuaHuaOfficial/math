import DotsCTBlocks

/-!
# Simultaneous tests by finite signed rows

The functions g are ordinary finite rows, a their signed differences.
No element of a completed group algebra is required as an input.
All heights, rows and choices of units may change for the next precision.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries Switch
open scoped Classical

section Finite
variable {O : Type} [CommRing O]
    {g a : ℕ → ℕ → PowerSeries O} {N n : ℕ}

def row (n : ℕ) (v : ℕ → PowerSeries O) : Sheet O :=
  ∑ i ∈ Finset.range (2^n), C (v i)*(1+X)^i

def children (g a : ℕ → ℕ → PowerSeries O) (N : ℕ) : Prop :=
  ∀ n<N, ∀ i<2^n, g (n+1) i + g (n+1) (i+2^n) = g n i ∧
    g (n+1) i - g (n+1) (i+2^n) = a n i

private theorem row_step (n : ℕ) (v : ℕ → PowerSeries O) :
    row (n+1) v = row n v + (1+X)^(2^n)*row n (fun i => v (i+2^n)) := by
  simp only [row,pow_succ 2 n,mul_two,Finset.sum_range_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm (2^n) i,pow_add]
  ring

private theorem children.step (h : children g a N) (hn : n<N) :
    let T := row n (fun i => g (n+1) (i+2^n))
    row (n+1) (g (n+1)) = row n (g n)+(test X n-2)*T ∧
    row (n+1) (g (n+1)) = row n (a n)+test X n*T := by
  intro T
  have hpos : row n (g n) = row n (g (n+1)) + T := by
    unfold T
    rw [row,row,row,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [←(h n hn i (Finset.mem_range.mp hi)).1,map_add,add_mul]
  have hneg : row n (a n) = row n (g (n+1)) - T := by
    unfold T
    rw [row,row,row,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [←(h n hn i (Finset.mem_range.mp hi)).2,map_sub,sub_mul]
  rw [row_step,hpos,hneg,test]
  change row n (g (n+1)) + (1+X)^(2^n)*T = _ ∧
    row n (g (n+1)) + (1+X)^(2^n)*T = _
  constructor <;> ring

theorem children.base (h : children g a N) : constantCoeff (row N (g N))=g 0 0 := by
  induction N with
  | zero => simp [row]
  | succ N ih =>
    have hh : children g a N := fun m hm => h m (by omega)
    have ht : constantCoeff (test X N : Sheet O)=2 := by
      rw [test,map_add,map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow,one_add_one_eq_two]
    rw [(h.step (Nat.lt_succ_self _)).1,map_add,map_mul,map_sub,ht,map_ofNat,sub_self,zero_mul,add_zero]
    exact ih hh

theorem children.test_dvd (h : children g a N) (hn : n<N) :
    test X n ∣ row N (g N) - row n (a n) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | he
    · rw [(h.step (Nat.lt_succ_self _)).2,add_sub_cancel_left]
      exact dvd_mul_right _ _
    have hh : children g a N := fun m hm => h m (by omega)
    obtain ⟨c,hc⟩ := test_nested (X:Sheet O) he
    obtain ⟨v,hv⟩ := ih hh he
    refine ⟨v+c*row N (fun i => g (N+1) (i+2^N)),?_⟩
    rw [(h.step (Nat.lt_succ_self _)).1,hc]
    linear_combination hv

end Finite

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    {g a : ℕ → ℕ → PowerSeries O} {d k N n : ℕ}
    {L : Sheet ℤ_[2]} {W : Sheet O} {W₀ : PowerSeries O}

private theorem test_bit (h₂ : (2:O) ∈ maximalIdeal O)
    {W B : Sheet O} (h : test X n ∣ W-B)
    (hd : d<2^n) (hb : edgeOrder (edge B) = d) :
    edgeOrder (edge W) = d := by
  have h₂' : (2:ResidueField O)=0 := by
    simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h₂
  have h₂'' : (2:PowerSeries (ResidueField O))=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=ResidueField O)) h₂'
  have he : X^(2^n) ∣ PowerSeries.map (residue O) (edge W) -
      PowerSeries.map (residue O) (edge B) := by
    obtain ⟨c,hc⟩ := h
    obtain ⟨b,hb⟩ := test_residue (dvd_refl (2:Sheet O)) X n
    refine ⟨PowerSeries.map (residue O) (edge c),?_⟩
    rw [←map_sub,←map_sub,hc,hb,edge]
    simp only [map_mul,map_add,map_pow,map_X,map_ofNat,h₂'',zero_mul,add_zero]
  have hc (i:ℕ) (hi:i≤d) : coeff i (PowerSeries.map (residue O) (edge W)) =
      coeff i (PowerSeries.map (residue O) (edge B)) := by
    rw [←sub_eq_zero,←map_sub]
    exact X_pow_dvd_iff.mp he i (lt_of_le_of_lt hi hd)
  obtain ⟨h₁,h₀⟩ := order_eq_nat.mp hb
  exact order_eq_nat.mpr ⟨by rw [hc _ le_rfl]; exact h₁,
    fun i hi => (hc i hi.le).trans (h₀ i hi)⟩

variable [IsAdicComplete (maximalIdeal O) O]

/-- Only a single test height.  Localized comparisons are needed exactly
at this height and only if the signed row is nonzero there. -/
def AtHeight (n : ℕ) (L : Sheet ℤ_[2]) (B : Sheet O) : Prop :=
  sampleAt h₂ n B ≠ 0 →
    ∃ D p₀ : ArithmeticFiber n,
      AllHeights (sampleAt (two_mem two_adic_irreducible) n L) D p₀ ∧
      AfterConstants (arithmeticTo h₂ ι n (D * p₀^2)) (sampleAt h₂ n B)

theorem one_height (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (h : AtHeight h₂ ι n L W) :
    testMap (test X n) (scalarSeries ι L) ∣ testMap (test X n) W := by
  apply test_of_tame _ (specialize_surj h₂ n) (specialize_kernel h₂ n)
  change sampleAt h₂ n (scalarSeries ι L) ∣ sampleAt h₂ n W
  by_cases hb : sampleAt h₂ n W = 0
  · rw [hb]
    exact dvd_zero _
  obtain ⟨D,p₀,hd,he⟩ := h hb
  have hp : D * p₀^2 ≠ 0 := fun hz =>
    AfterConstants.nonvanishing h₂ he hb (by rw [hz,map_zero])
  obtain ⟨hi,_,hu⟩ := fiber_arithmetic two_adic_irreducible n
  have hv := hd.d2 (sample_ne two_adic_irreducible n hL) hp
  obtain ⟨U,ww,wn,wa,wf,ε,he⟩ := he
  have hf := map_dvd (arithmeticTo h₂ ι n) (arithmetic_dvd hv (sample_ne two_adic_irreducible n hL))
  rw [arithmetic_specialize] at hf
  apply bounded_reflects_dvd (S:=U)
  change extendSeries (algebraMap (RootRing O n) U) (sampleAt h₂ n (scalarSeries ι L)) ∣
    extendSeries (algebraMap (RootRing O n) U) (sampleAt h₂ n W)
  rw [he]
  exact dvd_mul_of_dvd_right (map_dvd _ hf) _

theorem children.at_height (h : children g a N) (hn : n<N)
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (hh : ∃ e:ℕ, AtHeight h₂ ι n L (2^e*row n (a n))) :
    testMap (test X n) (scalarSeries ι L) ∣ testMap (test X n) (row N (g N)) := by
  obtain ⟨e,he⟩ := hh
  obtain ⟨k,hk⟩ := clear_test (one_height h₂ ι hL he)
  rw [←mul_assoc,←pow_add] at hk
  obtain ⟨x,y,hxy⟩ := hk
  obtain ⟨z,hz⟩ := h.test_dvd hn
  apply test_of_clear (k:=k+e)
  refine ⟨x+2^(k+e)*z,y,?_⟩
  linear_combination hxy + (2:Sheet O)^(k+e)*hz

/-- The lengths and actual primitive heights may depend on the desired
central precision.  The power of 2 cleared may even vary by height. -/
theorem blocks_of_rows
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (h : ∀ k:ℕ, d<k → ∃ (N:ℕ) (g a:ℕ → ℕ → PowerSeries O) (f:ℕ→ℕ),
      children g a N ∧ StrictMono f ∧
      (∃ u : PowerSeries O, IsUnit u ∧ (2:PowerSeries O)^k ∣ W₀*u-g 0 0) ∧
      (∃ n<N, d<2^n ∧ edgeOrder (edge (row n (a n))) = d) ∧
      ∀ i<k, f i<N ∧ ∃ e:ℕ, AtHeight h₂ ι (f i) L (2^e*row (f i) (a (f i)))) :
    blocks (scalarSeries ι L) W₀ d := by
  intro k hk
  obtain ⟨N,g,a,f,hg,hf,h₀,⟨n,hn,hd,he⟩,ht⟩ := h k hk
  refine ⟨row N (g N),f,hf,?_,(test_bit h₂ (hg.test_dvd hn) hd he).le,?_⟩
  · intro i hi
    exact children.at_height h₂ ι hg (ht i hi).1 hL (ht i hi).2
  rwa [hg.base]

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.children.base
#print axioms DotsCurve.Horizontal.children.test_dvd
#print axioms DotsCurve.Horizontal.one_height
#print axioms DotsCurve.Horizontal.children.at_height
#print axioms DotsCurve.Horizontal.blocks_of_rows
end