import ReciprocalSums.Arithmetic.Reciprocity
import ReciprocalSums.Arithmetic.Steinberg
import ReciprocalSums.Diophantine.Sample

/-! On the actual five-prime sample, the finite D conditions force
    positivity by orthogonality with the existing negative B class. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Parity ReciprocalSums.HilbertSymbols
open scoped Classical
variable {S T U V p K : ℕ} {ε m t c : ℚ}

private theorem five_even (x : ℚ_[2]) (hx : Even x.valuation) :
    H x (5:ℚ_[2]) = 0 := by
  have he : eps (5:ℚ_[2]) = 0 := by
    simpa using eps_odd (show Odd 5 by decide)
  have ho : ord (5:ℚ_[2]) = 0 := by
    simpa using ord_odd_unit (show Odd 5 by decide)
  rw [H_two,Htwo,he,ho,ord_even hx]
  ring

private theorem dyadic_orthogonal (h : Places S T U V m) (hc : c ≠ 0)
    (hB : AllB m c) (ht : t ≠ 0) (hd : D (m:ℚ_[2]) (t:ℚ_[2])) :
    H (c:ℚ_[2]) (t:ℚ_[2]) = 0 := by
  have he : Even (c:ℚ_[2]).valuation := by
    rw [Padic.valuation_ratCast]
    exact (allB_two h.two hc).mp (hB.2 2)
  have h4 : (1-(m:ℚ_[2])).valuation = 4 := by
    have hh := h.two
    rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at hh
    exact hh
  have ht' : (t:ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr ht
  rcases (FiveTermTwo.D_v4_iff (by ring : 1-(m:ℚ_[2])+m=1) h4 ht').mp hd with
    ⟨r,hr⟩|⟨r,hr⟩
  · exact square_right _ ht' ((isSquare_iff_exists_sq _).mpr ⟨r,hr.symm⟩)
  · have hr0 : r^2 ≠ 0 := right_ne_zero_of_mul (hr.trans_ne ht')
    rw [← hr,mul_right _ (by norm_num : (5:ℚ_[2]) ≠ 0) hr0,
      five_even _ he,square_right _ hr0 (IsSquare.sq r),add_zero]

private theorem odd_orthogonal [hp : Fact p.Prime] (h2 : p ≠ 2)
    (h : Places S T U V m) (hc : c ≠ 0) (hB : AllB m c)
    (ht : t ≠ 0) (hd : D (m:ℚ_[p]) (t:ℚ_[p])) :
    H (c:ℚ_[p]) (t:ℚ_[p]) = 0 := by
  have ht' : (t:ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr ht
  have hc' : (c:ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hc
  have htest := (h.B hc).mp hB
  by_cases hs : p ∣ S
  · exact square_right _ ht' ((FiveTermLocal.DRep_small_iff h2
      (by ring : 1-(m:ℚ_[p])+m=1) (h.small p hs) ht').mp hd)
  by_cases hz : p ∣ T
  · exact square_left hc' (htest.square p hz) _
  by_cases hu : p = U ∨ p = V
  · have hm : (m:ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr h.pos.ne'
    have hl : 1 - (m:ℚ_[p]) ≠ 0 := by
      have hn : ((1-m:ℚ):ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr (sub_pos.mpr h.lt).ne'
      simpa only [Rat.cast_sub,Rat.cast_one] using hn
    have hv : (m:ℚ_[p]).valuation = -1 := by
      rw [Padic.valuation_ratCast]
      exact h.pole p hu
    rcases htest.pole p hu with hsq|hbc
    · exact square_left hc' hsq _
    rcases (FiveTermLocal.DRep_pole_iff h2 hv ht').mp hd with hsq|hdt
    · exact square_right _ ht' hsq
    unfold Sq at hbc
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_one] at hbc
    rw [← class_left hl hc' hbc, ← class_right _ hm ht' hdt, ReciprocalSums.HilbertSymbols.symm]
    exact steinberg hm hl
  obtain ⟨hu,hv⟩ := not_or.mp hu
  obtain ⟨hl,hm⟩ := h.good p h2 hs hz hu hv
  have htE := (FiveTermLocal.DRep_good_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
    hl hm ht').mp hd
  refine odd_even h2 ?_ htE
  rw [Padic.valuation_ratCast]
  exact htest.support p hp.out hs hu hv

theorem finite_D_positive_of_B (h : Places S T U V m) (hc : c < 0) (hB : AllB m c)
    (ht : t ≠ 0) (hd : ∀ (p : ℕ) [Fact p.Prime], D (m:ℚ_[p]) (t:ℚ_[p])) :
    0 < t := by
  obtain ⟨N,hN⟩ := reciprocity hc.ne ht
  have h0 : ∑ p ∈ Finset.range N, atOdd p c t = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.Prime ∧ p≠2
    · have : Fact p.Prime := ⟨hp.1⟩
      rw [atOdd_prime hp.2]
      exact odd_orthogonal hp.2 h hc.ne hB ht (hd p)
    exact atOdd_else hp c t
  have hh := hN N le_rfl
  rw [h0,dyadic_orthogonal h hc.ne hB ht (hd 2),zero_add] at hh
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · simp [realBit,hc,ht'] at hh
  · exact ht'

open ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Residue

theorem finite_D_positive (s : ReciprocalSums.EllipticCurves.Sample K ε m) (ht : t ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p])) :
    0 < t := by
  obtain ⟨_,hl,_,_,_,_,⟨c,hc,hc'⟩,_⟩ := s.gates
  have hB := (every_one_iff hc.ne hl.ne).mp hc'
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,sel,hy,hm,rfl⟩ := s
  have i := sel.input plan hy hm
  exact finite_D_positive_of_B i.f.places hc hB ht h

theorem finite_D_all (s : ReciprocalSums.EllipticCurves.Sample K ε m) (ht : t ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p])) :
    ReciprocalSums.Diophantine.Cover.AllD m t := by
  have hp : (0:ℝ) < (t:ℝ) := by exact_mod_cast finite_D_positive s ht h
  have hq : (t:ℝ) * (Real.sqrt (t:ℝ))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  refine ⟨⟨(Real.sqrt (t:ℝ))⁻¹, 0, inv_ne_zero (Real.sqrt_pos.mpr hp).ne', ?_⟩,h⟩
  rw [hq]
  ring

theorem finite_D_square (s : ReciprocalSums.EllipticCurves.Sample K ε m) (ht : t ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p])) :
    IsSquare t ∨ IsSquare (t/m) := by
  have hd := finite_D_all s ht h
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,sel,hy,hm,rfl⟩ := s
  have i := sel.input plan hy hm
  exact i.table.smallD plan.probes t ht hd

end ReciprocalSums.Frobenius
