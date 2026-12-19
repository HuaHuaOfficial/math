import ReciprocalSums.SimultaneousPrimes.CrossSubset
import ReciprocalSums.SimultaneousPrimes.CrossBudget
import ReciprocalSums.GaloisActions.CrossGSupport

/-! The exact one-chart six-direction input. The support of the angular
count is cut once by the old ideal, never replaced across subsets. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.CrossSieve ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.PrimesInNumberFields (RP pts phiE phi_pos GenPair scale smallCut)
open ReciprocalSums.CrossSector
open G5.RootSubsetMoment ReciprocalSums.Transference ReciprocalSums.Count
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}
variable {D : Frame 6}
variable {X B H Z P A q : ℕ} {W : ℝ}
variable {σ τ : E →+* ℂ} {T : Set RP}

namespace NormPlane
variable {N : NormPlane D.forms e}

def fresh (D : Frame 6) (z : ℕ) := z.primesLE.filter fun p => p ∉ D.S

def denominator (D : Frame 6) (N : NormPlane D.forms e) (W : ℝ) : ℝ :=
  W / (phiE E (N.stepSize D):ℝ)

theorem Fixed.den_pos (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    (hW : 0 < W) : 0 < N.denominator D W := by
  exact div_pos hW (by exact_mod_cast phi_pos hE h.step_pos)

def TestControl (D : Frame 6) (N : NormPlane D.forms e) (A B X q P : ℕ) : Prop :=
  SixControl e (N.oldIdeal D) (N.siteList D B X) N.rows
    (fine (N.fees D) (N.axisGate D B A X) X)
    (broad (N.fees D) (N.axisGate D B A X) X (smallCut P X).primesLE) A X q P

def TestMass (D : Frame 6) (N : NormPlane D.forms e) (A B X P : ℕ) (W : ℝ) : Prop :=
  ∃ Ω : Finset (GenPair E),
    PrimeInput (fraction E) e N.rows (N.fees D) (N.axisGate D B A X)
      (N.oldIdeal D) (N.siteList D B X) (normCut e X)
      (fresh D (smallCut P X)) (smallCut P X).primesLE (scale X)
      (N.denominator D W * (X:ℝ)^2) (smallCut P X)
      (fun d => (d:ℝ)^2 * scaleLoss P X) Ω

theorem Fixed.real_controls (h : Fixed D N)
    (hc : Coordinates D.forms) (ha : 1 ≤ A) (ha' : ∀ i, height (N.rows i) ≤ A)
    (q P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ B : ℕ,
      (∀ x y : ℤ, openSite D B x y →
        ((x ∈ Icc 0 (X:ℤ)) ∧ (y ∈ Icc 0 (X:ℤ))) ∧
          height (coord e (N.point x y)) ≤ X) →
      (∀ x y : ℤ, openSite D B x y →
        Ideal.absNorm (N.oldIdeal D)*X ≤ Ideal.absNorm (gen (N.point x y))) →
      N.TestControl D A B X q P := by
  filter_upwards [six_controls e ha h.good.modulus q P] with X hg
  intro B hb hs
  refine hg (N.oldIdeal D) (N.siteList D B X) N.rows (N.fees D) (coordinatesAt D B)
    (coordinates_between D B) (N.fees_pos h.good) (N.separate h.good.regular) ha' ?_ ?_ ?_
  · intro α hα
    obtain ⟨x,y,rfl,_,hw⟩ := N.site_origin α hα
    exact (hb x y hw).2
  · intro α hh
    obtain ⟨x,y,he,hi,hw⟩ := N.from_gate hc α (A:=A) (B:=B) (X:=X) hh
    exact Finset.mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_product.mpr (hb x y hw).1,hi,hw⟩,he.symm⟩
  · intro α hα
    obtain ⟨x,y,rfl,_,hw⟩ := N.site_origin α hα
    exact hs x y hw

theorem Ready.genuine (h : Ready D N) (hE : Module.finrank ℚ E = 2) (hW : 0 < W)
    (hπ : Budgeted σ τ (N.oldIdeal D) T (N.stepSize D) W) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ B A q : ℕ,
      (∀ x y : ℤ, pts σ τ X (N.point x y) ∈ T → openSite D B x y) →
      (∀ x y : ℤ, openSite D B x y →
         ((x ∈ Icc 0 (X:ℤ)) ∧ (y ∈ Icc 0 (X:ℤ))) ∧
            height (coord e (N.point x y)) ≤ X) →
      (∀ x y : ℤ, openSite D B x y → ∀ i, 0 < V D.forms x y (some i)) →
      N.TestControl D A B X q P → N.TestMass D A B X P W := by
  have hV := h.toFixed.den_pos hE hW
  have hne := h.toFixed.nonzero hE
  filter_upwards [hπ P,error_scale P hV,ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hπ' he hL
  intro B A q hw hb hv hf
  obtain ⟨U,hU,hK⟩ := hπ'
  obtain ⟨h2,hsmall,hpos,hnorm,hwidth,hweight⟩ := he
  have hlog : 0 < Real.log X := by linarith
  let z := smallCut P X
  let Ω := U.filter fun x => x.2 - N.origin D ∈ N.fixedCell D
  have hread (a) (ha : a∈Ω) :
      ∃ x y : ℤ, a.2=N.point x y ∧ InClass D x y ∧ openSite D B x y := by
    obtain ⟨hh,hm⟩ := mem_filter.mp ha
    obtain ⟨x,y,he,hc⟩ := h.toFixed.lifted hm
    refine ⟨x,y,he,hc,hw x y ?_⟩
    rw [← he]
    exact ((hU _).mp hh).2.2
  have hreal (a) (ha : a∈Ω) : a.2 ∈ N.siteList D B X ∧
      gen a.2 = N.oldIdeal D*a.1 ∧ Prime a.1 ∧ X ≤ Ideal.absNorm a.1 := by
    obtain ⟨x,y,he,hc,hw'⟩ := hread a ha
    obtain ⟨hh,hm,_⟩ := (hU _).mp (mem_filter.mp ha).1
    have hs : a.2 ∈ N.siteList D B X := Finset.mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_product.mpr (hb x y hw').1,hc,hw'⟩,he.symm⟩
    exact ⟨hs,hm,hh,SixControl.largeIdeal hf hne _ hs _ hm⟩
  have hψ : 0 ≤ scaleLoss P X := by unfold scaleLoss; positivity
  have hsieve (p : ℕ) (hp : p∈fresh D z) :
      Regular (fraction E) p ∧ (p:ℝ) ≤ z ∧ p∉D.S := by
    obtain ⟨hh,hu⟩ := mem_filter.mp hp
    obtain ⟨hle,hhp⟩ := Nat.mem_primesLE.mp hh
    obtain ⟨hh₁,hh₂⟩ := h.large p hhp hu
    exact ⟨h.toFixed.ordinary hE hhp hu hh₂ hh₁,by exact_mod_cast hle,hu⟩
  refine ⟨Ω,?_,?_,?_,(fun p hp => ⟨(hsieve p hp).1,(hsieve p hp).2.1⟩),
    filter_subset _ _,fun _ hp => (Nat.mem_primesLE.mp hp).2,h2,
    mul_nonneg hV.le (sq_nonneg _),hpos,hnorm,fun d _ => mul_nonneg (sq_nonneg _) hψ,
    (mul_le_mul_of_nonneg_right (ReciprocalSums.PrimesInNumberFields.log_cost _ _ hψ) (by positivity)).trans hweight,?_⟩
  · intro a ha
    obtain ⟨hs,hgen,hpr,-⟩ := hreal a ha
    refine ⟨ReciprocalSums.Buchstab.mem_box.mpr ⟨hpr.ne_zero,?_⟩,hs,hgen,hpr⟩
    have ht := normCut_mem e (SixControl.heightS hf _ hs)
    rw [hgen,map_mul] at ht
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
      (fun hz => hne (Ideal.absNorm_eq_zero_iff.mp hz)))).trans ht
  · intro a ha
    obtain ⟨x,y,he,hc,hw'⟩ := hread a ha
    rw [he]
    exact N.gate_of_point h.good hc hw' (Z:=0) (fun i => by simpa using hv x y hw' i)
      (SixControl.heightRow hf) (hb x y hw').2
  · intro a ha p hp hh
    have hu : p∈D.S := by
      by_contra hu
      exact hh (mem_filter.mpr ⟨hp,hu⟩)
    obtain ⟨x,y,he,hc,hw'⟩ := hread a ha
    rintro ⟨i,hi⟩
    rw [he] at hi
    exact h.old_units hc (hv x y hw') hu i hi
  · intro R hR hd
    have hp (p) (hq : p∈R) := (hsieve p (hR hq)).1.1
    have hu (p) (hq : p∈R) := (hsieve p (hR hq)).2.2
    have hk := hK (∏ p∈R,p) (Finset.prod_pos fun p hq => (hp p hq).pos)
      ((Nat.cast_le.mpr hd).trans hwidth)
    rw [denominator,show W / (phiE E (N.stepSize D):ℝ) * (X:ℝ)^2 =
      (W * (X:ℝ)^2) / (phiE E (N.stepSize D):ℝ) by ring]
    simp only [Nat.cast_prod]
    refine h.subset_estimate hE U R hp hu ?_ hψ hk
    intro a ha hc
    have ha' : a∈Ω := mem_filter.mpr ⟨ha,hc⟩
    obtain ⟨-,hg,hpr,hbig⟩ := hreal a ha'
    refine ⟨hpr,hg,?_,?_⟩
    · intro p hq
      have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤p) (hsieve p (hR hq)).2.1 2
      exact lt_of_lt_of_le (by exact_mod_cast hh.trans_lt hsmall) hbig
    · intro x y he
      refine hv _ _ (hw _ _ ?_)
      rw [← he]
      exact ((hU _).mp ha).2.2

end NormPlane

end ReciprocalSums.CrossKai
