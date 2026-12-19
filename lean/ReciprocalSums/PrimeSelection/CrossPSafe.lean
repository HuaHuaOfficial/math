import ReciprocalSums.PrimeSelection.CrossPDiff
import ReciprocalSums.PrimeSelection.CrossPOther
import ReciprocalSums.LevelStructures.CrossKQuiet

/-! The inertia and local conditions are imposed on the actual
companion, not merely on its mod-two digits.  Both conditions
persist under subtracting the old four-lift. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups ReciprocalSums.WeilPairing.FixedOdd

structure SafeRow (ℓ:ℕ) (F:Γ ℚ→Geom α β) : Prop where
  at_old : ∀(p:ℕ)[Fact p.Prime], IsSquare (-(ℓ:ℚ_[p])) → ∀t:Γ ℚ, AtSite (site p) t F
  at_good : ∀(p:ℕ)[Fact p.Prime], twistCutoff α β<p → p≠ℓ → ∀(t:Γ ℚ)
    (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p], ∀i, Branch p t Q i →
      ∀g, InQ Q (atVertex p t g) → F (atVertex p t g)=0

variable {n ℓ T:ℕ} {χ:Quad ℚ} {F L:Γ ℚ→Geom α β}

theorem SafeRow.sub (hf:SafeRow ℓ F) (hl:SafeRow ℓ L) : SafeRow ℓ (F-L) := by
  constructor
  · intro p hp hu t
    exact AtSite.sub (hf.at_old p hu t) (hl.at_old p hu t)
  intro p hp ht hn t Q hQ hv i hi g hg
  rw [Pi.sub_apply,hf.at_good p ht hn t Q i hi g hg,
    hl.at_good p ht hn t Q i hi g hg,sub_self]

include ha hb hab in
theorem safe_regular (L:(diagram α β).cycles) (hl:∀g,(2:ℕ)^n • L.val g=0) :
    SafeRow ℓ L.val := by
  constructor
  · intro p hp _ t
    exact AtSite.regular (site p) t L
  intro p hp ht _ t Q hQ hv i hi g hg
  exact regular_zero ha hb hab L hl ht hi hg

variable [Fact ℓ.Prime]

include ha hb hab in
theorem safe_twisted (hχ:Cuts (-(ℓ:ℚ)) χ) (F:((diagram α β).twist χ).cycles)
    (hf:∀g,(2:ℕ)^n • F.val g=0) : SafeRow ℓ F.val := by
  constructor
  · intro p hp ho t
    have hr : IsSquare (placeMap (site p) (-(ℓ:ℚ))) := by
      rw [map_neg,map_natCast]
      exact ho
    have he : ReciprocalSums.Selmer.restrict (placeMap (site p)) χ=1 :=
      ((hχ.restrict _).eq_iff ReciprocalSums.Selmer.cuts_one).mpr (by rwa [div_one])
    refine AtSite.twisted (site p) t F ?_
    intro g
    change (ReciprocalSums.Selmer.restrict (placeMap (site p)) χ) g=1
    rw [he]
    rfl
  intro p hp ht hn t Q hQ hv i hi g hg
  exact twisted_zero ha hb hab hχ F hf ht hn hi hg

theorem quiet_mixed (hχ:Cuts (-(ℓ:ℚ)) χ) (ht:twistCutoff α β≤T)
    (hf:∀g,(2:ℕ)^n • F g=0) (hl:∀g,(2:ℕ)^n • L g=0)
    (sf:SafeRow ℓ F) (sl:SafeRow ℓ L) :
    QuietAt T ℓ χ (mixed ha hb hab n F L) := by
  intro p hp hq hn t Q hQ hv i hi g hg
  have hcut := ht.trans_lt hq
  have he := inertia_character hχ (after_cutoff ha hb hab hcut).1 hn hi hg
  refine ⟨?_,mixed_annihilates ha hb hab hf hl
    (sf.at_good p hcut hn t Q i hi g hg) (sl.at_good p hcut hn t Q i hi g hg)⟩
  have aux (v:Site) (z:Γ (atSite v)) (hh:ReciprocalSums.Selmer.restrict (placeMap v) χ z=1) :
      bits χ (twistedRes v t z)=0 := by
    rw [twist_bit,bits]
    exact if_pos hh
  exact aux (site p) g he

omit [Fact ℓ.Prime] in
theorem split_mixed (hn:(2:ℕ)^n∣4)
    (hf:∀g,(2:ℕ)^n • F g=0) (hl:∀g,(2:ℕ)^n • L g=0)
    (sf:SafeRow ℓ F) (sl:SafeRow ℓ L) :
    SmallSplit ℓ (mixed ha hb hab n F L) := by
  intro p hp hu t
  obtain ⟨f,hf₀,he⟩ := split_at ha hb hab (site p) t n
    (sf.at_old p hu t) (sl.at_old p hu t) hf hl
  refine ⟨f,hf₀,fun g hg=>⟨?_,(he g hg).2⟩⟩
  obtain ⟨m,hm⟩ := hn
  rw [hm,pow_mul,(he g hg).1,one_pow]

end ReciprocalSums.CrossPrime.Triad
