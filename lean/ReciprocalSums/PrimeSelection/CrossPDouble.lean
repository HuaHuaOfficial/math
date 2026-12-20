import ReciprocalSums.PrimeSelection.CrossPDrift
import ReciprocalSums.LevelStructures.CrossKCup

/-! The governing binary obstruction is locally trivial for two genuine
rows on the untwisted diagram. The fourth mixed obstruction is instead
tested on the twisted diagram, using the same old second operand. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

variable {χ:Quad ℚ} {a c:Mark} {h:Γ ℚ→Scalar}

theorem digit_pair (a c:Mark) (g j:Γ ℚ) :
    pairing ha hb hab 1 (digit ha hb hab c g) (digit ha hb hab a j) =
      ReciprocalSums.WeilPairing.Descent.encode ℚ (plane a c g j) :=
  at_digits ha hb hab _ _ _ _

theorem row_local (L F:(diagram α β).cycles)
    (hl:∀g,(2:ℕ) • L.val g=digit ha hb hab a g)
    (hf:∀g,F.val g=digit ha hb hab c g) :
    ∀v t,localZero (plane a c) v t := by
  intro v t
  let M : (diagram α β).cycles := (2:ℕ) • L
  let S : Γ ℚ → Geom α β := F.val
  let T : Γ ℚ → Geom α β := M.val
  change ∀g,S g=digit ha hb hab c g at hf
  have hm (g:Γ ℚ) : T g=digit ha hb hab a g := hl g
  have h₁ (g:Γ ℚ) : (2:ℕ)^1 • S g=0 := by rw [pow_one,hf,digit_two]
  have h₂ (g:Γ ℚ) : (2:ℕ)^1 • T g=0 := by rw [pow_one,hm,digit_two]
  have hs := split_at ha hb hab v t 1 (AtSite.regular v t F) (AtSite.regular v t M) h₁ h₂
  have he : mixed ha hb hab 1 S T = fun g j=>ReciprocalSums.WeilPairing.Descent.encode ℚ (plane a c g j) := by
    funext g j
    rw [mixed,hf,hm,digit_stable,digit_pair]
  change Split ⊤ 2 (Compass.localValue v t (mixed ha hb hab 1 S T)) at hs
  rw [he] at hs
  unfold localZero
  apply encode_iff.mp
  refine Eq.mp (congrArg (Split ⊤ 2) ?_) hs
  funext g j
  exact encode_map (ReciprocalSums.WeilPairing.twistedMap v t) _

theorem row_double {L:Γ ℚ→Geom α β} (hl:∀g,(2:ℕ) • L g=digit ha hb hab a g)
    (g j:Γ ℚ) : (2:ℕ) • act (stable α β) g (L j)=digit ha hb hab a j := by
  rw [act_scalar,hl,digit_stable]

theorem row_four (hh:Governs a c h)
    (F:((diagram α β).twist χ).cycles) (L:(diagram α β).cycles)
    (hf₄:∀g,(2:ℕ)^2 • F.val g=0) (hl₄:∀g,(2:ℕ)^2 • L.val g=0)
    (hf:∀g,(2:ℕ) • F.val g=digit ha hb hab c g)
    (hl:∀g,(2:ℕ) • L.val g=digit ha hb hab a g) :
    Defect χ a c (mixed ha hb hab 2 F.val L.val) := by
  let S : Γ ℚ → Geom α β := F.val
  let T : Γ ℚ → Geom α β := L.val
  change ∀g,(2:ℕ)^2 • S g=0 at hf₄
  change ∀g,(2:ℕ)^2 • T g=0 at hl₄
  change ∀g,(2:ℕ) • S g=digit ha hb hab c g at hf
  change ∀g,(2:ℕ) • T g=digit ha hb hab a g at hl
  change Defect χ a c (mixed ha hb hab 2 S T)
  refine ⟨mixed_loc ha hb hab 2 (cycle_loc F) (cycle_loc L),?_,⟨h,hh.lc,?_⟩,?_⟩
  · apply mixed_law ha hb hab (by decide : 0<2) hf₄ hl₄ L.property.1 (corrected_law ha hb hab F hf)
    intro g j k
    rw [at_bottom ha hb hab (digit_two ha hb hab c j) 1,pow_one,
      row_double ha hb hab hl,digit_pair]
  · intro g j
    have hd := commute ha hb hab (a:=1) (hf₄ g) (act_ann g (hl₄ j))
    rw [←two_nsmul,←two_nsmul,hf,row_double ha hb hab hl,digit_pair] at hd
    rw [mixed,←hd,←hh.law,encode_sub,encode_add,ReciprocalSums.WeilPairing.Descent.boundary,fixed_two (encode_order _)]
  intro g j _ hg hj _
  have u := hf g
  rw [digit_zero ha hb hab hg] at u
  rw [mixed,at_bottom ha hb hab u 1,pow_one,row_double ha hb hab hl,
    digit_zero ha hb hab hj,empty_right ha hb hab (n:=1) (by rwa [pow_one])]

end ReciprocalSums.CrossPrime.Triad
