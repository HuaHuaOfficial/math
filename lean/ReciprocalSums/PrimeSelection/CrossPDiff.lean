import ReciprocalSums.PrimeSelection.CrossPDouble

/-! The first nontrivial companion coset uses a difference of two
four-lifts of the very same row.  This produces an order-two cochain,
without assuming any four-lift of the second untwisted row. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

variable {χ:Quad ℚ} {a c:Mark}

theorem diff_order {F L:Γ ℚ→Geom α β}
    (hf:∀g,(2:ℕ) • F g=digit ha hb hab c g)
    (hl:∀g,(2:ℕ) • L g=digit ha hb hab c g) (g:Γ ℚ) :
    (2:ℕ)^1 • (F-L) g=0 := by
  rw [pow_one,Pi.sub_apply,nsmul_sub,hf,hl,sub_self]

theorem diff_law (F:((diagram α β).twist χ).cycles) (L:(diagram α β).cycles)
    (hf:∀g,(2:ℕ) • F.val g=digit ha hb hab c g) (g j:Γ ℚ) :
    let S : Γ ℚ → Geom α β := F.val
    let T : Γ ℚ → Geom α β := L.val
    (S-T) (g*j)=act (stable α β) g ((S-T) j)+(S-T) g+
      drift ha hb hab χ c g j := by
  intro S T
  have hL:T (g*j)=act (stable α β) g (T j)+T g := L.property.1 g j
  have hF:S (g*j)=act (stable α β) g (S j)+S g+drift ha hb hab χ c g j :=
    corrected_law ha hb hab F hf g j
  have hm : act (stable α β) g (S j-T j)=
      act (stable α β) g (S j)-act (stable α β) g (T j) :=
    map_sub (actHom (stable α β) g) _ _
  simp only [Pi.sub_apply,hF,hL,hm]
  abel

theorem row_two (F:((diagram α β).twist χ).cycles) (L R:(diagram α β).cycles)
    (hf:∀g,(2:ℕ) • F.val g=digit ha hb hab c g)
    (hl:∀g,(2:ℕ) • L.val g=digit ha hb hab c g)
    (hr:∀g,R.val g=digit ha hb hab a g) :
    let S : Γ ℚ → Geom α β := F.val
    let T : Γ ℚ → Geom α β := L.val
    let V : Γ ℚ → Geom α β := R.val
    Defect χ a c (mixed ha hb hab 1 (S-T) V) := by
  intro S T V
  change ∀g,(2:ℕ) • S g=digit ha hb hab c g at hf
  change ∀g,(2:ℕ) • T g=digit ha hb hab c g at hl
  change ∀g,V g=digit ha hb hab a g at hr
  have h₁ := diff_order ha hb hab hf hl
  have h₂ (g:Γ ℚ) : (2:ℕ)^1 • V g=0 := by rw [pow_one,hr,digit_two]
  have hh : Loc (S-T) := by
    intro g
    filter_upwards [cycle_loc F g,cycle_loc L g] with j hj hk
    change S j=S g at hj
    change T j=T g at hk
    rw [Pi.sub_apply,Pi.sub_apply,hj,hk]
  refine ⟨mixed_loc ha hb hab 1 hh (cycle_loc R),?_,?_,?_⟩
  · apply mixed_law ha hb hab (by decide : 0<1) h₁ h₂ R.property.1 (diff_law ha hb hab F L hf)
    intro g j k
    rw [hr,digit_stable,digit_pair]
  · refine ⟨fun _=>0,fun _=>Eventually.of_forall fun _=>rfl,?_⟩
    intro g j
    have e:=root ha hb hab (h₁ g) (act_ann g (h₂ j))
    rw [pow_one] at e
    rw [mixed,e]
    simp [ReciprocalSums.WeilPairing.Descent.boundary,ReciprocalSums.WeilPairing.Descent.encode]
  intro g j _ _ hj _
  rw [mixed,hr,digit_stable,digit_zero ha hb hab hj,empty_right ha hb hab (h₁ g)]

end ReciprocalSums.CrossPrime.Triad
