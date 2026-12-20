import ReciprocalSums.KummerTheory.Descent
import ReciprocalSums.LocalOperators.Mooring

/-! A single factor four on the full address module.  We never take a
trace through the deck, whose degree can grow with the split conductor. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.TateImage Filter
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {P Q:I→Geom m} {z:Γ ℚ→I→Geom m} {U:Axes (Geom m)} {τ:Γ ℚ}

structure TwistedDescent (χ:Quad ℚ) (b:Γ ℚ→I) (e:ℕ)
    (P Q:I→Geom m) (z:Γ ℚ→I→Geom m) : Prop where
  thread : Thread (cutGroup χ) b e z
  division : ∀j,(2:ℕ)^e • Q j=P j
  abelian : ∀j,AbelianAt χ (P j)
  admits : ∀g:cutGroup χ,∀j,∃A, AbelianAt χ A ∧
    (2:ℕ)^e • A=move m g (P (j+b g.val))-P j
  formula : ∀g:cutGroup χ,∀j A, AbelianAt χ A →
    (2:ℕ)^e • A=move m g (P (j+b g.val))-P j →
    z g.val j=(4:ℕ) • (move m g (Q (j+b g.val))-Q j-A)

namespace TwistedDescent

theorem upstairs (h:TwistedDescent χ b e P Q z)
    (g:cutGroup χ) (j:I) (hf:move m g (P (j+b g.val))=P j) :
    z g.val j=(4:ℕ) • (move m g (Q (j+b g.val))-Q j) := by
  rw [h.formula g j 0 (abelian_zero χ) (by rw [hf,sub_self,smul_zero]),sub_zero]

theorem restricted (h:TwistedDescent χ b e P Q z)
    (L:Subgroup (cutGroup χ)) (hb:∀g∈L,b g.val=0) (j:I) :
    Descent (P j) (Q j) e L (fun g=>z g.val.val j) := by
  refine ⟨h.division j,fun g=>h.thread.apt g.val.val g.val.property j,?_,?_,?_⟩
  · intro g k
    have ht:=h.thread.law g.val.val g.val.property k.val.val k.val.property j
    rw [hb _ g.property,add_zero] at ht
    exact ht
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact ((show Continuous (fun x:L=>x.val.val) by fun_prop).tendsto g).eventually
      (h.thread.near j g.val.val)
  · intro g A hA
    have hx:=h.formula g.val j A hA.1
    rw [hb _ g.property,add_zero] at hx
    exact hx hA.2


theorem descend_at (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (ha:∀j,AbelianAt χ (P j)) (hq:∀j,(2:ℕ)^e • Q j=P j)
    (hc:∀g:cutGroup χ,∀j,∃A, AbelianAt χ A ∧
      (2:ℕ)^e • A=move m g (P (j+b g.val))-P j) :
    ∃z:Γ ℚ→I→Geom m,TwistedDescent χ b e P Q z := by
  choose A hA using hc
  let Z (g:cutGroup χ) (j:I) :=
    (4:ℕ) • (move m g (Q (j+b g.val))-Q j-A g j)
  let z (g:Γ ℚ) (j:I) := if hg:g∈cutGroup χ then Z ⟨g,hg⟩ j else 0
  have onCut (g:cutGroup χ) (j:I) : z g.val j=Z g j := by
    exact dite_eq_left g.property
  have formula (g:cutGroup χ) (j:I) (C:Geom m) (hc₁:AbelianAt χ C)
      (hc₂:(2:ℕ)^e • C=move m g (P (j+b g.val))-P j) :
      z g.val j=(4:ℕ) • (move m g (Q (j+b g.val))-Q j-C) := by
    have he:(4:ℕ) • (A g j-C)=0:=by
      apply d.torsion_exponent (n:=e) _ ((hA g j).1.sub hc₁)
      rw [smul_sub,(hA g j).2,hc₂,sub_self]
    rw [smul_sub,sub_eq_zero] at he
    rw [onCut]
    dsimp only [Z]
    rw [smul_sub,he,←smul_sub]
  have coc (g f:cutGroup χ) (j:I) :
      z (g*f).val j=move m g (z f.val (j+b g.val))+z g.val j := by
    have hsum:(2:ℕ)^e • (move m g (A f (j+b g.val))+A g j)
        = move m (g*f) (P (j+b (g*f).val))-P j := by
      rw [smul_add,←map_nsmul,(hA f (j+b g.val)).2,(hA g j).2,map_sub,move_mul,
        Subgroup.coe_mul,hb.plus _ g.property _ f.property,←add_assoc j (b g.val) (b f.val)]
      abel
    rw [formula (g*f) j _ (((hA f (j+b g.val)).1.transport g).add (hA g j).1) hsum,
      onCut f,onCut g,Subgroup.coe_mul,hb.plus _ g.property _ f.property,←add_assoc j (b g.val) (b f.val)]
    simp only [Z,move_mul,map_nsmul,map_sub,smul_sub,smul_add]
    abel
  refine ⟨z,⟨?_,?_,?_⟩,hq,ha,(fun g j=>⟨A g j,hA g j⟩),formula⟩
  · intro g hg j
    let t:cutGroup χ:=⟨g,hg⟩
    change (2:ℕ)^e • z t.val j=0
    rw [onCut]
    dsimp only [Z]
    rw [smul_comm,smul_sub (2^e:ℕ),smul_sub (2^e:ℕ),←map_nsmul,
      hq,hq,(hA t j).2,sub_self,smul_zero]
  · intro j g
    by_cases hg:g∈cutGroup χ
    · let t:cutGroup χ:=⟨g,hg⟩
      filter_upwards [(cut_open χ).mem_nhds hg,hb.near g,
        ReciprocalSums.WeilPairing.Clock.loc_act (P (j+b g)) g,
        ReciprocalSums.WeilPairing.Clock.loc_act (Q (j+b g)) g] with f hf hfg hp hy
      let u:cutGroup χ:=⟨f,hf⟩
      have had:(2:ℕ)^e • A t j=move m u (P (j+b u.val))-P j := by
        change (2:ℕ)^e • A t j=act m f (P (j+b f))-P j
        rw [hfg,hp]
        exact (hA t j).2
      change z u.val j=z t.val j
      rw [formula u j _ (hA t j).1 had,onCut t]
      dsimp only [Z]
      change (4:ℕ) • (act m f (Q (j+b f))-Q j-A t j)=_
      rw [hfg]
      exact congrArg (fun x:Geom m=>(4:ℕ) • (x-Q j-A t j)) hy
    · filter_upwards [((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isOpen_compl.mem_nhds hg]
        with f hf
      simp only [z,dite_eq_right (show f∉cutGroup χ from hf),dite_eq_right hg]
  · intro g hg f hf j
    exact coc ⟨g,hg⟩ ⟨f,hf⟩ j

end TwistedDescent
end ReciprocalSums.DescentCohomology.Braid
end
