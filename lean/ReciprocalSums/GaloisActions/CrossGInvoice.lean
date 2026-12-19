import ReciprocalSums.GaloisActions.CrossGSilk

/-! Fiberwise odd splitting and a uniform invoice for actual cochains. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.DescentCohomology.Braid (Motion combine subPlace)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.Unramified
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups Filter MulAction Finset
open ReciprocalSums.WeilPairing (Symbols)
open scoped Classical Topology Pointwise

variable {H:Subgroup (Γ ℚ)} {α β:ℚ} {I:Type} [AddCommGroup I] {e:ℕ}
    {b:Γ ℚ→I} {X Y:Γ ℚ→I→Geom α β}

theorem Thread.at_place (hx:Thread H b e X) (v:Site) (a:GI):
    Thread (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a) e
      (restrictAt v a X):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · rw [restrictAt,←map_nsmul,hx.apt (twistedRes v a g) hg,map_zero]
  · exact (((hx.near j).pre (twistedRes v a).continuous) g).mono
      fun f h=>congrArg (Triad.place α β v a) h
  rw [restrictAt,map_mul,hx.law (twistedRes v a g) hg (twistedRes v a f) hf,
    map_add,Triad.place_act]
  rfl

namespace Braid
variable {p C:ℕ} [Fact p.Prime] {z:GI}
theorem Invoice.allocate (h:Invoice H b e C X Y p z):
    ∃a c:ℕ,C=a+c ∧ cleared H b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y) p z:=by
  obtain ⟨i,j,hle,h⟩:=h
  refine ⟨C-(i+j)+i,j,by omega,?_⟩
  rw [pow_add,mul_smul]
  exact h.more _

variable [Fintype I] (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem cleared.total (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (oh:IsOpen (H:Set GI)) (ho:p≠2) (a:GI) (hc:cleared H b e X Y p a):
    Split (subPlace H p a) (2^e) (localValue (vertex p) a (braid hα hm hl b e X Y)):=by
  let U:=subPlace H p a
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p a).continuous
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  rw [braid_at hα hm hl (vertex p) a (place_ne_zero _ hα) (place_ne_zero _ hm) ((placeMap _).injective.ne hl)]
  rcases hc with ⟨x,hL,h⟩|⟨Q,hq,hp,hs,h₁,h₂⟩
  · exact left_total _ _ _ (hy.at_place (vertex p) a) hL (fun g hg=>h g hg trivial)
  apply clean _ _ _ (hb.at_place (vertex p) a) (hx.at_place (vertex p) a)
    (hy.at_place (vertex p) a) h₁ h₂
  intro c hcycle hz
  let ε:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p a).continuous.comp continuous_subtype_val
  let J:Set U:={x|InQ Q (ε x)}
  have hr:Rings J:=prime_rings (p:=p) ε hε Q (fun g=>hs g.val)
  obtain ⟨d,hd,hsum,hne,hd0⟩:=open_angle ho U ou a
  have hi (x:U) (hx:x∈J) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  exact free_split ou hr hd hsum hne (fun g hg=>hd0 g (hi g hg)) hcycle
    (fun g hg f=>hz g.val g.property hg f.val f.property)

theorem paid_everywhere {χ:Quad ℚ}
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀a:GI,cleared (cutGroup χ) b e X Y r a):
    Compass.OddZero χ (2^e) (braid hα hm hl b e X Y):=by
  intro r hr ho a
  exact cleared.total hα hm hl hb hx hy (Center.cut_open χ) ho a (h r ho a)

theorem invoices {χ:Quad ℚ}
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:GI,Invoice (cutGroup χ) b e C X Y r z):
    Compass.OddZero χ (2^e) (braid hα hm hl b e ((2:ℕ)^C • X) Y):=by
  intro r hr ho z
  obtain ⟨i,j,hij,hc⟩:=(h r ho z).allocate
  have hloc:=cleared.total hα hm hl hb (hx.times _) (hy.times _)
    (Center.cut_open χ) ho z hc
  rw [braid_at hα hm hl (vertex r) z (place_ne_zero _ hα) (place_ne_zero _ hm) ((placeMap _).injective.ne hl),
    restrict_times,restrict_times] at hloc
  change Split (subPlace (cutGroup χ) r z) (2^e)
    (localValue (vertex r) z (braid hα hm hl b e ((2:ℕ)^C • X) Y))
  rw [braid_at hα hm hl (vertex r) z (place_ne_zero _ hα) (place_ne_zero _ hm) ((placeMap _).injective.ne hl),
    restrict_times,hij]
  exact trade _ _ _ (hx.at_place _ _) (hy.at_place _ _) hloc


end Braid
end ReciprocalSums.CrossPrime.Triad
end
