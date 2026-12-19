import ReciprocalSums.Cohomology.CrossMBraid
import ReciprocalSums.LevelStructures.CrossKCup

/-! Restriction of the genuine cup, including transport to the second branch of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (Site atSite placeMap place_ne_zero)
open ReciprocalSums.EllipticCurves.Tower (twistedRes)
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass (localValue OddZero one_branch)
open ReciprocalSums.WeilPairing (twistedMap Symbols)
open ReciprocalSums.WeilPairing.Descent (Split actU)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open ReciprocalSums.Selmer (Cuts)
variable {I:Type} [AddCommGroup I] [Fintype I] {e:ℕ}
section Place
variable {α β:ℚ} (hα:α≠0) (hm:β≠0) (hl:α≠β) {X Y:Γ ℚ→I→Geom α β}
  {χ:Quad ℚ} {b:Γ ℚ→I}

def restrictAt (v:Site) (a:Γ ℚ) (X:Γ ℚ→I→Geom α β)
    (g:Γ (atSite v)) (j:I):=place α β v a (X (twistedRes v a g) j)

theorem braid_at (v:Site) (a:Γ ℚ) (h0:placeMap v α≠0) (ht:placeMap v β≠0) (hu:placeMap v α≠placeMap v β) :
    localValue v a (braid hα hm hl b e X Y)=braid h0 ht hu (b ∘ twistedRes v a) e
      (restrictAt v a X) (restrictAt v a Y):=by
  funext g f
  change Units.map (twistedMap v a).toMonoidHom
    (braid hα hm hl b e X Y (twistedRes v a g) (twistedRes v a f))=_
  rw [braid,braid,map_prod]
  refine prod_congr rfl fun j _=>?_
  rw [line,line,place_pair hα hm hl v a h0 ht hu,place_act]
  rfl

theorem strict_zero {K:Type} [Field K] [CharZero K] {u v:K} (h0:u≠0) (ht:v≠0) (hu:u≠v)
    (w:Γ K→I) (A B:Γ K→I→Geom u v) (hA:∀g j,A g j=0):
    Split ⊤ (2^e) (braid h0 ht hu w e A B):=by
  refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g _=>⟨one_pow _,fun f _=>?_⟩⟩
  rw [show ReciprocalSums.WeilPairing.Descent.boundary (fun _:Γ K=>(1:(Ω K)ˣ)) g f=1 by simp [ReciprocalSums.WeilPairing.Descent.boundary,actU]]
  apply prod_eq_one
  intro j _
  rw [line,hA,pairing_flip,pairing,Symbols.at_null]
  exact inv_one

theorem to_other {d:ℚ} (hd:d<0) (hχ:Cuts d χ) {a z:Γ ℚ}
    (ht:∀σ,twistedRes dyad z σ∈cutGroup χ) (hn:χ a≠χ z)
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (ho:OddZero χ (2^e) (braid hα hm hl b e X Y))
    (hz:∀g j,restrictAt dyad z X g j=0):
    Split ⊤ (2^e)
      (braid (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) (b ∘ twistedRes dyad a)
        e (restrictAt dyad a X) (restrictAt dyad a Y)):=by
  rw [←braid_at hα hm hl dyad a (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl)]
  apply one_branch hd hχ ht hn (braid_cycle hα hm hl hb hx hy)
    (braid_core hα hm hl hb hy ((cutGroup χ).isClosed_of_isOpen (ReciprocalSums.EllipticCurves.Center.cut_open χ))) ho
  rw [braid_at hα hm hl dyad z (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl)]
  exact strict_zero _ _ _ _ _ _ hz

end Place

end ReciprocalSums.CrossPrime.Triad
