import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.GaloisActions.CrossGOddPrice
import ReciprocalSums.DescentCohomology.CTApproach
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open OddBound ReciprocalSums.DescentCohomology.Tame
abbrev Fixed {L:Type} [Field L] (α β:L) (H:Subgroup (Γ L)) (e:ℕ) :=
  {x:ReciprocalSums.DescentCohomology.Bank.Cap (Geom α β) e // ∀g∈H,G5.CTSk.act (stable α β) g x.val=x.val}

def put (α β:ℚ) (p:ℕ) [Fact p.Prime] (a:GI) :
    Geom α β →+ Geom (α:ℚ_[p]) (β:ℚ_[p]) := Triad.place α β (vertex p) a

theorem put_injective (α β:ℚ) (p:ℕ) [Fact p.Prime] (a:GI) :
    Function.Injective (put α β p a) := Triad.place_injective α β (vertex p) a

variable {α β:ℚ} {p e c:ℕ} [Fact p.Prime] {U:Subgroup (Γ ℚ_[p])}
local notation "k" => ℚ_[p]
theorem put_act (a:GI) (g:Γ k) (P:Geom α β) :
    put α β p a (G5.CTSk.act (stable α β) (atVertex p a g) P)=G5.CTSk.act (stable (α:k) (β:k)) g (put α β p a P) :=
  Triad.place_act (vertex p) a g P

theorem put_count (hα:α≠0) (hm:β≠0) (hl:α≠β) (a:GI)
    (hc:Nat.card {x:Vect (α:k) (β:k) e // ∀g∈U,G5.CTSk.act (stable (α:k) (β:k)) g x.val=x.val}≤c) :
    Nat.card {x:Vect α β e // ∀g:U,G5.CTSk.act (stable α β) (atVertex p a g.val) x.val=x.val}≤c := by

  let _:=finite_vectors ((Rat.cast_ne_zero (α:=k)).mpr hα)
    ((Rat.cast_ne_zero (α:=k)).mpr hm)
    (show (α:k)≠(β:k) from fun h=>hl (Rat.cast_injective (α:=k) h)) e
  have hp (x:Vect α β e):(2:ℕ)^e • put α β p a x.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]
  let r:=fun x:Vect α β e=>(⟨put α β p a x.val,hp x⟩:Vect (α:k) (β:k) e)
  have hu (x:Vect α β e) (hx:∀g:U,G5.CTSk.act (stable α β) (atVertex p a g.val) x.val=x.val)
      (g:Γ k) (hg:g∈U) : G5.CTSk.act (stable (α:k) (β:k)) g (r x).val=(r x).val:=
    (put_act a g x.val).symm.trans (congrArg (put α β p a) (hx ⟨g,hg⟩))
  refine le_trans (Nat.card_le_card_of_injective
    (fun x:{x:Vect α β e // ∀g:U,G5.CTSk.act (stable α β) (atVertex p a g.val) x.val=x.val}=>
      (⟨r x.val,hu x.val x.property⟩:{x:Vect (α:k) (β:k) e // ∀g∈U,G5.CTSk.act (stable (α:k) (β:k)) g x.val=x.val})) ?_) hc
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply put_injective α β p a
  exact congrArg (fun t:{x:Vect (α:k) (β:k) e // ∀g∈U,G5.CTSk.act (stable (α:k) (β:k)) g x.val=x.val}=>t.val.val) he


end ReciprocalSums.CrossPrime.Triad.Bank
end
