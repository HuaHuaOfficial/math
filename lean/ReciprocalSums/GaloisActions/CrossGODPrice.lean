import ReciprocalSums.GaloisActions.CrossGODTrace
import ReciprocalSums.GaloisActions.CrossGQuiet
import ReciprocalSums.GaloisActions.CrossGOddCost
import ReciprocalSums.Modularity.CrossB
/-! Transfer each actual odd trace through the *same* inertia branch.
Only the fixed odd place contributes a cost, independent of precision,
addresses, orbit size, and the new auxiliary primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll)
open ReciprocalSums.DescentCohomology.Braid.OddDeck (odd_back)
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
variable {χ:Quad ℚ} {α β:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom α β)} {τ:GI}
    {P Q:I→Geom α β} {Z:GI→I→Geom α β}

private theorem zcomm₀ {R:Type} [AddCommGroup R] (j:ℕ) (l:ℤ) {t:R} (ht:j • t=0) :
    j • (l • t)=0:=by rw [smul_comm,ht,smul_zero]
private theorem zsub₀ {R:Type} [AddCommGroup R] (l:ℤ) (v w:R) :
    l • (v-w)=l • v-l • w:=smul_sub l v w

def Fixed (χ:Quad ℚ) (q:ℕ) [Fact q.Prime] (P:I→Geom α β) : Prop:=
  ∀g:cutGroup χ,AtInertia q g.val→∀i,∃n:ℕ, Odd n ∧ Triad.move α β (g^n) (P i)=P i

def local_price (sm:RadicalFrame α β) (hq:2<q) : ℕ:=
  (Triad.Odd.inertia_cost (p:=q) (α:=(α:ℚ_[q])) (β:=(β:ℚ_[q])) (ne_of_gt hq)
    (place_ne_zero (vertex q) (sm.pos.trans sm.lt).ne') (place_ne_zero (vertex q) sm.pos.ne') ((placeMap (vertex q)).injective.ne sm.lt.ne')).choose

def table_floor (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S, local_price sm (ReciprocalSums.DescentCohomology.Braid.old_gt hS j)

theorem a_branch (sm:RadicalFrame α β) (hq:2<q)
    (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (z:GI) (J:Ideal ZI) [hJ:J.IsPrime] [hc:CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:ReciprocalSums.WeilPairing.FixedOdd.Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    (hy:TwistedDescent χ b e P Q Z) (hfix:Fixed χ q P) (i:I) :
    ∃T:Geom (α:ℚ_[q]) (β:ℚ_[q]), (2:ℕ)^e • T=0 ∧ ∀g:Γ ℚ_[q],InQ J (atVertex q z g)→
      G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g T-T=(2:ℕ)^local_price sm hq •
        Triad.place α β (vertex q) z (Z (atVertex q z g) i):=by
  let ψ:=Triad.place α β (vertex q) z
  obtain ⟨B,bB,fB,h,r,π,D,hcard,hr,hpi,he⟩:=average d hb hy i
  let ι:Γ ℚ_[q]→*cutGroup χ:=(atVertex q z).toMonoidHom.codRestrict _ hv
  let w:=π.comp ι
  have hw (g:Γ ℚ_[q]) (hg:InQ J (atVertex q z g)):w g=1:=
    hpi (ι g) (hz g hg) (hfix (ι g) ⟨J,hJ,hc,hg⟩ i)
  have hD (g:Γ ℚ_[q]) (hg:w g=1) : G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g ((2:ℕ)^e • ψ D)=(2:ℕ)^e • ψ D:=by
    have h₁:=congrArg ψ (he (ι g) hg).1
    change Triad.place α β (vertex q) z (G5.CTSk.act (stable α β) (twistedRes (vertex q) z g) ((2:ℕ)^e • D))=
      Triad.place α β (vertex q) z ((2:ℕ)^e • D) at h₁
    erw [Triad.place_act (vertex q) z g,map_nsmul] at h₁
    exact h₁
  have hcost:=(Triad.Odd.inertia_cost (p:=q) (α:=(α:ℚ_[q])) (β:=(β:ℚ_[q])) (ne_of_gt hq)
    (place_ne_zero (vertex q) (sm.pos.trans sm.lt).ne') (place_ne_zero (vertex q) sm.pos.ne') ((placeMap (vertex q)).injective.ne sm.lt.ne')).choose_spec
  obtain ⟨T,hT,heT⟩:=hcost z J j H w hcard hw e (ψ D) hD
  let N:=Nat.gcdA r (2^e)
  let k:=local_price sm hq
  refine ⟨N • T,zcomm₀ _ N hT,?_⟩
  intro g hg
  have h₁:=congrArg ψ (he (ι g) (hw g hg)).2
  change Triad.place α β (vertex q) z (G5.CTSk.act (stable α β) (twistedRes (vertex q) z g) D-D)=
    Triad.place α β (vertex q) z (r • Z (atVertex q z g) i) at h₁
  erw [map_sub,Triad.place_act (vertex q) z g,map_nsmul] at h₁
  have hz₁ : (2:ℕ)^e • ψ (Z (atVertex q z g) i)=0:=by
    rw [←map_nsmul,hy.thread.apt _ (hv g),map_zero]
  have hh : G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g T-T=(2:ℕ)^k • (r • ψ (Z (atVertex q z g) i)):=by
    rw [←h₁]
    exact heT g hg
  change G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g (N • T)-N • T=_
  rw [map_zsmul,←zsub₀]
  rw [show G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g T-T=_ from hh]
  have hall : (2:ℕ)^e • ((2:ℕ)^k • ψ (Z (atVertex q z g) i))=0:=by
    rw [nat_comm ((2:ℕ)^e) ((2:ℕ)^k),hz₁,nat_zero]
  have hlast:=odd_back hr _ hall
  rw [nat_comm r ((2:ℕ)^k)] at hlast
  exact hlast

theorem fixed_table {C:ℕ} (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (hs:q∈S) (z:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:ReciprocalSums.WeilPairing.FixedOdd.Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    (hy:TwistedDescent χ b e P Q Z) (hfix:Fixed χ q P) :
    paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • Z))
      {g | InQ J (atVertex q z g)}:=by
  let j₀:S:=⟨q,hs⟩
  have hq:2<q:=ReciprocalSums.DescentCohomology.Braid.old_gt hS j₀
  have hle:local_price sm hq ≤ C:=by
    apply le_trans _ hC
    letI : ∀i:S,Fact i.val.Prime:=fun i=>⟨(hS _ i.property).1⟩
    exact Finset.single_le_sum (f:=fun i:S=>local_price sm (ReciprocalSums.DescentCohomology.Braid.old_gt hS i))
      (fun _ _=>Nat.zero_le _) (mem_univ j₀)
  obtain ⟨l,hcl⟩:=Nat.exists_eq_add_of_le hle
  rw [hcl,add_comm,pow_add,mul_smul,restrict_times]
  apply paid.times
  choose T hT hT' using a_branch sm hq d hb z J H hv hz hy hfix
  refine ⟨T,hT,?_⟩
  intro g _ hg
  funext i
  rw [restrict_times]
  change (2:ℕ)^local_price sm hq • Triad.place α β (vertex q) z (Z (atVertex q z g) i)=
    G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g (T (i+b (atVertex q z g)))-T i
  rw [hz g hg,add_zero]
  exact (hT' i g hg).symm

theorem unramified (sm:RadicalFrame α β) (d:Base α β U χ τ)
    (hb:Motion (cutGroup χ) b) (hy:TwistedDescent χ b e P Q Z)
    (ho:¬q∣2) (hq:¬q∣Geometry.bad α β) (hfix:Fixed χ q P)
    (g:GI) (hg:g∈cutGroup χ) (hi:AtInertia q g) (hs:b g=0) : Z g=0:=by
  funext i
  obtain ⟨B,bB,fB,h,r,π,D,hcard,hr,hpi,he⟩:=average d hb hy i
  have h₁:= (he ⟨g,hg⟩ (hpi _ hs (hfix ⟨g,hg⟩ hi i))).2
  change G5.CTSk.act (stable α β) g D-D=r • Z g i at h₁
  have h₂:=(hy.thread.apt g hg i)
  have h₃:=Geometry.difference_at_odd (a:=e) sm ho hq hi D (by
    rw [h₁,nat_comm ((2:ℕ)^e) r,h₂,nat_zero])
  have H:=odd_back hr _ h₂
  rw [←h₁,h₃,smul_zero] at H
  exact H.symm

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
