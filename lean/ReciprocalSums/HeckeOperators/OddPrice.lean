import ReciprocalSums.HeckeOperators.OddTrace
import ReciprocalSums.PrincipalSeries.Price
import ReciprocalSums.Modularity.CrossB
/-! Transfer each actual odd trace through the *same* inertia branch.
Only the fixed odd place contributes a cost, independent of precision,
addresses, orbit size, and the new auxiliary primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
variable {χ:Quad ℚ} {m ε:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom m)} {τ:GI}
    {P Q:I→Geom m} {Z:GI→I→Geom m}

def Fixed (χ:Quad ℚ) (q:ℕ) [Fact q.Prime] (P:I→Geom m) : Prop:=
  ∀g:cutGroup χ,AtInertia q g.val→∀i,∃n:ℕ, Odd n ∧ move m (g^n) (P i)=P i

def local_price (sm:Sample K ε m) (hq:2<q) : ℕ:=
  (ReciprocalSums.EllipticCurves.Tower.Binary.Odd.inertia_cost (p:=q) (ne_of_gt hq)
    (sample_at (p:=q) sm).1 (sample_at (p:=q) sm).2).choose

def table_floor (sm:Sample K ε m) (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S, local_price sm (old_gt hS j)

theorem a_branch (sm:Sample K ε m) (hq:2<q)
    (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (z:GI) (J:Ideal ZI) [hJ:J.IsPrime] [hc:CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    (hy:TwistedDescent χ b e P Q Z) (hfix:Fixed χ q P) (i:I) :
    ∃T:Geom (m:ℚ_[q]), (2:ℕ)^e • T=0 ∧ ∀g:Γ ℚ_[q],InQ J (atVertex q z g)→
      act (m:ℚ_[q]) g T-T=(2:ℕ)^local_price sm hq •
        twistedPoint (vertex q) z m (Z (atVertex q z g) i):=by
  let ψ:=twistedPoint (vertex q) z m
  obtain ⟨B,bB,fB,h,r,π,D,hcard,hr,hpi,he⟩:=average d hb hy i
  let ι:Γ ℚ_[q]→*cutGroup χ:=(atVertex q z).toMonoidHom.codRestrict _ hv
  let w:=π.comp ι
  have hw (g:Γ ℚ_[q]) (hg:InQ J (atVertex q z g)):w g=1:=
    hpi (ι g) (hz g hg) (hfix (ι g) ⟨J,hJ,hc,hg⟩ i)
  have hD (g:Γ ℚ_[q]) (hg:w g=1) : act (m:ℚ_[q]) g ((2:ℕ)^e • ψ D)=(2:ℕ)^e • ψ D:=by
    have h₁:=congrArg ψ (he (ι g) hg).1
    change twistedPoint (vertex q) z m (act m (twistedRes (vertex q) z g) ((2:ℕ)^e • D))=
      twistedPoint (vertex q) z m ((2:ℕ)^e • D) at h₁
    erw [twisted_action (vertex q) z g,map_nsmul] at h₁
    exact h₁
  have hcost:=(ReciprocalSums.EllipticCurves.Tower.Binary.Odd.inertia_cost (p:=q) (ne_of_gt hq)
    (sample_at (p:=q) sm).1 (sample_at (p:=q) sm).2).choose_spec
  obtain ⟨T,hT,heT⟩:=hcost z J j H w hcard hw e (ψ D) hD
  let N:=Nat.gcdA r (2^e)
  let k:=local_price sm hq
  refine ⟨N • T,by rw [smul_comm,hT,smul_zero],?_⟩
  intro g hg
  have h₁:=congrArg ψ (he (ι g) (hw g hg)).2
  change twistedPoint (vertex q) z m (act m (twistedRes (vertex q) z g) D-D)=
    twistedPoint (vertex q) z m (r • Z (atVertex q z g) i) at h₁
  erw [map_sub,twisted_action (vertex q) z g,map_nsmul] at h₁
  have hz₁ : (2:ℕ)^e • ψ (Z (atVertex q z g) i)=0:=by
    rw [←map_nsmul,hy.thread.apt _ (hv g),map_zero]
  have hh : act (m:ℚ_[q]) g T-T=(2:ℕ)^k • (r • ψ (Z (atVertex q z g) i)):=by
    rw [←h₁]
    exact heT g hg
  change actHom (m:ℚ_[q]) g (N • T)-N • T=_
  rw [map_zsmul,←smul_sub]
  rw [show actHom (m:ℚ_[q]) g T-T=_ from hh]
  have hall : (2:ℕ)^e • ((2:ℕ)^k • ψ (Z (atVertex q z g) i))=0:=by
    rw [smul_comm ((2:ℕ)^e) ((2:ℕ)^k),hz₁,smul_zero]
  have hlast:=odd_back hr _ hall
  rw [smul_comm r ((2:ℕ)^k)] at hlast
  exact hlast

theorem fixed_table {C:ℕ} (sm:Sample K ε m) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (hs:q∈S) (z:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    (hy:TwistedDescent χ b e P Q Z) (hfix:Fixed χ q P) :
    paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • Z))
      {g | InQ J (atVertex q z g)}:=by
  let j₀:S:=⟨q,hs⟩
  have hq:2<q:=old_gt hS j₀
  have hle:local_price sm hq ≤ C:=by
    apply le_trans _ hC
    letI : ∀i:S,Fact i.val.Prime:=fun i=>⟨(hS _ i.property).1⟩
    exact Finset.single_le_sum (f:=fun i:S=>local_price sm (old_gt hS i))
      (fun _ _=>Nat.zero_le _) (mem_univ j₀)
  obtain ⟨l,hcl⟩:=Nat.exists_eq_add_of_le hle
  rw [hcl,add_comm,pow_add,mul_smul,restrict_times]
  apply paid.times
  choose T hT hT' using a_branch sm hq d hb z J H hv hz hy hfix
  refine ⟨T,hT,?_⟩
  intro g _ hg
  funext i
  rw [restrict_times]
  change (2:ℕ)^local_price sm hq • twistedPoint (vertex q) z m (Z (atVertex q z g) i)=
    act (m:ℚ_[q]) g (T (i+b (atVertex q z g)))-T i
  rw [hz g hg,add_zero]
  exact (hT' i g hg).symm

theorem unramified (sm:Sample K ε m) (d:Base m U χ τ)
    (hb:Motion (cutGroup χ) b) (hy:TwistedDescent χ b e P Q Z)
    (ho:¬q∣2) (hq:¬q∣bad m) (hfix:Fixed χ q P)
    (g:GI) (hg:g∈cutGroup χ) (hi:AtInertia q g) (hs:b g=0) : Z g=0:=by
  funext i
  obtain ⟨B,bB,fB,h,r,π,D,hcard,hr,hpi,he⟩:=average d hb hy i
  have h₁:= (he ⟨g,hg⟩ (hpi _ hs (hfix ⟨g,hg⟩ hi i))).2
  change act m g D-D=r • Z g i at h₁
  have h₂:=(hy.thread.apt g hg i)
  have h₃:=Clocks.difference_at_odd (a:=e) sm ho hq hi D (by
    rw [h₁,smul_comm ((2:ℕ)^e) r,h₂,smul_zero])
  have H:=odd_back hr _ h₂
  rw [←h₁,h₃,smul_zero] at H
  exact H.symm

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
