import ReciprocalSums.PrincipalSeries.Bill
import ReciprocalSums.LocalOperators.Ration
import ReciprocalSums.LocalOperators.Ports
import ReciprocalSums.LocalOperators.Prices
import ReciprocalSums.WeilPairing.QuarterAt
import ReciprocalSums.WeilPairing.Opposite
import ReciprocalSums.WeilPairing.QuadraticVertex
import ReciprocalSums.Descent.QuadraticPairs.OddCost
import ReciprocalSums.LocalOperators.Rudder
import ReciprocalSums.PrincipalSeries.ChordLite

/-! One actual split odd place: read the singular
coordinate once over the full lattice. The witness on division points
and that for the strict row live at exactly the same prime of ZI.
Constants predate the division index, the moving clock and the family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {I:Type} [AddCommGroup I]
    {q:ℕ} [hqq:Fact q.Prime] {d:GI}

lemma dock_sub {X Y:Tape (m:cutField χ) (Q.raised k)}
    (hx:Strict (m:cutField χ) s v B F (Q.raised k) e X)
    (hy:Strict (m:cutField χ) s v B F (Q.raised k) e Y):
    dock A i q d (hx.difference hy)=dock A i q d hx-dock A i q d hy:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change twistedPoint (vertex q) d m (abroad i m
    (X (A.pull (atVertex q d g)) x-Y (A.pull (atVertex q d g)) x))=_
  rw [map_sub,map_sub]
  rfl

def vessel (q:ℕ) [Fact q.Prime] (d:GI) (D:I→Geom m) (j:I):Geom (m:ℚ_[q]):=
  twistedPoint (vertex q) d m (D j)

lemma vessel_actual {D:I→Geom m} {b:GI→I}
    (hs:∀g,atVertex q d g∈cutGroup χ)
    (hy:Thread (cutGroup χ) b e (shiftedPair m b D)):
    ∀g:Γ ℚ_[q],∀j:I,act (m:ℚ_[q]) g ((2:ℕ)^e •
      vessel q d D (j+(b ∘ atVertex q d) g))=(2:ℕ)^e • vessel q d D j:=by
  intro g j
  have ht:=(hy.at_place (vertex q) d).apt g (hs g) j
  change (2:ℕ)^e • twistedPoint (vertex q) d m
    (act m (twistedRes (vertex q) d g) (D (j+b (atVertex q d g)))-D j)=0 at ht
  rw [map_sub] at ht
  erw [twisted_action (vertex q) d g,smul_sub,sub_eq_zero] at ht
  change actHom (m:ℚ_[q]) g _=_
  rw [map_nsmul]
  exact ht

theorem vessel_price (sm:Sample K ε m) (hq:2<q):
    ∃u:ℕ,∀(d:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
      (j:AA→+*PadicAlgCl q),Branch q d J j→
    ∀{I:Type} [AddCommGroup I] [Finite I] {h:ℕ} {b:GI→I},
      Nat.card I=2^h→Motion (cutGroup χ) b→
      (∀g,atVertex q d g∈cutGroup χ)→
      (∀g,InQ J (atVertex q d g)→b (atVertex q d g)=0)→
    ∀{e:ℕ} {D:I→Geom m}, Thread (cutGroup χ) b e (shiftedPair m b D)→
      paid (subPlace (cutGroup χ) q d) (b ∘ atVertex q d) e
        (restrictAt (vertex q) d ((2:ℕ)^u • shiftedPair m b D))
        {g | InQ J (atVertex q d g)}:=by
  obtain ⟨hm,hl⟩:=sample_at (p:=q) sm
  obtain ⟨u,hu⟩:=inertia_rows (p:=q) (by omega) hm hl
  refine ⟨u,?_⟩
  intro d J hJ hchar j H I aI fi h b hi hb hs hz e D hy
  have ht:=hb.rotor_at hs
  obtain ⟨x,hx,hx'⟩:=hu d J j H (b ∘ atVertex q d) hi ht.add hz e
    (vessel q d D) (vessel_actual hs hy)
  refine ⟨x,hx,?_⟩
  intro g _ hg
  funext l
  rw [restrict_times]
  change (2:ℕ)^u • twistedPoint (vertex q) d m
    (act m (twistedRes (vertex q) d g) (D (l+b (atVertex q d g)))-D l)=_
  rw [map_sub]
  erw [twisted_action (vertex q) d g]
  exact (hx' g hg l).symm

theorem old_invoice (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:Sample K ε m) (hq:2<q)
    (hk:0<k) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:PowerSeries (Store n)) (hn:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P≠0):
    let ν:=multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P)
    ∃C₀ C₁:ℕ,∀(d:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
      (j:AA→+*PadicAlgCl q) (f:Γ ℚ_[q]),Branch q d J j→Chosen q d J f→
    ∀{I:Type} [AddCommGroup I] [Finite I] {h e:ℕ} {b:GI→I} {a:I→Q.space k},
      Nat.card I=2^h→Motion (cutGroup χ) b→Wave e a→
      (∀g,atVertex q d g∈cutGroup χ)→
      (∀g,InQ J (atVertex q d g)→b (atVertex q d g)=0)→
      ((2:Q.space k)^e∣localEuler m q (a (b (atVertex q d f)))-φ P)→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom m},
      Thread (cutGroup χ) b e (shiftedPair m b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀l,Strict (m:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*ν))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀C:ℕ,C₀≤C→
      Invoice (cutGroup χ) b e C (strand A i m a (X l-X l') c) (shiftedPair m b D) q d:=by
  intro ν
  obtain ⟨u,hu⟩:=vessel_price (χ:=χ) sm hq
  obtain ⟨v,hv⟩:=clock_read_at sm hq
  obtain ⟨M,hM⟩:=Q.ann_price hk hp φ hφ h0 P hn
  obtain ⟨bas⟩:=Q.register k
  refine ⟨v+u,M,?_⟩
  intro d J hJ hj j f H hf I aI fi h e b a hi hb ha hs hz hh s w hw B F D hy ι fι X hx
  have ht:=hb.rotor_at hs
  let T:=fun l=>dock A i q d (hx l)
  obtain ⟨z,hz',hread⟩:=hv H hf bas ha ht hz T
    (fun l=>dock_law A he (hx l) ha hs ht hw) (fun l=>dock_near A (hx l) bas)
  obtain ⟨key,hkey⟩:=hM e _ hh z hz'
  refine ⟨key,?_⟩
  intro l l' hl c C hc
  have hY:=hu d J j H hi hb hs hz hy
  refine ⟨v,u,hc,Or.inr ⟨J,hJ,hj,H.stable,?_,hY⟩⟩
  obtain ⟨y,h⟩:=hread l l' (hkey l l' hl)
  refine pier A ((hx l).difference (hx l')) ha ht ⟨y,?_⟩ c
  intro g hg
  rw [dock_sub A Q]
  exact h g hg

end ReciprocalSums.DescentCohomology.Braid
end

/-! Each old split prime has two actual embeddings.
Pay once for each, then transport the cleared cup around the whole
double coset by equivariance, with no additional cardinality loss. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {I:Type} [AddCommGroup I]
    {q:ℕ} [hqq:Fact q.Prime] {d:GI}


theorem join_key {ι:Type} {a b c d e:ℕ}
    (x:ι→Fin (2^(e*a+c))) (y:ι→Fin (2^(e*b+d))) :
    ∃z:ι→Fin (2^(e*(a+b)+(c+d))),∀i j,z i=z j→x i=x j ∧ y i=y j:=by
  let f:Fin (2^(e*a+c))×Fin (2^(e*b+d))≃Fin (2^(e*(a+b)+(c+d))):=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,←pow_add]
      congr 1
      ring)
  exact ⟨fun i=>f (x i,y i),fun i j h=>Prod.mk.inj (f.injective h)⟩

def side (d x:GI) (r:Bool):GI:=if r then d*x else x

theorem Invoice.pair_at {I:Type} [AddCommGroup I] {b:GI→I}
    {X Y:GI→I→Geom m} {C:ℕ} {x:GI}
    (hb:Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hneg:χ d≠1)
    (h:Invoice (cutGroup χ) b e C X Y q x)
    (h':Invoice (cutGroup χ) b e C X Y q (d*x)) (z:GI):
    Invoice (cutGroup χ) b e C X Y q z:=by
  have hz:χ (z*x⁻¹)=1 ∨ χ (z*x⁻¹)=χ d:=by
    rcases Int.units_eq_one_or (χ (z*x⁻¹)) with hl|hl
    · exact Or.inl hl
    exact Or.inr (hl.trans ((Int.units_eq_one_or (χ d)).resolve_left hneg).symm)
  rw [map_mul,map_inv] at hz
  rcases hz with hz|hz
  · exact h.turn hb hx hy (mul_inv_eq_one.mp hz)
  exact h'.turn hb hx hy (by
    rw [map_mul,←hz,inv_mul_cancel_right])

def exposure {n:ℕ} (p:ArithmeticFiber n) (P:Bool→PowerSeries (Store n)) : ℕ :=
  multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P false))+
  multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P true))


theorem twin_charge (x₀:GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:Sample K ε m) (hq:2<q)
    (hk:0<k) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:Bool→PowerSeries (Store n))
    (hn:∀t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P t)≠0) :
    ∃C₀ C₁:ℕ,∀{I:Type} [AddCommGroup I] [Finite I] {h e:ℕ} {b:GI→I} {a:I→Q.space k},
      Nat.card I=2^h→Motion (cutGroup χ) b→Wave e a→
      (∀z g,atVertex q z g∈cutGroup χ)→
      (∀z (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q],∀g,InQ J (atVertex q z g)→
        b (atVertex q z g)=0)→
      (∀t:Bool,∃f:Γ ℚ_[q],(∀{J:Ideal ZI} [J.IsPrime] [CharP (ZI ⧸ J) q]
          {j:AA→+*PadicAlgCl q}, Branch q (side d x₀ t) J j→Chosen q (side d x₀ t) J f)∧
        (2:Q.space k)^e∣localEuler m q (a (b (atVertex q (side d x₀ t) f)))-φ (P t))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom m},
      Thread (cutGroup χ) b e (shiftedPair m b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀l,Strict (m:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*exposure p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀C:ℕ,C₀≤C→∀z:GI,
      Invoice (cutGroup χ) b e C (strand A i m a (X l-X l') c) (shiftedPair m b D) q z:=by
  obtain ⟨c₀,c₁,h₀⟩:=old_invoice A Q he sm hq hk hp φ hφ h0 (P false) (hn false)
  obtain ⟨d₀,d₁,h₁⟩:=old_invoice A Q he sm hq hk hp φ hφ h0 (P true) (hn true)
  refine ⟨max c₀ d₀,c₁+d₁,?_⟩
  intro I aI fi h e b a hi hb ha hs hz hf s w hw B F D hy ι fι X hx
  obtain ⟨J,hJ,hj,j,H⟩:=branch (r:=q) x₀
  obtain ⟨J',hJ',hj',j',H'⟩:=branch (r:=q) (d*x₀)
  obtain ⟨f,hf₀,hdiv⟩:=hf false
  obtain ⟨g,hf₁,hdiv'⟩:=hf true
  obtain ⟨x,hx'⟩:=h₀ x₀ J j f H (hf₀ H) hi hb ha (hs x₀) (hz x₀ J) hdiv hw hy hx
  obtain ⟨y,hy'⟩:=h₁ (d*x₀) J' j' g H' (hf₁ H') hi hb ha (hs (d*x₀)) (hz (d*x₀) J') hdiv' hw hy hx
  obtain ⟨u,hu⟩:=join_key x y
  rw [exposure,Nat.mul_add,Nat.mul_add]
  refine ⟨u,?_⟩
  intro l l' heq c C hc z
  have ht:=strand_thread A he ⟨ha.origin,ha.shift⟩ ((hx l).difference (hx l')) hw c
  obtain ⟨hxl,hyl⟩:=hu l l' heq
  exact Invoice.pair_at hb ht hy hd (hx' l l' hxl c C (le_trans (le_max_left _ _) hc))
    (hy' l l' hyl c C (le_trans (le_max_right _ _) hc)) z

end ReciprocalSums.DescentCohomology.Braid
end

/-! Pay the sum, not the maximum times the number of
places: take the dependent product of the actual two-sided observation
labels. The payment exponent is fixed before the clock and precision. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology Pointwise

theorem key_product {J ι:Type} [Fintype J] {e f g:ℕ} (r c:J→ℕ)
    (x:∀j:J,ι→Fin (2^(e*(f*(g*r j))+c j))) :
    ∃y:ι→Fin (2^(e*(f*(g*∑j,r j))+∑j,c j)),
      ∀i l,y i=y l→∀j,x j i=x j l:=by
  let u:(∀j:J,Fin (2^(e*(f*(g*r j))+c j)))≃Fin (2^(e*(f*(g*∑j,r j))+∑j,c j)):=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_pi,Fintype.card_fin]
      simp only [Fintype.card_fin]
      rw [prod_pow_eq_pow_sum,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum])
  exact ⟨fun i=>u (fun j=>x j i),fun i l h=>congrFun (u.injective h)⟩

local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI}

def levy {n:ℕ} (p:ArithmeticFiber n) (P:S→Bool→PowerSeries (Store n)):ℕ:=
  ∑j,exposure p (P j)

def inSync {I V:Type} [CommRing V] (d x:GI) (e q:ℕ) [Fact q.Prime]
    (m:ℚ) (a:I→V) (b:GI→I) (y:Bool→V):Prop:=
  ∀t:Bool,∃f:Γ ℚ_[q],(∀{J:Ideal ZI} [J.IsPrime] [CharP (ZI ⧸ J) q]
          {j:AA→+*PadicAlgCl q}, Branch q (side d x t) J j→Chosen q (side d x t) J f)∧
        (2:V)^e∣localEuler m q (a (b (atVertex q (side d x t) f)))-y t

theorem aggregate (x:S→GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:Sample K ε m)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hk:0<k) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:S→Bool→PowerSeries (Store n))
    (hn:∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) :
    ∃C₀ C₁:ℕ,1≤C₀ ∧ ∀{I:Type} [AddCommGroup I] [Finite I] {h e:ℕ} {b:GI→I} {a:I→Q.space k},
      Nat.card I=2^h→Motion (cutGroup χ) b→Wave e a→
      (∀q:ℕ,∀[Fact q.Prime],q∈S→∀z g,atVertex q z g∈cutGroup χ)→
      (∀q:ℕ,∀[Fact q.Prime],q∈S→
        ∀z (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q],∀g,InQ J (atVertex q z g)→
          b (atVertex q z g)=0)→
      (∀j:S,∀[Fact j.val.Prime],inSync d (x j) e j.val m a b (φ ∘ P j))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom m},
      Thread (cutGroup χ) b e (shiftedPair m b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀l,Strict (m:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*levy p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀q:ℕ,∀[Fact q.Prime],q∈S→∀z:GI,
      Invoice (cutGroup χ) b e C₀ (strand A i m a (X l-X l') c) (shiftedPair m b D) q z:=by
  letI inst : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  have hq (j:S):2<j.val:=by
    have h:=(hS _ j.property).1.two_le
    have h':j.val≠2:=fun t=>(hS _ j.property).2 (dvd_of_eq t)
    omega
  choose cost extra hh using fun j:S=>twin_charge A Q (x j) hd he sm (hq j) hk hp φ hφ h0 (P j) (hn j)
  let C:=1+∑j,cost j
  refine ⟨C,∑j,extra j,Nat.le_add_right _ _,?_⟩
  intro I aI fi h e b a hi hb ha hs hz hf s w hw B F D hy ι fι X hx
  choose key hkey using fun j:S=>hh j hi hb ha (hs _ j.property) (hz _ j.property)
    (hf j) hw hy hx
  obtain ⟨z,hz'⟩:=key_product (e:=e) (f:=2^n) (g:=Q.test.natDegree)
    (fun j=>exposure p (P j)) extra key
  have hu (j:S):cost j≤C:=
    (single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) (mem_univ j)).trans
      (Nat.le_add_left _ _)
  refine ⟨z,?_⟩
  intro l l' heq c q hq' hqs a'
  let j:S:=⟨q,hqs⟩
  have hs' := hz' l l' heq j
  exact hkey j l l' hs' c C (hu j) a'

end ReciprocalSums.DescentCohomology.Braid
end

/-! The restrictions of this particular signed clock
vanish on every old inertia group. The very same moduli suffice for
all remaining places and a single normalized ordinary residue. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

theorem old_roll_zero (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (hs:q∈S) (ho:¬q∣2) (hr:¬q∣r) (z:GI)
    (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q] (g:Γ ℚ_[q])
    (hg:InQ J (atVertex q z g)) (u:Oˣ) (n:ℕ):
    roll θ r ψ u n (atVertex q z g)=0:=by
  have ha:=old_vertex (Center.cut_open χ) hθ hs z g
  obtain ⟨ht,hv⟩:=old_zero ho hr hθ hψ hg ha
  rw [roll_value u n _ ha]
  change (PadicInt.toZModPow (n+1) (u.val*(θ ⟨_,ha⟩).toAdd),(ψ ⟨_,ha⟩).toAdd)=_
  rw [ht,hv]
  simp

theorem border (x:S→GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:Sample K ε m)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hn:3≤n) (hk:0<k) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:S→Bool→PowerSeries (Store n))
    (hP:∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃C₀ C₁:ℕ,∀e:ℕ,∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    (∀q∈S,¬q∣r)→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→Wave e a→
    (∀j:S,∀[Fact j.val.Prime],inSync d (x j) e j.val m a b (φ ∘ P j))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:Address n (height r)→Geom m},
      Thread (cutGroup χ) b e (shiftedPair m b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀l,Strict (m:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*levy p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀q:ℕ,∀[Fact q.Prime],q≠2→∀z:GI,
      q∈S ∨ q=r→Invoice (cutGroup χ) b e C₀
        (strand A i m a (X l-X l') c) (shiftedPair m b D) q z:=by

  obtain ⟨C,M,hC,hbulk⟩:=aggregate A Q x hd he sm hS hk hp φ hφ h0 P hP
  refine ⟨C,M,?_⟩
  intro e
  obtain ⟨w,hw⟩:=moving_invoice A Q (C:=C) hn hk e he hχ hθ hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd' hrs ψ g t hg hv ht hs b a hb ha hf s w' hw' B F D hy ι fι X hx
  have hk':Nat.card (Address n (height r))=2^(n+1+height r):=by
    rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,ZMod.card,←pow_add]
  obtain ⟨key,hkey⟩:=hbulk hk' hb ha
    (fun _ _ hq=>old_vertex (Center.cut_open χ) hθ hq)
    (fun q _ hq z J _ _ g hg=>old_roll_zero hθ hs hq (hS q hq).2 (hrs q hq) z J g hg u n)
    hf hw' hy hx
  refine ⟨key,?_⟩
  intro l l' heq c q hq _ z h
  rcases h with h|rfl
  · exact hkey l l' heq c q h z
  · exact hw hh ho hd' hg hv ht hs hb hw' ((hx l).difference (hx l')) _ z c hC

end ReciprocalSums.DescentCohomology.Braid
end

/-! Exact reversal of the physical unit change of
coordinate, evaluated along one fixed horizontal prime. The tame
argument is a 2-adic limit on the given ultrafilter. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink PowerSeries
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Selmer ReciprocalSums.DescentCohomology.Braid ReciprocalSums.Frobenius ReciprocalSums.WeilPairing.FixedOdd
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:Oˣ) {k:ℕ}
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ}

include hφ in
theorem tooth_short {e b:ℕ} (x:I (n+1)×O)
    (ht:(2:L.space k)^e∣(1+AdjoinRoot.root (L.raised k))^(2^b:ℕ)-1):
    (2:L.space k)^e∣L.phaseI k b (x.1,PadicInt.toZModPow b x.2)-
      φ (wheel n (toothLimit x)):=by
  let g:=L.readRow φ
  have hg:(2:L.space k)^e∣g (wrap b):=by
    rw [wrap,map_sub,map_pow,map_one]
    change (2:L.space k)^e∣φ (wheel n (C (1+PowerSeries.X)))^(2^b:ℕ)-1
    rwa [L.read_tame φ hφ]
  have h:=hg.trans (map_dvd g (stride_at x.2 b))
  rw [map_sub,map_pow,←dvd_neg,neg_sub] at h
  rw [toothLimit,map_mul,map_mul,map_pow,map_pow,L.read_dyadic φ hφ]
  have hg':g (1+PowerSeries.X)=1+AdjoinRoot.root (L.raised k):=L.read_tame φ hφ
  rw [hg'] at h
  simp only [phaseI,ray,map_pow]
  rw [←sub_mul]
  exact dvd_mul_of_dvd_left h _

include hφ in
theorem tooth_clock (hk:0<k) (e:ℕ) (hh:Tendsto (fun j=>height (r j)) U₀ atTop)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (η:∀j,cutGroup χ→*Digit (height (r j)))
    (g:cutGroup χ):
    ∀ᶠ j in U₀,(2:L.space k)^e∣
      L.unbeam u k (height (r j)) (roll θ (r j) (η j) u n g.val)-
      φ (wheel n (toothLimit (Pulse.oldTooth θ η U₀ n g))):=by
  obtain ⟨b,hb,ht⟩:=((L.unbeam_keep u hk e).and (L.turns hk e)).exists
  filter_upwards [hh.eventually (eventually_ge_atTop b),
    Pulse.trimAt_limit u θ η U₀ n b g] with j hj hs
  rw [roll_value u n g.val g.property]
  let z:=Pulse.trimAt u θ (η j) n g
  let y:=Pulse.oldTooth θ η U₀ n g
  change (2:L.space k)^e ∣ L.unbeam u k (height (r j)) z - φ (wheel n (toothLimit y))
  rw [←sub_add_sub_cancel (L.unbeam u k (height (r j)) z) (L.unbeam u k b (keep (n+1) hj z)) (φ (wheel n (toothLimit y)))]
  apply dvd_add (hb _ hj z)
  have he:relabel (n+1) b u (keep (n+1) hj z)=(y.1,PadicInt.toZModPow b y.2):=hs hj
  change (2:L.space k)^e∣L.phaseI k b (relabel (n+1) b u (keep (n+1) hj z))-
    φ (wheel n (toothLimit y))
  rw [he]
  exact L.tooth_short φ hφ y ht

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! Transport the numerator at both true Frobenius
labels along the same evaluation; no interchange of iterated limits. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Selmer ReciprocalSums.DescentCohomology.Braid ReciprocalSums.Frobenius ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:Oˣ) {k:ℕ}
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ} {q:ℕ} [Fact q.Prime]

theorem local_map {R A:Type} [CommRing R] [CommRing A] (f:R→+*A)
    (m:ℚ) (x:R):f (localEuler m q x)=localEuler m q (f x):=by
  unfold localEuler
  split
  · unfold badEuler
    split
    · rw [map_one]
    · rw [map_sub,map_natCast,map_mul,map_intCast]
  · simp only [goodEuler,map_add,map_sub,map_natCast,map_mul,map_intCast,map_pow]

theorem local_diff {R:Type} [CommRing R] (m:ℚ) (q:ℕ) [Fact q.Prime]
    {x y t:R} (h:t∣x-y):
    t∣localEuler m q x-localEuler m q y:=by
  let J:Ideal R:=Ideal.span {t}
  let f:=Ideal.Quotient.mk J
  have hf (z:R):t∣z ↔ f z=0:=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  apply (hf _).mpr
  rw [map_sub,local_map,local_map]
  have he:=(hf _).mp h
  rw [map_sub,sub_eq_zero] at he
  rw [he,sub_self]

include hφ in
theorem tooth_euler (hk:0<k) (e:ℕ) (hh:Tendsto (fun j=>height (r j)) U₀ atTop)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (η:∀j,cutGroup χ→*Digit (height (r j)))
    (g:cutGroup χ) (m:ℚ) (q:ℕ) [Fact q.Prime]:
    ∀ᶠ j in U₀,(2:L.space k)^e∣
      localEuler m q (L.unbeam u k (height (r j)) (roll θ (r j) (η j) u n g.val))-
      φ (wheel n (localEuler m q (toothLimit (Pulse.oldTooth θ η U₀ n g)))):=by
  filter_upwards [L.tooth_clock u φ hφ hk e hh θ η g] with j hj
  rw [local_map,local_map]
  exact local_diff m q hj

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! One limit for all old primes and both conjugate
branches. At every fixed height-one prime, a genuine product
divisibility pays the sum of the valuations and keeps each factor
nonzero. No nonvanishing is extrapolated from a finite-level value. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Limit Finset
open scoped Classical
local notation "O" => ℤ_[2]

variable {S:Finset ℕ} {n k:ℕ} {p:ArithmeticFiber n}

theorem divisor_cost {R:Type} [CommRing R] [IsDomain R]
    {J:Type} [Fintype J] {p y:R} (hp:Prime p) (hy:y≠0)
    (hm:FiniteMultiplicity p y)
    (x:J→R) (hx:(∏j,x j)∣y):
    (∀j,x j≠0) ∧ ∑j,multiplicity p (x j) ≤ multiplicity p y:=by
  have hn:∀j,x j≠0:=fun j=>ne_zero_of_dvd_ne_zero hy
    ((dvd_prod_of_mem x (mem_univ j)).trans hx)
  refine ⟨hn,?_⟩
  have he:=emultiplicity_le_emultiplicity_of_dvd_right (a:=p) hx
  rw [Finset.emultiplicity_prod hp,hm.emultiplicity_eq_multiplicity] at he
  have ht (j:J):FiniteMultiplicity p (x j):=
    FiniteMultiplicity.of_dvd ((dvd_prod_of_mem x (mem_univ j)).trans hx) hm
  simp only [fun j=>(ht j).emultiplicity_eq_multiplicity] at he
  exact_mod_cast he

variable [hinst:∀j:S,Fact j.val.Prime]
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (η:∀j,cutGroup χ→*Digit (height (r j))) (d:GI)
    (x:S→GI) (f:∀j:S,Γ ℚ_[j.val])
    (hc:∀j:S,∀t:Bool,atVertex j.val (side d (x j) t) (f j)∈cutGroup χ)

def twinSeries (m:ℚ) (n:ℕ) (U₀:Ultrafilter ℕ)
    (hc:∀j:S,∀t:Bool,atVertex j.val (side d (x j) t) (f j)∈cutGroup χ)
    (j:S) (t:Bool):PowerSeries (Store n):=
  wheel n (localEuler m j.val
    (toothLimit (Pulse.oldTooth θ η U₀ n ⟨_,hc j t⟩)))

theorem twin_sync (m:ℚ) (u:Oˣ)
    (hcom:∀j:S,∀{z:GI} {J:Ideal ZI} {ι:AA→+*PadicAlgCl j.val},
      Branch j.val z J ι→Chosen j.val z J (f j))
    (Q:Lens p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (e:ℕ) (hh:Tendsto (fun i=>height (r i)) U₀ atTop):
    ∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val m (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ twinSeries θ η d x f m n U₀ hc j):=by
  apply eventually_all.mpr
  intro j
  have hz:∀t:Bool,∀ᶠ i in U₀,(2:Q.space k)^e∣localEuler m j.val
      (Q.unbeam u k (height (r i)) (roll θ (r i) (η i) u n
        (atVertex j.val (side d (x j) t) (f j))))-φ (twinSeries θ η d x f m n U₀ hc j t):=
    fun t=>Q.tooth_euler u φ hφ hk e hh θ η ⟨_,hc j t⟩ m j.val
  filter_upwards [eventually_all.mpr hz] with i hi hj t
  exact ⟨f j,fun H=>hcom j H,hi t⟩

omit hinst in
theorem levy_paid (hp:Prime p) (P:S→Bool→PowerSeries (Store n))
    (Y:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))∣Y t):
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    levy p P ≤ multiplicity p (Y false)+multiplicity p (Y true):=by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have h (t:Bool):=divisor_cost hp (hy t) (FiniteMultiplicity.of_prime_left hp (hy t))
    (fun j:S=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)) (hd t)
  refine ⟨fun j t=>(h t).1 j,?_⟩
  simp only [levy,exposure,Finset.sum_add_distrib]
  exact Nat.add_le_add (h false).2 (h true).2

theorem twins_paid (m:ℚ) (u:Oˣ)
    (hcom:∀j:S,∀{z:GI} {J:Ideal ZI} {ι:AA→+*PadicAlgCl j.val},
      Branch j.val z J ι→Chosen j.val z J (f j))
    (Q:Lens p) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (hh:Tendsto (fun i=>height (r i)) U₀ atTop)
    (Y:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (twinSeries θ η d x f m n U₀ hc j t))∣Y t):
    ∃P:S→Bool→PowerSeries (Store n),
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    levy p P ≤ multiplicity p (Y false)+multiplicity p (Y true) ∧
    ∀e:ℕ,∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val m (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ P j):=by
  have ht:=levy_paid hp _ Y hy hd
  exact ⟨_,ht.1,ht.2,fun e=>twin_sync θ η d x f hc m u hcom Q φ hφ hk e hh⟩

end ReciprocalSums.DescentCohomology.Braid
end

/-! Count both contributions at once: the cost of
discarding the odd places and the two undepleted physical factors.
All products and all lengths are at one and the same horizontal
prime. No comparison with the conjugate prime is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Limit Finset
open scoped Classical
local notation "O" => ℤ_[2]
variable {S:Finset ℕ} {n k:ℕ} {p:ArithmeticFiber n}

theorem debit_one {R:Type} [CommRing R] [IsDomain R] {p y z w:R}
    (hp:Prime p) (hy:y≠0) (hm:FiniteMultiplicity p y)
    (h:w*z∣y):
    w≠0 ∧ z≠0 ∧ multiplicity p w + multiplicity p z ≤ multiplicity p y:=by
  have hv:=mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero hy h)
  have hd:=emultiplicity_le_emultiplicity_of_dvd_right (a:=p) h
  have hf:=FiniteMultiplicity.of_dvd h hm
  rw [hm.emultiplicity_eq_multiplicity,hf.emultiplicity_eq_multiplicity,
    multiplicity_mul hp hf] at hd
  exact ⟨hv.1,hv.2,by exact_mod_cast hd⟩

theorem debit_both (hp:Prime p) (P:S→Bool→PowerSeries (Store n))
    (Y Z:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))*Z t∣Y t):
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    (∀t,Z t≠0) ∧
    levy p P+(multiplicity p (Z false)+multiplicity p (Z true))≤
      multiplicity p (Y false)+multiplicity p (Y true):=by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have h (t:Bool):=debit_one hp (hy t) (FiniteMultiplicity.of_prime_left hp (hy t)) (hd t)
  obtain ⟨hn,hc⟩:=levy_paid hp P _ (fun t=>(h t).1) (fun _=>dvd_refl _)
  refine ⟨hn,fun t=>(h t).2.1,?_⟩
  refine (Nat.add_le_add hc (le_refl _)).trans ?_
  rw [add_add_add_comm]
  exact Nat.add_le_add (h false).2.2 (h true).2.2

variable [∀j:S,Fact j.val.Prime]
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {η:∀j,cutGroup χ→*Digit (height (r j))}
    {f g:ℕ→cutGroup χ} {m:ℚ}

theorem paid_places (hp:Prime p) (u:Oˣ) (Q:Lens p)
    (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (hh:Tendsto (fun i=>height (r i)) U₀ atTop)
    (hr:Pulse.Labelled χ S f g)
    (Y Z:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t:Bool,Pulse.tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n (if t then g else f)
      *Z t∣Y t):
    ∃(d:GI) (x:S→GI) (P:S→Bool→PowerSeries (Store n)),χ d≠1 ∧
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    (∀t,Z t≠0) ∧
    levy p P+(multiplicity p (Z false)+multiplicity p (Z true))≤
      multiplicity p (Y false)+multiplicity p (Y true) ∧
    ∀e:ℕ,∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val m (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ P j):=by
  obtain ⟨d,x,v,hneg,hv,he⟩:=hr.square
  have ht (j:S) (t:Bool):atVertex j.val (side d (x j) t) (v j)∈cutGroup χ:=by
    rw [side,←he j t]
    exact Subtype.property _
  let P:=twinSeries θ η d x v m n U₀ ht
  have hw (t:Bool):(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))=
      Pulse.tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n (if t then g else f):=by
    apply Finset.prod_congr rfl
    intro j _
    have ha:(⟨_,ht j t⟩:cutGroup χ)=(if t then g else f) j.val:=by
      apply Subtype.ext
      exact (he j t).symm.trans (by cases t <;> rfl)
    change live (two_mem two_adic_irreducible) n (localEuler m j.val
      (toothLimit (Pulse.oldTooth θ η U₀ n ⟨_,ht j t⟩)))=_
    rw [ha]
  obtain ⟨hn,hz,hc⟩:=debit_both hp P Y Z hy (fun t=>by rw [hw];exact hd t)
  refine ⟨d,x,P,hneg,hn,hz,hc,?_⟩
  intro e
  exact twin_sync θ η d x v ht m u (fun j {_ _ _} h => hv j h) Q φ hφ hk e hh

end ReciprocalSums.DescentCohomology.Braid
end
