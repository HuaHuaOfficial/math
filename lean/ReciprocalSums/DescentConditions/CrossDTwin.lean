import ReciprocalSums.DescentConditions.CrossDUniform
import ReciprocalSums.DescentConditions.CrossDSlab
import ReciprocalSums.DescentConditions.CrossDVessel
import ReciprocalSums.ModularForms.CrossHTurn
import ReciprocalSums.PrincipalSeries.Price

/-! Fixed primes. Both arithmetic embeddings use the same genuine
local price on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave Branch Chosen branch old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open Radial (Strict Tape)
open OddBound (Vect)
open Triad.FixedOdd
open Artin (act)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Braid (subPlace Motion roll roll_value height_congr roll_first roll_second)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass.Lens Finset
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

open ReciprocalSums.DescentCohomology.Braid (join_key key_product)
section
variable {χ:Quad ℚ} {α β:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {I:Type} [AddCommGroup I]
    {q:ℕ} [hqq:Fact q.Prime] {d:GI}
theorem old_invoice (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:RadicalFrame α β) (hread:Readable α β q) (hq:2<q)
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
      ((2:Q.space k)^e∣Pulse.localEuler α β q (a (b (atVertex q d f)))-φ P)→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom α β},
      Thread (cutGroup χ) b e (shiftedPair α β b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀l,Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*ν))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀C:ℕ,C₀≤C→
      Invoice (cutGroup χ) b e C (strand A i α β a (X l-X l') c) (shiftedPair α β b D) q d:=by
  intro ν
  obtain ⟨u,hu⟩:=vessel_price (χ:=χ) sm hq
  obtain ⟨v,hv⟩:=clock_read_at sm hread hq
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
def side (d x:GI) (r:Bool):GI:=if r then d*x else x

theorem Invoice.pair_at {I:Type} [AddCommGroup I] {b:GI→I}
    {X Y:GI→I→Geom α β} {C:ℕ} {x:GI}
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


theorem twin_charge (x₀:GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:RadicalFrame α β) (hread:Readable α β q) (hq:2<q)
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
        (2:Q.space k)^e∣Pulse.localEuler α β q (a (b (atVertex q (side d x₀ t) f)))-φ (P t))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom α β},
      Thread (cutGroup χ) b e (shiftedPair α β b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀l,Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*exposure p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀C:ℕ,C₀≤C→∀z:GI,
      Invoice (cutGroup χ) b e C (strand A i α β a (X l-X l') c) (shiftedPair α β b D) q z:=by
  obtain ⟨c₀,c₁,h₀⟩:=old_invoice A Q he sm hread hq hk hp φ hφ h0 (P false) (hn false)
  obtain ⟨d₀,d₁,h₁⟩:=old_invoice A Q he sm hread hq hk hp φ hφ h0 (P true) (hn true)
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


end

section
variable {χ:Quad ℚ} {α β:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI}

def levy {n:ℕ} (p:ArithmeticFiber n) (P:S→Bool→PowerSeries (Store n)):ℕ:=
  ∑j,exposure p (P j)

def inSync {I V:Type} [CommRing V] (d x:GI) (e q:ℕ) [Fact q.Prime]
    (α β:ℚ) (a:I→V) (b:GI→I) (y:Bool→V):Prop:=
  ∀t:Bool,∃f:Γ ℚ_[q],(∀{J:Ideal ZI} [J.IsPrime] [CharP (ZI ⧸ J) q]
          {j:AA→+*PadicAlgCl q}, Branch q (side d x t) J j→Chosen q (side d x t) J f)∧
        (2:V)^e∣Pulse.localEuler α β q (a (b (atVertex q (side d x t) f)))-y t

theorem aggregate (x:S→GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:RadicalFrame α β)
    (hread:∀p:ℕ,∀[Fact p.Prime],2<p→Readable α β p)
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
      (∀j:S,∀[Fact j.val.Prime],inSync d (x j) e j.val α β a b (φ ∘ P j))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:I→Geom α β},
      Thread (cutGroup χ) b e (shiftedPair α β b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀l,Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*levy p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀q:ℕ,∀[Fact q.Prime],q∈S→∀z:GI,
      Invoice (cutGroup χ) b e C₀ (strand A i α β a (X l-X l') c) (shiftedPair α β b D) q z:=by
  letI inst : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  have hq (j:S):2<j.val:=by
    have h:=(hS _ j.property).1.two_le
    have h':j.val≠2:=fun t=>(hS _ j.property).2 (dvd_of_eq t)
    omega
  choose cost extra hh using fun j:S=>twin_charge A Q (x j) hd he sm (hread _ (hq j)) (hq j) hk hp φ hφ h0 (P j) (hn j)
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


end
end ReciprocalSums.CrossPrime.Triad.Braid
end
