import ReciprocalSums.LocalConditions.Transfer

/- Retain strict data before imposing the opposite ordinary-local quotient.
   The same catalogue of odd invoices is consumed; only its exact cost enters. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open ReciprocalSums.OnePlace
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}

theorem Invoice.both_fixed {I:Type} [AddCommGroup I] {H:Subgroup (Γ ℚ)}
    {q:ℕ} [Fact q.Prime] {d:GI} {X Y:GI→I→Geom m} {b:GI→I}
    (h:Invoice H b e C X Y q d):
    cleared H b e ((2:ℕ)^C • X) ((2:ℕ)^C • Y) q d:=by
  obtain ⟨i,j,hij,h⟩:=h.allocate
  have hh:=h.more ((2:ℕ)^j)
  have he:(2:ℕ)^j • ((2:ℕ)^i • X)=(2:ℕ)^C • X:=by
    rw [←mul_smul,←pow_add,add_comm j i,←hij]
  rw [he] at hh
  unfold cleared at hh ⊢
  rcases hh with hu|⟨Q,hQ,hP,hs,hx,hy⟩
  · exact Or.inl hu
  refine Or.inr ⟨Q,hQ,hP,hs,hx,?_⟩
  rw [hij,pow_add,mul_smul,restrict_times]
  exact hy.times _


def OddRows (fee:ℕ) (hm:m≠0) (hl:m≠1) (a₀ b₀:GI) (D:Address n h→Geom m) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (e L:ℕ):Prop:=
  ∃Y:Fin L→Tape (m:cutField χ) (Q.raised k),
    Function.Injective Y ∧ ∀l,
    Strict (m:cutField χ) s v B F₂ (Q.raised k) e (Y l) ∧
    (∃R:Tape (m:cutField χ) (Q.raised k),Y l=(2:ℕ)^fee • R ∧
      Strict (m:cutField χ) s v B F₂ (Q.raised k) e R ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        Invoice (cutGroup χ) b e fee (strand A i m a R c) (shiftedPair m b (orient m a₀ b₀ D)) p' z') ∧
    ∀c:Q.space k,
      (∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i m a (Y l) c) 0 p' z' ∧
        cleared (cutGroup χ) b e (strand A i m a (Y l) c)
          ((2:ℕ)^fee • shiftedPair m b (orient m a₀ b₀ D)) p' z') ∧
      ReciprocalSums.EllipticCurves.Tower.Binary.Compass.OddZero χ (2^e) (braid hm hl b e
        (strand A i m a (Y l) c) (shiftedPair m b (orient m a₀ b₀ D)))

theorem odd_occupants {ι:Type} [Fintype ι] {L C₁ a₁:ℕ}
    (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hv:Wave e a)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    {R:ι→Tape (m:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e (R j))
    (q:ι→Fin (2^(e*a₁+C₁)))
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':Γ ℚ,
      p'∈S ∨ p'=r→Invoice (cutGroup χ) b e C (strand A i m a (R j-R l) c)
        (shiftedPair m b (orient m a₀ b₀ D)) p' z')
    (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F₂))
    (hc:Nat.card (ScalarKer ρ r S F₂)≤2^((S.card+1)*2))
    (hi:Function.Injective R)
    (hsize:2^(e*a₁+C₁)*(L+1)*2^fixed_loss Q k S (m:cutField χ) C<Fintype.card ι):
    OddRows A C hm hl a₀ b₀ D i F₂ s v (outside ρ r S) a b e L:=by
  obtain ⟨_,j,hj,hin⟩:=many_charged (a:=C) (by exact_mod_cast hm) (by exact_mod_cast hl)
    hk ht hc hi hx q (L+1) (by rw [Fintype.card_fin]; exact hsize)
  let Y:=fun l:Fin L=>(2:ℕ)^C • (R (j l.castSucc)-R (j (Fin.last L)))
  refine ⟨Y,?_,?_⟩
  · intro q₁ q₂ hq
    unfold Y at hq
    rw [smul_sub,smul_sub] at hq
    exact Fin.castSucc_injective _ (hin (sub_left_inj.mp hq))
  intro l
  let α:=j l.castSucc
  let β:=j (Fin.last L)
  have heq:q α=q β:=(hj _).trans (hj _).symm
  have hInv (c:Q.space k):∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀y:GI, Invoice (cutGroup χ) b e C
      (strand A i m a (R α-R β) c) (shiftedPair m b (orient m a₀ b₀ D)) q' y :=
    fun q' _ hn y=>rim_invoice A he hρ hbb hp' sm hB hS hv hb hw hz hD hp
      ((hx α).difference (hx β)) c q' hn y (hfee α β heq c q' hn y)
  have hx':=(hx α).difference (hx β)
  refine ⟨hx'.times ((2:ℕ)^C),⟨R α-R β,rfl,hx',hInv⟩,?_⟩
  intro c
  have hY:Y l=(2:ℕ)^C • (R α-R β):=rfl
  rw [hY,strand_smul]
  exact ⟨fun q' _ hn y=>⟨(hInv c q' hn y).discard,(hInv c q' hn y).both_fixed⟩,
    invoices hm hl hb (strand_thread A he hv hx' hw c) (oriented_thread hb hbb hD hp) (hInv c)⟩

local notation "O" => ℤ_[2]
variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}

theorem odd_boarding {L T C₁ a₁:ℕ}
    (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ht:Continuous θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    {j:(cutField χ).fixingSubgroup} (hj:Signed r j ψ) (hξ:Continuous ψ₀)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hψ':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→ψ y=ψ₀ z)
    (w:Oˣ) (hh:n+1≤height r)
    {P D:Address n (height r)→Geom m}
    (hD:∀j,(2:ℕ)^(e+1) • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+roll θ₀ r ψ₀ w n g))
    (hwave:Wave (e+1) (Q.unbeam w k (height r)))
    (hsupply:Supply m S ρ θ r ψ F₂ (Q.raised k) e T)
    (hd:2^((e+1)*a₁+C₁)*(L+1)*
      2^fixed_loss Q k S (m:cutField χ) C<2^(e*(2^n*T)))
    (hpass:
      let b:=roll θ₀ r ψ₀ w n
      let a:=Q.unbeam w k (height r)
      Motion (cutGroup χ) b → ReciprocalSums.WeilPairing.FixedOdd.Wave (e+1) a →
      (∀g∈cutGroup χ,a (b g)=phase (Q.raised k)
        (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) (A.pull g))→
      Thread (cutGroup χ) b (e+1) (shiftedPair m b (orient m a₀ b₀ D))→
      ∀{ι:Type} [Finite ι] {R:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀i,Strict (m:cutField χ) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ))
        (outside ρ r S) F₂ (Q.raised k) (e+1) (R i))→
      ∃q:ι→Fin (2^((e+1)*a₁+C₁)),
        ∀i' j',q i'=q j'→∀c:Q.space k,∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀z':GI,
        q'∈S ∨ q'=r→Invoice (cutGroup χ) b (e+1) C (strand A i m a (R i'-R j') c)
          (shiftedPair m b (orient m a₀ b₀ D)) q' z'):
    OddRows A C hm hl a₀ b₀ D i F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) (outside ρ r S)
      (Q.unbeam w k (height r)) (roll θ₀ r ψ₀ w n) (e+1) L:=by
  obtain ⟨R,hi,hx⟩:=hsupply
  obtain ⟨htc,hcc⟩:=pin_count hN hmod hN' hχ he hc hS hp' F₂
  have hmove:=roll_motion ht hξ w hh
  have hphase:=roll_actual A ht' hψ' w hh Q k
  obtain ⟨q,hq⟩:=hpass hmove ⟨hwave.origin,hwave.shift⟩ hphase
    (oriented_thread hmove hbb hD hp) hx
  exact odd_occupants (Q:=Q) A hm hl he hρ hbb hp' sm hB hS hwave hmove hphase
    (roll_quiet A hθ hj ht' hψ' w n) hD hp hx q hq hk htc hcc hi
    (by rw [Fintype.card_fin];exact hd)

end ReciprocalSums.DescentCohomology.Braid
end

set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open ReciprocalSums.OnePlace
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}


local notation "O" => ℤ_[2]
variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}


open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Limit
variable {r₀:ℕ→ℕ} [∀j,Fact (r₀ j).Prime] {U₀:Ultrafilter ℕ}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {η:∀j,cutGroup χ→*Digit (height (r₀ j))}
    {δ:ℕ→cutGroup χ} {v₀:ℕ→Unram.L}

theorem odd_rate (C c b l y D d:ℕ) (hd:0<d)
    (h:l+y≤D):
    ∀ᶠ e:ℕ in atTop,
      (2:ℕ)^((e+1)*(2^n*(d*l))+C)*(2^(e*(2^n*(d*y))+c)+1)*2^b <
        2^(e*(2^n*(d*(D+1)))):=by
  filter_upwards [eventually_ge_atTop (2^n*(d*(D+1))+C+c+b+1)] with e he
  refine ReciprocalSums.DescentCohomology.Pass.Lens.rate _ _ _ _ _ _ _ ?_ he
  rw [←Nat.mul_add, ←Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le h) hd)
    (by positivity)

theorem odd_passage (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hn:3≤n) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ₀:Visible (cutGroup χ) S θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ j).val ∧
      shave 3 (θ₀ (δ j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ j y=η j z)
    (w:Oˣ) (hp:Prime p) (π:PowerSeries (Store n)→+*Q.space k)
    (hπ:∀g:Polynomial (Store n),π (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,π f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    {f₀ g₀:ℕ→cutGroup χ} (hlb:Pulse.Labelled χ S f₀ g₀)
    (Y:Bool→ArithmeticFiber n) (U:Bool→PowerSeries (Store n)) (hy:∀t,Y t≠0)
    (hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,
      Pulse.tameLedger m S θ₀ η U₀ (two_mem two_adic_irreducible) n (if t then g₀ else f₀)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t)
    (hsupply:∀e,∀ᶠ j in U₀, Supply m S ρ θ (r₀ j) (φ j) F₂ (Q.raised k) e
      (Q.test.natDegree*(multiplicity p (Y false)+multiplicity p (Y true)+1)))
    (hchart:∀e:ℕ,∀ᶠ j in U₀, Wave e (Q.unbeam w k (height (r₀ j)))):
    ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      ∀P' D':Address n (height (r₀ j))→Geom m,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,act m g (P' i)=P' (i+roll θ₀ (r₀ j) (η j) w n g)) →
      OddRows A C hm hl a₀ b₀ D' i F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam w k (height (r₀ j))) (roll θ₀ (r₀ j) (η j) w n)
        (e+1) (2^(e*(2^n*(Q.test.natDegree*(
        multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U false))+
        multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U true)))))+c)):=by
  letI:∀j:S,Fact j.val.Prime:=fun j=>⟨(hS j j.property).1⟩
  obtain ⟨d,x,P,hneg,hP,_,hlevy,hsync⟩:=paid_places (m:=m) (θ:=θ₀) (η:=η) hp w Q π hπ hk hh hlb Y
    (fun t=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)) hy (fun t => hd t)
  obtain ⟨C,C₁,hpass⟩:=border A Q x hneg he sm hS hn hk hp π hπ h0 P hP hχ hθ₀ hm hl w
  intro D₀
  let fee := max C (D₀+1)
  have hCD:D₀≤fee:=le_trans (Nat.le_succ _) (le_max_right _ _)
  have hC1:1≤fee:=le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  refine ⟨fee,hCD,hC1,?_⟩
  intro c
  have hrate:=odd_rate (n:=n) C₁ c (fixed_loss Q k S (m:cutField χ) fee) _ _ _ _ Q.pos hlevy
  filter_upwards [hrate] with e hfee
  obtain ⟨L,hL⟩:=hpass (e+1)
  filter_upwards [prime_away hN hS hr,hf,hj,hh.eventually (eventually_ge_atTop L),
    hh.eventually (eventually_ge_atTop (n+1)),hsync (e+1),hsupply e,hchart (e+1)]
    with j hq hfr hchar hmin ht hclock hw hchart'
  obtain ⟨⟨t,hE,htame⟩,hψ⟩:=hchar
  obtain ⟨t₀,ht₀,hs₀⟩:=signed_to_cut hE htame hψ
  intro R D hD hR
  refine odd_boarding (Q:=Q) A hN hmod hN' hχ hm hl hk he hc hρ hbb
    Fact.out sm hB hS hθ₀.1 hθ htame hs₀.1 ht' hψ w ht hD hR hchart' hw
    (C:=fee) (C₁:=C₁) (a₁:=2^n*(Q.test.natDegree*levy p P)) hfee ?_
  intro b a hb ha hw' hy ι hι X hx
  obtain ⟨key,hkey⟩:=hL hmin hq.1 hq.2.1 hq.2.2 hfr.1 hfr.2 ht₀ hs₀ hb ha hclock hw' hy hx
  refine ⟨key,?_⟩
  intro x y hxy coeff d hd hodd z hz
  obtain ⟨u₁,u₂,hbudget,hin⟩:=hkey x y hxy coeff d hodd z hz
  exact ⟨u₁,u₂,hbudget.trans (le_max_left C (D₀+1)),hin⟩

end ReciprocalSums.DescentCohomology.Braid
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align Aligned Anchor)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {F₁ F₂:cutField χ→+*k₂} {a₀:GI} {fr:ℕ→cutGroup χ}
    {f₁ g₁:ℕ→cutGroup χ} {J₁:Model} {l:ℕ} {H₀:I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape}


theorem Sail.spill_joint [∀j:S,Fact j.val.Prime]
    (h:Sail sm hs b₀ X J₁ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ H₀)
    (A:Anchor χ ρ₁)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hn:3≤n)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁) (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (ha:Aligned ι F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hB:divisors (ReciprocalSums.DescentCohomology.Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ:Visible (cutGroup χ) S θ) (hT:Visible (cutField χ).fixingSubgroup S T)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hfrob:∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (fr j).val ∧
      shave 3 (θ (fr j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ₁ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ j y=η j z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z)
    (hlb:Labelled χ S f₁ g₁)
    (hfull:BoundedOverflow l m S ρ₁ T r₀ φ₁ F₂ U₀ n
      (tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n f₁ *
        sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))
      (tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n g₁ *
        sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))):
    let h₂:=two_mem two_adic_irreducible
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial L₀ hk) hm hl ι F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (ReciprocalSums.DescentCohomology.Geometry.qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))))+c)) ∧
      ∀P' D':ReciprocalSums.DescentCohomology.Pass.Lens.Address n (height (r₀ j))→Geom m,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,act m g (P' i)=P' (i+roll θ (r₀ j) (η j) u n g)) →
      OddRows A C hm hl a₀ b₀ D' ι F₂ (ReciprocalSums.DescentCohomology.Artin.project (ReciprocalSums.DescentCohomology.Geometry.qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (e+1) (2^(e*(2^n*(L₀.test.natDegree*(2*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))))))+c)):=by
  let h₂:=two_mem two_adic_irreducible
  let Y:Bool→ArithmeticFiber n:=fun t=>
    tameLedger m S θ η U₀ h₂ n (if t then g₁ else f₁) *
    sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))
  let U:Bool→PowerSeries (Store n):=fun _=>ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))
  have hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,tameLedger m S θ η U₀ h₂ n (if t then g₁ else f₁)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t:=by
    intro ht t
    exact dvd_refl (Y t)
  obtain ⟨hy,hz,π,hπ,h₁,hL,hQ⟩:=hfull
  have hY:∀t,Y t≠0:=by intro t;cases t;exact hy;exact hz
  refine ⟨π,hπ,h₁,hL,fun L₀=>?_⟩
  obtain ⟨_,hdeg,_,_,hSupply⟩:=hQ L₀
  refine ⟨hdeg,?_⟩
  filter_upwards [hSupply,eventually_gt_atTop 0] with k hS' hk
  obtain ⟨ψ,_,hψ,h0,_⟩:=L₀.bounded hk
  obtain ⟨ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,C₀,hmark⟩:=
    h.true_marks (by omega) hθ.1 hh (hfrob.mono fun _ ht=>ht.1) hdial hZ hm hl L₀ hk ψ hψ
  refine ⟨hk,ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,?_⟩
  have hleft:=ReciprocalSums.DescentCohomology.Braid.passage A (dial L₀ hk) hp hmod hp' hχ hm hl hn hk he hc hρ ha hF hbb hs sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS' hmark
  intro D₀
  obtain ⟨C,hCD,hC1,hright⟩:=ReciprocalSums.DescentCohomology.Braid.odd_passage A hp hmod hp' hχ hm hl hn hk he hc hρ hbb sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS'
    (fun e=>(hmark e).mono fun j h'=>by
      obtain ⟨P,D,hD,hP,hM⟩:=h'
      obtain ⟨hwave,_⟩:=hM
      exact hwave) D₀
  refine ⟨C,hCD,hC1,?_⟩
  intro c
  filter_upwards [hleft c,hright c] with e h₁ h₂'
  filter_upwards [h₁,h₂'] with j hC hO
  refine ⟨hC,?_⟩
  intro R D hD hR
  rw [two_mul]
  exact hO R D hD hR

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
