import ReciprocalSums.GaloisActions.CrossGMoving
import ReciprocalSums.DescentConditions.CrossDVessel

/- All fixed inertia payments precede the choice of e and the moving prime.
   Outside the old and moving sets the original Kummer table is quiet. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (old_zero old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll roll_value height_congr roll_first roll_second)
open Radial (Tape Strict)
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.CrossPrime.Triad.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]


lemma old_gt (hS:∀q∈S,q.Prime ∧ ¬q∣2) (j:S):2<j.val:=
  lt_of_le_of_ne (hS j.val j.property).1.two_le
    (fun h=>(hS j.val j.property).2 (dvd_of_eq h.symm))

def table_floor (χ:Quad ℚ) (sm:RadicalFrame α β)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S, (vessel_price (χ:=χ) sm (old_gt hS j)).choose

lemma fixed_table {I:Type} [AddCommGroup I] [Finite I] {h C:ℕ}
    (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:table_floor χ sm hS ≤ C)
    (hi:Nat.card I=2^h) {b:GI→I} (hb:Motion (cutGroup χ) b)
    (hs:q∈S) (z:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:ReciprocalSums.WeilPairing.FixedOdd.Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    {D:I→Geom α β} (hy:Thread (cutGroup χ) b e (shiftedPair α β b D)):
    paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • shiftedPair α β b D))
      {g | InQ J (atVertex q z g)}:=by
  let j₀:S:=⟨q,hs⟩
  have hj:=vessel_price (χ:=χ) sm (old_gt hS j₀)
  have hle:hj.choose≤C:=by
    apply le_trans _ hC
    letI : ∀i:S,Fact i.val.Prime:=fun i=>⟨(hS _ i.property).1⟩
    exact Finset.single_le_sum (f:=fun i:S=>(vessel_price (χ:=χ) sm (old_gt hS i)).choose)
      (fun _ _=>Nat.zero_le _) (mem_univ j₀)
  have hpay:=hj.choose_spec z J j H hi hb hv hz hy
  obtain ⟨l,hcl⟩:=Nat.exists_eq_add_of_le hle
  rw [hcl,add_comm,pow_add,mul_smul,restrict_times]
  exact hpay.times _

lemma cold_table (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (ho:¬q∣2) (hr:¬q∣r) (z:GI)
    (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q] (u:Oˣ) (n:ℕ)
    (g:Γ ℚ_[q]) (ha:g∈subPlace (cutGroup χ) q z)
    (hg:InQ J (atVertex q z g)):
    roll θ r ψ u n (atVertex q z g)=0:=by
  have hs:atVertex q z g∈cutGroup χ:=ha
  obtain ⟨ht,hv⟩:=old_zero ho hr hθ hψ hg hs
  rw [roll_value u n _ hs]
  change (PadicInt.toZModPow (n+1) (u.val*(θ ⟨_,hs⟩).toAdd),(ψ ⟨_,hs⟩).toAdd)=_
  rw [ht,hv]
  simp

theorem nonmoving_table {C:ℕ} (sm:RadicalFrame α β)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hC:table_floor χ sm hS≤C)
    (hρ:Function.Surjective ρ) (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (u:Oˣ) {b:GI→Address n (height r)} (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n)
    (ho:q≠2) (hn:¬q∣r) (z:GI) {D:Address n (height r)→Geom α β}
    (hy:Thread (cutGroup χ) b e (shiftedPair α β b D))
    (hQ:QuietOn χ r S (shiftedPair α β b D)):
    ∃J:Ideal ZI,J.IsPrime ∧ CharP (ZI ⧸ J) q ∧
      (∀g:Γ ℚ_[q],atVertex q z g∈stabilizer GI J) ∧
      (∀g∈subPlace (cutGroup χ) q z,InQ J (atVertex q z g)→b (atVertex q z g)=0) ∧
      paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
        (restrictAt (vertex q) z ((2:ℕ)^C • shiftedPair α β b D))
        {g|InQ J (atVertex q z g)}:=by
  subst b
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp ho
  obtain ⟨J,hJ,hq,j,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) z
  refine ⟨J,hJ,hq,H.stable,cold_table hθ hψ h2 hn z J u n,?_⟩
  by_cases h:q∈S
  · have hi:Nat.card (Address n (height r))=2^(n+1+height r):=by
      rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,ZMod.card,←pow_add]
    exact fixed_table sm hS hC hi hb h z J H
      (old_vertex (Center.cut_open χ) hθ h z)
      (fun g hg=>cold_table hθ hψ h2 hn z J u n g (old_vertex (Center.cut_open χ) hθ h z g) hg) hy
  rw [restrict_times]
  exact (paid_none z J (fun g hg=>hy.calm hQ hρ hS ho h hn hg)).times _

end ReciprocalSums.CrossPrime.Triad.Braid
end

/- The lower row and the charged upper Kummer row are tested together
   before any choice of period at the dyadic place. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (old_zero old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll roll_value height_congr roll_first roll_second)
open Radial (Tape Strict)
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.CrossPrime.Triad.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

open ReciprocalSums.EllipticCurves.Tower.Binary

theorem odd_cross {C:ℕ} {J:Type} [Fintype J] (M:Dial J (Q.space k))
    (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hC:table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→ ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a→
    (∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂},
    (∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{X X':Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
    Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e X →
    X=(2:ℕ)^C • X' → Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e X' →
    ∀{D:Address n (height r)→Geom α β},
      Thread (cutGroup χ) b e (shiftedPair α β b D)→
    (∀c:Q.space k,∀z:ℕ,∀[Fact z.Prime],z≠2→∀d:GI,cleared (cutGroup χ) b e
        (strand A i α β a X c) ((2:ℕ)^C • shiftedPair α β b D) z d)→
    ∀{R:Type} [CommRing R] (T:R→+*Q.space k), Function.Surjective T→
    ∀{Y:GI→Q.space k→+Geom α β},Weave.Thread (cutGroup χ) a (-b) e Y→
    ∀(f:R→Address n (height r)→ℕ) (W:R→+Geom α β), (∀v,(2:ℕ)^e • W v=0) →
    (∀g∈cutGroup χ,b g=0→∀v,Y g (T v)=(∑j,f v j •
        ((2:ℕ)^C • shiftedPair α β b D g j)) - (G5.CTSk.act (stable α β) g (W v) - W v)) →
    Compass.OddZero χ (2^e) (Weave.cup M hα hm hl e a b (Weave.weft A i α β X) Y):=by
  obtain ⟨w,hw⟩:=moving_all A Q (C:=C) hn hk e he hχ hθ hα hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb ha hz s v B F hph
    X X' hx hsx hx' D hD hcl R inst T hT Y hy f W hW hform
  have hxw:=Weave.weft_thread A he hx hph
  apply Weave.paid_everywhere M hα hm hl ha hb hxw hy
  intro q hq hq2 z
  by_cases hqr:q=r
  · subst q
    rw [hsx]
    exact hw hh ho hd hg hv ht hs hb hph hx' Y z hc
  have hnr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hr.out).mp hqr
  have hquiet:=opposite_quiet A sm hB _ hD hz
  obtain ⟨L,hL,hL',hstable,hz',hpay⟩:=
    nonmoving_table sm hS hC hρ hθ hs u hb rfl hq2 hnr z hD hquiet
  exact Weave.nonmoving M ha hxw hy z L hstable hz' T hT _ hpay f W hW hform
    (fun c=>hcl c q hq2 z)

end ReciprocalSums.CrossPrime.Triad.Braid
end
