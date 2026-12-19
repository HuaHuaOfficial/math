import ReciprocalSums.ModularForms.CrossHRimMeter
import ReciprocalSums.ModularForms.CrossHCharge

/-! Actual simultaneous strict occupants and the local bill. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

def Crowd (hα:α≠0) (hm:β≠0) (hl:α≠β) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₁ F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (u:G₂→Address n h)
    (γ:ZMod (2^(n+1))→G₂) (ζ:A₂) (f:G₂) (x:Unram.L) (Z:Points (α:C₂) (β:C₂)→+C₂)
    (e L:ℕ):Prop:=
  ∃(hv:Wave e a) (hu:Hand u) (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e),
    UnitRow α β γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
    ∃Y:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised k),
      Function.Injective Y ∧ ∀l,∃hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (Y l),
      (∃v₀ w,hx.atSite F₁=(Triad.Duo.Dial.source M) a v₀ D₀+
        point (rotor (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) hv hu) w) ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i α β a (Y l) c) 0 p' z'

theorem occupants {ι:Type} [Fintype ι] {L C₁ a₁:ℕ}
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (hM:Triad.Duo.Physical.Marks Q (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) M a
      (fun j=>branchAt α β b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e (R j))
    (q:ι→Fin (2^(e*a₁+C₁)))
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':Γ ℚ,
      p'∈S ∨ p'=r→Invoice (cutGroup χ) b e C (strand A i α β a (R j-R l) c)
        (shiftedPair α β b (orient α β a₀ b₀ D)) p' z')
    (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F₂))
    (hc:Nat.card (ScalarKer ρ r S F₂)≤2^((S.card+1)*2))
    (hi:Function.Injective R)
    (hsize:2^(e*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))*(L+1)*
      2^fixed_loss Q k S (α:cutField χ) (β:cutField χ) C<Fintype.card ι):
    Crowd A M hα hm hl i F₁ F₂ s v (outside ρ r S) a b u γ ζ f x Z e L:=by
  obtain ⟨hv,hu,D₀,hD₀,φ,hφ⟩:=meter_rim A M hd hχ hα hm hl he hρ ha hF hbb hp' sm hB hS
    hb hw hz ho hr hD hp hM hx q hfee
  let E:Fin (2^(e*a₁+C₁))×Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀))≃
      Fin (2^(e*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))):=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,←pow_add]
      congr 1
      ring)
  let key:=fun i=>E (q i,φ i)
  have hkey (l l':ι) (he:key l=key l'):q l=q l' ∧ φ l=φ l':=Prod.mk.inj (E.injective he)
  obtain ⟨key₀,j,hj,hin⟩:=many_charged (a:=C) (by exact_mod_cast hα) (by exact_mod_cast hm) (by exact_mod_cast hl)
    hk ht hc hi hx key (L+1) (by rw [Fintype.card_fin]; exact hsize)
  let Y:=fun l:Fin L=>(2:ℕ)^C • (R (j l.castSucc)-R (j (Fin.last L)))
  refine ⟨hv,hu,D₀,hD₀,Y,?_,?_⟩
  · intro q₁ q₂ hq
    unfold Y at hq
    rw [smul_sub,smul_sub] at hq
    exact Fin.castSucc_injective _ (hin (sub_left_inj.mp hq))
  intro l
  let α₁:=j l.castSucc
  let β₁:=j (Fin.last L)
  obtain ⟨heq,heq'⟩:=hkey α₁ β₁ ((hj _).trans (hj _).symm)
  refine ⟨((hx α₁).difference (hx β₁)).times ((2:ℕ)^C),?_,?_⟩
  · rw [atSite_scaled]
    exact (hφ α₁ β₁ heq heq').1
  intro c q' hq' hn y
  change cleared _ _ _ (strand A i α β a ((2:ℕ)^C • (R α₁-R β₁)) c) 0 q' y
  rw [strand_smul]
  exact (rim_invoice A he hρ hbb hp' sm hB hS hv hb hw hz hD hp
    ((hx α₁).difference (hx β₁)) c q' hn y (hfee α₁ β₁ heq c q' hn y)).discard

end Braid
end ReciprocalSums.CrossPrime.Triad

end
