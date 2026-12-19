import ReciprocalSums.ModularForms.CrossHRim
import ReciprocalSums.ModularForms.CrossHCharge

/-! A genuine lower row retains its owner and all odd-place certificates. -/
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

def OddRows (fee:ℕ) (hα:α≠0) (hm:β≠0) (hl:α≠β) (a₀ b₀:GI) (D:Address n h→Geom α β) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (e L:ℕ):Prop:=
  ∃Y:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised k),
    Function.Injective Y ∧ ∀l,
    Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (Y l) ∧
    (∃R:Tape (α:cutField χ) (β:cutField χ) (Q.raised k),Y l=(2:ℕ)^fee • R ∧
      Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e R ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        Invoice (cutGroup χ) b e fee (strand A i α β a R c) (shiftedPair α β b (orient α β a₀ b₀ D)) p' z') ∧
    ∀c:Q.space k,
      (∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i α β a (Y l) c) 0 p' z' ∧
        cleared (cutGroup χ) b e (strand A i α β a (Y l) c)
          ((2:ℕ)^fee • shiftedPair α β b (orient α β a₀ b₀ D)) p' z') ∧
      ReciprocalSums.EllipticCurves.Tower.Binary.Compass.OddZero χ (2^e) (braid hα hm hl b e
        (strand A i α β a (Y l) c) (shiftedPair α β b (orient α β a₀ b₀ D)))

theorem odd_occupants {ι:Type} [Fintype ι] {L C₁ a₁:ℕ}
    (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hv:Wave e a)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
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
    (hsize:2^(e*a₁+C₁)*(L+1)*2^fixed_loss Q k S (α:cutField χ) (β:cutField χ) C<Fintype.card ι):
    OddRows A C hα hm hl a₀ b₀ D i F₂ s v (outside ρ r S) a b e L:=by
  obtain ⟨_,j,hj,hin⟩:=many_charged (a:=C) (by exact_mod_cast hα) (by exact_mod_cast hm) (by exact_mod_cast hl)
    hk ht hc hi hx q (L+1) (by rw [Fintype.card_fin]; exact hsize)
  let Y:=fun l:Fin L=>(2:ℕ)^C • (R (j l.castSucc)-R (j (Fin.last L)))
  refine ⟨Y,?_,?_⟩
  · intro q₁ q₂ hq
    unfold Y at hq
    rw [smul_sub,smul_sub] at hq
    exact Fin.castSucc_injective _ (hin (sub_left_inj.mp hq))
  intro l
  let j₁:=j l.castSucc
  let j₂:=j (Fin.last L)
  have heq:q j₁=q j₂:=(hj _).trans (hj _).symm
  have hInv (c:Q.space k):∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀y:GI, Invoice (cutGroup χ) b e C
      (strand A i α β a (R j₁-R j₂) c) (shiftedPair α β b (orient α β a₀ b₀ D)) q' y :=
    fun q' _ hn y=>rim_invoice A he hρ hbb hp' sm hB hS hv hb hw hz hD hp
      ((hx j₁).difference (hx j₂)) c q' hn y (hfee j₁ j₂ heq c q' hn y)
  have hx':=(hx j₁).difference (hx j₂)
  refine ⟨hx'.times ((2:ℕ)^C),⟨R j₁-R j₂,rfl,hx',hInv⟩,?_⟩
  intro c
  have hY:Y l=(2:ℕ)^C • (R j₁-R j₂):=rfl
  rw [hY,strand_smul]
  exact ⟨fun q' _ hn y=>⟨(hInv c q' hn y).discard,(hInv c q' hn y).both_fixed⟩,
    invoices hα hm hl hb (strand_thread A he hv hx' hw c) (oriented_thread hb hbb hD hp) (hInv c)⟩


end Braid
end ReciprocalSums.CrossPrime.Triad

end
