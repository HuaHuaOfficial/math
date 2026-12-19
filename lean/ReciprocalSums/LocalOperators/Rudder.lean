import ReciprocalSums.LocalOperators.Ports
import ReciprocalSums.LocalOperators.Quays
import ReciprocalSums.WeilPairing.BeamPrice
import ReciprocalSums.WeilPairing.QuadraticVertex

/-! The moving place.  The same arithmetic Frobenius,
inertia generator, two-character clock and lattice at every precision.
The price in this quotient is one bit, independently of its length. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m:ℚ} {e n k r N C:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {u:Oˣ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

lemma roll_first (u:Oˣ) (n:ℕ) (g:GI) (hg:g∈cutGroup χ):
    (roll θ r ψ u n g).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n g:=by
  rw [roll_value u n g hg,Clock.phase_on _ _ hg]
  exact map_mul (PadicInt.toZModPow (n+1)) u.val (θ ⟨g,hg⟩).toAdd

lemma roll_second (u:Oˣ) (n:ℕ) (g:GI) (w:cutGroup χ) (hw:g=w.val):
    (roll θ r ψ u n g).2=(ψ w).toAdd:=by
  subst g
  rw [roll_value u n w.val w.property]
  rfl

theorem height_congr (hr:r.Prime):r≡1 [MOD 2^height r]:=by
  have h:=hr.one_lt
  have hh:(2:ℕ)^height r∣r-1:=
    (Nat.prime_two.pow_dvd_iff_le_factorization (show r-1≠0 by omega)).mpr le_rfl
  exact (Nat.modEq_iff_dvd' (by omega : 1≤r)).2 hh |>.symm

theorem moving_invoice (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂},
    (∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{X:Tape (m:cutField χ) (Q.raised k)}, Strict (m:cutField χ) s v B F (Q.raised k) e X→
    ∀(Y:GI→Address n (height r)→Geom m) (d:GI) (c:Q.space k),
      1≤C→Invoice (cutGroup χ) b e C (strand A i m a X c) Y r d:=by
  obtain ⟨w,hw⟩:=eventually_atTop.1 (Q.beam_price u hn hk e)
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb s v B F ha X hx Y d c hc
  obtain ⟨hbeam,hpay⟩:=hw (height r) hh
  have hvtx:=moving_vertex hχ ho hd hg d
  have hlive:Hand (b ∘ atVertex r d):=hb.rotor_at hvtx
  have h₂:r≠2:=fun h=>ho (dvd_of_eq h)
  have hm':(m:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hm
  have hl':(m:ℚ_[r])≠1:=(map_ne_one_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hl
  have h₁ (y:Γ ℚ_[r]) (hy:atVertex r d y∈cutGroup χ):
      ((b ∘ atVertex r d) y).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n (atVertex r d y):=
    roll_first u n _ hy
  have h₀ (y:Γ ℚ_[r]) (z:cutGroup χ) (hy:atVertex r d y=z.val) (h:ψ z=1):
      ((b ∘ atVertex r d) y).2=0:=by
    change (roll θ r ψ u n (atVertex r d y)).2=0
    rw [roll_second u n _ z hy,h]
    rfl
  obtain ⟨bas⟩:=Q.register k
  have hcost:=hpay hm' hl' h₂ (height_congr hr.out) d hθ hg hv ht hs hlive u
    (fun y hy=>Or.inl (h₁ y hy)) h₀ (dock A i r d hx)
    (dock_law A he hx hbeam hvtx hlive ha)
    (dock_near A hx bas)
  obtain ⟨y,hy⟩:=hcost
  refine ⟨1,0,hc,Or.inl ?_⟩
  rw [pow_one]
  exact pier A hx hbeam hlive ⟨y,fun g _=>hy g⟩ c

end ReciprocalSums.DescentCohomology.Braid
end
