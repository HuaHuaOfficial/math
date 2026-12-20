import ReciprocalSums.WeilPairing.FreePrice

/-! The anticyclotomic half-turn and a trivial tame address are attained by the
same actual local automorphism. Both signs use the same four-digit test. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r e j:ℕ} [hr:Fact r.Prime] {m:ℚ_[r]}
variable {V:Type} [CommRing V]
variable {R:Γ ℚ_[r]→*AddMonoid.End (V→+Vect m e)}
  {z:Γ ℚ_[r]→(V→+Vect m e)}

open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.WeilPairing.FixedOdd
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h}
  {s:Γ ℚ_[r]→Circle d × ZMod (2^h)} {a:Circle d × ZMod (2^h)→V}

theorem corner_odd [H.Normal] (ho:r≠2) (b:GI)
    (hθ:Visible H S θ) {g u:H} (hg:AbsoluteFrob r g.val)
    (hv:shave 3 (θ g)=Multiplicative.ofAdd 4)
    (hu:AtInertia r u.val) (hψ:Signed r u ψ) (hd:3≤d)
    (ht:∀y:Γ ℚ_[r],atVertex r b y∈H →
      (s y).1=phase θ d (atVertex r b y) ∨ (s y).1= -phase θ d (atVertex r b y))
    (hs:∀y:Γ ℚ_[r],∀v:H,atVertex r b y=v.val→ψ v=1→(s y).2=0) :
    ∃f:Γ ℚ_[r],s (f*f)=(2^d,0):=by
  have h₂:¬r∣2:=mt (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp ho
  obtain ⟨f,v,hf,hb,hh⟩:=half_odd h₂ b hθ hg hv hu hψ hd
  have hff:atVertex r b (f*f)=(v*v).val:=by rw [map_mul,hf];rfl
  have hH:atVertex r b (f*f)∈H:=by rw [hff];exact (v*v).property
  refine ⟨f,Prod.ext ?_ (hs _ _ hff (by rw [map_mul,hh,one_mul]))⟩
  change (s (f*f)).1=2^d
  rcases ht (f*f) hH with h|h
  · exact h.trans hb
  rw [h,hb]
  exact neg_eq_iff_add_eq_zero.mpr (Ribbon.twice d)

end ReciprocalSums.WeilPairing.Moving
end

/-! Full local coboundary on either horizontal sign after paying one 2,
for a genuinely ramified moving-prime address. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r e j:ℕ} [hr:Fact r.Prime] {m:ℚ_[r]}
variable {V:Type} [CommRing V]
variable {R:Γ ℚ_[r]→*AddMonoid.End (V→+Vect m e)}
  {z:Γ ℚ_[r]→(V→+Vect m e)}

open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.WeilPairing.FixedOdd
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h}
  {s:Γ ℚ_[r]→Circle d × ZMod (2^h)} {a:Circle d × ZMod (2^h)→V}

variable [Algebra ℤ_[2] V]

theorem signed_free_price [H.Normal] {J:Type} [Fintype J]
    (bas:Module.Basis J ℤ_[2] V) (hm:m≠0) (hl:m≠1) (ho:r≠2)
    (hmod:r≡1 [MOD 2^(3*e+j+2)]) (ha:Wave e a) (hs:Hand s)
    (hperiod:∀x,(2:V)^e∣a ((2:ℕ)^j • x)-1) (hflip:a (2^d,0)= -1)
    (b:GI) (hθ:Visible H S θ) {g u:H} (hg:AbsoluteFrob r g.val)
    (hv:shave 3 (θ g)=Multiplicative.ofAdd 4)
    (hu:AtInertia r u.val) (hψ:Signed r u ψ) (hd:3≤d)
    (ht:∀y:Γ ℚ_[r],atVertex r b y∈H →
      (s y).1=phase θ d (atVertex r b y) ∨ (s y).1= -phase θ d (atVertex r b y))
    (ht':∀y:Γ ℚ_[r],∀v:H,atVertex r b y=v.val→ψ v=1→(s y).2=0)
    (hz:Law (rotary m ha hs) z) (hc:Loc z) :
    ∃w:Tangent V m e,∀y,rotary m ha hs y w-w=(2:ℕ) • z y:=by
  obtain ⟨f,hf⟩:=corner_odd ho b hθ hg hv hu hψ hd ht ht'
  exact free_price bas hm hl ho hmod ha hs (fun y=>hperiod (s y)) hz hc f
    (by rw [hf,hflip,sub_self];exact dvd_zero _)

end ReciprocalSums.WeilPairing.Moving
end
