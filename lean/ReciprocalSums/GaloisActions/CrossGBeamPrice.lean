import ReciprocalSums.GaloisActions.CrossGFree
import ReciprocalSums.WeilPairing.BeamPrice

/-! The effective price uses one fixed precision, uniformly in the moving height. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Moving
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens
open Triad.FixedOdd
open ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.OnePlace ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open scoped Classical Topology
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:ℤ_[2]ˣ) {k h e:ℕ}
theorem beam_price (hn:3≤n) (hk:0<k) (e:ℕ) :
    ∀ᶠ h:ℕ in atTop,
    ∃ha:ReciprocalSums.WeilPairing.FixedOdd.Wave e (L.unbeam u k h),
    ∀ {r:ℕ} [hr:Fact r.Prime] {α β:ℚ_[r]},α≠0 → β≠0 → α≠β → r≠2 →
      r≡1 [MOD 2^h] →
    ∀ {H:Subgroup GI} [H.Normal] {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
       {ψ:H→*ReciprocalSums.OnePlace.Digit h} (b:GI), Visible H S θ →
    ∀ {g t:H},AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → ReciprocalSums.RayClassGroups.Signed r t ψ →
    ∀ {s:Γ ℚ_[r]→Address n h} (hs:ReciprocalSums.WeilPairing.FixedOdd.Hand s) (c:ℤ_[2]ˣ),
      (∀y:Γ ℚ_[r],atVertex r b y∈H →
          (s y).1=(PadicInt.toZModPow (n+1) c.val * ReciprocalSums.WeilPairing.Clock.phase θ n (atVertex r b y)) ∨
          (s y).1= -(PadicInt.toZModPow (n+1) c.val * ReciprocalSums.WeilPairing.Clock.phase θ n (atVertex r b y))) →
      (∀y:Γ ℚ_[r],∀v:H,atVertex r b y=v.val→ψ v=1→(s y).2=0) →
    ∀ z:Γ ℚ_[r]→Tangent (L.space k) α β e,
      ReciprocalSums.DescentCohomology.OddBound.Law (rotary α β ha hs) z → Loc z →
      ∃w:Tangent (L.space k) α β e,∀y,rotary α β ha hs y w-w=(2:ℕ) • z y:=by
  obtain ⟨bas⟩:=L.register k
  filter_upwards [L.beam_above u hk e] with h hh
  obtain ⟨ha,j,hj,hw⟩:=hh
  refine ⟨ha,?_⟩
  intro r hr α β hα hm hl ho hmod H hH S θ ψ b hθ g t hg hv ht hψ s hs c h₁ h₂ z hz hc
  have h₂r:¬r∣2:=mt (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp ho
  obtain ⟨f,v,hf,hb,hψv⟩:=ReciprocalSums.WeilPairing.Moving.half_odd h₂r b hθ hg hv ht hψ hn
  have hff:atVertex r b (f*f)=(v*v).val:=by rw [map_mul,hf];rfl
  have hvv:atVertex r b (f*f)∈H:=by rw [hff];exact (v*v).property
  have hf₁:s (f*f)=(2^n,0):=by
    refine Prod.ext ?_ (h₂ _ _ hff (by rw [map_mul,hψv,one_mul]))
    change (s (f*f)).1=2^n
    rcases h₁ (f*f) hvv with hy|hy
    · rw [hy,hb,unit_middle]
    rw [hy,hb,unit_middle]
    exact neg_eq_iff_add_eq_zero.mpr (Ribbon.twice n)
  exact free_price bas hα hm hl ho (Nat.ModEq.of_dvd (pow_dvd_pow 2 hj) hmod) ha hs
    (fun y=>hw (s y)) hz hc f (by rw [hf₁,L.unbeam_mid,sub_self];exact dvd_zero _)

end ReciprocalSums.CrossPrime.Triad.Moving
end
