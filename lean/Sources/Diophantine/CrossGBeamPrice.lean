import DotsCrossGFree
import DotsWeilBeamPrice

/-! The effective price uses one fixed precision, uniformly in the moving height. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Moving
open DotsCT.Movement DotsCurve.Horizontal DotsCT.Wire Filter
open DotsCurve.Center.Receiver.CM.AxisPair DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Tower DotsCT.Tame
open AstraSelmer (Γ)
open DotsCT.Pass DotsCT.Pass.Lens
open Triad.FixedOdd
open DotsWeil.Clock DotsWeil.Descent DotsCT.Bank
open G5.AstraOnePlace G5.AstraFrob AstraRay
open scoped Classical Topology
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:ℤ_[2]ˣ) {k h e:ℕ}
theorem beam_price (hn:3≤n) (hk:0<k) (e:ℕ) :
    ∀ᶠ h:ℕ in atTop,
    ∃ha:DotsWeil.FixedOdd.Wave e (L.unbeam u k h),
    ∀ {r:ℕ} [hr:Fact r.Prime] {α β:ℚ_[r]},α≠0 → β≠0 → α≠β → r≠2 →
      r≡1 [MOD 2^h] →
    ∀ {H:Subgroup GI} [H.Normal] {S:Finset ℕ} {θ:H→*G5.AstraOnePlace.Dyadic}
       {ψ:H→*G5.AstraOnePlace.Digit h} (b:GI), Visible H S θ →
    ∀ {g t:H},AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → AstraRay.Signed r t ψ →
    ∀ {s:Γ ℚ_[r]→Address n h} (hs:DotsWeil.FixedOdd.Hand s) (c:ℤ_[2]ˣ),
      (∀y:Γ ℚ_[r],atVertex r b y∈H →
          (s y).1=(PadicInt.toZModPow (n+1) c.val * DotsWeil.Clock.phase θ n (atVertex r b y)) ∨
          (s y).1= -(PadicInt.toZModPow (n+1) c.val * DotsWeil.Clock.phase θ n (atVertex r b y))) →
      (∀y:Γ ℚ_[r],∀v:H,atVertex r b y=v.val→ψ v=1→(s y).2=0) →
    ∀ z:Γ ℚ_[r]→Tangent (L.space k) α β e,
      DotsCT.OddBound.Law (rotary α β ha hs) z → Loc z →
      ∃w:Tangent (L.space k) α β e,∀y,rotary α β ha hs y w-w=(2:ℕ) • z y:=by
  obtain ⟨bas⟩:=L.register k
  filter_upwards [L.beam_above u hk e] with h hh
  obtain ⟨ha,j,hj,hw⟩:=hh
  refine ⟨ha,?_⟩
  intro r hr α β hα hm hl ho hmod H hH S θ ψ b hθ g t hg hv ht hψ s hs c h₁ h₂ z hz hc
  have h₂r:¬r∣2:=mt (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp ho
  obtain ⟨f,v,hf,hb,hψv⟩:=DotsWeil.Moving.half_odd h₂r b hθ hg hv ht hψ hn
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

#print axioms beam_price
end DotsLift.CrossPrime.Triad.Moving
end
