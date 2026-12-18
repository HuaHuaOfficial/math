import DotsWeilQuarter
import DotsPulseBeamTag

/- Red 250 / DotsWeilBeamPeriod: static source joined before first elaboration. -/
/-! The effective period is bounded independently of the full tame
height. We use the same Lens and the same actual root, not just a formal
variable with nilpotent coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCT.Pass.Lens
open DotsCT.Movement DotsCurve.Horizontal DotsCT.Wire Filter
open DotsCurve.Center.Receiver.CM.AxisPair DotsCT.LocalTwo.Unram.Generator
open DotsWeil DotsWeil.FixedOdd DotsWeil.Moving DotsCT.OddBound
open DotsCurve DotsCurve.Tower DotsCT.Tame AstraSelmer
open G5.AstraOnePlace G5.AstraFrob AstraRay
open scoped Classical Topology
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:ℤ_[2]ˣ) {k h e:ℕ}

theorem address_period (i:Address n h) : (2:ℕ)^(n+1+h) • i=0:=by
  have stop (d:ℕ) (x:ZMod (2^d)) : (2:ℕ)^d • x=0:=by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  apply Prod.ext
  · change (2:ℕ)^(n+1+h) • i.1=0
    rw [pow_add (2:ℕ) (n+1) h,mul_comm ((2:ℕ)^(n+1)) (2^h),mul_smul,stop,smul_zero]
  change (2:ℕ)^(n+1+h) • i.2=0
  rw [pow_add (2:ℕ) (n+1) h,mul_smul,stop,smul_zero]

theorem beam_period (hk:0<k) (e:ℕ) :
    ∃j:ℕ,∀ᶠ h:ℕ in atTop,
      DotsWeil.FixedOdd.Wave e (L.unbeam u k h) ∧
      ∀i:Address n h,(2:L.space k)^e∣L.unbeam u k h ((2:ℕ)^j • i)-1:=by
  obtain ⟨b,hb⟩:=(L.unbeam_keep u hk e).exists
  refine ⟨n+1+b,?_⟩
  filter_upwards [eventually_ge_atTop b,L.turns hk e] with h hh ht
  refine ⟨⟨L.unbeam_origin u k h,L.unbeam_law u ht⟩,?_⟩
  intro i
  have hy:=hb h hh ((2:ℕ)^(n+1+b) • i)
  rw [map_nsmul,address_period,L.unbeam_origin] at hy
  exact hy

end DotsCT.Pass.Lens
#print axioms DotsCT.Pass.Lens.address_period
#print axioms DotsCT.Pass.Lens.beam_period
end

/- Red 251 / DotsWeilBeamHand: static source joined before first elaboration. -/
/-! The genuine finite pair of addresses gives an ordinary Hand. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCT.Pass.Lens
open DotsCT.Movement DotsCurve.Horizontal DotsCT.Wire Filter
open DotsCurve.Center.Receiver.CM.AxisPair DotsCT.LocalTwo.Unram.Generator
open DotsWeil DotsWeil.FixedOdd DotsWeil.Moving DotsCT.OddBound
open DotsCurve DotsCurve.Tower DotsCT.Tame AstraSelmer
open G5.AstraOnePlace G5.AstraFrob AstraRay
open scoped Classical Topology
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:ℤ_[2]ˣ) {k h e:ℕ}

open DotsWeil.Clock DotsWeil.Descent DotsCT.Bank
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*G5.AstraOnePlace.Dyadic}
  {r:ℕ} [hr:Fact r.Prime] {m:ℚ_[r]} {ψ:H→*G5.AstraOnePlace.Digit h}
  {s:Γ ℚ_[r]→Address n h}

theorem beam_hand (hs:Loc s) (he:∀g y,s (g*y)=s g+s y) :
    DotsWeil.FixedOdd.Hand s:=
  ⟨hs,he,n+1+h,fun g=>address_period (s g)⟩

theorem beam_above (hk:0<k) (e:ℕ) :
    ∀ᶠ h:ℕ in atTop,
      ∃ (ha:DotsWeil.FixedOdd.Wave e (L.unbeam u k h)) (j:ℕ),
       3*e+j+2 ≤ h ∧ ∀i:Address n h,(2:L.space k)^e∣L.unbeam u k h ((2:ℕ)^j • i)-1:=by
  obtain ⟨j,hj⟩:=L.beam_period u hk e
  filter_upwards [hj,eventually_ge_atTop (3*e+j+2)] with h hh ht
  exact ⟨hh.1,j,ht,hh.2⟩

end DotsCT.Pass.Lens
#print axioms DotsCT.Pass.Lens.beam_hand
#print axioms DotsCT.Pass.Lens.beam_above
end

/- Red 252 / DotsWeilBeamPrice: static source joined before first elaboration. -/
/-! Single-2 coboundary on a true finite prime-power lens at every
sufficiently high moving prime. The threshold is taken before the
prime, the two signed addresses, and the cocycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCT.Pass.Lens
open DotsCT.Movement DotsCurve.Horizontal DotsCT.Wire Filter
open DotsCurve.Center.Receiver.CM.AxisPair DotsCT.LocalTwo.Unram.Generator
open DotsWeil DotsWeil.FixedOdd DotsWeil.Moving DotsCT.OddBound
open DotsCurve DotsCurve.Tower DotsCT.Tame AstraSelmer
open G5.AstraOnePlace G5.AstraFrob AstraRay
open scoped Classical Topology
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:ℤ_[2]ˣ) {k h e:ℕ}

open DotsWeil.Clock DotsWeil.Descent DotsCT.Bank
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*G5.AstraOnePlace.Dyadic}
  {r:ℕ} [hr:Fact r.Prime] {m:ℚ_[r]} {ψ:H→*G5.AstraOnePlace.Digit h}
  {s:Γ ℚ_[r]→Address n h}

theorem beam_price (hn:3≤n) (hk:0<k) (e:ℕ) :
    ∀ᶠ h:ℕ in atTop,
    ∃ha:DotsWeil.FixedOdd.Wave e (L.unbeam u k h),
    ∀ {r:ℕ} [hr:Fact r.Prime] {m:ℚ_[r]},m≠0 → m≠1 → r≠2 →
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
    ∀ z:Γ ℚ_[r]→Tangent (L.space k) m e,
      DotsCT.OddBound.Law (rotary m ha hs) z → Loc z →
      ∃w:Tangent (L.space k) m e,∀y,rotary m ha hs y w-w=(2:ℕ) • z y:=by
  obtain ⟨bas⟩:=L.register k
  filter_upwards [L.beam_above u hk e] with h hh
  obtain ⟨ha,j,hj,hw⟩:=hh
  refine ⟨ha,?_⟩
  intro r hr m hm hl ho hmod H hH S θ ψ b hθ g t hg hv ht hψ s hs c h₁ h₂ z hz hc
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
  exact DotsWeil.Moving.free_price bas hm hl ho (Nat.ModEq.of_dvd (pow_dvd_pow 2 hj) hmod) ha hs
    (fun y=>hw (s y)) hz hc f (by rw [hf₁,L.unbeam_mid,sub_self];exact dvd_zero _)

end DotsCT.Pass.Lens
#print axioms DotsCT.Pass.Lens.beam_price
end
