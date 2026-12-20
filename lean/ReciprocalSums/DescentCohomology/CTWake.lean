import ReciprocalSums.DescentCohomology.CTTwistTrace
import ReciprocalSums.WeilPairing.Opposite
import ReciprocalSums.Descent.QuadraticPairs.Port
import ReciprocalSums.Descent.Tame
import ReciprocalSums.CMForms.CMAssembly
import ReciprocalSums.QuadraticOrders.OrderCut

/-!
# Old places for the actual integral equation and the actual marked CM disk

The same frame fixes the integral model, twisting character, two poles
and local factors, while the chosen CM marking fixes the orientation.
The place above q is selected once before the height and both clocks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.DescentCohomology.Geometry ZMod
open scoped Classical
variable {d X Y T U V K q : ℕ} {ε m:ℚ} [hq:Fact q.Prime]

lemma bad_twice (s:Sample K ε m) : CM.QSeries.bad m=2*ReciprocalSums.DescentCohomology.Geometry.bad m := by
  have hm := (ReciprocalSums.DescentCohomology.Geometry.numerator s).2.1
  have hp := Rat.num_pos.mpr s.gates.1
  have he : (m.num-m.den).natAbs=m.den-m.num.natAbs := by omega
  rw [CM.QSeries.bad,ReciprocalSums.DescentCohomology.Geometry.bad,he]
  ring

lemma pole_cost (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    (hv:q∣U*V) : q∣ReciprocalSums.DescentCohomology.Geometry.bad m ∧ badTrace m q=0 := by
  constructor
  · rw [ReciprocalSums.DescentCohomology.Geometry.bad,(frame_fraction fr).2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _
  have hu : q=U ∨ q=V := by
    rwa [hq.out.dvd_mul,Nat.prime_dvd_prime_iff_eq hq.out fr.up,
      Nat.prime_dvd_prime_iff_eq hq.out fr.vp] at hv
  have he : (m:ℚ_[q]).valuation = -1 := by rw [Padic.valuation_ratCast];exact fr.places.pole q hu
  have hm : (m:ℚ_[q])≠0 := Rat.cast_ne_zero.mpr fr.places.pos.ne'
  have hn : 1<‖(m:ℚ_[q])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hm,he,neg_neg,zpow_one]
    exact_mod_cast hq.out.one_lt
  have h₁ : 1<‖(m:ℚ_[q])-1‖ := by rw [norm_sub_rev];exact fr.places.poleNorm hu
  rw [badTrace,scaleAt,ite_eq_right hn.not_gt,ite_eq_right h₁.not_gt,he,ite_eq_right]
  decide

def bill (W:WeierstrassCurve ℤ) (U V q:ℕ) [Fact q.Prime]
    {R:Type} [CommRing R] (w:R) : R :=
  let t := quadraticChar (ZMod q) (B U V:ZMod q) * raw W q
  if q∣U*V then 1
  else if (q:ℤ)∣W.Δ then if t=0 then 1 else (q:R)-(t:R)*w
  else (q:R)-(t:R)*w+w^2

theorem billed (s:Sample K ε m) (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    (ho:q≠2) {R:Type} [CommRing R] (w:R) :
    localEuler m q w = bill (curve d X Y U V) U V q w := by
  by_cases hv:q∣U*V
  · obtain ⟨hb,ht⟩ := pole_cost fr hv
    simp only [localEuler,bill,hv,hb,ite_true,badEuler,ht]
  have he : q∣CM.QSeries.bad m ↔ q∣ReciprocalSums.DescentCohomology.Geometry.bad m := by
    have hq' : ¬q∣2 := mt (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp ho
    rw [bad_twice s,hq.out.dvd_mul,or_iff_right hq']
  simp only [localEuler,bill,ite_eq_right hv,frame_bad fr ho hv,raw_at fr ho hv,he]
  by_cases hq' : q∣ReciprocalSums.DescentCohomology.Geometry.bad m
  · simp only [ite_eq_left hq',badEuler]
  · simp only [ite_eq_right hq',goodEuler]

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.OnePlace ReciprocalSums.QuadraticOrders NumberField PrincipalTest
open scoped Classical nonZeroDivisors
variable {p N q K d x y T U V : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero N]
    {L:Type} [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℤ (𝓞 L)]
    {m ε:ℚ} {χ:Quad ℚ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

def Common (l:ℕ) [Fact l.Prime] (v:Γ ℚ_[l]) : Prop :=
  ∀{a:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl l},ReciprocalSums.WeilPairing.FixedOdd.Branch l a Q i→
    ∀t:ZI,Ideal.Quotient.mk Q (atVertex l a v • t)=Ideal.Quotient.mk Q t^l

theorem real_hits (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hθ:Visible (cutGroup χ) (tame N) θ) (ιc:AA→+*ℂ) (X:WithEis L p N q)
    (hu:∀t:𝓞 L,IsUnit t→t=1 ∨ t= -1) {l:ℕ} [hlp:Fact l.Prime]
    (hl:l∈tame N) (v:Γ ℚ_[l]) (hv:Common l v) :
    ∃a:GI,∃ha:atVertex l a v∈cutGroup χ,
      ∀k:ℕ,0<k→¬l∣k→Hits ιc X.o k ⟨atVertex l a v,ha⟩ (twig X.πN l) := by
  obtain ⟨b,hb⟩:=X.marked hu
  obtain ⟨hdiv,P,he,_⟩:=hb l hl
  have hlarge:2<l:=by
    have hle:=hlp.out.two_le
    have hne:=(Finset.mem_erase.mp hl).1
    omega
  have hw : twig X.πN l=RingHom.ker P.l := by
    rw [twig,dif_pos hdiv,he] <;> rfl
  rw [hw]
  exact QSeries.Ferry.fixed_prime X.o P X.S ho hχ ιc X.even hlarge (hθ.2.2.2.2.2 l hl).1 v hv

def Original (X:WithEis L p N q) (ιc:AA→+*ℂ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (W:WeierstrassCurve ℤ) (U V:ℕ)
    (m:ℚ) (l:ℕ) [Fact l.Prime] : Prop :=
  (∀ (R:Type) [CommRing R] (w:R),localEuler m l w=Frey.bill W U V l w) ∧
  ∃(v:Γ ℚ_[l]) (a:GI) (ha:atVertex l a v∈cutGroup χ),Common l v ∧
    AbsoluteFrob l (atVertex l a v) ∧
    (∀k:ℕ,0<k→¬l∣k→Hits ιc X.o k ⟨atVertex l a v,ha⟩ (twig X.πN l)) ∧
    ∀c:GI,c∉cutGroup χ→AbsoluteFrob l (atVertex l (c*a) v) ∧
      ∃hb:atVertex l (c*a) v∈cutGroup χ,
      ∀(r h n:ℕ)(u:cutGroup χ)(ψ:cutGroup χ→*ReciprocalSums.OnePlace.Digit h),
        ReciprocalSums.RayClassGroups.Signed r u ψ→∀b:ZMod (2^(n+1)),
          twinAddress θ ψ b ⟨atVertex l (c*a) v,hb⟩ =
            -twinAddress θ ψ b ⟨atVertex l a v,ha⟩

theorem original_at (s:Sample K ε m) (fr:ReciprocalSums.Diophantine.Parity.Frame d x y T U V m)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hθ:Visible (cutGroup χ) (tame N) θ)
    (ιc:AA→+*ℂ) (X:WithEis L p N q) (hu:∀t:𝓞 L,IsUnit t→t=1 ∨ t= -1)
    {l:ℕ} [hlp:Fact l.Prime] (hl:l∈tame N) :
    Original X ιc θ (Frey.curve d x y U V) U V m l := by
  obtain ⟨v,hv⟩ := common_frob l
  obtain ⟨a,ha,ht⟩ := real_hits ho hχ hθ ιc X hu hl v hv
  refine ⟨fun R _ w => Frey.billed s fr (Finset.mem_erase.mp hl).1 w,
    v,a,ha,@hv,(old_prime hθ hl v hv a).1,ht,?_⟩
  intro c hc
  obtain ⟨hb,hb'⟩:=old_prime hθ hl v hv (c*a)
  refine ⟨hb,hb',?_⟩
  intro r h n u ψ hψ b
  exact opposite_address hθ hψ (by simpa using hc) ha hb' b

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
