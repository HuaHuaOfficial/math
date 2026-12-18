import DotsCTTake

/-!
# Keep the same level witnesses as the signed window grows

The extension by zero outside the cut subgroup makes an address sum
determine a genuine global cocycle, not only a scalar-valued reading.
After taking a cofinal diagonal, all fixed Kummer levels therefore
hold on the same individual tables. No change of the prime sequence.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsCurve.Center
open AstraSelmer Filter
open scoped Classical DotsCurve.Center.System

theorem System.HLevel.down {D:System} {χ:Quad ℚ} {P:D.A} {i j:ℕ}
    {g:Tate (D.HSel χ)} (h:D.HLevel χ P j (g (dyadicModuleEquiv (denominator j))))
    (hi:i≤j) : D.HLevel χ P i (g (dyadicModuleEquiv (denominator i))) := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hi
  obtain ⟨R,f,hR,hf,hc⟩:=h
  refine ⟨(2:ℕ)^b • R,(2:ℕ)^b • f,?_,?_,?_⟩
  · rw [←mul_smul,←pow_add,hR]
  · change (2:ℕ)^b • f.val=_
    rw [hf,map_nsmul]
  rw [map_nsmul,hc,←map_nsmul,←map_nsmul,denominator_shift]

namespace Receiver.CM.AxisPair.Angle
open G5.AstraFrob G5.AstraOnePlace DotsCurve.Derivative Velu Return Return.Landing
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N r h:ℕ} {f:Form p N} {o:Oriented A f} {π π₀:A→+*ZMod N}
    {e:A→+*ℤ_[2]} {M:Model} {ιc:AA→+*ℂ} {m:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {χ:Quad ℚ} {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)}
    {ξ:cutGroup χ→*Digit h} {hm:m≠0} {hl:m≠1}

theorem Table.true_level (T:Table o π π₀ ιc e R P hm hl M w z b L a ξ)
    {j:ℕ} {x:(ordinary m).HSel χ} (hx:At hm o π₀ ιc R P hl M w j L a ξ x) :
    (ordinary m).HLevel χ (w • newTrace π₀ o R P (read ιc M m)) j x := by
  obtain ⟨f,hf,hg⟩:=T.center.2.2.2.2.2 j
  obtain ⟨c,hc,rfl⟩:=hx
  have hfc:f=c:=by
    apply Subtype.ext
    funext σ
    by_cases hχ:χ σ=1
    · exact (hf ⟨σ,hχ⟩).trans (hc ⟨σ,hχ⟩).symm
    exact (f.property.1 σ hχ).trans (c.property.1 σ hχ).symm
  rwa [←hfc]

theorem Table.lower_at (T:Table o π π₀ ιc e R P hm hl M w z b L a ξ)
    {j:ℕ} {g:Tate ((ordinary m).HSel χ)}
    (hx:At hm o π₀ ιc R P hl M w j L a ξ (g (dyadicModuleEquiv (denominator j))))
    {i:ℕ} (hi:i≤j) :
    (ordinary m).HLevel χ (w • newTrace π₀ o R P (read ιc M m)) i
      (g (dyadicModuleEquiv (denominator i))) ∧
    At hm o π₀ ιc R P hl M w i L a ξ (g (dyadicModuleEquiv (denominator i))) :=
  let h':=(T.true_level hx).down hi
  ⟨h',T.augmented h'⟩

end Receiver.CM.AxisPair.Angle

namespace Receiver.CM.AxisPair.Pulse
open QSeries.Quay

theorem eventual_admissible (N:ℕ) [NeZero N] :
    ∀ᶠ n:ℕ in atTop, admissible N (n+1+2) := by
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Or.inr
  intro i hi
  have hi' : 2^i≤N:=Nat.le_of_dvd (NeZero.pos N) hi
  have hi'' : i<2^i:=Nat.lt_two_pow_self
  omega

/-- The sequence of primes itself stays unchanged. Only the requested
Kummer exponent and strip width on each tail increase, simultaneously. -/
theorem choose_strip (P:ℕ→ℕ→Prop) (H:∀j,∀ᶠ i:ℕ in atTop,P j i) :
    ∃w:ℕ→ℕ,Tendsto w atTop atTop ∧ ∀ᶠ i in atTop,P (w i) i := by
  let w (i:ℕ):=Nat.findGreatest (fun j=>P j i) i
  refine ⟨w,tendsto_atTop.2 (fun k=>?_),?_⟩
  · filter_upwards [eventually_ge_atTop k,H k] with i hi hk
    exact Nat.le_findGreatest (P:=fun j=>P j i) hi hk
  filter_upwards [H 0] with i hi
  exact Nat.findGreatest_spec (P:=fun j=>P j i) (Nat.zero_le i) hi

theorem diagonal {N:ℕ} [NeZero N] (P:ℕ→ℕ→ℕ→ℕ→Prop)
    (H:∀ᶠ n:ℕ in atTop,∀ j t:ℕ,admissible N (n+1+2)→∀ᶠ i in atTop,P n j t i) :
    ∀ᶠ n:ℕ in atTop,∃w:ℕ→ℕ,Tendsto w atTop atTop ∧ ∀ᶠ i in atTop,P n (w i) (w i) i := by
  filter_upwards [H,eventual_admissible N] with n hn ha
  exact choose_strip (fun j i=>P n j j i) fun j=>hn j j ha

#print axioms System.HLevel.down
#print axioms Angle.Table.true_level
#print axioms Angle.Table.lower_at
#print axioms eventual_admissible
#print axioms choose_strip
#print axioms diagonal
end Receiver.CM.AxisPair.Pulse
end DotsCurve.Center
end
