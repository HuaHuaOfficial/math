import ReciprocalSums.Descent.SplitPrimes.Limit
import ReciprocalSums.Descent.SplitPrimes.Normalize
import ReciprocalSums.CMForms.CMQuiet

/-! The same fixed tame coordinate as in the integral signed probe.
No postulate on the geometric action, on an Artin symbol, or on a
change of normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (Labels)
open Velu UpperHalfPlane Filter Return Return.Landing QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {m:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

section AtPrime
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}


theorem Table.represents {hm:m≠0} {hl:m≠1} {e:A→+*ℤ_[2]}
    (T:Table o π π₀ ιc e R P hm hl M w z b L a ρ)
    {j:ℕ} {x:(ordinary m).HSel χ}
    (hx:At hm o π₀ ιc R P hl M w j L a ρ x) :
    (ordinary m).HLevel χ (w • newTrace π₀ o R P (read ιc M m)) j x := by
  obtain ⟨f₀,hf₀,h₀⟩:=hx
  obtain ⟨f₁,hf₁,h₁⟩:=T.center.2.2.2.2.2 j
  have hff:f₀=f₁:=by
    apply Subtype.ext
    funext g
    by_cases he:χ g=1
    · exact (hf₀ ⟨g,he⟩).trans (hf₁ ⟨g,he⟩).symm
    exact (f₀.2.1 g he).trans (f₁.2.1 g he).symm
  rw [←h₀,hff]
  exact h₁

theorem Table.signed {hm:m≠0} {hl:m≠1}
    (o:Oriented A f) (S:DyadicAt p π) (hπ:Facing.Reverse o π π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hb:Continuous b) (hG:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hr:2<r) {t:cutGroup χ} {ψ:cutGroup χ→*Digit h}
    (ht:TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) r) t) (hs:ReciprocalSums.RayClassGroups.Signed r t ψ)
    (T:Table o π π₀ ιc S.e R P hm hl M w z b L a ρ) :
    ∃(L':(ZMod r)ˣ→*Digit h) (a':ClassGroup A→ZMod (2^h)),
      Table o π π₀ ιc S.e R P hm hl M w z b L' a' ψ ∧
      (∀v:Digit h, ∃g:cutGroup χ,b g=1 ∧ ψ g=v) := by
  have hq:Quiet o r χ ιc:=PrincipalTest.quiet o S ho hχ ιc hd
    ((Nat.Prime.odd_of_ne_two (Fact.out:r.Prime)) hr.ne')
  have hsup:=supports o S ho hχ hd hu R.hq he T.based hq T.exactMark
  obtain ⟨L',a',hL',ha',hρ,hD⟩:=transfer o S ho hχ hd hu R.hq he T.ontoLog T.based
    ht hs T.localConst hsup T.exactMark T.coord
  have hψ:IsLocallyConstant ψ:=fun t=>hs.1.isOpen_preimage t (isOpen_discrete _)
  refine ⟨L',a',record o S (hπ.marker S) ho hχ hd hu he hz hm hl M w hb hψ hL' ha' hρ hD,?_⟩
  exact tame_fiber o S ho hχ hd hu R.hq hL' hρ hz b 0
    (by simpa only [pow_zero,one_mul] using hG) hr

end AtPrime

variable {I:Type} {U:Filter I} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {a₀:ℕ→ℤ} {hN:1<N}


theorem signed_rows {K:ℕ} {ε:ℚ} (s:Sample K ε m)
    (hcomp:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) {τ₀:Γ ℚ} (hτ:χ τ₀≠1)
    (o:Oriented A f) (S:DyadicAt p π) (hπ:Facing.Reverse o π π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hp:Param M m hN a₀ V c) (hc:Hilbert.ClearAt M N p)
    (ιc:AA→+*ℂ) (ha:Allow N a₀) (R:Reps A N q) (w:ℤ)
    (hd:2∣N) (hunit:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hb:Continuous b) (hG:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ} {τ:Γ ℚ}
    (hu:Tendsto r U atTop) (hr:∀ n,∀ᶠ i in U,r i≡1 [MOD (2^n)])
    (hf:∀ᶠ i in U,AbsoluteFrob (r i) (γ i))
    (hg:Tendsto (fun i=>J_matrix s (γ i)) U (𝓝 (J_matrix s τ)))
    (hδ:(J_matrix s τ).det=1)
    (hcut:∀ᶠ i in U,χ (γ i)=1) :
    ∃(Q:Points m) (g:Tate ((ordinary m).HSel χ)),
      ReciprocalSums.Selmer.base m Q=oldTrace π₀ o R (read ιc M m) ∧
      (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m Q) g ∧
      ∀j:ℕ,∀ᶠ i in U, Nonempty (Split A (r i)) ∧
        ∃R':Reps A N (r i), R'.rep=R.rep ∧
          ∀(P:Split A (r i)) {h:ℕ} (hh:2^h∣r i-1) {t:cutGroup χ} {ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) t → ReciprocalSums.RayClassGroups.Signed (r i) t ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)),
            Table o π π₀ ιc S.e R' P s.gates.1.ne' s.gates.2.1.ne M w z b L a ψ ∧
            (∀v:Digit h, ∃g:cutGroup χ,b g=1 ∧ ψ g=v) ∧
            At s.gates.1.ne' o π₀ ιc R' P s.gates.2.1.ne M w j L a ψ
              ((((w:ℤ_[2])*((J_matrix s τ).trace-2)) • g)
                (dyadicModuleEquiv (denominator j))) := by

  obtain ⟨Q,g,h₁,h₂,h₃⟩:=full_limit s hcomp hτ o S hπ ho hχ hp hc ιc ha R w
    hd hunit he hz hb hG hu hr hf hg hδ hcut
  refine ⟨Q,g,h₁,h₂,fun j=>?_⟩
  filter_upwards [h₃ j,hu.eventually (eventually_gt_atTop 2)] with i hi hri
  obtain ⟨hn,R',hr',hl⟩:=hi
  refine ⟨hn,R',hr',fun P h hh t ψ ht hs=>?_⟩
  have hz':Labels (e:=S.e) (o:=o) R' z:=by
    intro c
    rw [hr']
    exact hz c
  have hG':∀g,Ray.Law ιc o S.e π R' z g (b g).toAdd := by
    intro w n D
    obtain ⟨τ,hτ⟩:=hG w n D
    refine ⟨τ,fun d=>⟨(hτ d).1,?_⟩⟩
    unfold Fibre.genuine
    rw [hr']
    exact (hτ d).2
  obtain ⟨L,a,ρ,hT,hA⟩:=hl P h hh
  obtain ⟨L',a',T',honto⟩:=hT.signed o S hπ ho hχ hd hunit he hz' hb hG' hri ht hs
  exact ⟨L',a',T',honto,T'.augmented (hT.represents hA)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
