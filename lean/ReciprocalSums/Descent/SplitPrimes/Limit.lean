import ReciprocalSums.Descent.SplitPrimes.Reverse
import ReciprocalSums.Descent.SplitPrimes.Class
import ReciprocalSums.Descent.SplitPrimes.Reflection

/-!
One tame Kummer row at the actual horizontal centre, and a row at
EVERY positive dyadic height using the same coefficient and same
calibration. The mark used at the centre is allowed to differ; its
first j is unchanged, which is the entire reason the common calibration
is forced. No control theorem is used.
-/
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

private theorem evaluated (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (R:Reps A N r) (P:Split A r)
    (ιc:AA→+*ℂ) (i:Pair A r) :
    ιc (fibres o π R P ιc i 0)=PrincipalTest.invJ o (layer R P i) := by
  obtain ⟨k,hk,hi⟩:=wide P (R.rep i.1) i.2
  exact congrFun (Hilbert.algebraic o S ho hχ ιc hk hi) 0

theorem first_equal (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (R:Reps A N r) (P:Split A r)
    (ιc:AA→+*ℂ) (i:Pair A r) :
    fibres o π R P ιc i 0=fibres o π₀ R P ιc i 0 :=
  ιc.injective ((evaluated o S ho hχ R P ιc i).trans (evaluated o S₀ ho hχ R P ιc i).symm)

theorem retag (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (ha:Based P R L a)
    (hz:Labels (e:=S.e) (o:=o) R z)
    (hs:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) :
    ∀g,Step (fibres o π₀ R P ιc) (address L a) g (ρ g).toAdd := by
  intro g
  obtain ⟨j,_,d,Y,hY,hh,_⟩:=PrincipalTest.shift_all o S₀ ho hχ ιc 0 P R hd hu R.hq hz g
  obtain ⟨τ,hτ⟩:=hs g
  obtain ⟨v,hv⟩:=step he hu ha hY hh
  refine ⟨v,fun i=>⟨?_,(hv i).2⟩⟩
  have hf:g.val (fibres o π R P ιc i 0)=fibres o π R P ιc (v i) 0:=by
    rw [first_equal o S S₀ ho hχ R P ιc i,first_equal o S S₀ ho hχ R P ιc (v i)]
    exact congrFun (hv i).2 0
  have ht:τ i=v i:=separated o S ho hχ hu R.hq P ιc
    ((congrFun (hτ i).2 0).symm.trans hf)
  rw [←ht]
  exact (hτ i).1

/-- The same integral tame angle on the two exact tables and the compatible
row of all local and global Kummer classes. -/
structure Table (o:Oriented A f) (π π₀:A→+*ZMod N) (ιc:AA→+*ℂ)
    (e:A→+*ℤ_[2]) (R:Reps A N r) (P:Split A r)
    (hm:m≠0) (hl:m≠1) (M:Model) (w:ℤ) (z:ClassGroup A→ℤ_[2])
    (b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h) : Prop where
  localConst : IsLocallyConstant ρ
  ontoLog : Function.Surjective (lg L)
  based : Based P R L a
  exactMark : ∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd
  centerMark : ∀g,Step (fibres o π₀ R P ιc) (address L a) g (ρ g).toAdd
  coord : ∀(n:ℕ) (D:Fibre e o n) g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd
  center : Integral.Entry hm hl ρ (address L a) (pay ιc M m w o π₀ R P)
    (w • newTrace π₀ o R P (read ιc M m))
  high : ∀(n:ℕ) (D:Fibre e o n),
    Integral.Entry hm hl (both n b ρ) (coord₂ L a z)
      (raised ιc M m w o π R P D)
      (w • ∑i:Disk A n, Hilbert.descending o π P ιc M m (D.orbit (R.rep i.1).val i.2))

theorem record (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hm:m≠0) (hl:m≠1) (M:Model) (w:ℤ) (hb:Continuous b)
    (hc:IsLocallyConstant ρ) (hL:Function.Surjective (lg L)) (ha:Based P R L a)
    (hs:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (hD:∀(n:ℕ) (D:Fibre S.e o n) g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd) :
    Table o π π₀ ιc S.e R P hm hl M w z b L a ρ := by
  have h₀:=retag o S S₀ ho hχ hd hu he ha hz hs
  exact ⟨hc,hL,ha,hs,h₀,hD,entry hm hl hc h₀ M w,
    fun n D=>high_entry hm hl hb hc D (hD n D) M w⟩

theorem assemble (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hm:m≠0) (hl:m≠1) (M:Model) (w:ℤ) (hb:Continuous b)
    (H:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd) (P:Split A r) (hh:2^h∣r-1) :
    ∃(L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h),
      Table o π π₀ ιc S.e R P hm hl M w z b L a ρ := by
  obtain ⟨L,hL⟩:=discrete hh
  obtain ⟨a,ha⟩:=based P R L he R.hq
  obtain ⟨ρ,hc,hs,hD⟩:=synchronized o S ho hχ ιc P R hd hu R.hq hz he ha H
  exact ⟨L,a,ρ,record o S S₀ ho hχ hd hu he hz hm hl M w hb hc hL ha hs hD⟩

def At (hm:m≠0) (o:Oriented A f) (π₀:A→+*ZMod N) (ιc:AA→+*ℂ)
    (R:Reps A N r) (P:Split A r) (hl:m≠1) (M:Model) (w:ℤ) (j:ℕ)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h)
    (x:(ordinary m).HSel χ) : Prop :=
  let D:=ordinary m
  let H:=fun t=>Integral.halves (ReciprocalSums.Selmer.geometric_half hm hl)
     (Integral.pile (address L a) (pay ιc M m w o π₀ R P) t) j
  ∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,Integral.cob D ρ H g s) ∧ D.hcls χ f=x

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.augmented {hm:m≠0} {hl:m≠1} {e:A→+*ℤ_[2]}
    (T:Table o π π₀ ιc e R P hm hl M w z b L a ρ)
    {j:ℕ} {x:(ordinary m).HSel χ}
    (hx:(ordinary m).HLevel χ (w • newTrace π₀ o R P (read ιc M m)) j x) :
    At hm o π₀ ιc R P hl M w j L a ρ x :=
  T.center.augmented j hx
end AtPrime

variable {I:Type} {U:Filter I} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {a₀:ℕ→ℤ} {hN:1<N}

/-- First fix a Kummer exponent. For all sufficiently advanced auxiliary
primes retain every orientation of the split axes and every available
tame power, before applying any character or forgetting the dyadic row. -/
theorem full_limit {K:ℕ} {ε:ℚ} (s:Sample K ε m)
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
          ∀(P:Split A (r i)) (h:ℕ),2^h∣r i-1 →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h))
              (ρ:cutGroup χ→*Digit h),
            Table o π π₀ ιc S.e R' P s.gates.1.ne' s.gates.2.1.ne M w z b L a ρ ∧
            At s.gates.1.ne' o π₀ ιc R' P s.gates.2.1.ne M w j L a ρ
              ((((w:ℤ_[2])*((J_matrix s τ).trace-2)) • g)
                (dyadicModuleEquiv (denominator j))) := by
  obtain ⟨Q,g,Z,hQ,hgQ,h₀,h₁⟩:=Hilbert.full_rows s hcomp hτ o (hπ.marker S) ho hχ
    hp hc ιc ha R w hu hr hf hg hδ hcut
  refine ⟨Q,g,hQ,hgQ,fun j=>?_⟩
  filter_upwards [h₀ j,h₁] with i hi hi'
  obtain ⟨hn,R',hr',hl⟩:=hi'
  refine ⟨hn,R',hr',fun P h hh=>?_⟩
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
  obtain ⟨L,a,ρ,hT⟩:=assemble o S (hπ.marker S) ho hχ hd hunit he hz'
    s.gates.1.ne' s.gates.2.1.ne M w hb hG' P hh
  rw [hl R' P] at hi
  exact ⟨L,a,ρ,hT,hT.augmented hi⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
