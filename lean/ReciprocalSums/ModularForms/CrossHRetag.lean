import ReciprocalSums.ModularForms.CrossHRecord
import ReciprocalSums.ModularForms.CrossHCycle
import ReciprocalSums.ModularForms.CrossHKummer
import ReciprocalSums.SimultaneousPrimes.CrossRCompanion
import ReciprocalSums.Descent.SplitPrimes.Signed

/-! The original integral Kummer of every cut-fixed point is zero,
so augment directly after the genuine signed retagging. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open ReciprocalSums.Selmer (Γ)
open CM.AxisPair.Angle (Quiet supports transfer tame_fiber)
open Filter ReciprocalSums.OnePlace
open CM.QSeries (Allow)
open scoped Topology ReciprocalSums.EllipticCurves.Center.System
namespace Angle

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {α β:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

section AtPrime
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}

theorem Table.signed {hα:α≠0} {hβ:β≠0} {hab:α≠β}
    (o:Oriented A f) (S:DyadicAt p π) (hπ:CM.AxisPair.Facing.Reverse o π π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hb:Continuous b) (hG:∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hr:2<r) {t:cutGroup χ} {ψ:cutGroup χ→*Digit h}
    (ht:TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) r) t) (hs:ReciprocalSums.RayClassGroups.Signed r t ψ)
    (T:Table o π π₀ ιc S.e R P hα hβ hab M w z b L a ρ) :
    ∃(L':(ZMod r)ˣ→*Digit h) (a':ClassGroup A→ZMod (2^h)),
      Table o π π₀ ιc S.e R P hα hβ hab M w z b L' a' ψ ∧
      (∀v:Digit h, ∃g:cutGroup χ,b g=1 ∧ ψ g=v) := by
  have hq:Quiet o r χ ιc:=CM.AxisPair.PrincipalTest.quiet o S ho hχ ιc hd
    ((Nat.Prime.odd_of_ne_two (Fact.out:r.Prime)) hr.ne')
  have hsup:=supports o S ho hχ hd hu R.hq he T.based hq T.exactMark
  obtain ⟨L',a',hL',ha',hρ,hD⟩:=transfer o S ho hχ hd hu R.hq he T.ontoLog T.based
    ht hs T.localConst hsup T.exactMark T.coord
  have hψ:IsLocallyConstant ψ:=fun t=>hs.1.isOpen_preimage t (isOpen_discrete _)
  refine ⟨L',a',record o S (hπ.marker S) ho hχ hd hu he hz hα hβ hab M w hb hψ hL' ha' hρ hD,?_⟩
  exact tame_fiber o S ho hχ hd hu R.hq hL' hρ hz b 0
    (by simpa only [pow_zero,one_mul] using hG) hr

end AtPrime

variable {I:Type} {U:Filter I} {F:ComplexFrame α β} {c:ℂ} {a₀:ℕ→ℤ} {hN:1<N}

theorem old_zero {T:ℕ} (h:CutData α β T p χ)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ιc:AA→+*ℂ) (R:Reps A N q) (M:Model) :
    (diagram α β).HKummer χ (oldTrace π o R (Triad.read ιc M α β)) 0 := by
  obtain ⟨τ,hτ⟩:=h.outside
  exact cut_zero (h.frame.pos.trans h.frame.lt).ne' h.frame.pos.ne' h.frame.lt.ne'
    h.ordinary h.exponent hτ (Hilbert.fixed o S ho hχ ιc R M α β)

theorem signed_rows {T:ℕ} (h:CutData α β T p χ) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (o:Oriented A f) (S:DyadicAt p π) (hπ:CM.AxisPair.Facing.Reverse o π π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hp:F.Param M hN a₀ c) (hc:CM.AxisPair.Hilbert.ClearAt M N p)
    (ιc:AA→+*ℂ) (ha:Allow N a₀) (R:Reps A N q) (w:ℤ)
    (hd:2∣N) (hunit:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hb:Continuous b) (hG:∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd)
    {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ}
    (hu:Tendsto r U atTop)
    (hf:∀ᶠ i in U,AbsoluteFrob (r i) (γ i))
    (hcut:∀ᶠ i in U,χ (γ i)=1) :
      ∀j:ℕ,∀ᶠ i in U, Nonempty (Split A (r i)) ∧
        ∃R':Reps A N (r i), R'.rep=R.rep ∧
          ∀(P:Split A (r i)) {h:ℕ} (hh:2^h∣r i-1) {t:cutGroup χ} {ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) t → ReciprocalSums.RayClassGroups.Signed (r i) t ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)),
            Table o π π₀ ιc S.e R' P hα hβ hab M w z b L a ψ ∧
            (∀v:Digit h, ∃g:cutGroup χ,b g=1 ∧ ψ g=v) ∧
            At hα hβ o π₀ ιc R' P hab M w j L a ψ 0 := by
  have hclean : ∀ᶠ i in U,∀j,Clean (R.rep j).val (r i) := by
    rw [Filter.eventually_all]
    intro j
    let J:=(R.rep j).val
    filter_upwards [hu.eventually (eventually_gt_atTop (Ideal.absNorm J))] with i hi
    have h : (r i).Coprime (Ideal.absNorm J) :=
      (Nat.Prime.coprime_iff_not_dvd (Fact.out:(r i).Prime)).mpr
        (Nat.not_dvd_of_pos_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors (R.rep j)) hi)
    have ht:IsCoprime (Ideal.absNorm J:ℤ) (r i:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using h.symm
    have ht' : IsCoprime (Ideal.absNorm J:A) (r i:A) := by simpa using ht.map (Int.castRingHom A)
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    exact ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr ht').ge.trans
      (sup_le_sup_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem J))) _)
  intro j
  filter_upwards [hclean,hcut,hf,hu.eventually (eventually_gt_atTop (p+N+2))]
      with i hi hi' hfi hri
  have hco := (Nat.Prime.coprime_iff_not_dvd (Fact.out:(r i).Prime)).mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (show N<r i by omega))
  let R':Reps A N (r i):=⟨R.rep,R.at_class,R.hN,hi⟩
  refine ⟨CM.AxisPair.Ray.split_at o hχ ⟨_,hi'⟩ hfi (by omega) (by omega),
     R',rfl,fun P k hh t ψ ht hs=>?_⟩
  have hz':Labels (e:=S.e) (o:=o) R' z := hz
  have hG':∀g,CM.AxisPair.Ray.Law ιc o S.e π R' z g (b g).toAdd := hG
  obtain ⟨L,a,ρ,hT⟩:=assemble o S (hπ.marker S) ho hχ hd hunit he hz'
    hα hβ hab M w hb hG' P hh
  obtain ⟨L',a',T',honto⟩:=hT.signed o S hπ ho hχ hd hunit he hz' hb hG' (by omega) ht hs
  refine ⟨L',a',T',honto,T'.augmented ?_⟩
  rw [Hilbert.old_eigen o (hπ.marker S) ho hχ hα hβ hab hp hc ιc ha hco]
  have h₀ : (diagram α β).HLevel χ (oldTrace π₀ o R' (Triad.read ιc M α β)) j 0 :=
    old_zero h o (hπ.marker S) ho hχ ιc R' M j
  have he₀ := CM.AxisPair.Hilbert.times
    (CM.AxisPair.Hilbert.times h₀ (Series.pointTrace (E α β) (r i)-2)) w
  simpa only [smul_zero] using he₀

end Angle
end ReciprocalSums.CrossPrime.Triad
