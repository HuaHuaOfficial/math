import ReciprocalSums.ModularForms.CrossHDial

/-! A common family of genuine geometric rows at the same prime and precision. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin (Cell)
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.CrossPrime.Triad.Stage ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.CrossPrime.Triad.Relative (Leaf)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups (height)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Radial (Depth transpose_action Shift Accord Room source_rows)
open Module

section Native
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
    {a b c n e d:ℕ} {p:Polynomial (Store n)}
    {G H:Shift (Cell m D s v I F a b c) p}

theorem observation (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G):
    Strict m D s v I F p e (traceAt G):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,tracked_rule h⟩
  · exact congrArg (fun w:(Cell m D s v I F a b c)=>w.val g 0 0) (h.torsion x)
  · exact (G x).property.2.2.1 0 0 g
  · apply AddMonoidHom.ext
    intro x
    change (G x).val g 0 0=0
    rw [(G x).property.2.2.2.1 g hg] <;> rfl
  · apply AddMonoidHom.ext
    intro x
    change (G x).val (resGal F g) 0 0=0
    rw [(G x).property.2.2.2.2.1 g] <;> rfl

theorem recover (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G)
    (h':Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p H)
    (he:traceAt G=traceAt H)
    (z:AdjoinRoot p):(2:ℕ) • G z=(2:ℕ) • H z:=by
  have hh:=h.twice_sub h'
  have hg:∀g x,traceAt (G+G-(H+H)) g x=0:=by
    intro g x
    have hx:=DFunLike.congr_fun (congrFun he g) x
    change traceAt G g x + traceAt G g x - (traceAt H g x + traceAt H g x)=0
    rw [hx,sub_self]
  have hw:=DFunLike.congr_fun (tracked_zero hh hg) z
  rw [two_nsmul,two_nsmul]
  exact sub_eq_zero.mp hw

theorem populate {J:Type} {M:Mat d}
    (h:Room (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) M n e b)
    {W:J→Fin d→ReciprocalSums.DescentCohomology.Dual.Char (Store n)}
    (hi:∀x y,(∀j z,(2:ℕ) • W x j z=(2:ℕ) • W y j z)→x=y)
    (hw:∀x,(∀j,Depth e (W x j)) ∧
      transpose_action (Polynomial.aeval (cycle n (axle M)) p) (W x)=0):
    ∃ X:J→Tape m D p,Function.Injective X ∧ ∀x,Strict m D s v I F p e (X x):=by
  obtain ⟨l,hi',h₀⟩:=h
  choose A ha using fun x=>h₀ (W x) (hw x).1
  choose R hr using fun x=>acquire hi' (hw x).1 (ha x).2.2 (hw x).2
  refine ⟨fun x=>traceAt (R x),?_,fun x=>observation (hr x).1⟩
  intro x y hxy
  apply hi x y
  intro j z
  have hh:=recover (hr x).1 (hr y).1 hxy (AdjoinRoot.of p z)
  rw [(hr x).2.first,(hr y).2.first] at hh
  have ht:=congrArg (l j) hh
  rwa [map_nsmul,map_nsmul,(ha x).2.1.first,(ha y).2.1.first] at ht

end Native

variable {K:IntermediateField ℚ AA} {r n d e:ℕ} {α β:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}
    {p:ArithmeticFiber n} (Q:Lens p)

theorem supply_window {L:Mat d}
    (h:WindowAt α β S ρ θ r ψ F L n (e+1)) (q:Polynomial (Store n)) {t:ℕ}
    (ht:t≤finrank (Store n) (LinearMap.ker (Polynomial.aeval (cycle n (axle L)) q).toLin')):
    Supply α β S ρ θ r ψ F q e t:=by
  let B:=Polynomial.aeval (cycle n (axle L)) q
  let J:=(Fin (2^n) × Fin (finrank (Store n) (LinearMap.ker B.toLin')))→ZMod (2^e)
  obtain ⟨W,hW,hX⟩:=source_rows n e B
  obtain ⟨X,hY,hZ⟩:=populate (a:=cutSize r) (c:=16*cutSize r) (b:=cutSize r)
    (m:=(α:K)) (D:=(β:K)) (s:=Artin.project (qθ ρ θ r)) (v:=Artin.project (ψ.comp ρ))
    (I:=outside ρ r S) (F:=F) (M:=L) (n:=n) (e:=e+1) (p:=q) h hW hX
  have hc:Fintype.card (Fin (2^(e*(2^n*t))))≤Fintype.card J:=by
    rw [Fintype.card_fin,show Fintype.card J=(2^e)^(2^n*finrank (Store n) (LinearMap.ker B.toLin'))
      by simp only [J,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card],←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
  obtain ⟨ι⟩:=Function.Embedding.nonempty_of_card_le hc
  exact ⟨X ∘ ι,hY.comp ι.injective,fun x=>hZ _⟩

theorem plentiful {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hp:Prime p)
    (hq:Tendsto (fun i=>cutSize (q i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K α β (q i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size α β S ρ θ (q i) (φ i) F=(2^cutSize (q i))^(d*(cutSize (q i)+1)))
    (hl:Tendsto B V (𝓝 L)):
    ∀ᶠ j:ℕ in atTop,∀e:ℕ,∀ᶠ i in V,Supply α β S ρ θ (q i) (φ i) F (Q.raised j) e
      (Q.test.natDegree*multiplicity p (sampleAt (two_mem two_adic_irreducible) n L.det)):=by
  have hf:=fixed_limit hl (hb.mono fun _ hi=>ReciprocalSums.CrossPrime.Triad.Watch.at_linear hi.1)
  filter_upwards [Q.stages hp (axle L)] with j hj
  rw [←hf] at hj
  intro e
  filter_upwards [all_windows hq hb hl n (e+1)] with i hi
  exact supply_window hi _ hj


end ReciprocalSums.CrossPrime.Triad.Radial

end
