import ReciprocalSums.Cohomology.CrossMRowFlight
import ReciprocalSums.Cohomology.CrossMRowPress
import ReciprocalSums.Cohomology.CrossMLineage

/-! Constructor for the actual arithmetic fibre. Use the same finite
corrected CM row for the payments, all old Frobenius squares, and
the new transverse reading. Only the final bound is taken over all e. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (reprLow tick fall_repr)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.WeilPairing.Descent (Split)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.CrossPrime.Triad.Geometry (bad)
open ReciprocalSums.CrossPrime.Triad.Shore ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects roll)
open ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.Shear
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "AA₂" => PadicAlgCl 2

variable {α β:ℚ} {χ:Quad ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {δ τ₀ a₀ b₂:GI}
    {I J J':Type} [Fintype J] [Fintype J']
    {p n k s:ℕ} {π:ArithmeticFiber n} (L:Lens π)
    (M:Dial J (L.space k)) (N:Dial J' (L.space s)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {ζ:AA₂} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {u:Oˣ}
    {e C D P C₂:ℕ}

/-- What the arithmetic table and its two components have to supply.
The old/new inertia laws, old zeroes on the descended row and the new
coordinate values are NOT hypotheses here. -/
def FibreBill (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (χ:Quad ℚ) (δ:GI) (p:ℕ) (hs:s ≤ k)
    (S:Finset ℕ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (u:Oˣ) (ζ:AA₂)
    (a₀ b₂:GI) (T:Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β))
    (D₀:Finset (I→cutGroup χ)) (i:I) (g σ:cutGroup χ)
    (E e C D P C₂ L₀:ℕ) (v:L.space s)
    (lam:cutGroup χ→L.space k) (z:cutGroup χ→L.space k→+ReciprocalSums.CrossPrime.Triad.Geom α β) : Prop :=
  ∃(ℓ t B q:ℕ) (_:Fact ℓ.Prime) (_:Fact q.Prime)
    (γ:GI) (Q:Ideal ZI) (_:Q.IsPrime) (_:CharP (ZI ⧸ Q) ℓ)
    (old:Finset ℕ) (h:cutGroup χ) (ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height q))
    (A:Address n (ReciprocalSums.RayClassGroups.height q)→L.space k)
    (b:GI→Address n (ReciprocalSums.RayClassGroups.height q)),
    ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p t B ℓ γ ∧ e≤t ∧ L₀<ℓ ∧ ℓ≠q ∧ ℓ∉old ∧ ℓ∉S ∧
    (∀w:ZI,Ideal.Quotient.mk Q (γ • w)=(Ideal.Quotient.mk Q w)^ℓ) ∧
    InQ Q σ.val ∧ ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ=g ∧
    Signed q h ψ ∧ b=roll θ q ψ u n ∧ lam=(fun x:cutGroup χ=>A (b x.val)) ∧
    Wave e (L.fall hs ∘ A) ∧ Motion (cutGroup χ) b ∧ Reflects χ b ∧
    (∀q'∈old,∃γ' t' B',ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p t' B' q' γ' ∧ e≤t' ∧ L₀<q' ∧ q'≠q ∧
      (∃x'∈D₀,x' i=ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ')) ∧
    (∃(P' Q':Address n (ReciprocalSums.RayClassGroups.height q)→ReciprocalSums.CrossPrime.Triad.Geom α β) (Z':GI→Address n (ReciprocalSums.RayClassGroups.height q)→ReciprocalSums.CrossPrime.Triad.Geom α β)
      (hz:TwistedDescent χ (-b) E P' Q' Z'),
      z=mirrorLedger M A hz.thread 1 ∧ StableSheet χ P' ζ ∧
      (∀l:ℕ,∀[Fact l.Prime],l≠2→l≠q→l∉insert ℓ old→OddDeck.Fixed χ l P')) ∧
    (γ∉cutGroup χ → ¬ℓ∣2 → ¬ℓ∣p → ¬ℓ∣bad α β → ℓ≠q → ℓ∉old → ℓ∉S →
      (∀x,AtInertia ℓ x→b x=0) →
      (∀x,AtInertia ℓ x→∀w:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • w=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) x w=w) →
      ∀(P' Q':Address n (ReciprocalSums.RayClassGroups.height q)→ReciprocalSums.CrossPrime.Triad.Geom α β) (Z':GI→Address n (ReciprocalSums.RayClassGroups.height q)→ReciprocalSums.CrossPrime.Triad.Geom α β)
        (c:L.space k) (Y:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β),
      TwistedDescent χ (-b) e P' Q' Z' → StableSheet χ P' ζ →
      (∀l:ℕ,∀[Fact l.Prime],l≠2→l≠q→l∉insert ℓ old→OddDeck.Fixed χ l P') →
      Thread (cutGroup χ) (L.fall hs ∘ A) b e Y →
      Measured χ M A (L.fall hs) b e c Z' Y →
      ∀z'∈T,∃X:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β,(∀g':cutGroup χ,X g'.val=P • z' g') ∧
        Prepaid N hα hm hl χ (L.fall hs ∘ A) b ℓ e C D a₀⁻¹ b₂⁻¹ (insert q old)
          {x|InQ Q x} (shiftBy v (against γ ((2:ℕ)^C₂ • Y))) X) ∧
    ∀Y:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β, Thread (cutGroup χ) (L.fall hs ∘ A) (-b) e Y →
    ∀X:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β, Thread (cutGroup χ) (L.fall hs ∘ A) b e X → ∀z':GI,
      Split (decomp (cutGroup χ) (site q) z') (2^e)
        (localValue (site q) z' (cup N hα hm hl e (L.fall hs ∘ A) b ((2:ℕ) • X) Y))

theorem flights
    (d:ReciprocalSums.CrossPrime.Triad.Base α β U χ τ₀) (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hθ:Visible (cutGroup χ) S θ)
    (hgood:∀l:ℕ,∀[Fact l.Prime],l≠2→l∉S→¬l∣bad α β)
    (ht:∀x,twistedRes dyad b₂⁻¹ x∈cutGroup χ) (hne:χ a₀⁻¹≠χ b₂⁻¹)
    {μ:Ultrafilter I} {E:I→ℕ} {ψ:I→cutGroup χ→L.space k}
    {l:(I→cutGroup χ)→L.space k} {z:I→cutGroup χ→L.space k→+ReciprocalSums.CrossPrime.Triad.Geom α β}
    (tr:Tracks μ E ψ z) (ha:Tendsto E (μ:Filter I) atTop)
    (hlam:∀x:I→cutGroup χ, Near μ (fun i=>ψ i (x i)) (l x))
    (hL:∀ᶠi in (μ:Filter I), Loc (ψ i) ∧
      ∀x y,(2:L.space k)^E i ∣ ψ i (x*y)-ψ i x*ψ i y)
    (hs:s ≤ k) (h:I→cutGroup χ) (hh:l h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:L.space k,
      orientAt U μ h (register U μ E z) (x,tick L k ^ s * t)=0)
    (D₀:Finset (I→cutGroup χ))
    (hz:∀x∈D₀,∀t:L.space k,orientAt U μ h (register U μ E z) (x,t)=0)
    (g σ:I→cutGroup χ) (T:I→Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β)) (v:L.space s)
    (hin:∀L₀:ℕ, ∀ᶠi in (μ:Filter I),FibreBill L M N hα hm hl U χ δ p hs S θ u ζ
      a₀ b₂ (T i) D₀ i (g i) (σ i) (E i) e C D P C₂ L₀ v (ψ i) (z i)) :
    ∀ᶠi in (μ:Filter I),Flight L N hα hm hl U χ δ p (T i) D₀ i (g i) e C D P (2^C₂) v
      (fun t=>orientAt U μ h (register U μ E z) (σ,reprLow L hs t)) := by
  obtain ⟨L₀,hL₀⟩:=auxiliary_quiet hα hm hl
  let δ₀:O := (ReciprocalSums.EllipticCurves.TateImage.limit μ (ReciprocalSums.CrossPrime.Triad.overCut U χ) h + 1).det
  let w₀:L.space k→+ReciprocalSums.EllipticCurves.Evaluation.V O := rebate U μ h _ (tr.inside ha hlam) 1
  have hpr := tr.press ha hlam hL M.b (L.fall hs) (L.fall_surj hs)
    (tick L k ^ s) (L.fall_ker hs) h hh h₀ D₀ hz σ e
  filter_upwards [hin L₀,hpr,ha.eventually (eventually_ge_atTop e)] with i hi hv hei
  obtain ⟨ℓ,t,B,q,hℓ,hq,γ,Q,hQ,hchar,old,f,ξ,A,b,haux,he,hbig,hne',hol,hfresh,hf,hσ,hg,
    hξ,hb,hphase,hA,hmot,hanti,hold,⟨P',Q',Z',hZ,hz',hstable,hfix⟩,hpre,hmv⟩:=hi
  obtain ⟨y,hy,hy',hyold,hyn⟩:=hv
  rw [hphase] at hy
  rw [hphase,hz'] at hy'
  have hthread:Thread (cutGroup χ) (L.fall hs ∘ A) b e (spread y):=expand_line hy
  obtain ⟨z',hz'',hmeasure⟩:=Measured.of_press (M:=M) (a:=A) (T:=L.fall hs)
    (δ:=δ₀) (v:=y) (w:=(slot U e).comp w₀) d hmot hZ hei (fun _=>slot_tors U e _) hy'
  have hγ:γ∉cutGroup χ:=by
    change χ γ≠1
    rw [haux.sign]
    decide
  have h₂:¬ℓ∣2:=Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ:¬ℓ∣p:=Nat.not_dvd_of_pos_of_lt hp haux.past
  have hbad:=hgood ℓ (ne_of_gt haux.odd) hfresh
  have hquiet (j:ℕ) (hj:j∈insert ℓ old) :
      (∀x:GI,AtInertia j x→b x=0) ∧
      (∀x:GI,AtInertia j x→∀w:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • w=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) x w=w):=by
    obtain ⟨γ',t',B',haux',hb',hn'⟩:
        ∃γ' t' B',ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p t' B' j γ' ∧ L₀<j ∧ j≠q:=by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨_,_,_,haux,hbig,hne'⟩
      obtain ⟨γ',t',B',haux',_,hb',hn',_⟩:=hold j hj
      exact ⟨_,_,_,haux',hb',hn'⟩
    obtain ⟨hc,htor⟩:=hL₀ hp hχ hθ hξ u n haux' hb' hn'
    exact ⟨by rw [hb]; exact hc, fun x hx=>htor x hx e⟩
  have hnew:=hquiet ℓ (Finset.mem_insert_self _ _)
  have hmul := hthread.multiplied ((2:ℕ)^C₂)
  refine ⟨Address n (ReciprocalSums.RayClassGroups.height q),inferInstance,L.fall hs ∘ A,b,ℓ,t,B,q,hℓ,hq,
    γ,(σ i).val,a₀⁻¹,b₂⁻¹,Q,hQ,hchar,old,(2:ℕ)^C₂ • spread y,haux,he,hf,hσ,hg,hA,hmot,
    hanti,hmul,ht,hne,fun j hj=>(hquiet j hj).1,fun j hj=>(hquiet j hj).2,
    hpre hγ h₂ hₚ hbad hne' hol hfresh hnew.1 hnew.2 _ _ _ _ _ hz'' hstable hfix hthread hmeasure,
    hmv _ ((hmul.negative_at hanti hγ).translated v),?_,?_⟩
  · intro j hj
    obtain ⟨γ',t',B',haux',he',_,_,⟨x',hx',hg'⟩⟩:=hold j hj
    refine ⟨_,_,_,haux',he',⟨x',hx',hg'⟩,?_⟩
    intro w
    have heq:spread y (γ'^2) = y (x' i):=by
      rw [hg']
      exact spread_val y _ (ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ').property
    rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,heq,hyold x' hx',nsmul_zero]
  intro j
  have hread:=hyn (reprLow L hs (v*N.c j))
  rw [fall_repr] at hread
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,spread_val y _ (σ i).property]
  exact congrArg (fun w:ReciprocalSums.CrossPrime.Triad.Geom α β=>(2:ℕ)^C₂ • w) hread


/-- A single complete low-layer payment on the real family suffices;
the inertial reading is that of the very same oriented high-layer row. -/
theorem from_bills
    (d:ReciprocalSums.CrossPrime.Triad.Base α β U χ τ₀) (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hθ:Visible (cutGroup χ) S θ)
    (hgood:∀l:ℕ,∀[Fact l.Prime],l≠2→l∉S→¬l∣bad α β)
    (ht:∀x,twistedRes dyad b₂⁻¹ x∈cutGroup χ) (hne:χ a₀⁻¹≠χ b₂⁻¹)
    {μ:Ultrafilter I} {E:I→ℕ} {ψ:I→cutGroup χ→L.space k}
    {l:(I→cutGroup χ)→L.space k} {z:I→cutGroup χ→L.space k→+ReciprocalSums.CrossPrime.Triad.Geom α β}
    (tr:Tracks μ E ψ z) (ha:Tendsto E (μ:Filter I) atTop)
    (hlam:∀x:I→cutGroup χ, Near μ (fun i=>ψ i (x i)) (l x))
    (hL:∀ᶠi in (μ:Filter I), Loc (ψ i) ∧
      ∀x y,(2:L.space k)^E i ∣ ψ i (x*y)-ψ i x*ψ i y)
    (hs:s ≤ k) (h:I→cutGroup χ) (hh:l h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:L.space k,
      orientAt U μ h (register U μ E z) (x,tick L k ^ s * t)=0)
    {r:ℕ} (hr : r ≤ s) (hD:0<L.test.natDegree)
    (Y:Submodule O (World χ I (L.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O))
    (he:∀f∈Y,∀x a b,f (x,a+b)=f (x,a)+f (x,b))
    (hk:∀f∈Y,∀x a,f (x,tick L k ^ r * a)=0)
    (g σ:I→cutGroup χ)
    (W:L.space k→ₗ[O](L.space k→ReciprocalSums.EllipticCurves.Evaluation.V O))
    (hW:∀a b,W a b=orientAt U μ h (register U μ E z) (σ,a*b))
    (hread:r*(2^n*L.test.natDegree)≤Module.finrank O (LinearMap.range W))
    (hfamily:∀v:L.space s,∃C D P C₂:ℕ, 0<C ∧ 0<D ∧ 0<P ∧ ∀e:ℕ,
      ∃(T:I→Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β)) (D₀:Finset (I→cutGroup χ)),
      Y ≤ Meets U μ (L.fall hs) e (fun i=>AddSubmonoid.closure (T i)) ∧
      (∀f∈Y,∀x∈D₀,∀t,f (x,t)=0) ∧
      (∀x∈D₀,∀t:L.space k,orientAt U μ h (register U μ E z) (x,t)=0) ∧
      (∀ᶠi in (μ:Filter I),∀z'∈T i,∀x v,(2:ℕ)^e • z' x v=0) ∧
      (∀L₀:ℕ,∀ᶠi in (μ:Filter I),FibreBill L M N hα hm hl U χ δ p hs S θ u ζ
        a₀ b₂ (T i) D₀ i (g i) (σ i) (E i) e C D P C₂ L₀ v (ψ i) (z i))) :
    Module.finrank O (Y.map (ReciprocalSums.DescentCohomology.Shore.readAt g)) ≤ s*(2^n*L.test.natDegree) := by
  have hlin:=(orientAt_inside (tr.inside (U:=U) ha hlam) h hh).1
  refine from_meets L N hα hm hl U δ μ hp hχ hr hs hD Y g he hk
    (fun a=>orientAt U μ h (register U μ E z) (σ,a)) (hlin σ) (h₀ σ) W hW hread ?_
  intro v
  obtain ⟨C,D,P,C₂,hC,hD',hP,hall⟩:=hfamily v
  refine ⟨C,D,P,2^C₂,hC,hD',hP,by positivity,?_⟩
  intro e
  obtain ⟨T,D₀,hmeet,hzero,hz,hcap,hin⟩:=hall e
  exact ⟨T,D₀,hmeet,hzero,hcap,flights L M N hα hm hl d hp hχ hθ hgood ht hne
    tr ha hlam hL hs h hh h₀ D₀ hz g σ T v hin⟩

end ReciprocalSums.CrossPrime.Triad.Weave
end
