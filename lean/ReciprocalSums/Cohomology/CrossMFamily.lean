import ReciprocalSums.GaloisActions.CrossGODCouple
import ReciprocalSums.Cohomology.CrossMRowFibre
import ReciprocalSums.GaloisActions.CrossGThread
import ReciprocalSums.GaloisActions.CrossGBill

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Braid (Motion roll Reflects)
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Pass.Lens Triad.Geometry
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "AA₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

open ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open Triad.Weave
local notation "DX" => ℕ × ℕ
variable {χ:Quad ℚ} {α β:ℚ} {K n p k d s r E:ℕ} {ε:ℚ}
    {S:Finset ℕ} {U:Axes (Geom α β)} {τ τ₀ a₀ b₂:GI} {ζ:AA₂}
    {ξx:ZMod (2^(n+1))→Tate.U (n+1)}
    {g:ZMod (2^(n+1))→G₂} {f:G₂} {x:ℕ→Unram.L} {Z:Points (α:C₂) (β:C₂)→+C₂}
    {H:Type} [Fintype H] {π:ArithmeticFiber n} (L:Lens π)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F₁ F₂:cutField χ→+*k₂}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {u:Oˣ}
    {q:ℕ→ℕ} {η:∀i,cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height (q i))}
    {σ w:ℕ→Γ (cutField χ)→ℕ} {gauge:∀i,G₂→Address n (ReciprocalSums.RayClassGroups.height (q i))}
    {u₁:Ultrafilter ℕ} {h₀:DX→cutGroup χ} {l:(DX→cutGroup χ)→L.space k}
    {X:Fin (2^E+1)→DX→Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d)}
    {Z₀ Z₁:∀i:DX,GI→Address n (ReciprocalSums.RayClassGroups.height (q i.2))→Geom α β}
    {X₁:DX→cutGroup χ→L.space k→+Geom α β}
    {v:H→DX→Derivative.Place χ} {y:DX→Derivative.Place χ}
    {Y₀:Submodule O (LineRecord χ DX (L.space k))}

theorem family (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (M:Dial (L.Index k) (L.space k))
    (M₀:Dial (L.Index d) (L.space d)) (N:Dial (L.Index s) (L.space s))
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hn:3≤n) (hd:0<d) (hk:0<k) (hs:0<s)
    (hdr:d ≤ r) (hrs:r ≤ s) (hsk:s ≤ k)
    (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (base:Base α β U χ τ₀) (hgood:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣bad α β)
    (hχ:Cuts (-(p:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (mark:High.Mark ζ ξx g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hρ:Function.Surjective ρ)
    (h₁:Aligned ι F₁ a₀) (h₂:Aligned ι F₂ b₂)
    (hq:Tendsto q (u₁:Filter ℕ) atTop)
    (hh:Tendsto (fun j=>ReciprocalSums.RayClassGroups.height (q j)) (u₁:Filter ℕ) atTop)
    (hstage:∀ᶠ i in (u₁:Filter ℕ),
      let b:=roll θ (q i) (η i) u n
      Fact (q i).Prime ∧ ¬q i∣2 ∧ ¬q i∣p ∧
      (∃g t:cutGroup χ,AbsoluteFrob (q i) g.val ∧
        shave 3 (θ g)=Multiplicative.ofAdd 4 ∧ AtInertia (q i) t.val ∧ Signed (q i) t (η i)) ∧
      Hand (gauge i) ∧ b ∘ twistedRes dyad a₀⁻¹=gauge i ∧
      (∀c:GI,c=a₀ ∨ c=b₂ →
        (∀g:G₂,twistedRes dyad c⁻¹ g∈cutGroup χ) ∧
        ∃j:Address n (ReciprocalSums.RayClassGroups.height (q i)),Axis (b ∘ twistedRes dyad c⁻¹) j ζ ∧
          j+j=0 ∧ L.unbeam u k (ReciprocalSums.RayClassGroups.height (q i)) j= -1))
    (hclock:∀ᶠ i in (u₁:Filter ℕ),¬2∣q i ∧ (∃t,Signed (q i) t (η i)) ∧
      ∀z∈cutGroup χ,L.unbeam u k (ReciprocalSums.RayClassGroups.height (q i)) (roll θ (q i) (η i) u n z)=
        ReciprocalSums.DescentCohomology.Radial.phase (L.raised k) (σ i) (w i) (A.pull z)) :
    let a:=fun i:DX=>L.unbeam u k (ReciprocalSums.RayClassGroups.height (q i.2))
    let b:=fun j=>roll θ (q j) (η j) u n
    let b':=fun i:DX=>b i.2
    let a₀':=fun j=>L.unbeam u d (ReciprocalSums.RayClassGroups.height (q j))
    let V:=ReciprocalSums.DescentCohomology.Shore.twin q u₁
    let t:=AdjoinRoot.mk (L.raised k) L.test
    let eps:=fun i:DX=>i.1+1
    Triad.Shore.InitialRows A M₀ hα hm hl ι F₁ F₂ σ w S q u₁ a₀' b gauge E X →
    (∀ᶠ i in (V:Filter DX),Motion (cutGroup χ) (b' i) ∧ Reflects χ (b' i)) →
    (∀z:DX→cutGroup χ,Triad.Shore.Near V (fun i=>a i (b' i (z i).val)) (l z)) →
    (∀ᶠ i in (V:Filter DX),Loc (fun z:cutGroup χ=>a i (b' i z.val)) ∧
      ∀x y:cutGroup χ,(2:L.space k)^eps i ∣
        a i (b' i (x*y).val)-a i (b' i x.val)*a i (b' i y.val)) →
    l (h₀*h₀)= -1 →
    Triad.Panel.Permit U τ p V eps (q ∘ Prod.snd) b' (fun _ P=>StableSheet χ P ζ)
      (Option H) (plusOne v y) Z₁ →
    (∀ᶠ i in (V:Filter DX),Triad.Panel.Link U (eps i) (y i) (Z₀ i) (Z₁ i)) →
    Triad.Shore.CMRow U M V eps a b' (q ∘ Prod.snd) ζ l (h₀*h₀) t s
      (allPlaces (plusOne v y)) Z₁ X₁ →
    Y₀ ≤ Submodule.span O (Set.range (fun j=>inflateRow (L.fall ((hdr.trans hrs).trans hsk))
      (Triad.Shore.reading A ι U V eps (X j)))) ⊔
      Triad.Shore.cmSpace U M V eps a b' (q ∘ Prod.snd) ζ l (h₀*h₀) t r (allPlaces v) →
    (∀f∈Y₀,∀g'∈squareList v,∀c:L.space k,f (g',c)=0) →
    (∀g'∈squareList (plusOne v y),∀c:L.space k,
      Triad.Shore.orientAt U V (h₀*h₀) (Triad.Shore.register U V eps X₁) (g',c)=0) →
    ∀v₀:L.space s,∃C D P C':ℕ, 0<C ∧ 0<D ∧ 0<P ∧ ∀e:ℕ,
      ∃(T:DX→Set (cutGroup χ→L.space s→+Geom α β)) (D₀:Finset (DX→cutGroup χ)),
      Y₀ ≤ Triad.Shore.Meets U V (L.fall hsk) e (fun i=>AddSubmonoid.closure (T i)) ∧
      (∀f∈Y₀,∀z∈D₀,∀t,f (z,t)=0) ∧
      (∀z∈D₀,∀t:L.space k,Triad.Shore.orientAt U V (h₀*h₀) (Triad.Shore.register U V eps X₁) (z,t)=0) ∧
      (∀ᶠi in (V:Filter DX),∀z'∈T i,∀x v,(2:ℕ)^e • z' x v=0) ∧
      (∀L₀:ℕ,∀ᶠi in (V:Filter DX),FibreBill L M N hα hm hl U χ τ p hsk S θ u ζ
        a₀ b₂ (T i) D₀ i (ReciprocalSums.EllipticCurves.TateImage.squareAt χ (y i).frob) (y i).inertia⁻¹
        (eps i) e C D P C' L₀ v₀ (fun z:cutGroup χ=>a i (b' i z.val)) (X₁ i)) := by
  intro a b b' a₀' V t eps hX hb hlm hL hh₀ hpermit hlink hc' hy hzero hz v₀
  let C₀:=Weave.discount α β hα hm hl hS
  let C:=OddDeck.table_floor sm hS
  obtain ⟨cost,len,hTag⟩:=N.tag (n+1) 0
  let fee:=jointFee (Fintype.card (L.Index s)) cost
  have hfee:0<fee:=jointFee_pos _ _
  refine ⟨fee*fee,1*fee,(2:ℕ)^C₀*2^C,C,Nat.mul_pos hfee hfee,
    Nat.mul_pos (by decide) hfee,Nat.mul_pos (by positivity) (by positivity),?_⟩
  intro e
  let L₁:=L.fall (hdr.trans hrs)
  let L₂:=L.fall hsk
  let B:=fun i:DX=>Triad.Shore.Eligible (α:=α) (β:=β) M χ (a i) L₂ (b' i) (q i.2) ζ e (allPlaces v i)
  let R:=fun i:DX=>Triad.Shore.Stripe A M₀ L₁ ι hα hm hl F₁ F₂ (σ i.2) (w i.2) (q i.2) S e
    (a₀' i.2) (b i.2) (gauge i.2) (-(gauge i.2))
  have ht:Tendsto eps (V:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hq)
  have hwave {j:ℕ} (hj:0<j) : ∀ᶠi in (u₁:Filter ℕ),
      Wave e (L.unbeam u j (ReciprocalSums.RayClassGroups.height (q i))) := by
    filter_upwards [hh.eventually (L.turns hj e)] with i hi
    exact ⟨L.unbeam_origin u j _,L.unbeam_law u hi⟩
  refine ⟨fun i=> R i ∪ B i,squareList v,hy.trans (sup_le ?_ ?_),hzero,?_,?_,?_⟩
  · refine Triad.Shore.stripe_meets (θ₁:=fun j=> -(gauge j)) A M₀ U hX (hdr.trans hrs) hsk hq ?_ B
    filter_upwards [hwave hd,hstage] with i hw hi
    obtain ⟨_,_,_,_,hu,_,_⟩:=hi
    exact ⟨hw,hu,hu.minus,fun z=>add_neg_cancel (gauge i z)⟩
  · exact Triad.Shore.cm_meets M (L.fall hsk) (L.fall_surj hsk) (L.fall_ker hsk) hrs
      base ht hlm hh₀ hL (hb.mono fun _ hi=>hi.1) R
  · rw [squareList_step] at hz
    exact fun z h=>hz z (Finset.mem_insert_of_mem h)
  · refine Eventually.of_forall fun i z h=>?_
    rcases h with h|h
    · exact Triad.Shore.stripe_cap A M₀ h
    · exact Triad.Shore.eligible_cap M h
  · intro L₀
    obtain ⟨P₀,hP₀⟩:=Braid.moving_split L (C:=1) hn hs e hχ hθ hα hm hl u
    have hplaces:=Triad.Shore.Compare.step_places S ht hpermit hlink e L₀
    filter_upwards [hplaces,hc'.actual,hb,(twin_last q u₁).eventually hstage,
      (twin_last q u₁).eventually hclock,(twin_last q u₁).eventually (hwave hd),
      (twin_last q u₁).eventually (hwave hs),
      (twin_last q u₁).eventually (hwave hk),
      (twin_last q u₁).eventually (hh.eventually (eventually_ge_atTop P₀))]
      with i hp hreal hb' hst hclock' hw₀ hw₁ hw₂ hsize
    obtain ⟨B₀,Q,hQ,hchar,haux,he',hbig,hne,hold,hfresh,hfrob,hσ,hset,hprev⟩:=hp
    obtain ⟨hq',ho,hp',⟨g₁,t₁,hg,hv,ht₁,hψ⟩,hhand,hreal₁,hsite⟩:=hst
    obtain ⟨_,_,hphase⟩:=hclock'
    obtain ⟨P',Q',hz',hrow,hstable,hfixed⟩:=hreal
    have hfall:L₂ ∘ a i=L.unbeam u s (ReciprocalSums.RayClassGroups.height (q i.2)) :=
      funext (L.fall_unbeam hsk u _)
    have hmid:Wave e (L₂ ∘ a i):=hfall.symm ▸ hw₁
    let _ : Fact (q i.2).Prime:=hq'
    let _ : Fact (y i).q.Prime:=⟨haux.prime⟩
    let _ : Q.IsPrime:=hQ
    let _ : CharP (ZI ⧸ Q) (y i).q:=hchar
    refine ⟨(y i).q,eps i,B₀,q i.2,inferInstance,inferInstance,
      (y i).frob,Q,hQ,hchar,allPlaces v i,t₁,η i.2,a i,b' i,
      haux,he',hbig,hne,hold,hfresh,hfrob,hσ,rfl,hψ,rfl,rfl,hmid,hb'.1,hb'.2,hprev,
      ⟨P',Q',Z₁ i,hz',hrow,hstable,?_⟩,?_,?_⟩
    · rw [hset] at hfixed
      exact hfixed
    · intro hγ hℓ hu hbad hneq hnot hnS hclock htor P₂ Q₂ Z₂ c Y
        hdesc hsheet hout hthread hmeasured
      have haxis:∀d:GI,d=a₀ ∨ d=b₂ →
          (∀g:G₂,twistedRes dyad d⁻¹ g∈cutGroup χ) ∧
          ∃j:Address n (ReciprocalSums.RayClassGroups.height (q i.2)),Axis (b' i ∘ twistedRes dyad d⁻¹) j ζ ∧
            j+j=0 ∧ L₂ (a i j)= -1:=by
        intro c h
        obtain ⟨hm',j,haxis,hjj,ha⟩:=hsite c h
        refine ⟨hm',j,haxis,hjj,?_⟩
        exact (congrArg L₂ ha).trans (by rw [map_neg,map_one])
      have hp₀:∀j,L₁ ((L₂ ∘ a i) j)=a₀' i.2 j:=by
        intro j
        rw [hfall]
        exact L.fall_unbeam (hdr.trans hrs) u _ _
      have hph:∀g∈cutGroup χ,a₀' i.2 (b' i g)=
          ReciprocalSums.DescentCohomology.Radial.phase (L.raised d) (σ i.2) (w i.2) (A.pull g):=by
        intro g hg'
        refine (L.fall_unbeam ((hdr.trans hrs).trans hsk) u _ (b' i g)).symm.trans ?_
        refine (congrArg (L.fall ((hdr.trans hrs).trans hsk)) (hphase g hg')).trans ?_
        unfold ReciprocalSums.DescentCohomology.Radial.phase
        rw [map_mul,map_pow,map_add,map_one]
        rfl
      exact stripe_and_eligible (M:=M) (C:=C) (C₀:=C₀)
        (allPlaces v i) u hθ hψ N L₂ (L.fall_surj hsk) hw₂ hmid sm hS le_rfl
        base hb'.1 rfl hgood hthread hdesc hsheet hmeasured
        (fun l _ h₂ hq hℓ' hprev=>hout l h₂ hq (by simp only [Finset.mem_insert,not_or]; exact ⟨hℓ',hprev⟩))
        hα hm hl hχ hb'.2 hγ v₀ hℓ hu hbad hneq hnS hnot hclock htor Q a₀ b₂
        haxis (by omega) mark hζ hf hfix hxx hZ ss hTag A he hρ h₁ h₂ L₁ M₀ hw₀ hp₀ hph
        le_rfl hhand hhand.minus (fun g=>add_neg_cancel (gauge i.2 g)) hreal₁
    · change ∀Y:GI→L.space s→+Geom α β,Weave.Thread (cutGroup χ) (L₂ ∘ a i) (-(b' i)) e Y →
        ∀X:GI→L.space s→+Geom α β,Weave.Thread (cutGroup χ) (L₂ ∘ a i) (b' i) e X → ∀z:GI,
          Split (ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) (q i.2) z) (2^e)
            (localValue (ReciprocalSums.DescentCohomology.Tame.vertex (q i.2)) z (Weave.cup N hα hm hl e (L₂ ∘ a i) (b' i) ((2:ℕ) • X) Y))
      rw [hfall]
      intro Y hY X hX z
      have spr := hP₀ hsize ho hp' hg hv ht₁ hψ hb'.1 hX hw₁ N hY z le_rfl
      rw [pow_one] at spr
      exact spr
end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
