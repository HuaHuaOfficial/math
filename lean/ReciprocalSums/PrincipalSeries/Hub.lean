import ReciprocalSums.PrincipalSeries.Start
import ReciprocalSums.LocalEstimates.Allowance
import ReciprocalSums.PrincipalSeries.Lineage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "A₂" => PadicAlgCl 2
variable {χ:Quad ℚ} {I E R:Type} [Fintype E] [CommRing R] [Algebra O R]
    {J:I→Type} [∀i,AddCommGroup (J i)] [∀i,Fintype (J i)]
    {m:ℚ} {U:Axes (Geom m)} {M:Dial E R}
    {u:Ultrafilter I} {a:I→ℕ} {A:∀i,J i→R} {b:∀i,Γ ℚ→J i}
    {q:I→ℕ} {ζ:A₂} {l:(I→cutGroup χ)→R} {h:I→cutGroup χ} {t:R}


/-- Empty face: the displayed price identity, not just agreement of the
points in one completion, fixes the actual global row multiplied by β. -/
theorem contracted_seed {J₀:Type} [AddCommGroup J₀] [Fintype J₀]
    {a₀:J₀→R} {b₀:Γ ℚ→J₀} {e:ℕ} {Z₀:Γ ℚ→J₀→Geom m}
    {g:cutGroup χ→R→+Geom m} {D:J₀→Geom m} {x y:Γ ℚ} {d:ℤ}
    (hz:ReciprocalSums.DescentCohomology.Braid.Thread (cutGroup χ) (-b₀) e Z₀)
    (hg:∀u:cutGroup χ,∀t:R,g u t=∑j,
      (PadicInt.toZModPow e (M.coeff (t*a₀ j))).val •
        shiftedPair m (-b₀) (orient m x y D) u.val j)
    (hZ:∀u:cutGroup χ,∀j,Z₀ u.val j=(4:ℕ) • d •
      shiftedPair m (-b₀) (orient m x y D) u.val j) :
    ∀u t,mirrorLedger M a₀ hz 1 u t=((4:ℤ)*d) • g u t:=by
  intro u t
  rw [mirrorLedger_apply,hg,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [one_mul,hZ u j,smul_comm ((4:ℤ)*d),mul_smul]
  simp only [show (4:ℤ)=(↑(4:ℕ):ℤ) from rfl,natCast_zsmul]

/-- Do not choose roots of division a second time or modify the old
sample.  The arithmetic source specifies one normalized top row at the
very same precision, with its finite inertia data. -/
theorem charged_start {r d k:ℕ}
    {strict Y:Submodule O (LineRecord χ I R)}
    {permit:HistoryRule χ m J} {β:ℤ}
    {Z:∀i,Γ ℚ→J i→Geom m}
    {z:I→cutGroup χ→R→+Geom m} {L:I→cutGroup χ→R}
    (ha:Tendsto a (u:Filter I) atTop) (hβ:β≠0)
    (hz:Tracks u a L z)
    (hband:Band U u l {h} t r d (orientAt U u h (register U u a z)) Y)
    (hw:Y ≤ strict ⊔ LinearMap.range (translates (hband.inside hband.line)))
    (hex:2*(k*d)<Module.finrank O Y+r*d)
    (hp:permit Empty (fun x=>nomatch x) Z)
    (he:∀ᶠi in (u:Filter I),Wave (a i) (A i) ∧
      ∃ (P Q:J i→Geom m) (hx:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
        StableSheet χ P ζ ∧ (∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→OddDeck.Fixed χ p P) ∧
        ∀g t,mirrorLedger M (A i) hx.thread 1 g t=β • z i g t) :
    Winning U u l {h} t k d (lawfulRows U M u a A b q ζ l h t r strict permit) r:=by
  let y:=fun i=>β • z i
  have hy (i:I) (g:cutGroup χ) (t:R):y i g t=β • z i g t:=rfl
  have hh:∀ᶠ i in (u:Filter I),Wave (a i) (A i) ∧
        ∃(P Q:J i→Geom m) (hx:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
        y i=mirrorLedger M (A i) hx.thread 1 ∧ StableSheet χ P ζ ∧
        ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→p∉(∅:Finset ℕ)→OddDeck.Fixed χ p P:=by
    filter_upwards [he] with i hi
    obtain ⟨ha,P,Q,hx,hs,hf,hz⟩:=hi
    exact ⟨ha,P,Q,hx,funext fun g=>AddMonoidHom.ext fun v=>(hz g v).symm,
      hs,fun p _ h₂ hq _=>hf p h₂ hq⟩
  have htr:Tracks u a (fun i x=>A i (b i x.val)) y:=by
    constructor
    · filter_upwards [hh] with i hi
      obtain ⟨_,_,_,hx,he,_⟩:=hi
      rw [he]
      exact mirrorLedger_near M (A i) hx.thread 1
    · filter_upwards [hh] with i hi
      obtain ⟨_,_,_,hx,he,_⟩:=hi
      rw [he]
      exact mirrorLedger_cap M (A i) hx.thread 1
    · filter_upwards [hh] with i hi
      obtain ⟨ha,_,_,hx,he,_⟩:=hi
      rw [he]
      exact mirrorLedger_law M (A i) hx.thread ha 1
  have hmul:=push_register (U:=U) (h:=h) ha hz htr (Eventually.of_forall hy)
  obtain ⟨Y',hY,hspan,hsize⟩:=hband.enlarge (β:O) (by exact_mod_cast hβ) hmul hw
  have H:CMRow U M u a A b q ζ l h t r (fun _=>∅) Z y:=
    ⟨htr,hY.inside hY.line,hY.killed hY.line,hh.mono fun _ hi=>hi.2⟩
  exact ⟨_,Y',hY,lawful_start hp H hspan,by rw [hsize];exact hex⟩


open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour

/-- Enter the descent through the labelled empty face.  In contrast with a
free choice of a non-torsion point, the witness here must be the actual
empty-face table evaluated on the supplied division points. -/
theorem entered {r d k N:ℕ} {τ:Γ ℚ}
    {strict Y:Submodule O (LineRecord χ I R)}
    {z:I→cutGroup χ→R→+Geom m} {L:I→cutGroup χ→R}
    {B:∀i,J i→Geom (m:ℚ_[2])} {b₀ b₂:Γ ℚ}
    (ha:Tendsto a (u:Filter I) atTop) {c:ℤ} (hc:c≠0)
    (hz:Tracks u a L z)
    (hband:Band U u l {h} t r d (orientAt U u h (register U u a z)) Y)
    (hw:Y ≤ strict ⊔ LinearMap.range (translates (hband.inside hband.line)))
    (hex:2*(k*d)<Module.finrank O Y+r*d)
    (hd:∀ᶠ i in (u:Filter I),Dossier χ M (A i) (b i) (a i) b₀ b₂ (B i) (z i))
    (hA:∀ᶠ i in (u:Filter I),Wave (a i) (A i))
    (hs:∀ᶠ i in (u:Filter I),∀P D:J i→Geom m,(∀j,(2:ℕ)^(a i) • D j=P j) →
        (∀x∈cutGroup χ,∀j,act m x (P j)=P (j+b i x)) →
        B i=branchAt m b₀ ∘ P →
        Panel.Stage (χ:=χ) U τ N (a i) (q i) (b i) (fun P=>StableSheet χ P ζ)
          (fun j:Empty=>Empty.elim j)
          (fun g j=>(4:ℕ) • c • shiftedPair m (-(b i)) (orient m b₂ b₀ D) g j)) :
    Winning U u l {h} t k d
      (lawfulRows U M u a A b q ζ l h t r strict
        (Panel.Permit U τ N u a q b (fun _ P=>StableSheet χ P ζ))) r:=by
  let ok (i:I) (P D:J i→Geom m):Prop:=
    (∀j,(2:ℕ)^(a i) • D j=P j) ∧
    (∀x∈cutGroup χ,∀j,act m x (P j)=P (j+b i x)) ∧ B i=branchAt m b₀ ∘ P ∧
    ∀g:cutGroup χ,∀t:R,z i g t=∑j,(PadicInt.toZModPow (a i) (M.coeff (t*A i j))).val •
      shiftedPair m (-(b i)) (orient m b₂ b₀ D) g.val j
  have sel (i:I):∃ P D,(∃p w,ok i p w) → ok i P D:=by
    by_cases h:∃p w,ok i p w
    · obtain ⟨p,w,hw⟩:=h
      exact ⟨p,w,fun _=>hw⟩
    exact ⟨0,0,fun he=>False.elim (h he)⟩
  choose P D hPD using sel
  let Z:=fun i g j=>(4:ℕ) • c • shiftedPair m (-(b i)) (orient m b₂ b₀ (D i)) g j
  have he:∀ᶠ i in (u:Filter I),ok i (P i) (D i):=
    hd.mono fun i hi=>hPD i hi
  have hp:Panel.Permit (χ:=χ) U τ N u a q b (fun _ P=>StableSheet χ P ζ) Empty (fun j=>nomatch j) Z:=by
    unfold Panel.Permit
    filter_upwards [he,hs] with i hi hi'
    convert hi' _ _ hi.1 hi.2.1 hi.2.2.1 using 1
    all_goals first | rfl | exact funext fun x:Empty=>nomatch x
  refine charged_start ha (β:=(4:ℤ)*c) (mul_ne_zero (by decide) hc) hz hband hw hex hp ?_
  filter_upwards [hp.actual,he,hA] with i hx hi hi'
  obtain ⟨p,w,hz',hs',hf⟩:=hx
  exact ⟨hi',p,w,hz',hs',fun l _ h₂ hq=>hf l h₂ hq (by simp),
    contracted_seed hz'.thread hi.2.2.2 (fun _ _=>rfl)⟩

end ReciprocalSums.DescentCohomology.Shore
end


/-! From the same tail records to a maximal horizontal challenge.
The two limits are the original twin ultrafilter, not new extractions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.OnePlace ReciprocalSums.WeilPairing.Moving ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "DX" => ℕ × ℕ
local notation "k₂" => ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ} {U:Axes (Geom m)}
    {u:Ultrafilter ℕ} {τ:Γ ℚ} {C:Type} [CommRing C] [IsLocalRing C]
    {n H k N:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {r:ℕ→ℕ} {η:∀i,cutGroup χ→*Digit (height (r i))}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {S:Finset ℕ}
    {s v:ℕ→Γ (cutField χ)→ℕ} {w:Oˣ}

theorem witness_clocks (A:Anchor χ ρ) (M:Dial (Q.Index H) (Q.space H))
    (hH:0<H) (hθ:Visible (cutGroup χ) S θ)
    (hh:Tendsto (fun i=>height (r i)) (u:Filter ℕ) atTop)
    (h : ∀ᶠ i in (u:Filter ℕ), ¬2 ∣ r i ∧ (∃ y, Signed (r i) y (η i)) ∧
      ∀ g ∈ cutGroup χ, Q.unbeam w H (height (r i)) (roll θ (r i) (η i) w n g) =
        Radial.phase (Q.raised H) (s i) (v i) (A.pull g)) :
    let U₁:=twin r u
    let L:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
    let a:=fun i:DX=>Q.unbeam w H (height (r i.2))
    let b:=fun i:DX=>roll θ (r i.2) (η i.2) w n
    (∀ᶠ i in (U₁:Filter DX),Wave (i.1+1) (a i)) ∧
    (∀ᶠ i in (U₁:Filter DX),Motion (cutGroup χ) (b i) ∧ Reflects χ (b i)) ∧
    (∀y:DX→cutGroup χ,Near U₁ (fun i=>a i (b i (y i).val)) (L y)) ∧ L 1=1:=by
  intro U₁ L a b
  have ha:∀ᶠ i in (U₁:Filter DX),Wave (i.1+1) (a i):=by
    apply (twin_iff r u _).mpr
    refine Eventually.of_forall fun j=>?_
    filter_upwards [hh.eventually (Q.turns hH (r j+1))] with i hi
    exact ⟨Q.unbeam_origin w H _,Q.unbeam_law w hi⟩
  have hb:∀ᶠ i in (U₁:Filter DX),Motion (cutGroup χ) (b i) ∧ Reflects χ (b i):=by
    filter_upwards [(twin_last r u).eventually h,(twin_last r u).eventually
      (hh.eventually (eventually_ge_atTop (n+1)))] with i hi hi'
    obtain ⟨_,⟨y,hy⟩,_⟩:=hi
    exact ⟨roll_motion hθ.1 hy.1 w hi',roll_reflects hθ hy w n⟩
  have hl (y:DX→cutGroup χ):Near U₁ (fun i=>a i (b i (y i).val)) (L y):=by
    refine (near_anchor M.b U₁ (fun j=>Radial.phase (Q.raised H) (s j.2) (v j.2)
      (A.pull (y j).val))).congr ?_
    intro e
    filter_upwards [(twin_last r u).eventually h] with i hi
    change (2:Q.space H)^e ∣ a i (b i (y i).val)-Radial.phase (Q.raised H) (s i.2) (v i.2) (A.pull (y i).val)
    rw [←hi.2.2 _ (y i).property]
    change (2:Q.space H)^e ∣ a i (b i (y i).val)-a i (b i (y i).val)
    rw [sub_self]
    exact dvd_zero _
  refine ⟨ha,hb,hl,Near.unique M.b (hl 1) ?_⟩
  intro e
  filter_upwards [ha,hb] with i ha' hb'
  have hz:=hb'.1.plus _ (cutGroup χ).one_mem _ (cutGroup χ).one_mem
  rw [one_mul] at hz
  have h0:b i 1=0:=add_left_cancel (hz.symm.trans (add_zero _).symm)
  change (2:Q.space H)^e ∣ a i (b i 1)-1
  rw [h0,ha'.origin,sub_self]
  exact dvd_zero _


variable {e:ℕ} {h₀:DX→cutGroup χ}
    {B:∀i:ℕ,Address n (height (r i))→Geom (m:k₂)}
    {g:DX→cutGroup χ→Q.space H→+Geom m}
    {b₀ b₂:Γ ℚ} {ζ:A₂} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F₁ F₂:cutField χ→+*k₂}
    {Ω₀:∀i,G₂→Address n (height (r i))}
    {Y₀:Submodule O (LineRecord χ DX (Q.space H))}


theorem challenge_at (A:Anchor χ ρ) (hk:0<k) (hH:0<H) (hle:k≤H)
    (D:RealBase m U χ τ) (hm:m≠0) (hl:m≠1)
    (hN:0<N) (hχ:Cuts (-(N:ℚ)) χ)
    (π:ArithmeticFiber n →+* ResidueField C) (hp:Prime p) (hπ:π p=0)
    (hθ:Visible (cutGroup χ) S θ) (hn:2≤n)
    (hh:Tendsto (fun i=>height (r i)) (u:Filter ℕ) atTop)
    (hr:Tendsto r (u:Filter ℕ) atTop)
    (h : ∀ᶠ i in (u:Filter ℕ), ¬2 ∣ r i ∧ (∃ y, Signed (r i) y (η i)) ∧
      ∀ x ∈ cutGroup χ, Q.unbeam w H (height (r i)) (roll θ (r i) (η i) w n x) =
        Radial.phase (Q.raised H) (s i) (v i) (A.pull x))
    (ht:Tracks (twin r u) (fun i=>i.1+1)
      (fun i x=>Radial.phase (Q.raised H) (s i.2) (v i.2) (A.pull x.val)) g)
    (hd:∀ᶠ i in (twin r u:Filter DX), Dossier χ (dial Q hH)
        (Q.unbeam w H (height (r i.2))) (roll θ (r i.2) (η i.2) w n)
        (i.1+1) b₀ b₂ (B i.2) (g i))
    {c:ℤ} (hc:c≠0)
    (hstage:∀ᶠ i in (twin r u:Filter DX),
      ∀P E:Address n (height (r i.2))→Geom m,(∀j,(2:ℕ)^(i.1+1) • E j=P j) →
        (∀x∈cutGroup χ,∀j,act m x (P j)=P (j+roll θ (r i.2) (η i.2) w n x)) →
        B i.2=branchAt m b₀ ∘ P →
        Panel.Stage (χ:=χ) U τ N (i.1+1) (r i.2) (roll θ (r i.2) (η i.2) w n)
          (fun P=>StableSheet χ P ζ) (fun j:Empty=>Empty.elim j)
          (fun x j=>(4:ℕ) • c • shiftedPair m (-(roll θ (r i.2) (η i.2) w n))
            (orient m b₂ b₀ E) x j)) :
    let U₁:=twin r u
    let M:=dial Q hH
    let L:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
    let a:=fun i:DX=>Q.unbeam w H (height (r i.2))
    let b:=fun i:DX=>roll θ (r i.2) (η i.2) w n
    let t:=AdjoinRoot.mk (Q.raised H) Q.test
    let a₀:=fun i:ℕ=>Q.unbeam w k (height (r i))
    let b':=fun i:ℕ=>roll θ (r i) (η i) w n
    let δ:=2^n*Q.test.natDegree
    let X₀:=orientAt U U₁ (h₀*h₀) (register U U₁ (fun i=>i.1+1) g)
    L (h₀*h₀)= -1 → ∀hw:X₀∈envelope U U₁ L {h₀*h₀},
    Starts U A (dial Q hk) hm hl ι F₁ F₂ s v S r u a₀ b' Ω₀ e (Q.fall hle) hw Y₀ →
    Band U U₁ L {h₀*h₀} t k δ X₀ Y₀ → 2*(H*δ)<Module.finrank O Y₀+k*δ →
    ∃ X:Fin (2^e+1)→DX → Tape (m:cutField χ) (Q.raised k),
      InitialRows A (dial Q hk) hm hl ι F₁ F₂ s v S r u a₀ b' Ω₀ e X ∧
      (∀ᶠ i in (U₁:Filter DX),Wave (i.1+1) (a i)) ∧
      (∀ᶠ i in (U₁:Filter DX),Motion (cutGroup χ) (b i) ∧ Reflects χ (b i)) ∧
      (∀y:DX→cutGroup χ,Near U₁ (fun i=>a i (b i (y i).val)) (L y)) ∧ L 1=1 ∧
      Challenge U U₁ L {h₀*h₀} t H δ τ N (lawfulRows U M U₁ (fun i=>i.1+1) a b
        (r ∘ Prod.snd) ζ L (h₀*h₀) t k
        (Submodule.span O (Set.range (fun j=>inflateRow (Q.fall hle)
          (reading A ι U U₁ (fun i=>i.1+1) (X j)))))
        (Panel.Permit U τ N U₁ (fun i=>i.1+1) (r ∘ Prod.snd) b
          (fun _ P=>StableSheet χ P ζ))) := by
  intro U₁ M L a b t a₀ b' δ X₀ hL hw hstart hY hwin
  have ha:Tendsto (fun i:DX=>i.1+1) (U₁:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hr)
  obtain ⟨X,hX,hsp⟩:=hstart
  obtain ⟨hA,hB,hu,h₁⟩:=witness_clocks A M hH hθ hh h
  refine ⟨X,hX,hA,hB,hu,h₁,?_⟩
  have hsize:Fintype.card (Q.Index H)=H*δ:=by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold δ
    ring
  have hhi:Tendsto (fun i:DX=>height (r i.2)) (U₁:Filter DX) atTop:=
    hh.comp (twin_last r u)
  refine final_challenge (r:=r ∘ (Prod.snd:DX→ℕ)) (η:=fun i:DX=>η i.2)
    A M w hp hH hsize D hm hl hN hχ π hπ hθ hn hhi
    ((twin_last r u).eventually h) h₀ hL _ hle ?_
  exact entered ha hc ht hY hsp hwin hd hA hstage

end ReciprocalSums.DescentCohomology.Shore
end
