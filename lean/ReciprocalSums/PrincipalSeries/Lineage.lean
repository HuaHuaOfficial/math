import ReciprocalSums.PrincipalSeries.Turn
import ReciprocalSums.LocalEstimates.Twisted
import ReciprocalSums.HeckeOperators.OddAway
import ReciprocalSums.LocalConditions.Against
import ReciprocalSums.PrincipalSeries.Switch


/-! Pass from a corrected high-precision line to the same finite
descent at any fixed precision.  The original curve, the addresses,
the labelled points and the deck are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.DescentCohomology ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Shore
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom m}
    {T:R→+*W} {M:Dial J R}
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
local notation "AA₂" => PadicAlgCl 2

variable {J':Type} [Fintype J'] (N:Dial J' W)
    {ζ:AA₂} {r:I} {c:R} {Y:GI→W→+Geom m} {z:GI→I→Geom m}
    {U:Axes (Geom m)} {τ:GI} {P Q:I→Geom m}

def StableSheet (χ:Quad ℚ) (P:I→Geom m) (ζ:AA₂) : Prop :=
  ∀a₀:GI,∀g:G₂,g∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inertia → g ζ=ζ →
    twistedRes dyad a₀⁻¹ g∈cutGroup χ→
      ∀j,act m (twistedRes dyad a₀⁻¹ g) (P j)=P j

def Measured (χ:Quad ℚ) (M:Dial J R) (a:I→R) (T:R→+*W) (b:GI→I) (e:ℕ)
    (c:R) (z:GI→I→Geom m) (Y:GI→W→+Geom m) : Prop :=
  ∃w:R→+Geom m,(∀v,(2:ℕ)^e • w v=0) ∧
    ∀g:cutGroup χ,∀v:R,Y g.val (T v)=
      (∑j,(PadicInt.toZModPow e (M.coeff (v*(c*a j)))).val • z g.val j) -
        (act m g.val (w (a (b g.val)*v))-w v)


theorem TwistedDescent.reduce_to {E:ℕ}
    (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b E P Q z) (he:e≤E) :
    ∃z':GI→I→Geom m,TwistedDescent χ b e P ((2:ℕ)^(E-e) • Q) z' ∧
      ∀g:cutGroup χ,∀j,z' g.val j=(2:ℕ)^(E-e) • z g.val j:=by
  let r:ℕ:=2^(E-e)
  have hr:(2:ℕ)^e*r=(2:ℕ)^E:=by rw [show r=(2:ℕ)^(E-e) from rfl,←pow_add,Nat.add_sub_of_le he]
  have hq (j:I):(2:ℕ)^e • (r • Q) j=P j:=by
    rw [Pi.smul_apply,←mul_smul,hr,hz.division]
  have hc (g:cutGroup χ) (j:I) : ∃A,AbelianAt χ A ∧
      (2:ℕ)^e • A=move m g (P (j+b g.val))-P j:=by
    obtain ⟨A,hA,hA'⟩:=hz.admits g j
    exact ⟨r • A,hA.nsmul r,by rw [←mul_smul,hr,hA']⟩
  obtain ⟨z',hz'⟩:=TwistedDescent.descend_at d hb hz.abelian hq hc
  refine ⟨z',hz',?_⟩
  intro g j
  obtain ⟨A,hA,hA'⟩:=hz.admits g j
  have hu:(2:ℕ)^e • (r • A)=move m g (P (j+b g.val))-P j:=by
    rw [←mul_smul,hr,hA']
  change z' g.val j=r • z g.val j
  rw [hz'.formula g j _ (hA.nsmul r) hu,hz.formula g j A hA hA',Pi.smul_apply,Pi.smul_apply,
    map_nsmul,smul_comm r (4:ℕ)]
  simp only [smul_sub]

theorem Measured.of_press {E:ℕ}
    (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ (-b) E P Q z) (he:e≤E)
    {δ:O} {w:R→+Geom m} (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom m}
    (hf:∀x:cutGroup χ,∀t:R,v x (T t)=
      (2:ℕ)^(E-e) • mirrorLedger M a hz.thread 1 x (δ • t) -
       (move m x (w (a (b x.val)*t))-w t)) :
    ∃z':GI→I→Geom m,TwistedDescent χ (-b) e P ((2:ℕ)^(E-e) • Q) z' ∧
      Measured χ M a T b e (algebraMap O R δ) z' (spread v):=by
  obtain ⟨z',hz',hv⟩:=hz.reduce_to d hb.backwards he
  refine ⟨z',hz',w,hw,?_⟩
  intro g t
  rw [spread_val _ _ g.property,hf,Algebra.smul_def,←mirrorLedger_scale,mirrorLedger_apply,
    Finset.smul_sum]
  refine congrArg (fun x:Geom m=>x-(move m g (w (a (b g.val)*t))-w t)) ?_
  refine Finset.sum_congr rfl fun j _=>?_
  rw [smul_comm,←hv,shrink_digit (hz'.thread.apt _ g.property j) he]

theorem Measured.represents (hc:Measured χ M a T b e c z Y)
    (ht:Function.Surjective T) (ha:Wave e a) :
    OddDeck.Represents χ (-b) e 0 z Y:=by
  obtain ⟨w,hw,h⟩:=hc
  exact OddDeck.Represents.of_row T ht ha
    (fun v j=>(PadicInt.toZModPow e (M.coeff (v*(c*a j)))).val) w hw h

theorem Measured.translated (hc:Measured χ M a T b e c z Y)
    (u:R) :
    Measured χ M a T b e (u*c) z (Weave.shiftBy (T u) Y):=by
  obtain ⟨w,hw,h⟩:=hc
  let w':R→+Geom m:=w.comp (AddMonoidHom.mulLeft u)
  have hw' (v:R): w' v=w (u*v):=rfl
  refine ⟨w',fun v=>hw (u*v),?_⟩
  intro g v
  rw [Weave.shiftBy_at,←map_mul T u v,h,hw',hw',mul_left_comm u (a (b g.val)) v]
  simp only [←mul_assoc,mul_comm u v]

theorem Measured.multiplied (hc:Measured χ M a T b e c z Y)
    (k:ℕ) : Measured χ M a T b e ((k:R)*c) z (k • Y):=by
  have hk:=hc.translated (k:R)
  have he:Weave.shiftBy (T (k:R)) Y=k • Y:=by
    funext g
    apply AddMonoidHom.ext
    intro v
    rw [Weave.shiftBy_at,map_natCast,←nsmul_eq_mul,map_nsmul]
    rfl
  rwa [he] at hk

end ReciprocalSums.DescentCohomology.Braid
end


/-! Membership in the span of actual, normalized CM translates.
The set of old places is evaluated in each moving arithmetic fibre,
not by a union of its values across the ultrafilter. -/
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
    {m:ℚ} (U:Axes (Geom m)) (M:Dial E R)
    (u:Ultrafilter I) (a:I→ℕ) (A:∀i,J i→R) (b:∀i,Γ ℚ→J i)
    (q:I→ℕ) (ζ:A₂) (l:(I→cutGroup χ)→R) (h:I→cutGroup χ) (t:R)

structure CMRow (r:ℕ) (old:I→Finset ℕ)
    (Z:∀i,Γ ℚ→J i→Geom m) (z:I→cutGroup χ→R→+Geom m) : Prop where
  tracks : Tracks u a (fun i x=>A i (b i x.val)) z
  inside : orientAt U u h (register U u a z) ∈ envelope U u l {h}
  killed : orientAt U u h (register U u a z) ∈ Killed χ I (t^r)
  actual : ∀ᶠ i in (u:Filter I),∃(P Q:J i→Geom m)
    (hz:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
    z i=mirrorLedger M (A i) hz.thread 1 ∧ StableSheet χ P ζ ∧
    ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→p∉old i→OddDeck.Fixed χ p P

def cmSpace (r:ℕ) (old:I→Finset ℕ) : Submodule O (LineRecord χ I R) :=
  Submodule.span O {f|∃ (Z:∀i,Γ ℚ→J i→Geom m) (z:I→cutGroup χ→R→+Geom m)
    (H:CMRow U M u a A b q ζ l h t r old Z z),
      f∈LinearMap.range (translates H.inside)}


abbrev HistoryRule (χ:Quad ℚ) (m:ℚ) (J:I→Type) :=
  ∀H:Type,[Fintype H]→(H→I→Derivative.Place χ)→(∀i,Γ ℚ→J i→Geom m)→Prop

variable {U M u a A b q ζ l h t} {r s:ℕ} {old new:I→Finset ℕ}
    {Z:∀i,Γ ℚ→J i→Geom m} {z:I→cutGroup χ→R→+Geom m}
    {H:Type} [Fintype H]

def allPlaces (v:H→I→Derivative.Place χ) (i:I) : Finset ℕ :=
  Finset.univ.image fun j=>(v j i).q

def squareList (v:H→I→Derivative.Place χ) : Finset (I→cutGroup χ) :=
  Finset.univ.image fun j=>atSquare χ (fun i=>(v j i).frob)

def plusOne (v:H→I→Derivative.Place χ) (x:I→Derivative.Place χ) :
    Option H→I→Derivative.Place χ := fun j i=>j.elim (x i) (fun y=>v y i)

theorem allPlaces_mono (v:H→I→Derivative.Place χ) (x:I→Derivative.Place χ) (i:I) :
    allPlaces v i ⊆ allPlaces (plusOne v x) i := by
  intro p hp
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hp
  exact Finset.mem_image.mpr ⟨some j,Finset.mem_univ _,rfl⟩

theorem squareList_step (v:H→I→Derivative.Place χ) (x:I→Derivative.Place χ) :
    squareList (plusOne v x)=insert (atSquare χ (fun i=>(x i).frob)) (squareList v):=by
  ext y
  rw [Finset.mem_insert]
  constructor
  · intro hy
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
    cases j with
    | none=>exact Or.inl rfl
    | some j=>exact Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · rintro (rfl|hy)
    · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨some j,Finset.mem_univ _,rfl⟩

theorem CMRow.later (hc:CMRow U M u a A b q ζ l h t r old Z z)
    (hr:r ≤ s) (ho:∀i,old i ⊆ new i) : CMRow U M u a A b q ζ l h t s new Z z:=by
  refine ⟨hc.tracks,hc.inside,?_,?_⟩
  · intro x v
    obtain ⟨d,hd⟩:=pow_dvd_pow t hr
    rw [hd,mul_assoc]
    exact hc.killed x (d*v)
  · filter_upwards [hc.actual] with i hi
    obtain ⟨P,Q,hz,he,hp,hf⟩:=hi
    exact ⟨P,Q,hz,he,hp,fun p hp h₂ h₃ he=>hf p h₂ h₃ (fun hh=>he (ho i hh))⟩

theorem CMRow.orbit (hc:CMRow U M u a A b q ζ l h t r old Z z) :
    LinearMap.range (translates hc.inside) ≤ cmSpace U M u a A b q ζ l h t r old:=by
  intro f hf
  exact Submodule.subset_span (show ∃(Y:∀i,Γ ℚ→J i→Geom m) (y:I→cutGroup χ→R→+Geom m)
    (H:CMRow U M u a A b q ζ l h t r old Y y),f∈LinearMap.range (translates H.inside)
    from ⟨Z,z,hc,hf⟩)

theorem cmSpace_mono (hr:r ≤ s) (ho:∀i,old i ⊆ new i) :
    cmSpace U M u a A b q ζ l h t r old ≤ cmSpace U M u a A b q ζ l h t s new:=by
  apply Submodule.span_le.mpr
  rintro f ⟨Z,z,hc,hf⟩
  exact (hc.later hr ho).orbit hf

def lawfulRows (U:Axes (Geom m)) (M:Dial E R)
    (u:Ultrafilter I) (a:I→ℕ) (A:∀i,J i→R) (b:∀i,Γ ℚ→J i)
    (q:I→ℕ) (ζ:A₂) (l:(I→cutGroup χ)→R) (h:I→cutGroup χ) (t:R)
    (d:ℕ) (strict:Submodule O (LineRecord χ I R))
    (permit:HistoryRule χ m J) (r:ℕ) (w:LineRecord χ I R)
    (Y:Submodule O (LineRecord χ I R)) : Prop :=
  d ≤ r ∧ ∃(H:Type) (_:Fintype H) (v:H→I→Derivative.Place χ)
      (Z:∀i,Γ ℚ→J i→Geom m) (z:I→cutGroup χ→R→+Geom m),
    permit H v Z ∧ CMRow U M u a A b q ζ l h t r (allPlaces v) Z z ∧
    w=orientAt U u h (register U u a z) ∧
    (∀f∈Y,∀x∈squareList v,∀c:R,f (x,c)=0) ∧
    Y ≤ strict ⊔ cmSpace U M u a A b q ζ l h t r (allPlaces v)

variable {strict:Submodule O (LineRecord χ I R)} {permit:HistoryRule χ m J}
    {Y:Submodule O (LineRecord χ I R)} {w:LineRecord χ I R}
    {d:ℕ} {v:H→I→Derivative.Place χ}

theorem lawful_start (hp:permit Empty (fun j=>nomatch j) Z)
    (hc:CMRow U M u a A b q ζ l h t d (fun _=>∅) Z z)
    (hy:Y ≤ strict ⊔ LinearMap.range (translates hc.inside)) :
    lawfulRows U M u a A b q ζ l h t d strict permit d (orientAt U u h (register U u a z)) Y:=by
  let v₀:Empty→I→Derivative.Place χ:=fun j=>nomatch j
  have he:allPlaces v₀=fun _=>∅:=by ext; simp [allPlaces]
  have he':squareList v₀=∅:=by ext; simp [squareList]
  refine ⟨le_rfl,Empty,inferInstance,v₀,Z,z,hp,?_,rfl,?_,?_⟩
  · rwa [he]
  · simp only [he',Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
  · rw [he]
    exact hy.trans (sup_le_sup_left hc.orbit _)

theorem lawful_step (hd:d ≤ r) (hr:r ≤ s)
    (hzero:∀f∈Y,∀g∈squareList v,∀c:R,f (g,c)=0)
    (hy:Y ≤ strict ⊔ cmSpace U M u a A b q ζ l h t r (allPlaces v))
    (x:I→Derivative.Place χ) (hp:permit (Option H) (plusOne v x) Z)
    (hc:CMRow U M u a A b q ζ l h t s (allPlaces (plusOne v x)) Z z)
    (hz:∀g∈squareList (plusOne v x),∀c:R,orientAt U u h (register U u a z) (g,c)=0) :
    lawfulRows U M u a A b q ζ l h t d strict permit s (orientAt U u h (register U u a z))
      ((Y ⊓ LinearMap.ker (readAt (atSquare χ (fun i=>(x i).frob)))) ⊔
        LinearMap.range (translates hc.inside)):=by
  refine ⟨hd.trans hr,Option H,inferInstance,plusOne v x,Z,z,hp,hc,rfl,?_,?_⟩
  · intro f hf g hg c
    obtain ⟨f₀,hf₀,f₁,hf₁,rfl⟩:=Submodule.mem_sup.mp hf
    obtain ⟨a₀,rfl⟩:=hf₁
    change f₀ (g,c)+orientAt U u h (register U u a z) (g,a₀*c)=0
    rw [hz g hg,add_zero]
    rw [squareList_step] at hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact congrFun (LinearMap.mem_ker.mp hf₀.2) c
    exact hzero f₀ hf₀.1 g hg c
  · refine sup_le ?_ (hc.orbit.trans le_sup_right)
    exact inf_le_left.trans (hy.trans (sup_le_sup_left (cmSpace_mono hr (allPlaces_mono v x)) _))


theorem push_register (ha:Tendsto a (u:Filter I) atTop)
    {b₀:ℤ} {y:I→cutGroup χ→R→+Geom m}
    {L L':I→cutGroup χ→R} (hz:Tracks u a L z) (hy:Tracks u a L' y)
    (he:∀ᶠi in (u:Filter I),∀x t,y i x t=b₀ • z i x t) :
    orientAt U u h (register U u a y)=(b₀:O) • orientAt U u h (register U u a z):=by
  have hre:register U u a y=(b₀:O) • register U u a z:=by
    rw [Int.cast_smul_eq_zsmul]
    funext q
    let Z:=fun i=>z i (q.1 i) q.2
    let Y:=fun i=>y i (q.1 i) q.2
    have hZ:BoundedAt u a Z:=hz.capped.mono fun i hi=>hi (q.1 i) q.2
    have hY:BoundedAt u a Y:=hy.capped.mono fun i hi=>hi (q.1 i) q.2
    change residue U u a Y=b₀ • residue U u a Z
    apply ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed.slot_ext U
    intro e
    obtain ⟨i,h₁,h₂,h₃⟩:=((residue_event U ha hY e).and
      ((residue_event U ha hZ e).and he)).exists
    rw [map_zsmul,h₁,h₂,show Y i=b₀ • Z i from h₃ _ _,smul_comm]
  rw [hre]
  funext q
  simp only [orientAt,Pi.add_apply,Pi.smul_apply,around,smul_sub,smul_add]
  simp only [smul_smul,mul_comm (b₀:O)]

theorem Band.enlarge {d:ℕ} (hY:Band U u l {h} t r d w Y)
    (c:O) (hc:c≠0) {w':LineRecord χ I R} (he:w'=c • w)
    (hs:Y ≤ strict ⊔ LinearMap.range (translates (hY.inside hY.line))) :
    ∃(W:Submodule O (LineRecord χ I R)) (hW:Band U u l {h} t r d w' W),
      W ≤ strict ⊔ LinearMap.range (translates (hW.inside hW.line)) ∧
        Module.finrank O W=Module.finrank O Y:=by
  letI:=hY.finite
  let F:LineRecord χ I R→ₗ[O]LineRecord χ I R:=c • LinearMap.id
  have hf:Function.Injective F:=by
    intro x y hx
    have hg:c • (x-y)=0:=by rw [smul_sub];exact sub_eq_zero.mpr hx
    exact sub_eq_zero.mp ((smul_eq_zero.mp hg).resolve_left hc)
  let W:=Y.map F
  have sub (B:Submodule O (LineRecord χ I R)) (hy:Y ≤ B):W ≤ B:=by
    rintro a ⟨x,hx,rfl⟩
    exact B.smul_mem c (hy hx)
  have hi:=sub _ hY.inside
  have hw:w'∈W:=⟨w,hY.line,he.symm⟩
  have heq (a:R):F (translates (hY.inside hY.line) a)=translates (hi hw) a:=by
    funext x
    change c • w (x.1,a*x.2)=w' (x.1,a*x.2)
    rw [he,Pi.smul_apply]
  have hr: (LinearMap.range (translates (hY.inside hY.line))).map F=
      LinearMap.range (translates (hi hw)):=by
    apply le_antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(heq a).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨_,⟨a,rfl⟩,heq a⟩
  let Φ:=Submodule.equivMapOfInjective F hf Y
  have hn:w'≠0:=by
    intro hn
    exact hY.nonzero (hf (show F w=F 0 by rw [map_zero,←hn];exact he.symm))
  have hwd:Module.finrank O (LinearMap.range (translates (hi hw)))=r*d:=by
    rw [←hr,←(Submodule.equivMapOfInjective F hf _).finrank_eq,hY.width]
  have hW:Band U u l {h} t r d w' W:=
    ⟨Module.Finite.of_surjective Φ.toLinearMap Φ.surjective,hi,
      sub _ hY.stagedAt,sub _ hY.killed,hw,hn,
      fun a=>⟨_,hY.orbit a,heq a⟩,hwd⟩
  refine ⟨W,hW,?_,Φ.finrank_eq.symm⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp (hs hx)
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (strict.smul_mem c hy)) ?_
  apply Submodule.mem_sup_right
  rw [←hr]
  exact ⟨z,hz,rfl⟩


end ReciprocalSums.DescentCohomology.Shore
end
