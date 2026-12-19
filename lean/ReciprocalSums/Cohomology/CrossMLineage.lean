import ReciprocalSums.Cohomology.CrossMMeasured
import ReciprocalSums.Cohomology.CrossMSwitch
import ReciprocalSums.PrincipalSeries.Lineage


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Shore (readAt Killed LineRecord allPlaces squareList plusOne allPlaces_mono squareList_step)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial)
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "A₂" => PadicAlgCl 2
variable {χ:Quad ℚ} {I E R:Type} [Fintype E] [CommRing R] [Algebra O R]
    {J:I→Type} [∀i,AddCommGroup (J i)] [∀i,Fintype (J i)]
    {m₀ m₁:ℚ} (U:Axes (Geom m₀ m₁)) (M:Dial E R)
    (u:Ultrafilter I) (a:I→ℕ) (A:∀i,J i→R) (b:∀i,Γ ℚ→J i)
    (q:I→ℕ) (ζ:A₂) (l:(I→cutGroup χ)→R) (h:I→cutGroup χ) (t:R)

structure CMRow (r:ℕ) (old:I→Finset ℕ)
    (Z:∀i,Γ ℚ→J i→Geom m₀ m₁) (z:I→cutGroup χ→R→+Geom m₀ m₁) : Prop where
  tracks : Tracks u a (fun i x=>A i (b i x.val)) z
  inside : orientAt U u h (register U u a z) ∈ envelope U u l {h}
  killed : orientAt U u h (register U u a z) ∈ Killed χ I (t^r)
  actual : ∀ᶠ i in (u:Filter I),∃(P Q:J i→Geom m₀ m₁)
    (hz:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
    z i=mirrorLedger M (A i) hz.thread 1 ∧ StableSheet χ P ζ ∧
    ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→p∉old i→OddDeck.Fixed χ p P

def cmSpace (r:ℕ) (old:I→Finset ℕ) : Submodule O (LineRecord χ I R) :=
  Submodule.span O {f|∃ (Z:∀i,Γ ℚ→J i→Geom m₀ m₁) (z:I→cutGroup χ→R→+Geom m₀ m₁)
    (H:CMRow U M u a A b q ζ l h t r old Z z),
      f∈LinearMap.range (translates H.inside)}


abbrev HistoryRule (χ:Quad ℚ) (m₀ m₁:ℚ) (J:I→Type) :=
  ∀H:Type,[Fintype H]→(H→I→Derivative.Place χ)→(∀i,Γ ℚ→J i→Geom m₀ m₁)→Prop

variable {U M u a A b q ζ l h t} {r s:ℕ} {old new:I→Finset ℕ}
    {Z:∀i,Γ ℚ→J i→Geom m₀ m₁} {z:I→cutGroup χ→R→+Geom m₀ m₁}
    {H:Type} [Fintype H]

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
  exact Submodule.subset_span (show ∃(Y:∀i,Γ ℚ→J i→Geom m₀ m₁) (y:I→cutGroup χ→R→+Geom m₀ m₁)
    (H:CMRow U M u a A b q ζ l h t r old Y y),f∈LinearMap.range (translates H.inside)
    from ⟨Z,z,hc,hf⟩)

theorem cmSpace_mono (hr:r ≤ s) (ho:∀i,old i ⊆ new i) :
    cmSpace U M u a A b q ζ l h t r old ≤ cmSpace U M u a A b q ζ l h t s new:=by
  apply Submodule.span_le.mpr
  rintro f ⟨Z,z,hc,hf⟩
  exact (hc.later hr ho).orbit hf

def lawfulRows (U:Axes (Geom m₀ m₁)) (M:Dial E R)
    (u:Ultrafilter I) (a:I→ℕ) (A:∀i,J i→R) (b:∀i,Γ ℚ→J i)
    (q:I→ℕ) (ζ:A₂) (l:(I→cutGroup χ)→R) (h:I→cutGroup χ) (t:R)
    (d:ℕ) (strict:Submodule O (LineRecord χ I R))
    (permit:HistoryRule χ m₀ m₁ J) (r:ℕ) (w:LineRecord χ I R)
    (Y:Submodule O (LineRecord χ I R)) : Prop :=
  d ≤ r ∧ ∃(H:Type) (_:Fintype H) (v:H→I→Derivative.Place χ)
      (Z:∀i,Γ ℚ→J i→Geom m₀ m₁) (z:I→cutGroup χ→R→+Geom m₀ m₁),
    permit H v Z ∧ CMRow U M u a A b q ζ l h t r (allPlaces v) Z z ∧
    w=orientAt U u h (register U u a z) ∧
    (∀f∈Y,∀x∈squareList v,∀c:R,f (x,c)=0) ∧
    Y ≤ strict ⊔ cmSpace U M u a A b q ζ l h t r (allPlaces v)

variable {strict:Submodule O (LineRecord χ I R)} {permit:HistoryRule χ m₀ m₁ J}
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
    {b₀:ℤ} {y:I→cutGroup χ→R→+Geom m₀ m₁}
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
    apply slot_ext U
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


end ReciprocalSums.CrossPrime.Triad.Shore
end
