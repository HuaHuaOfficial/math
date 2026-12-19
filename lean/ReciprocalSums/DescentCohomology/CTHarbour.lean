import ReciprocalSums.DescentCohomology.CTPrism
import ReciprocalSums.DescentCohomology.CTReef
import ReciprocalSums.DescentCohomology.CTStrait
import ReciprocalSums.DescentCohomology.CTMirror

/-!
# The signed probe and both geometric readings on the same sheet

No change of auxiliary prime or branch is made at the ultrafilter.
The additional predicate may record the entire cochain presentation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
def unbeam (u:Oˣ) (n:ℕ) (j:I n) := red n (↑u⁻¹:O)*j

theorem tape_unbeam {h n:ℕ} (u:Oˣ) (x:I n×I h→O) (j:I n) :
    ReciprocalSums.DescentCohomology.Ink.stamp (fun k:I h=>x (j,k))=tapes (beam u x) (unbeam u n j) := by
  change _=ReciprocalSums.DescentCohomology.Ink.stamp (fun k:I h=>x (red n u.val*(red n (↑u⁻¹:O)*j),k))
  rw [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]


theorem branch_join (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (a:GI)
    (b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (ψ:cutGroup χ→*Digit h) (n:ℕ) :
    branchMap hs a (Angle.both n b ψ)=
      combine (branchMap hs a ((shave n).comp b)) (branchMap hs a ψ) := by
  exact MonoidHom.ext fun _=>rfl

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

def Fed (sm:Sample K ε m) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (r n:ℕ) [Fact r.Prime] (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n)
    (b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ξ:cutGroup χ→*Digit (height r))
    (Y:I (height r)→Geom (m:k₂)) (B:I (n+1)×I (height r)→Geom (m:k₂)) : Prop :=
  ∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height r)),
    ExactTame ((cutField χ).fixingSubgroup) r x ∧ Signed r x φ ∧ E φ ∧
    (∀ (t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
  ∃(P:Split (𝓞 W) r) (R':Reps (𝓞 W) N r) (L:(ZMod r)ˣ→*Digit (height r))
    (a:ClassGroup (𝓞 W)→I (height r)),
    R'.rep=X.R.rep ∧
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ξ ∧
    (∀v:Digit (height r),∃y:cutGroup χ,b y=1 ∧ ξ y=v) ∧
    Y=branchAt m b₀ ∘ Integral.pile (Angle.address L a) (Angle.pay ιc J m 1 X.o π₀ R' P) ∧
    B=branchAt m b₀ ∘ Angle.groupRow X.o X.πN ιc J R' P L a z m (D (n+1))

theorem Crew.feed
    (hc:Crew sm δ θ r d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g s₀ w E ξ Y C F)
    (hlo:s₀ ≤ n) (hhi:n ≤ s₀+w) (hn:n+1≤height r) (hr:Odd r)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(((ReciprocalSums.OnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
    let t:=branchMap hs b₀ ((shave (n+1)).comp b)
    let p:=branchMap hs b₀ ξ
    IsLocallyConstant p ∧ (∀σ∈inertia,p σ=1) ∧
    ∃B:I (n+1)×I (height r)→Geom (m:k₂),∃x:I (n+1)×I (height r)→O,
      Fed sm hs b₀ r n X J ιc π₀ z D b E ξ Y B ∧
      Recovered m n (height r) Z B (combine t p) γ ζ c₀ f v' x ∧ Invoice δ n (height r) F u x h₂ := by
  intro b t p
  obtain ⟨x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,_,_,hY,hF⟩:=hc
  obtain ⟨_,y,ψ,_,hh,_,hψ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hx hφ
  have hs':ψ=ξ:=by
    apply MonoidHom.ext
    intro a
    let ax:(cutField χ).fixingSubgroup:=⟨a.val,by rw [cut_fixing];exact a.property⟩
    exact (hh ax a rfl).symm.trans (halign ax a rfl)
  subst ψ
  obtain ⟨q,hq,hq'⟩:=hF.recover sm T (by omega) (by omega) hn hr hψ he hb hζ mu hf hfix hv hZ hd hG h₂
  rw [branch_join] at hq
  exact ⟨hF.1.constant,hF.1.tame,_,q,⟨x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,hY,rfl⟩,hq,hq'⟩


variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}

def DeepReads (m:ℚ) (n:ℕ) (f:G₂) (v':ℕ→Unram.L) (Z:Points (m:K₂)→+K₂)
    (γ:I (n+1)→G₂) (ζ:A₂) (c₀:Oˣ) (h:ℕ→ℕ) (U₀:Ultrafilter ℕ)
    (t:G₂→*Multiplicative (I (n+1))) (p:∀i,G₂→*Multiplicative (I (h i)))
    (Y:∀i,I (n+1)×I (h i)→Geom (m:k₂)) (P:I (n+1)→Tape) (u:Oˣ) : Prop :=
  ∀ b:ℕ,n+1≤b →
  ∃(p':G₂→*Multiplicative (I b)) (z:I (n+1)×I b→O) (Q:I (n+1)×I b→Geom (m:k₂)),
      IsLocallyConstant p' ∧ (∀σ∈inertia,p' σ=1) ∧
      (∀j:I (n+1),wrap b ∣ P (unbeam u (n+1) j)-ReciprocalSums.DescentCohomology.Ink.stamp (fun k=>z (j,k))) ∧
      Shift (combine t p') Q ∧ (∀j,thin m (Q j)) ∧
      Rebuilt m Z Q γ ζ (inertiaAddress c₀ (n+1) b) f (v' b) b ((combine t p') f).toAdd z ∧
      ∀a:ℕ,∀ᶠ i in U₀,∃e:b≤h i,project (shrink e) (p i)=p' ∧
        LocalDiff a (Tr (keep (n+1) e) _ ((2:ℕ)^(n+1) • framed m (Y i))) Q
          (fun σ=>(combine t p' σ).toAdd)

set_option maxHeartbeats 1050000 in
theorem mooring
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g s₀ (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₁ i) (W₀ i))
    (hlo:s₀ ≤ n) (hw:Tendsto w₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hW:Tendsto W₀ U₀ (𝓝 F))
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(((ReciprocalSums.OnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
    let t:=branchMap hs b₀ ((shave (n+1)).comp b)
    let p:=fun i=>branchMap hs b₀ (η i)
    ∃(B:∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)) (P:I (n+1)→Tape),
      (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
      DeepReads m n f v' Z γ ζ c₀ (fun i=>height (r₀ i)) U₀ t p B P u ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) := by
  intro b t p
  let H (i:ℕ) (B:I (n+1)×I (height (r₀ i))→Geom (m:k₂))
      (x:I (n+1)×I (height (r₀ i))→O) : Prop :=
    Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) B ∧
    Recovered m n (height (r₀ i)) Z B (combine t (p i)) γ ζ c₀ f v' x ∧
    Invoice δ n (height (r₀ i)) (W₀ i) u x h₂
  have H₀:∀ᶠ i in U₀,IsLocallyConstant (p i) ∧ (∀σ∈inertia,p i σ=1) ∧ ∃B x,H i B x := by
    filter_upwards [hc,hr,hh.eventually (eventually_ge_atTop (n+1)),hw.eventually (eventually_ge_atTop n)]
      with i hi hri hhi hwi
    exact hi.feed hlo (by omega) hhi hri he hb hζ mu hf hfix hv hZ hd hG h₂
  have ex (i:ℕ):∃B x,(∃B x,H i B x)→H i B x := by
    by_cases ha:∃B x,H i B x
    · obtain ⟨B,x,h⟩:=ha
      exact ⟨B,x,fun _=>h⟩
    exact ⟨0,0,fun h=>False.elim (ha h)⟩
  choose B x hx using ex
  have HL:∀ᶠ i in U₀,H i (B i) (x i):=H₀.mono fun i hi=>hx i hi.2.2
  obtain ⟨P,hP⟩:=across (N:=n+1) (h:=fun i=>height (r₀ i)) (fun i=>beam u (x i)) U₀
  refine ⟨B,P,HL.mono (fun _ hi=>hi.1),?_,banks (n:=n) (P:=P) hh u h₂ hd hW (x:=x) hP
    (HL.mono fun _ hi=>hi.2.2)⟩
  have ht (j:I (n+1)) : Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (fun k=>x i (j,k))) U₀
      (𝓝 (P (unbeam u (n+1) j))) := by
    exact (tendsto_pi_nhds.mp hP (unbeam u (n+1) j)).congr'
      (Eventually.of_forall fun i=>(tape_unbeam u (x i) j).symm)
  intro b' hb'
  exact fixed_strait (γ:=γ) (ζ:=ζ) (c:=c₀) sm hf hv hZ hh t p (fun i=>(2:ℕ)^(n+1) • framed m (B i)) x
    (fun j=>P (unbeam u (n+1) j)) ht (H₀.mono fun _ hi=>⟨hi.1,hi.2.1⟩)
    (HL.mono fun _ hi=>hi.2.1) hb'

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end


/-!
# The signed probe and both geometric readings on the same sheet

All ramified heights read the same limiting arithmetic sheet and the same central class.
The additional predicate may record the entire cochain presentation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}

def Sail
    (sm:Sample K ε m) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n) (u:Oˣ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r₀:ℕ→ℕ) [∀i,Fact (r₀ i).Prime]
    (E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop)
    (η:∀i,cutGroup χ→*Digit (height (r₀ i))) (Y₀:∀i,I (height (r₀ i))→Geom (m:k₂))
    (U₀:Ultrafilter ℕ) (Z:Points (m:K₂)→+K₂) (n:ℕ) (c₀:Oˣ) (P:I (n+1)→Tape) : Prop :=
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p:=fun i=>branchMap hs b₀ (η i)
  ∃(B:∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)) (ζ:A₂)
    (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
    DeepReads m n f v' Z γ ζ c₀ (fun i=>height (r₀ i)) U₀ t p B P u

theorem harbour
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g s₀ (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₁ i) (W₀ i))
    (hw:Tendsto w₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hW:Tendsto W₀ U₀ (𝓝 F))
    {σ:ℂ→+*K₂} (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hem:emb b₀=σ.comp ιc)
    (hM:Ray.Mounted θ d X J ιc z G u D)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (σ.comp ιc) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    ∃c₀:Oˣ,∀n≥s₀,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) := by
  obtain ⟨k,hk,hp,ρ,he⟩:=PrincipalTest.residue_two σ ιc
  have ha:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1:=by rw [hem];exact he
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  obtain ⟨c₀,hb,_⟩:=full_local (b:=b) hs b₀ X.o X.S ho hχ ιc hσ hem ha X.even X.odd hu hM.1 hM.2.1
  refine ⟨c₀,fun n hn=>?_⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A₂ (2^(n+1+2))
  obtain ⟨α,γ,hγ⟩:=High.exists_mark hζ
  obtain ⟨f,hf,hfix⟩:=fixed_frob hζ
  obtain ⟨v',hv⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.tower hf
  rw [←hem] at hG
  obtain ⟨B,P,hB,hP,hA⟩:=mooring hc hn hw hh hr hW ha hb hζ hγ hf hfix hv hZ hd hG h₂
  exact ⟨P,⟨B,ζ,α,γ,f,v',hζ,hγ,hf,hfix,hv,hB,hP⟩,hA⟩

theorem close_center {L:Sheet O}
    (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L)≠0)
    (he:edgeOrder (edge L)=↑(d+16:ℕ)) (hw:edgeOrder (edge F)=↑(d+16:ℕ))
    (hr:∀n≥s₀,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))
    (hp:∀ᶠ n in atTop,∀P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P→
        sampleAt h₂ n F≠0 → Price h₂ n L (ReciprocalSums.DescentCohomology.Ink.stamp P))
    {j:Tape} (hF:PowerSeries.order (up (PowerSeries.constantCoeff F))=(2:ℕ) • PowerSeries.order (up j)) :
    PowerSeries.order (up (PowerSeries.constantCoeff L))=(2:ℕ) • PowerSeries.order (up j) := by
  refine (reflected_order h₂ hl he hw.le ?_).trans hF
  intro N
  obtain ⟨n,hn,hs',h⟩:=((eventually_ge_atTop N).and ((eventually_ge_atTop s₀).and hp)).exists
  obtain ⟨P,hP,ha⟩:=hr n hs'
  by_cases hx:sampleAt h₂ n F=0
  · have h0:sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (0:I (n+1)→Tape))=0:=by
      simp [ReciprocalSums.DescentCohomology.Ink.stamp,sampleAt]
    refine ⟨n,hn,0,primitive_price h₂ ?_,?_⟩
    · rw [h0,zero_pow (by decide : (2:ℕ)≠0)]
      exact dvd_zero _
    · rw [hx,h0,zero_mul]
  exact ⟨n,hn,P,h P hP hx,ha⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
