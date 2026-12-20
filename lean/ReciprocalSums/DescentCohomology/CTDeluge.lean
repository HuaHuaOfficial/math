import ReciprocalSums.DescentCohomology.CTOverflow
import ReciprocalSums.DescentCohomology.CTMatrixCut
import ReciprocalSums.DescentCohomology.CTMast

/-! A failing fibre has a uniformly small distinguished test, for either
orientation of the analytic pair combined. The bound is the original
matrix size, not a multiple of the ramification degree. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.DescentCohomology.Limit
open PowerSeries.WithPiTopology Module Matrix IsLocalRing
open scoped Topology PowerSeries.WithPiTopology Classical

variable {K:IntermediateField ℚ AA} {r n d e:ℕ} {m:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}

def BoundedOverflow {ι:Type} (d:ℕ) (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (q:ι→ℕ) (φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i)))
    (F:K→+*ℚ_[2]) (V:Ultrafilter ι) (n:ℕ) (Y Z:ArithmeticFiber n) : Prop :=
  Y≠0 ∧ Z≠0 ∧ ∃p:ArithmeticFiber n,Prime p ∧ (Ideal.span {p}).height=1 ∧ Nonempty (Lens p) ∧
    ∀Q:Lens p,0<Q.test.natDegree ∧ Q.test.natDegree≤d ∧
      multiplicity p Y+multiplicity p Z<d ∧
      Q.test.natDegree*(multiplicity p Y+multiplicity p Z+1)≤d ∧
      ∀ᶠ j:ℕ in atTop,∀e:ℕ,∀ᶠ i in V,
       Supply m S ρ θ (q i) (φ i) F (Q.raised j) e
         (Q.test.natDegree*(multiplicity p Y+multiplicity p Z+1))

theorem BoundedOverflow.forget {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {Y Z:ArithmeticFiber n} (h:BoundedOverflow d m S ρ θ q φ F V n Y Z) :
    Overflow m S ρ θ q φ F V n Y Z := by
  obtain ⟨hY,hZ,p,hp,hh,hL,hP⟩:=h
  exact ⟨hY,hZ,p,hp,hh,hL,fun Q=>(hP Q).2.2.2.2⟩

theorem bounded_overflow {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hm:(m:K)≠0) (h₁:(m:K)≠1)
    (hq:Tendsto (fun i=>cutSize (q i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K m (q i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size m S ρ θ (q i) (φ i) F=(2^cutSize (q i))^(d*(cutSize (q i)+1)))
    (hl:Tendsto B V (𝓝 L)) (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    (h:FullRows V R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0)
    {P:Ink.I (n+1)→Ink.Tape} {W:Sheet ℤ_[2]}
    (hy:sampleAt h₂ n (Ink.stamp P)≠0)
    (hz:sampleAt h₂ n (Ink.stamp (fun i=>Ink.turn (P (-i))))≠0)
    (hh:Watch.Fault h₂ (FullRows V R) n (Ink.stamp P))
    (ha:Associated (sampleAt h₂ n W) (sampleAt h₂ n (Ink.stamp P)*
      sampleAt h₂ n (Ink.stamp (fun i=>Ink.turn (P (-i)))))) :
    BoundedOverflow d m S ρ θ q φ F V n (sampleAt h₂ n (Ink.stamp P)) (sampleAt h₂ n (Ink.stamp (fun i=>Ink.turn (P (-i))))) :=by
  obtain ⟨p,hp,hd,hx⟩:=Watch.paired_witness h₂ h hne hh ha
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  rw [multiplicity_eq_of_associated_right ha,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (mul_ne_zero hy hz))] at hx
  refine ⟨hy,hz,p,hp,hd,exists_lens hp,fun Q=>?_⟩
  have hbound:Q.test.natDegree*multiplicity p (sampleAt h₂ n L.det)≤d:=by
    have hf:=fixed_limit hl (hb.mono fun _ hi=>Watch.at_linear hi.1)
    obtain ⟨j,hj⟩:=(Q.stages hp (axle L)).exists
    rw [←hf] at hj
    obtain ⟨hdom,hloc,_⟩:=value_ring two_adic_irreducible n
    apply hj.trans
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi,Fintype.card_fin]
  have ht:=(Nat.mul_le_mul_left Q.test.natDegree hx).trans hbound
  refine ⟨Q.pos,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ht,
    (Nat.le_mul_of_pos_left _ Q.pos).trans ht,ht,?_⟩
  filter_upwards [plentiful Q hm h₁ hp hq hb hl] with j hj
  intro e
  exact (hj e).mono fun i hi=>hi.less (Nat.mul_le_mul_left _ hx)


end ReciprocalSums.DescentCohomology.Radial
end

/-!
# Carrier of a true excess

The finite strict rows and the geometric two-address rows have a
common sampling map. No reciprocals of formal series or losses in
the exponent are used when extracting the excess.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align Aligned)
variable {F₁ F₂:cutField χ→+*k₂} {α₀:AA ≃ₐ[cutField χ] Ω (cutField χ)} {a₀:GI}

variable {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)}
    {c₁:I (height r)→O} {sm:Sample K ε m}
    {hN:1<N} {b':ℕ→ℤ} {Λ:ℂ→+Points (m:ℂ)} {shift₀:ℂ}


variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}

open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open scoped Matrix

variable {e l:ℕ} {S:Finset ℕ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {B:Mat l} {M:ℕ→Mat l} {R:ℕ→Set (Mat l)} {C₀:Oˣ}

def Deluge (sm:Sample K ε m) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n) (u:Oˣ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r₀:ℕ→ℕ) [∀i,Fact (r₀ i).Prime]
    (E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop)
    (η:∀i,cutGroup χ→*Digit (height (r₀ i))) (Y₀:∀i,I (height (r₀ i))→Geom (m:k₂))
    (U₀:Ultrafilter ℕ) (Z:Points (m:K₂)→+K₂) (C₀:Oˣ)
    (S:Finset ℕ) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j)))
    (F₂:cutField χ→+*k₂) (F:Sheet O) : Prop :=
  let h₂:=two_mem two_adic_irreducible
  ∃l:ℕ,∀ᶠ n:ℕ in atTop, ∃P:I (n+1)→Tape,
    Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
    Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
      sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) ∧
    sampleAt h₂ n F≠0 ∧
    BoundedOverflow l m S ρ T r₀ φ F₂ U₀ n (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P))
      (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P)))

theorem deluge
    (hq:Tendsto (fun i=>cutSize (r₀ i)) U₀ atTop)
    (hb:∀ᶠ j in U₀,AtMatrix (cutField χ) m (r₀ j) S ρ T (φ j) F₂ l (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size m S ρ T (r₀ j) (φ j) F₂=(2^cutSize (r₀ j))^(l*(cutSize (r₀ j)+1)))
    (hM:Tendsto M U₀ (𝓝 B))
    (h:FullRows U₀ R=Set.range (fun Q:Mat l=>Q*B))
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff B.det)≠0)
    (he:↑(d+16:ℕ)≤edgeOrder (edge B.det)) (hw:edgeOrder (edge F)=↑(d+16:ℕ))
    (hr:∀n≥e,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt (two_mem two_adic_irreducible) n F)
        (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
         sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff B.det))≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    Deluge sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z C₀ S ρ T φ F₂ F :=by
  have h₂:=two_mem two_adic_irreducible
  have hm:(m:cutField χ)≠0:=by exact_mod_cast sm.gates.1.ne'
  have h₁:(m:cutField χ)≠1:=by exact_mod_cast sm.gates.2.1.ne
  refine ⟨l,?_⟩
  filter_upwards [real_defect h₂ h hl he hw hr hne] with n hn
  obtain ⟨P,hP,ha,_,hf,hy,hz,_,ho⟩:=hn
  exact ⟨P,hP,ha,hf,ReciprocalSums.DescentCohomology.Radial.bounded_overflow hm h₁ hq hb hM h₂ h hl hy hz ho ha⟩


/-- The unit here is the actual inertia multiplier used to reconstruct
the log, not a fresh unit chosen for a second reading. -/
def Dialed (χ:Quad ℚ) (b₀:GI) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (u C₀:Oˣ) : Prop :=
  ∃(k:Type) (_:Field k) (_:CharP k 2) (ρ:ZI→+*k),
    (∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1) ∧
    (∀w i,Tate.Wire.Rotor ρ w i→(((ReciprocalSums.OnePlace.scale u.val).comp θ) i).toAdd=C₀.val*log4 w)

theorem dialed_harbour {s₀:ℕ}
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g s₀ (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₀ i) (W₀ i))
    (hw:Tendsto w₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hW:Tendsto W₀ U₀ (𝓝 F))
    {σ:ℂ→+*K₂} (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hem:emb b₀=σ.comp ιc)
    (hM:Ray.Mounted θ d X J ιc z G u D)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (σ.comp ιc) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    ∃C₀:Oˣ,Dialed χ b₀ θ u C₀ ∧ ∀n≥s₀,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) := by
  obtain ⟨k,hk,hp,ρ,he⟩:=PrincipalTest.residue_two σ ιc
  have ha:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1:=by rw [hem];exact he
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  obtain ⟨C₀,hb,_⟩:=full_local (b:=b) hs b₀ X.o X.S ho hχ ιc hσ hem ha X.even X.odd hu hM.1 hM.2.1
  refine ⟨C₀,⟨k,hk,hp,ρ,ha,hb⟩,fun n hn=>?_⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A₂ (2^(n+1+2))
  obtain ⟨α,γ,hγ⟩:=High.exists_mark hζ
  obtain ⟨f,hf,hfix⟩:=fixed_frob hζ
  obtain ⟨v',hv⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.tower hf
  rw [←hem] at hG
  obtain ⟨B,P,hB,hP,hA⟩:=mooring hc hn hw hh hr hW ha hb hζ hγ hf hfix hv hZ hd hG h₂
  exact ⟨P,⟨B,ζ,α,γ,f,v',hζ,hγ,hf,hfix,hv,hB,hP⟩,hA⟩


/-- Physical counterwindow. Both labels refer to the same packet of
primitive geometric reads. We keep both orientations of the ordinary
place. A declaration of this type alone asserts no existence. -/
def Storm (sm:Sample K ε m) (δ:ℚ) (χ:Quad ℚ) (d:ℕ) (X:WithEis W p N q)
    (J:Model) (ιc:AA→+*ℂ) (S:Finset ℕ) : Prop :=
  let A:=cutField χ
  ∃(i:AA ≃ₐ[A] Ω A) (ρ:Γ A→*A.fixingSubgroup)
    (T:A.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic),
    Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    Visible A.fixingSubgroup S T ∧ Visible (cutGroup χ) S θ ∧
    (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→T t=θ t') ∧
  ∃(U₀:Ultrafilter ℕ) (r₀:ℕ→ℕ) (_:∀j,Fact (r₀ j).Prime)
    (γ:ℕ→cutGroup χ) (τ:A.fixingSubgroup),
    (U₀:Filter ℕ)≤atTop ∧ Tendsto r₀ U₀ atTop ∧
    (∀a:ℕ,∀ᶠ j in U₀,r₀ j≡1 [MOD (2^a)]) ∧ Tendsto (fun j=>height (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>cutSize (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>(γ j).val) U₀ (𝓝 τ.val) ∧
    Tendsto (fun j=>J_matrix sm (γ j).val) U₀ (𝓝 (J_matrix sm τ.val)) ∧
    (J_matrix sm τ.val).det=1 ∧ (J_matrix sm τ.val).trace≠2 ∧
    shave 3 (T τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (γ j).val ∧
      shave 3 (θ (γ j))=Multiplicative.ofAdd 4) ∧
  ∃(π₀:(𝓞 W)→+*ZMod N) (σ:ℂ→+*K₂) (G:Geom m→+K₂)
    (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Reverse X.o X.πN π₀ ∧ (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧ Ray.Mounted θ d X J ιc z G u D ∧
  ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (F₁ F₂:A→+*k₂) (a₀ b₀:GI)
    (Z:Points (m:K₂)→+K₂),
    F₁≠F₂ ∧ Aligned i F₁ a₀ ∧ χ b₀=χ a₀ ∧ emb b₀=σ.comp ιc ∧ NormalLog (m:=m) Z ∧
  ∃(E₀:∀j,(A.fixingSubgroup→*Digit (height (r₀ j)))→Prop)
    (φ:∀j,A.fixingSubgroup→*Digit (height (r₀ j)))
    (η:∀j,cutGroup χ→*Digit (height (r₀ j)))
    (Y₀:∀j,I (height (r₀ j))→Geom (m:k₂)) (C₀:Oˣ) (F:Sheet O) (c:ℕ),
    (∀ᶠ j in U₀,(∃a:A.fixingSubgroup,ExactTame A.fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      Largest (r₀ j) (φ j) ∧ Function.Surjective (fun g=>(T g,φ j g)) ∧
      Towers A c m (r₀ j) S ρ T (φ j) ∧ StrictControl m ρ (r₀ j) S ((φ j).comp ρ) ∧
      (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→φ j t=η j t')) ∧
    edgeOrder (edge F)=↑(d+16:ℕ) ∧ Dialed χ b₀ θ u C₀ ∧
    Deluge sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z C₀ S ρ T φ F₂ F

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
