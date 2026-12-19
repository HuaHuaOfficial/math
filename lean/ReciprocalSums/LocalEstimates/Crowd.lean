import ReciprocalSums.LocalEstimates.Gale
import ReciprocalSums.LocalEstimates.Odds
import ReciprocalSums.QuadraticOrders.OrderCut
/-! Exact transfer from H45, avoiding the distinct axes' tooth-clock declarations. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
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


private theorem fresh_paid_supply {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hm:(m:K)≠0) (h₁:(m:K)≠1)
    (hq:Tendsto (fun i=>cutSize (q i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K m (q i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size m S ρ θ (q i) (φ i) F=(2^cutSize (q i))^(d*(cutSize (q i)+1)))
    (hl:Tendsto B V (𝓝 L)) (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    {W E₁ E₂ X Y:ArithmeticFiber n}
    (ha:Associated W (X*Y)) (hw:W≠0) (he:E₁*E₂≠0)
    {π:ArithmeticFiber n} (hp:Prime π) (hd:(Ideal.span {π}).height=1)
    (hx:multiplicity π W + multiplicity π (E₁*E₂) < multiplicity π (sampleAt h₂ n L.det)) :
    BoundedOverflow d m S ρ θ q φ F V n (E₁*X) (E₂*Y) := by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have hh : Associated (W*(E₁*E₂)) ((E₁*X)*(E₂*Y)) := by
    rw [mul_comm W, mul_mul_mul_comm E₁ X E₂ Y]
    exact Associated.mul_left _ ha
  have hn := mul_ne_zero hw he
  have hxy := hh.ne_zero_iff.mp hn
  obtain ⟨hy,hz⟩:=mul_ne_zero_iff.mp hxy
  rw [←multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hn),
      multiplicity_eq_of_associated_right hh,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hxy)] at hx
  refine ⟨hy,hz,π,hp,hd,exists_lens hp,fun Q=>?_⟩
  have hbound:Q.test.natDegree*multiplicity π (sampleAt h₂ n L.det)≤d:=by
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
/-! Receipts for the actual lower chart, with one common opposed label
pair, the very same limiting matrix and the phase before deletion. -/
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
open Hinge PrincipalTest Hilbert

def FreshInvoice (sm:Sample K ε m) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (X:WithEis W p N q) (J M₂:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n) (u:Oˣ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r₀:ℕ→ℕ) [∀i,Fact (r₀ i).Prime]
    (E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop)
    (η:∀i,cutGroup χ→*Digit (height (r₀ i))) (Y₀:∀i,I (height (r₀ i))→Geom (m:k₂))
    (U₀:Ultrafilter ℕ) (Z:Points (m:K₂)→+K₂) (C₀:Oˣ)
    (S:Finset ℕ) [∀q:S,Fact q.val.Prime]
    (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j)))
    (F₂:cutField χ→+*k₂) (F:Sheet O) (l:ℕ) : Prop :=
  let h₂:=two_mem two_adic_irreducible
  ∃f g:ℕ→cutGroup χ,Labelled χ S f g ∧
    ∀ᶠ n:ℕ in atTop,∃ (P:I (n+1)→Tape) (Y':∀i,I (height (r₀ i))→Geom (m:k₂)) (H:I (n+1)→Tape),
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
        sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) ∧
      Sail sm hs b₀ X M₂ ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n C₀ H ∧
      Charged m S θ η U₀ f g n P H ∧
      BoundedOverflow l m S ρ T r₀ φ F₂ U₀ n
        (tameLedger m S θ η U₀ h₂ n f * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H)))
        (tameLedger m S θ η U₀ h₂ n g * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H)))

variable {M₁ M₂:Model} {V:ℂ→+Points (m:ℂ)} {c₂:ℂ} {euler:ℕ→ℤ}
    {hd:1<d} {a':ℕ}

theorem fresh_invoice [∀q:tame d,Fact q.val.Prime]
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hallow:Allow d euler) (h2:2∣d)
    (hp:Param M₁ m hd (trim euler [2]) V c₂) (hc:OpenAt M₁ d p)
    (hm':Param M₂ m hN (trim euler [2]) V c₂) (hc':ClearAt M₂ N p)
    (hu':Param J m hN 0 V (scaledOdd d c₂)) (hu'':ClearAt J N p)
    (hcost:CorrectAt m (tame d) euler) (hunit:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hθ:Visible (cutGroup χ) (tame d) θ)
    (ha:AgainstAll (r₀:=r₀) η φ U₀)
    (hpr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (ho':∀ᶠ i in U₀,Odd (r₀ i)) (hD:Dialed χ b₀ θ u C₀) (hZ:NormalLog (m:=m) Z)
    (hq:Tendsto (fun i=>cutSize (r₀ i)) U₀ atTop)
    (hb:∀ᶠ j in U₀,AtMatrix (cutField χ) m (r₀ j) (tame d) ρ T (φ j) F₂ l (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size m (tame d) ρ T (r₀ j) (φ j) F₂=(2^cutSize (r₀ j))^(l*(cutSize (r₀ j)+1)))
    (hM:Tendsto M U₀ (𝓝 B))
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff B.det)≠0)
    (hr:∀n≥e,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt (two_mem two_adic_irreducible) n F)
        (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
         sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))
    (he:↑a'≤edgeOrder (edge B.det)) (hw:edgeOrder (edge F)=↑a')
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff B.det)) ≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    FreshInvoice sm hs b₀ X J M₂ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z C₀ (tame d) ρ T φ F₂ F l:=by
  have h₂:=two_mem two_adic_irreducible
  have hm:(m:cutField χ)≠0:=by exact_mod_cast sm.gates.1.ne'
  have h₁:(m:cutField χ)≠1:=by exact_mod_cast sm.gates.2.1.ne
  obtain ⟨f,g,hfg,hv,hf⟩:=(aligned_hits ho hχ hNd hθ ιc X hunit).labels hχ hθ rfl ha
  refine ⟨f,g,hfg,?_⟩
  filter_upwards [ReciprocalSums.DescentCohomology.Ink.Settle.select h₂ hl he hw hne, eventually_ge_atTop e] with n hn hne'
  obtain ⟨P,hP,hA⟩:=hr n hne'
  obtain ⟨Y',H,hH,hpaid⟩:=hP.charge_at hD hZ hpr hh ho hχ hNd hallow h2 hp hc hm' hc' hu' hu''
    f g hv hf hcost hθ.1 ho'
  obtain ⟨hw',he',π,hπ,hπ',hi⟩:=hn P H (tameLedger m (tame d) θ η U₀ h₂ n f)
    (tameLedger m (tame d) θ η U₀ h₂ n g) hA (hpaid h₂).1 (hpaid h₂).2
  let Z' := sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H))
  have hz : Associated (Z'^2) (Z'*Z') := by simpa only [sq] using Associated.refl (Z'*Z')
  exact ⟨P,Y',H,hP,hA,hH,hpaid,ReciprocalSums.DescentCohomology.Radial.fresh_paid_supply hm h₁ hq hb hM h₂ hz hw' he' hπ hπ' hi⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
/-! Preserve both rows before and after the exact Euler transfer. No change of field, orientation, or limiting filter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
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
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align Aligned Anchor)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {F₁ F₂:cutField χ→+*k₂} {a₀:GI} {fr:ℕ→cutGroup χ}
    {f₁ g₁:ℕ→cutGroup χ} {J₁:Model} {l:ℕ} {H₀:I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape}


theorem FreshInvoice.crowded [∀j:S,Fact j.val.Prime]
    (h:FreshInvoice sm hs b₀ X J J₁ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z c₀ S ρ₁ T φ₁ F₂ F l)
    (A:Anchor χ ρ₁)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁) (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (ha:Aligned ι F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hB:divisors (ReciprocalSums.DescentCohomology.Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ:Visible (cutGroup χ) S θ) (hT:Visible (cutField χ).fixingSubgroup S T)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hfrob:∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (fr j).val ∧
      shave 3 (θ (fr j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ₁ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ j y=η j z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z) :
    let h₂:=two_mem two_adic_irreducible
    ∃f₁ g₁:ℕ→cutGroup χ,Labelled χ S f₁ g₁ ∧
    ∀ᶠ n:ℕ in atTop,∃ (P:I (n+1)→Tape) (Y':∀i,I (height (r₀ i))→Geom (m:k₂)) (H₀:I (n+1)→Tape),
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
        sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) ∧
      Sail sm hs b₀ X J₁ ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n c₀ H₀ ∧
      Charged m S θ η U₀ f₁ g₁ n P H₀ ∧
      BoundedOverflow l m S ρ₁ T r₀ φ₁ F₂ U₀ n
        (tameLedger m S θ η U₀ h₂ n f₁ * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))
        (tameLedger m S θ η U₀ h₂ n g₁ * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))) ∧
      3≤n ∧ sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))≠0 ∧
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial L₀ hk) hm hl ι F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (ReciprocalSums.DescentCohomology.Geometry.qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))))+c)) ∧
      ∀P' D':ReciprocalSums.DescentCohomology.Pass.Lens.Address n (height (r₀ j))→Geom m,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,act m g (P' i)=P' (i+roll θ (r₀ j) (η j) u n g)) →
      OddRows A C hm hl a₀ b₀ D' ι F₂ (ReciprocalSums.DescentCohomology.Artin.project (ReciprocalSums.DescentCohomology.Geometry.qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (e+1) (2^(e*(2^n*(L₀.test.natDegree*(2*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))))))+c)):=by
  obtain ⟨f₁,g₁,hfg,hrow⟩:=h
  refine ⟨f₁,g₁,hfg,?_⟩
  filter_upwards [hrow,eventually_ge_atTop 3] with n hn hn'
  obtain ⟨P,Y',H₀,hP,hA,hH,hpaid,hfull⟩:=hn
  refine ⟨P,Y',H₀,hP,hA,hH,hpaid,hfull,hn',?_,?_⟩
  · intro hz
    exact hfull.1 (by rw [hz,mul_zero])
  exact hH.spill_joint A hp hmod hp' hχ hm hl hn' he hc hρ ha hF hbb hB hS
    hθ hT ht' hr hh hfrob hj hdial hZ hfg hfull

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
