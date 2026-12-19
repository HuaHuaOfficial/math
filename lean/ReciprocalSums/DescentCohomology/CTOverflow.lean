import ReciprocalSums.DescentCohomology.CTKeeled
import ReciprocalSums.LocalOperators.Ribbon
import ReciprocalSums.LocalOperators.Colony

/-! Failure of the old central order would force a whole tail of
genuine height-one strict length defects. The prime may vary with
the level, the depleting factor and the remaining class. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Watch
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Ink Matrix IsLocalRing Filter
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open scoped Classical Matrix ENat
local notation "O" => ℤ_[2]

variable {d n:ℕ} {ι:Type} {V:Ultrafilter ι} {R:ι→Set (Mat d)} {L:Mat d}

def Fault (h₂:(2:O)∈maximalIdeal O) (R:Set (Mat d)) (n:ℕ) (P:Sheet O) : Prop :=
  ∀(E:Sheet O) (D z:ArithmeticFiber n),
    D ∣ live h₂ n (E*skew E) → live h₂ n E*z ∣ live h₂ n P →
    ∃(q:ArithmeticFiber n) (hq:Prime q), (Ideal.span {q}).height=1 ∧
      ((multiplicity q D+2*multiplicity q z:ℕ):ℕ∞) < orderAt R hq

theorem excessive (h₂:(2:O)∈maximalIdeal O)
    (h:FullRows V R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    {P:Sheet O} (hf:¬ Price h₂ n L.det P) :
    Fault h₂ (FullRows V R) n P := by
  intro E D z he hz
  by_contra hn
  apply hf
  refine d2_price h₂ (sample_ne two_adic_irreducible n hne) he ?_ hz
  apply (right_needed h hne).mpr
  intro p hp hh
  exact le_of_not_gt (fun hlt=>hn ⟨p,hp,hh,hlt⟩)

theorem excessive_plain (h₂:(2:O)∈maximalIdeal O)
    {P:Sheet O} {A:Set (Mat d)} (hh:Fault h₂ A n P) :
    ∃(q:ArithmeticFiber n) (hq:Prime q), (Ideal.span {q}).height=1 ∧
      ((multiplicity q 1+2*multiplicity q (live h₂ n P):ℕ):ℕ∞)<orderAt A hq :=
  hh 1 1 (live h₂ n P) (one_dvd _) (by simp)


theorem on_fiber (h₂:(2:O)∈maximalIdeal O) (P:I (n+1)→Tape) :
    live h₂ n (stamp (fun i=>turn (P (-i)))) ∣ live h₂ n (skew (stamp P)) := by
  let A:=testMap (test (PowerSeries.X:Sheet O) n)
  have ha:A (stamp (fun i=>turn (P (-i)))) ∣ A (skew (stamp P)):=by
    unfold A
    rw [skew_stamp]
  have hz:live h₂ n (test PowerSeries.X n)=0:=by
    change bounded _ (PowerSeries.map (specialize h₂ n)
        (swapVars O (test PowerSeries.X n)))=0
    rw [swap_test,PowerSeries.map_C,(specialize_kernel h₂ n _).mpr (dvd_refl _),
      map_zero,map_zero]
  have hu:IsUnit (live h₂ n 2):=by
    change IsUnit (bounded _ (tame (specialize h₂ n) 2))
    rw [map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨k,a,b,hb⟩:=clear_test ha
  apply (hu.pow k).dvd_mul_left.mp
  rw [←map_pow,←map_mul,hb,map_add,map_mul,hz,zero_mul,zero_add,map_mul]
  exact dvd_mul_right _ _

theorem paired_fault (h₂:(2:O)∈maximalIdeal O) {F:Sheet O}
    {A:Set (Mat d)} {P:I (n+1)→Tape} (hh:Fault h₂ A n (stamp P))
    (ha:Associated (sampleAt h₂ n F) (sampleAt h₂ n (stamp P)*
      sampleAt h₂ n (stamp (fun i=>turn (P (-i)))))) :
    ∃(q:ArithmeticFiber n) (hq:Prime q), (Ideal.span {q}).height=1 ∧
      (multiplicity q (sampleAt h₂ n F):ℕ∞)<orderAt A hq := by
  have hb:live h₂ n F ∣ live h₂ n (stamp P*skew (stamp P)):=by
    rw [map_mul]
    exact ha.dvd.trans (mul_dvd_mul (dvd_refl _) (on_fiber h₂ P))
  obtain ⟨q,hq,hd,ho⟩:=hh (stamp P) (live h₂ n F) 1 hb (by rw [mul_one])
  exact ⟨q,hq,hd,lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right _ _)) ho⟩

theorem paired_witness (h₂:(2:O)∈maximalIdeal O) {F:Sheet O}
    (h:FullRows V R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    {P:I (n+1)→Tape} (hh:Fault h₂ (FullRows V R) n (stamp P))
    (ha:Associated (sampleAt h₂ n F) (sampleAt h₂ n (stamp P)*
      sampleAt h₂ n (stamp (fun i=>turn (P (-i)))))) :
    ∃q:ArithmeticFiber n,Prime q ∧ (Ideal.span {q}).height=1 ∧
      multiplicity q (sampleAt h₂ n F) < multiplicity q (sampleAt h₂ n L.det) := by
  obtain ⟨q,hq,hd,ho⟩:=paired_fault h₂ hh ha
  rw [measured _ h hne hq,ENat.natCast_lt_natCast] at ho
  exact ⟨q,hq,hd,ho⟩

theorem failed_test (h₂:(2:O)∈maximalIdeal O) {F:Sheet O} {j:ℕ}
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    (he:↑j≤edgeOrder (edge L.det)) (hw:edgeOrder (edge F)=↑j)
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff L.det))≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    ∀ᶠ n in (atTop:Filter ℕ), sampleAt h₂ n F≠0 ∧
      ∀P:I (n+1)→Tape,Associated (sampleAt h₂ n F)
        (sampleAt h₂ n (stamp P)*sampleAt h₂ n (stamp (fun i=>turn (P (-i))))) →
          ¬Price h₂ n L.det (stamp P) := by
  have hx:¬ReflectedTests h₂ L.det F:=fun h=>hne (priced_order h₂ hl he hw h)
  unfold ReflectedTests at hx
  obtain ⟨N,hN⟩:=not_forall.mp hx
  filter_upwards [eventually_ge_atTop N] with n hn
  constructor
  · intro h0
    have hy:sampleAt h₂ n (stamp (0:I (n+1)→Tape))=0:=by simp [stamp,sampleAt]
    refine hN ⟨n,hn,0,primitive_price h₂ ?_,?_⟩
    · rw [hy,zero_pow (by decide : (2:ℕ)≠0)]
      exact dvd_zero _
    · rw [h0,hy,zero_mul]
  exact fun P ha hp=>hN ⟨n,hn,P,hp,ha⟩

end ReciprocalSums.DescentCohomology.Watch
end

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


open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Watch
open scoped Matrix ENat

theorem real_defect {l:ℕ} {L:Mat l} {R:ℕ→Set (Mat l)}
    (h₂:(2:O)∈maximalIdeal O)
    (h:FullRows U₀ R=Set.range (fun Q:Mat l=>Q*L))
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    (he:↑(d+16:ℕ)≤edgeOrder (edge L.det)) (hw:edgeOrder (edge F)=↑(d+16:ℕ))
    (hr:∀n≥s₀,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff L.det))≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    ∀ᶠ n in (atTop:Filter ℕ),∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) ∧
      sampleAt h₂ n L.det≠0 ∧ sampleAt h₂ n F≠0 ∧
      sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P)≠0 ∧ sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))≠0 ∧
      ¬ Price h₂ n L.det (ReciprocalSums.DescentCohomology.Ink.stamp P) ∧
      Fault h₂ (FullRows U₀ R) n (ReciprocalSums.DescentCohomology.Ink.stamp P) := by
  filter_upwards [failed_test h₂ hl he hw hne,eventually_ge_atTop s₀] with n hn hns
  obtain ⟨P,hP,ha⟩:=hr n hns
  have hp:=hn.2 P ha
  refine ⟨P,hP,ha,sample_ne two_adic_irreducible n hl,hn.1,?_,?_,hp,excessive h₂ h hl hp⟩
  · intro hz
    have hy:=ha.symm.dvd
    rw [hz,zero_mul] at hy
    exact hn.1 (zero_dvd_iff.mp hy)
  · intro hz
    have hy:=ha.symm.dvd
    rw [hz,mul_zero] at hy
    exact hn.1 (zero_dvd_iff.mp hy)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-!
# Overloaded supply at a genuine arithmetic place

The order defect has an actual geometric consequence. The prime,
its distinguished lift, and the primary depth may depend on the
ramified character. For fixed depth the same original ultrafilter
works, with each precision chosen before passing to its tail.
-/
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

theorem Supply.less {q:Polynomial (Store n)} {a b:ℕ}
    (hy:Supply m S ρ θ r ψ F q e a) (hle:b≤a) : Supply m S ρ θ r ψ F q e b := by
  obtain ⟨X,hY,hZ⟩:=hy
  have hc:Fintype.card (Fin (2^(e*(2^n*b))))≤Fintype.card (Fin (2^(e*(2^n*a)))):=by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle))
  obtain ⟨ι⟩:=Function.Embedding.nonempty_of_card_le hc
  exact ⟨X ∘ ι,hY.comp ι.injective,fun x=>hZ _⟩

def Overflow {ι:Type} (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (q:ι→ℕ) (φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i)))
    (F:K→+*ℚ_[2]) (V:Ultrafilter ι) (n:ℕ) (Y Z:ArithmeticFiber n) : Prop :=
  Y≠0 ∧ Z≠0 ∧ ∃p:ArithmeticFiber n,Prime p ∧ (Ideal.span {p}).height=1 ∧ Nonempty (Lens p) ∧
    ∀Q:Lens p,∀ᶠ j:ℕ in atTop,∀e:ℕ,∀ᶠ i in V,
       Supply m S ρ θ (q i) (φ i) F (Q.raised j) e
         (Q.test.natDegree*(multiplicity p Y+multiplicity p Z+1))

theorem overflow {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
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
    Overflow m S ρ θ q φ F V n (sampleAt h₂ n (Ink.stamp P)) (sampleAt h₂ n (Ink.stamp (fun i=>Ink.turn (P (-i))))) :=by
  obtain ⟨p,hp,hd,hx⟩:=Watch.paired_witness h₂ h hne hh ha
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  rw [multiplicity_eq_of_associated_right ha,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (mul_ne_zero hy hz))] at hx
  refine ⟨hy,hz,p,hp,hd,exists_lens hp,fun Q=>?_⟩
  filter_upwards [plentiful Q hm h₁ hp hq hb hl] with j hj
  intro e
  exact (hj e).mono fun i hi=>hi.less (Nat.mul_le_mul_left _ hx)

end ReciprocalSums.DescentCohomology.Radial
end
