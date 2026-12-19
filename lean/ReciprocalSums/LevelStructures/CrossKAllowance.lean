import ReciprocalSums.LevelStructures.CrossKJourney

/-! One archive, all legal future choices and all prior square values, lifted pointwise on the same ultrafilter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Fibre Reps Split)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral (pile)
open ReciprocalSums.EllipticCurves.Derivative (indices)
open ReciprocalSums.EllipticCurves.TateImage (squareAt reflect_val)
open ReciprocalSums.Frobenius (AtInertia)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open scoped Classical nonZeroDivisors Topology
open Filter
namespace Panel

variable {χ:Quad ℚ} {α β:ℚ} {Z:Type} [AddCommGroup Z]
  {U:Axes (Geom α β)} {τ:Γ ℚ} {r a q:ℕ} {b:Γ ℚ→Z} {Good:(Z→Geom α β)→Prop}
  {H:Type} [Fintype H] {v:H→ReciprocalSums.EllipticCurves.Derivative.Place χ} {z:Γ ℚ→Z→Geom α β}

structure LocalRow (U:Axes (Geom α β)) (τ:Γ ℚ) (r a q:ℕ) (b:Γ ℚ→Z)
    (Good:(Z→Geom α β)→Prop) (v:H→ReciprocalSums.EllipticCurves.Derivative.Place χ) (z:Γ ℚ→Z→Geom α β) : Prop where
  actual : ∃ P Q,TwistedDescent χ (-b) a P Q z ∧ Good P ∧
    ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q→p∉Finset.univ.image (fun j=>(v j).q)→
      ∀g:cutGroup χ,AtInertia p g.val→∀j,∃k:ℕ,Odd k∧move α β (g^k) (P j)=P j
  squares : ∀l j,z ((v l).frob^2) j=0
  counted : ∀l,∃L,Counted U χ τ r a L (v l).q (v l).frob
  clock : ∀l,b ((v l).frob^2)=0 ∧ b ((v l).inertia⁻¹).val=0
  distinct : ∀l,(v l).q≠q
  disjoint : Function.Injective (fun j=>(v j).q)

abbrev Archive (χ:Quad ℚ) (α β:ℚ) (Z:Type) :=
  ∀T:Type,[Fintype T]→(T→ReciprocalSums.EllipticCurves.Derivative.Place χ)→(Γ ℚ→Z→Geom α β)→Prop

def Stage (U:Axes (Geom α β)) (τ:Γ ℚ) (r a q:ℕ) (b:Γ ℚ→Z)
    (Good:(Z→Geom α β)→Prop) (v:H→ReciprocalSums.EllipticCurves.Derivative.Place χ) (z:Γ ℚ→Z→Geom α β) : Prop :=
  ∃ W:Archive χ α β Z,W H v z ∧
    ∀T:Type,∀[Fintype T],∀ (u:T→ReciprocalSums.EllipticCurves.Derivative.Place χ) y,W T u y →
      LocalRow U τ r a q b Good u y ∧
      ∃L:ℕ,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a L ℓ g →
        ∃(σ:cutGroup χ) (w:Γ ℚ→Z→Geom α β),
          W (Option T) (past u ⟨ℓ,σ,g⟩) w ∧ Link U a ⟨ℓ,σ,g⟩ y w

theorem Stage.evidence (h:Stage U τ r a q b Good v z) :
    LocalRow U τ r a q b Good v z := by
  obtain ⟨_,hx,hs⟩:=h
  exact (hs H v z hx).1

theorem Stage.probe (h:Stage U τ r a q b Good v z) :
    ∃L:ℕ,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a L ℓ g →
      ∃(σ:cutGroup χ) (w:Γ ℚ→Z→Geom α β),
        Stage U τ r a q b Good (past v ⟨ℓ,σ,g⟩) w ∧ Link U a ⟨ℓ,σ,g⟩ z w := by
  obtain ⟨W,hx,hs⟩:=h
  obtain ⟨L,hL⟩:=(hs H v z hx).2
  refine ⟨L,?_⟩
  intro ℓ g hg
  obtain ⟨σ,w,hw,hlink⟩:=hL hg
  exact ⟨σ,w,⟨W,hw,hs⟩,hlink⟩

end Panel

namespace Panel

variable {χ:Quad ℚ} {α β:ℚ} {I:Type} {J:I→Type} [∀i,AddCommGroup (J i)]
  {U:Axes (Geom α β)} {τ:Γ ℚ} {r:ℕ} {u:Ultrafilter I} {a q:I→ℕ}
  {b:∀i,Γ ℚ→J i} {Good:∀i,(J i→Geom α β)→Prop}
  {H:Type} [Fintype H] {v:H→I→ReciprocalSums.EllipticCurves.Derivative.Place χ} {z:∀i,Γ ℚ→J i→Geom α β}

def Permit (U:Axes (Geom α β)) (τ:Γ ℚ) (r:ℕ) (u:Ultrafilter I) (a q:I→ℕ)
    (b:∀i,Γ ℚ→J i) (Good:∀i,(J i→Geom α β)→Prop)
    (H:Type) [Fintype H] (v:H→I→ReciprocalSums.EllipticCurves.Derivative.Place χ) (z:∀i,Γ ℚ→J i→Geom α β) : Prop :=
  ∀ᶠ i in (u:Filter I),Stage U τ r (a i) (q i) (b i) (Good i) (fun j=>v j i) (z i)

theorem Permit.actual (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∃ P Q,TwistedDescent χ (-(b i)) (a i) P Q (z i) ∧ Good i P ∧
      ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→p∉Finset.univ.image (fun j=>(v j i).q)→
        ∀g:cutGroup χ,AtInertia p g.val→∀j,∃k:ℕ,Odd k∧move α β (g^k) (P j)=P j := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.actual

theorem Permit.squares (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∀l j,z i ((v l i).frob^2) j=0 := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.squares

theorem Permit.counted (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∀l,∃L,Counted U χ τ r (a i) L (v l i).q (v l i).frob := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.counted

theorem Permit.fixed (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∀l,∀x:Geom α β,(2:ℕ)^(a i) • x=0→G5.CTSk.act (stable α β) ((v l i).frob^2) x=x := by
  filter_upwards [h.counted] with i hi l
  obtain ⟨_,hx⟩:=hi l
  exact hx.toAuxiliary.fixed

theorem Permit.clock (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∀l,b i ((v l i).frob^2)=0 ∧ b i ((v l i).inertia⁻¹).val=0 := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.clock

theorem Permit.distinct (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∀l,(v l i).q≠q i := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.distinct

theorem Permit.disjoint (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),Function.Injective (fun j=>(v j i).q) := by
  unfold Permit at h
  exact h.mono fun _ hi=>hi.evidence.disjoint

theorem Permit.probe (h:Permit U τ r u a q b Good H v z) :
    ∃L:I→ℕ,∀ (ℓ:I→ℕ) (g:I→Γ ℚ),(∀i,Auxiliary U χ τ r (a i) (L i) (ℓ i) (g i)) →
      ∃(σ:I→cutGroup χ) (w:∀i,Γ ℚ→J i→Geom α β),
        Permit U τ r u a q b Good (Option H)
          (fun j i=>j.elim ⟨ℓ i,σ i,g i⟩ (fun k=>v k i)) w ∧
        (∀i,AtInertia (ℓ i) ((σ i)⁻¹).val) ∧
        ∀ᶠ i in (u:Filter I),Link U (a i) ⟨ℓ i,σ i,g i⟩ (z i) (w i) := by
  let T (i:I) := Stage U τ r (a i) (q i) (b i) (Good i) (fun j=>v j i) (z i)
  have hs:∀ᶠ i in (u:Filter I),T i:=h
  let L (i:I) := if hi:T i then Classical.choose (Stage.probe hi) else 0
  refine ⟨L,?_⟩
  intro ℓ g hg
  have step (i:I) : ∃(σ:cutGroup χ) (w:Γ ℚ→J i→Geom α β),
      AtInertia (ℓ i) (σ⁻¹).val ∧ (T i →
      Stage U τ r (a i) (q i) (b i) (Good i) (past (fun j=>v j i) ⟨ℓ i,σ,g i⟩) w ∧
      Link U (a i) ⟨ℓ i,σ,g i⟩ (z i) w) := by
    by_cases hi:T i
    · have haux:=hg i
      rw [show L i=Classical.choose (Stage.probe hi) from dif_pos hi] at haux
      obtain ⟨σ,w,hw⟩:=Classical.choose_spec (Stage.probe hi) haux
      obtain ⟨Q,hQ,hq,_,hI,_⟩:=hw.2.at_prime
      exact ⟨σ,w,⟨Q,hQ,hq,hI⟩,fun _=>hw⟩
    obtain ⟨Q,hQ,hq,_⟩:=(hg i).frob
    exact ⟨1,0,⟨Q,hQ,hq,fun x=>by simp⟩,fun h'=>False.elim (hi h')⟩
  choose σ w ht using step
  refine ⟨σ,w,?_,fun i=>(ht i).1,hs.mono fun i hi=>((ht i).2 hi).2⟩
  unfold Permit
  exact hs.mono fun i hi=>((ht i).2 hi).1

end Panel

end ReciprocalSums.CrossPrime.Triad
end
