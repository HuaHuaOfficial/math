import ReciprocalSums.LocalEstimates.Journey

/-! inline. -/
/-! Finite evidence of a compatible history. A stage includes a
witness family stable under every fresh probe, not just a list of
pairwise unrelated origin and end certificates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.DescentCohomology.Braid
open scoped Classical nonZeroDivisors

open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Evaluation Filter
namespace Panel

variable {χ:Quad ℚ} {m:ℚ} {Z:Type} [AddCommGroup Z]
  {U:Axes (Geom m)} {τ:Γ ℚ} {r a q:ℕ} {b:Γ ℚ→Z} {Good:(Z→Geom m)→Prop}
  {H:Type} [Fintype H] {v:H→Derivative.Place χ} {z:Γ ℚ→Z→Geom m}

structure LocalRow (U:Axes (Geom m)) (τ:Γ ℚ) (r a q:ℕ) (b:Γ ℚ→Z)
    (Good:(Z→Geom m)→Prop) (v:H→Derivative.Place χ) (z:Γ ℚ→Z→Geom m) : Prop where
  actual : ∃ P Q,TwistedDescent χ (-b) a P Q z ∧ Good P ∧
    ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q→p∉Finset.univ.image (fun j=>(v j).q)→
      ∀g:cutGroup χ,AtInertia p g.val→∀j,∃k:ℕ,Odd k∧move m (g^k) (P j)=P j
  squares : ∀l j,z ((v l).frob^2) j=0
  counted : ∀l,∃L,Counted U χ τ r a L (v l).q (v l).frob
  clock : ∀l,b ((v l).frob^2)=0 ∧ b ((v l).inertia⁻¹).val=0
  distinct : ∀l,(v l).q≠q
  disjoint : Function.Injective (fun j=>(v j).q)

abbrev Archive (χ:Quad ℚ) (m:ℚ) (Z:Type) :=
  ∀T:Type,[Fintype T]→(T→Derivative.Place χ)→(Γ ℚ→Z→Geom m)→Prop

def Stage (U:Axes (Geom m)) (τ:Γ ℚ) (r a q:ℕ) (b:Γ ℚ→Z)
    (Good:(Z→Geom m)→Prop) (v:H→Derivative.Place χ) (z:Γ ℚ→Z→Geom m) : Prop :=
  ∃ W:Archive χ m Z,W H v z ∧
    ∀T:Type,∀[Fintype T],∀ (u:T→Derivative.Place χ) y,W T u y →
      LocalRow U τ r a q b Good u y ∧
      ∃L:ℕ,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a L ℓ g →
        ∃(σ:cutGroup χ) (w:Γ ℚ→Z→Geom m),
          W (Option T) (past u ⟨ℓ,σ,g⟩) w ∧ Link U a ⟨ℓ,σ,g⟩ y w

theorem Stage.evidence (h:Stage U τ r a q b Good v z) :
    LocalRow U τ r a q b Good v z := by
  obtain ⟨_,hx,hs⟩:=h
  exact (hs H v z hx).1

theorem Stage.probe (h:Stage U τ r a q b Good v z) :
    ∃L:ℕ,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a L ℓ g →
      ∃(σ:cutGroup χ) (w:Γ ℚ→Z→Geom m),
        Stage U τ r a q b Good (past v ⟨ℓ,σ,g⟩) w ∧ Link U a ⟨ℓ,σ,g⟩ z w := by
  obtain ⟨W,hx,hs⟩:=h
  obtain ⟨L,hL⟩:=(hs H v z hx).2
  refine ⟨L,?_⟩
  intro ℓ g hg
  obtain ⟨σ,w,hw,hlink⟩:=hL hg
  exact ⟨σ,w,⟨W,hw,hs⟩,hlink⟩

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! A single family on the same ultrafilter, with unboundedly many
fresh extensions. Every new edge uses the same old history and the
old and new points at the very same good reduction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.DescentCohomology.Braid
open scoped Classical nonZeroDivisors

open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Evaluation Filter
namespace Panel

variable {χ:Quad ℚ} {m:ℚ} {I:Type} {J:I→Type} [∀i,AddCommGroup (J i)]
  {U:Axes (Geom m)} {τ:Γ ℚ} {r:ℕ} {u:Ultrafilter I} {a q:I→ℕ}
  {b:∀i,Γ ℚ→J i} {Good:∀i,(J i→Geom m)→Prop}
  {H:Type} [Fintype H] {v:H→I→Derivative.Place χ} {z:∀i,Γ ℚ→J i→Geom m}

def Permit (U:Axes (Geom m)) (τ:Γ ℚ) (r:ℕ) (u:Ultrafilter I) (a q:I→ℕ)
    (b:∀i,Γ ℚ→J i) (Good:∀i,(J i→Geom m)→Prop)
    (H:Type) [Fintype H] (v:H→I→Derivative.Place χ) (z:∀i,Γ ℚ→J i→Geom m) : Prop :=
  ∀ᶠ i in (u:Filter I),Stage U τ r (a i) (q i) (b i) (Good i) (fun j=>v j i) (z i)

theorem Permit.actual (h:Permit U τ r u a q b Good H v z) :
    ∀ᶠ i in (u:Filter I),∃ P Q,TwistedDescent χ (-(b i)) (a i) P Q (z i) ∧ Good i P ∧
      ∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q i→p∉Finset.univ.image (fun j=>(v j i).q)→
        ∀g:cutGroup χ,AtInertia p g.val→∀j,∃k:ℕ,Odd k∧move m (g^k) (P j)=P j := by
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
    ∀ᶠ i in (u:Filter I),∀l,∀x:Geom m,(2:ℕ)^(a i) • x=0→act m ((v l i).frob^2) x=x := by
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
      ∃(σ:I→cutGroup χ) (w:∀i,Γ ℚ→J i→Geom m),
        Permit U τ r u a q b Good (Option H)
          (fun j i=>j.elim ⟨ℓ i,σ i,g i⟩ (fun k=>v k i)) w ∧
        (∀i,AtInertia (ℓ i) ((σ i)⁻¹).val) ∧
        ∀ᶠ i in (u:Filter I),Link U (a i) ⟨ℓ i,σ i,g i⟩ (z i) (w i) := by
  let T (i:I) := Stage U τ r (a i) (q i) (b i) (Good i) (fun j=>v j i) (z i)
  have hs:∀ᶠ i in (u:Filter I),T i:=h
  let L (i:I) := if hi:T i then Classical.choose (Stage.probe hi) else 0
  refine ⟨L,?_⟩
  intro ℓ g hg
  have step (i:I) : ∃(σ:cutGroup χ) (w:Γ ℚ→J i→Geom m),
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
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
