import DotsCTRoute
import DotsCTTone
import DotsPulseCapture

/-!
# The actual finite readers on the sequence giving the integral limiting matrix

No change of ultrafilter, clock, degree or sample. The arbitrary zero readers
on the filter-small complement do not occur in any claimed equation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace DotsCT.Centre
open AstraSelmer AstraRay G5.AstraFrob G5.AstraOnePlace AstraResidual
open DotsCurve DotsCurve.Center DotsCT.Geometry DotsCT.Stage DotsCT.Artin
open Bank.FiniteRow DotsCT.Dual DotsCT.Limit DotsCT.Nine DotsCT.Scarcity
open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Classical Topology PowerSeries.WithPiTopology

variable {K:IntermediateField ℚ AA} {m:ℚ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*G5.AstraOnePlace.Dyadic} {S:Finset ℕ}
    {p:ℕ→ℕ} {φ:∀i,K.fixingSubgroup→*Digit (height (p i))}
    {F:K→+*ℚ_[2]} {V:Ultrafilter ℕ} {d:ℕ} {M:ℕ→Mat d}
    {R:ℕ→Set (Mat d)}

abbrev Readers (m:ℚ) (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ)
    (θ:K.fixingSubgroup→*G5.AstraOnePlace.Dyadic) (r:ℕ)
    (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) (d:ℕ) :=
  Fin d→Dual.Char (Cell (m:K) (-1) (dial (qθ ρ θ r))
    (dial (ψ.comp ρ)) (outside ρ r S) F (cutSize r) (cutSize r) (16*cutSize r))

theorem readers
    (hA:∀ᶠ i in V,AtMatrix K m (p i) S ρ θ (φ i) F d (M i) (R i) ∧
      Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))) :
    ∃l:∀i,Readers m ρ S θ (p i) (φ i) F d,∀ᶠ i in V,Detailed (K:=K) l M i:=by
  let Good (i:ℕ) := AtMatrix K m (p i) S ρ θ (φ i) F d (M i) (R i) ∧
      Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))
  have H:∀i,∃l:Readers m ρ S θ (p i) (φ i) F d,Good i→
      Complete (K:=K) l ∧
      ∃(A:Matrix (Fin d) (Fin d) (ZMod 2)) (g k:Fin d→Fin d×Fin (cutSize (p i)+1)→ℕ),
      Resolves (K:=K) A g k l ∧ M i=sheet A g k:=by
    intro i
    by_cases h:Good i
    · obtain ⟨_,_,e,l,g,k,_,hr,hM,_⟩:=h.1
      refine ⟨l,fun _=>⟨⟨hr.1,?_⟩,_,g,k,hr,hM⟩⟩
      rw [Fintype.card_fin]
      exact h.2
    exact ⟨0,fun h'=>False.elim (h h')⟩
  choose l hl using H
  exact ⟨l,hA.mono (fun i hi=>hl i hi)⟩

theorem full_readers {N:ℕ} (h:Repair.Realized m ρ S θ F p φ N V) :
    ∃d≤N,∃(M:ℕ→Mat d) (B:Mat d) (R:ℕ→Set (Mat d))
      (l:∀i,Readers m ρ S θ (p i) (φ i) F d),
      (∀ᶠ i in V,Detailed (K:=K) l M i ∧
        AtMatrix K m (p i) S ρ θ (φ i) F d (M i) (R i)) ∧
      Tendsto M V (𝓝 B) ∧ Nine.residual B.det=X^d ∧
      PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff B.det)≠0 ∧
      Repair.FullRows V R=Set.range (fun Q:Mat d=>Q*B):=by
  obtain ⟨d,hd,M,B,R,hA,hM,_,_,hp,hb,_,_,hf⟩:=h
  obtain ⟨l,hl⟩:=readers (hA.mono (fun _ hi=>⟨hi.1,hi.2.2⟩))
  exact ⟨d,hd,M,B,R,l,hl.and (hA.mono (fun _ hi=>hi.1)),hM,hp,hb,hf⟩

theorem depth_grows (ha:Tendsto (fun i=>cutSize (p i)) V atTop) :
    Tendsto (fun i=>16*cutSize (p i)) V atTop:=by
  refine tendsto_atTop.2 fun n=>?_
  filter_upwards [ha.eventually (eventually_ge_atTop n)] with i hi
  exact hi.trans (Nat.le_mul_of_pos_left _ (by decide))

#print axioms readers
#print axioms full_readers
#print axioms depth_grows
end DotsCT.Centre
