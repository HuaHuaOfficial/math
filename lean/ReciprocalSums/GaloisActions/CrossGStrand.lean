import ReciprocalSums.GaloisActions.CrossGSite
import ReciprocalSums.GaloisActions.CrossGQuiet
import ReciprocalSums.PrimeSelection.CrossPAbroad
import ReciprocalSums.LevelStructures.CrossKDSource

/-! A lifted geometric row and its conjugate at the same two-adic branch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad resGal)
open ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Radial (phase)
open ReciprocalSums.DescentCohomology.Braid (vanish_difference anchor_outside)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups Filter
open Radial (Strict Tape)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F F':cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}

def strand (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ)
    (a:I→AdjoinRoot p) (X:Tape (α:cutField χ) (β:cutField χ) p) (c:AdjoinRoot p)
    (g:Γ ℚ) (j:I):Geom α β :=
  abroad i α β (X (A.pull g) (c*a j))

theorem strand_thread (he:Intertwines i ρ) (ha:Wave e a)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)) (c:AdjoinRoot p):
    Thread (cutGroup χ) b e (strand A i α β a X c):=by
  refine ⟨fun g _ j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · rw [strand,←map_nsmul,hx.capped,map_zero]
  · exact (A.cont.continuousAt.eventually (hx.continuousAt (c*a j) (A.pull g))).mono
      fun y hy=>congrArg (abroad i α β) hy
  have hd:(2:AdjoinRoot p)^e ∣ c*a (j+b g)-phase p s v (A.pull g)*(c*a j):=by
    rw [←hw g hg,mul_comm (a (b g)),mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right (ha.shift _ _) _
  unfold strand
  rw [A.mul g hg f hf,hx.rule,map_add,←vanish_difference _ (hx.capped _) hd,
    abroad_act he,A.on_cut g hg,add_comm]

theorem strand_place (he:Intertwines i ρ) (ha:Aligned i F' a₀)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X) (a:I→AdjoinRoot p) (c:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (strand A i α β a X c)=
      fun g j=>(hx.atSite F' g (c*a j)).val:=by
  funext σ j
  change Triad.place α β dyad a₀⁻¹ (abroad i α β
    (X (A.pull (twistedRes dyad a₀⁻¹ σ)) (c*a j))) =
      Bank.convertAt α β F' (X (resGal F' σ) (c*a j))
  rw [ha.at_return A he σ,←branch_place]
  exact (Bank.aligned_branch ha (abroad i α β (X (resGal F' σ) (c*a j)))).trans
    (congrArg (Bank.convertAt α β F') (here_abroad (i:=i) (α:=α) (β:=β) (X (resGal F' σ) (c*a j))))

theorem strand_zero (he:Intertwines i ρ) (ha:Aligned i F a₀)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X) (a:I→AdjoinRoot p) (c:AdjoinRoot p)
    (g:G₂) (j:I):
    restrictAt dyad a₀⁻¹ (strand A i α β a X c) g j=0:=by
  rw [strand_place A he ha hx,hx.atSite_strict]
  rfl

theorem pair_place {t:G₂→I} (a₀ b₀:Γ ℚ) (D:I→Geom α β)
    (ho:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0):
    restrictAt dyad a₀⁻¹ (shiftedPair α β b (orient α β a₀ b₀ D))=
      Duo.shifted (α:k₂) (β:k₂) t (fun j=>branchAt α β b₀ (D (-j))):=by
  have hh (j:I):Triad.place α β dyad a₀⁻¹ (orient α β a₀ b₀ D j)=
      branchAt α β b₀ (D (-j)):=by
    change (diagram α β).r dyad (G5.CTSk.act (stable α β) (a₀⁻¹)⁻¹
        (G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (D (-j))))=_
    rw [inv_inv,←G5.CTSk.act_mul,mul_inv_cancel_left]
    rfl
  funext g j
  rw [restrictAt,shiftedPair,map_sub,Triad.place_act,hh,hh,
      eq_neg_of_add_eq_zero_left (ho g),←sub_eq_add_neg]
  rfl

variable {r:ℕ} {S:Finset ℕ} {P:Polynomial (Store n)}
    {R:Tape (α:cutField χ) (β:cutField χ) P}
theorem strand_quiet (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F P e R)
    (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (a:I→AdjoinRoot P) (c:AdjoinRoot P):
    QuietOn χ r S (strand A i α β a R c):=by
  intro g hg h h'
  funext j
  simp only [strand,hx.outside _ (anchor_outside A hg h h'),AddMonoidHom.zero_apply,map_zero,Pi.zero_apply]

end ReciprocalSums.CrossPrime.Triad.Braid
end
