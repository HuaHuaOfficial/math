import DotsCrossMDescent
import DotsCrossKPrimary
import ReceiverSplitClass

/-! True finite Kummer towers on the selected two-root cubic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology

open AstraSelmer (resGal emb_zero)
open DotsCurve (atSite placeMap)
open scoped DotsCurve.Center.System

theorem geometric_half {α β : ℚ} (ha:α ≠ 0) (hb:β ≠ 0) (hab:α ≠ β)
    (P : Geom α β) : ∃ Q : Geom α β, Q+Q=P :=
  halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) P

namespace Integral
open DotsCurve.Center.Receiver.CM.AxisPair.Integral
variable {B:Type} [AddCommGroup B] [Fintype B] {χ:Quad ℚ} {α β:ℚ}
   {J:Type} [Fintype J]

theorem true_points (ha:α≠0) (hm:β≠0) (hl:α≠β)
    (u:cutGroup χ→*Multiplicative B) (hu:IsLocallyConstant u)
    (c:J→B) (X:J→Geom α β)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧
       move α β g (X i)=X (τ i)) :
    let D:=diagram α β
    let R:=fun (n:ℕ) (s:B)=>halves (geometric_half ha hm hl) (pile c X s) n
    let z:=fun n=>cob D u (R n)
    (∀n g s,(2:ℕ)^n • z n g s=0) ∧
    (∀n g s,(2:ℕ) • z (n+1) g s=z n g s) ∧
    (∀n s,IsLocallyConstant (fun g=>z n g s)) ∧
    (∀n g t s,z n (g*t) s=D.ρ g.val (z n t (s-(u g).toAdd))+z n g s) ∧
    (∀n v a,∃Q:B→D.B v,∀(σ:Γ (atSite v)) (g:cutGroup χ),
      g.val=a⁻¹*resGal (placeMap v) σ*a → ∀s:B,
        D.ρv v σ (Q (s-(u g).toAdd))-Q s =
          D.r v (D.ρ a (z n g s))) ∧
    ∀n,∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,z n g s) ∧
      D.HLevel χ (∑i,X i) n (D.hcls χ f) := by
  intro D R z
  have hy : EqRow D u (pile c X):=pile_equivariant D u c X h
  have hr (n:ℕ) (s:B) : (2:ℕ)^n • R n s=pile c X s :=
    many (geometric_half ha hm hl) _ _
  refine ⟨fun n=>killed hy (hr n),
    fun n=>tower (D:=D) (geometric_half ha hm hl) u (pile c X) n,
    fun n=>locally_constant D hu (R n),
    fun n=>cross D u (R n),fun n=>at_every_place D u (R n),?_⟩
  intro n
  obtain ⟨f,hf,hf'⟩:=augmentation hy (hr n)
  have he:=congrArg (fun x:D.A=>D.HLevel χ x n (D.hcls χ f)) (pile_sum c X)
  exact ⟨f,hf,he.mp hf'⟩

def Entry (ha:α≠0) (hm:β≠0) (hl:α≠β) (u:cutGroup χ→*Multiplicative B)
    (c:J→B) (X:J→Geom α β) (Y:Geom α β) : Prop :=
    let D:=diagram α β
    let R:=fun (n:ℕ) (s:B)=>halves (geometric_half ha hm hl) (pile c X s) n
    let z:=fun n=>cob D u (R n)
    (∀n g s,(2:ℕ)^n • z n g s=0) ∧
    (∀n g s,(2:ℕ) • z (n+1) g s=z n g s) ∧
    (∀n s,IsLocallyConstant (fun g=>z n g s)) ∧
    (∀n g t s,z n (g*t) s=D.ρ g.val (z n t (s-(u g).toAdd))+z n g s) ∧
    (∀n v a,∃Q:B→D.B v,∀(σ:Γ (atSite v)) (g:cutGroup χ),
      g.val=a⁻¹*resGal (placeMap v) σ*a → ∀s:B,
        D.ρv v σ (Q (s-(u g).toAdd))-Q s =
          D.r v (D.ρ a (z n g s))) ∧
    ∀n,∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,z n g s) ∧
      D.HLevel χ Y n (D.hcls χ f)

theorem register (ha:α≠0) (hm:β≠0) (hl:α≠β)
    (u:cutGroup χ→*Multiplicative B) (hu:IsLocallyConstant u)
    (c:J→B) (X:J→Geom α β) {Y:Geom α β} (ht:(∑i,X i)=Y)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧
       move α β g (X i)=X (τ i)) :
    Entry ha hm hl u c X Y := by
  subst Y
  exact true_points ha hm hl u hu c X h

theorem Entry.augmented {ha:α≠0} {hm:β≠0} {hl:α≠β}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom α β} {Y:Geom α β}
    (h:Entry ha hm hl u c X Y) (n:ℕ) {x:(diagram α β).HSel χ}
    (hx:(diagram α β).HLevel χ Y n x) :
    let D:=diagram α β
    let R:=fun s:B=>halves (geometric_half ha hm hl) (pile c X s) n
    ∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,cob D u R g s) ∧ D.hcls χ f=x := by
  obtain ⟨f,hf,hf'⟩:=h.2.2.2.2.2 n
  exact ⟨f,hf,hf'.unique hx⟩

end Integral

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.geometric_half
#print axioms DotsLift.CrossPrime.Triad.Integral.true_points
#print axioms DotsLift.CrossPrime.Triad.Integral.register
#print axioms DotsLift.CrossPrime.Triad.Integral.Entry.augmented
