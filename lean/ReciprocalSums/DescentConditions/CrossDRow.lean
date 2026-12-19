import ReciprocalSums.DescentConditions.CrossDAlign
import ReciprocalSums.DescentConditions.CrossDNodal
import ReciprocalSums.DescentConditions.CrossDBill

/-! The comparison on the actual row follows from 2-F and a maximum.
The 2-adic root is used only locally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Ω)
open ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {α β:ℚ}

open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology
namespace Disk
variable {ρ:AA→+*C} {δ:ℚ} {G:Geom α β→+C}
variable {Z:Points (α:C) (β:C)→+C}
variable {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C}

open ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator

private theorem zero_row {B:Type} [AddCommGroup B] [Fintype B] (a:B) (f:B→C)
    (hf:∀i,2*f i=f (i+a)) : ∀i,f i=0 := by
  obtain ⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ (fun i=>‖f i‖) Finset.univ_nonempty
  have h:=congrArg norm (hf (j-a))
  rw [sub_add_cancel,norm_mul,CM.Tate.two_norm] at h
  intro i
  exact norm_eq_zero.mp (by
    linarith [hj i (Finset.mem_univ _),hj (j-a) (Finset.mem_univ _),norm_nonneg (f i)])

theorem on_row (M:Packet α β) (d:Key α) {a:Γ ℚ}
    (hd:δ≠0) (hG:Ray.Calibrated (α:=α) (β:=β) (emb a) δ G)
    (hL:ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) L)
    {B:Type} [AddCommGroup B] [Fintype B]
    {g:Γ k} (hg:cyclo 2 g) {t:Γ k→*Multiplicative B}
    (hi:∀σ∈inertia,t σ=1) (V:B→Geom α β) (hV:Shift t (back β d a ∘ V)) :
    ∀i,L (local_view (β/α) (back β d a (V i)))=CM.Tate.incl (root α)*(δ:C)*G (V i) := by
  let z:=grade (β/α)
  let r:ℕ:=16*price z
  let x:=(t g).toAdd
  let Q (i:B):=r • (V i+V i-V (i+x))
  have hs (i:B) : thin (β/α) (back β d a (Q i)) := by
    have he:back β d a (Q i)=markP (m:=β/α) g (back β d a (V i)) := by
      have hh:=hV g i
      simp only [Function.comp_apply] at hh
      unfold Q markP strike
      rw [map_nsmul,map_sub,map_add,hh]
    rw [he]
    apply small_markP M.node_depth hg
    intro σ hσ
    simpa only [Function.comp_apply,hi σ hσ,toAdd_one,add_zero] using hV σ i
  let f (i:B):=L (local_view (β/α) (back β d a (V i)))-CM.Tate.incl (root α)*(δ:C)*G (V i)
  have hzero:∀i,f i=0 := by
    apply zero_row x
    intro i
    have hsmall:=hs i
    have hball:Tube.ball 1 (local_view (β/α) (back β d a (Q i))):=
      ⟨hsmall.1,hsmall.2.trans (by norm_num)⟩
    have heq:=on_branch M d hd hG hL (Q i) hball
    have hr:0<r:=Nat.mul_pos (by decide) (price_odd z).pos
    unfold Q at heq
    simp only [map_nsmul,nsmul_eq_mul,map_add,map_sub] at heq
    apply mul_left_cancel₀ (show (r:C)≠0 by exact_mod_cast hr.ne')
    unfold f
    linear_combination -heq
  intro i
  exact sub_eq_zero.mp (hzero i)

end Disk
end ReciprocalSums.CrossPrime.Triad
end
