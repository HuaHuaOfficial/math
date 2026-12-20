import ReciprocalSums.GaloisActions.CrossGBraid
import ReciprocalSums.GaloisActions.CrossGGeometry

/-! Odd-place invoices for true two-root cochains. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω ι Quad)
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.WeilPairing.Unramified MulAction ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.ResidualRepresentations (divisors outside)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Anchor)
open ReciprocalSums.DescentCohomology.Braid (subPlace anchor_outside)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.WeilPairing
open scoped Classical Topology Pointwise
variable {H:Subgroup (Γ ℚ)} {α β:ℚ} {I:Type} [AddCommGroup I] {e r C:ℕ}
    {b:Γ ℚ→I} {X Y:Γ ℚ→I→Geom α β} {p:ℕ} [hp:Fact p.Prime] {z:GI}
    {S:Finset ℕ} {χ:Quad ℚ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}

namespace Braid
def cleared (H:Subgroup (Γ ℚ)) (b:Γ ℚ→I) (e:ℕ) (X Y:Γ ℚ→I→Geom α β)
    (p:ℕ) [Fact p.Prime] (a:GI):Prop:=
  let U:=subPlace H p a
  let t:=b ∘ atVertex p a
  let C:=restrictAt (vertex p) a X
  let D:=restrictAt (vertex p) a Y
  (paid U t e C Set.univ) ∨
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      (∀g:Γ ℚ_[p],atVertex p a g∈stabilizer GI Q) ∧
      paid U t e C {g|InQ Q (atVertex p a g)} ∧ paid U t e D {g|InQ Q (atVertex p a g)}


theorem cleared.more (h:cleared H b e X Y p z) (l:ℕ):
    cleared H b e (l • X) Y p z:=by
  unfold cleared at *
  simp only [restrict_times] at *
  rcases h with hx|⟨Q,hQ,hP,hs,hx,hy⟩
  · exact Or.inl (hx.times l)
  exact Or.inr ⟨Q,hQ,hP,hs,hx.times l,hy⟩

def Invoice (H:Subgroup (Γ ℚ)) (b:Γ ℚ→I) (e C:ℕ)
    (X Y:Γ ℚ→I→Geom α β) (p:ℕ) [Fact p.Prime] (z:GI):Prop:=
  ∃a c:ℕ,a+c≤C ∧ cleared H b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y) p z

def QuietOn (χ:Quad ℚ) (r:ℕ) (S:Finset ℕ) (X:GI→I→Geom α β):Prop:=
  ∀g∈cutGroup χ,Off (2*(r:ZI)) g→(∀q∈S,¬AtInertia q g)→X g=0

end Braid
open Braid (QuietOn)
theorem Thread.calm (h:Thread (cutGroup χ) b e X) (hX:QuietOn χ r S X)
    (hρ:Function.Surjective ρ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    {x:GI} (hx:x∈cutGroup χ) (hi:AtInertia p x):X x=0:=by
  obtain ⟨Q,hQ,hq,hx'⟩:=hi
  have hp2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hnr:(2:ZI)*r∉Q:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_natCast]
    exact mul_ne_zero (by simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp2)
      (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p r).mp hr)
  by_cases ha:∀q∈S,¬AtInertia q x
  · exact hX _ hx ⟨Q,hQ,hnr,hx'⟩ ha
  push Not at ha
  obtain ⟨l,hl,hl'⟩:=ha
  obtain ⟨v,s,hv,hs,hw⟩:=turn_prime ho Q hρ
  have eq {g:GI} {q:ℕ} (aq:q∈S) (ag:AtInertia q g) : g • v=v :=
    prime_away (p:=p) (hS q aq).1 (fun hq=>hn (hq ▸ aq)) ag hv
  have cut (g:GI) (hg:g∈cutGroup χ) (hy:InQ Q g) (hb:g • v≠v) : X g=0:=
    hX g hg ⟨Q,hQ,hnr,hy⟩ (fun _ hk hky=>hb (eq hk hky))
  have hm:(ρ s).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ s).property
  have hz:=cut _ ((cutGroup χ).mul_mem hm hx) (atInertia_mul Q hs hx')
    (by rw [mul_smul,eq hl hl'];exact hw)
  funext j
  have hz₀:=congrFun hz (j-b (ρ s).val)
  rw [h.law _ hm _ hx,cut _ hm hs hw] at hz₀
  simp only [Pi.zero_apply,add_zero,sub_add_cancel] at hz₀
  have hz':=congrArg (G5.CTSk.act (stable α β) (ρ s).val⁻¹) hz₀
  have hone (P:Geom α β) : G5.CTSk.act (stable α β) 1 P=P := by cases P <;> rfl
  rw [←G5.CTSk.act_mul,inv_mul_cancel,hone,show G5.CTSk.act (stable α β) (ρ s).val⁻¹ 0=0 from
    map_zero (G5.CTSk.actHom (stable α β) (ρ s).val⁻¹)] at hz'
  exact hz'
namespace Braid
theorem paid_none (a:GI) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (hx:∀g∈cutGroup χ,AtInertia p g→X g=0):
    paid (subPlace (cutGroup χ) p a) (b ∘ atVertex p a) e
      (restrictAt (vertex p) a X) {g|InQ Q (atVertex p a g)}:=by
  apply paid.of_zero
  intro g hg hi
  funext j
  change Triad.place α β (vertex p) a (X (atVertex p a g) j)=0
  rw [hx (atVertex p a g) hg ⟨Q,inferInstance,inferInstance,hi⟩,
    Pi.zero_apply,map_zero]

theorem free_invoice (hρ:Function.Surjective ρ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hX:QuietOn χ r S X) (hY:QuietOn χ r S Y) (C:ℕ) (a:GI):
    Invoice (cutGroup χ) b e C X Y p a:=by
  obtain ⟨Q,hq,hp',hs⟩:=chosen_prime (p:=p) a
  refine ⟨0,0,Nat.zero_le C,?_⟩
  rw [pow_zero,one_smul,one_smul]
  exact Or.inr ⟨Q,hq,hp',hs,
    paid_none a Q (fun g hg=>hx.calm hX hρ hS ho hn hr hg),
    paid_none a Q (fun g hg=>hy.calm hY hρ hS ho hn hr hg)⟩

theorem opposite_quiet (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (sm:RadicalFrame α β)
    (hB:divisors (Geometry.bad α β) ⊆ S) (Y:I→Geom α β)
    (hy:Thread (cutGroup χ) b e (shiftedPair α β b Y))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0):
    QuietOn χ r S (shiftedPair α β b Y):=by
  intro g hg h h'
  funext j
  have ht:=anchor_outside A hg h h'
  have hk:=hy.apt g hg j
  rw [shiftedPair,hz g hg ht,add_zero] at hk ⊢
  rw [←A.on_cut g hg] at hk ⊢
  exact Geometry.off_difference sm hB ht (Y j) hk
end Braid
end ReciprocalSums.CrossPrime.Triad
end
