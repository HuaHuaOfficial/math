import DotsCrossStiffRule
import DotsCrossKRank
import DotsCrossTally

/-! The witnesses and the requested chart are carried by one packet.
    It is not necessary to vary the rational curve, or to assume a
    statement about all elliptic curves over all number fields. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsLift.CrossX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000

structure Packet (α β : ℚ) where
  A : ℤ
  D : ℤ
  a : ℤ
  b : ℤ
  pB : ℕ
  pJ : ℕ
  pI : ℕ
  pH : ℕ
  e : ℕ
  l₁ : ℕ
  l₂ : ℕ
  r : ℕ
  s : ℕ
  u : ℕ
  n : ℕ
  t : ℕ
  w : ℕ
  q : ℕ
  plan : MovingPlan A D a b pB pJ pI pH
  data : MovingData A D a b e l₁ l₂ r s u n t w q
  ns : NonSplitB a b r s
  depth : e%4=2
  first : α = alpha ((A:ℚ)/D) a b r s
  second : β = beta ((A:ℚ)/D) a b r s

variable {α β : ℚ}
namespace Packet
variable (M : Packet α β)

def slot₁ : ℚ := (M.r:ℚ)/M.s
def slot₂ : ℚ := -2*(M.r:ℚ)*M.s*((M.s:ℚ)-M.r)*N M.a M.b M.r M.s

include M

theorem positive : 0 < β ∧ β < α := by
  obtain ⟨h,h',_⟩ := M.data.real_order M.plan
  rw [← M.second] at h
  rw [← M.first, ← M.second] at h'
  exact ⟨h,h'⟩

theorem available : EveryChart α β M.slot₁ M.slot₂ := by
  have h := M.data.cross_live M.plan M.ns
  rw [← M.first,← M.second] at h
  exact h

theorem eight : Nat.card (Sel α β) = 8 := by
  have h := M.data.card_real M.plan M.ns
  rw [← M.first, ← M.second] at h
  exact h

def jammed : Prop := ¬SplitChart α β M.slot₁ M.slot₂

theorem consequences (h : M.jammed) :
    Module.finrank ℤ (Points α β) = 0 ∧ Nat.card (Sha α β) = 2 := by
  obtain ⟨hb,hba⟩ := M.positive
  exact obstruction (hb.trans hba).ne' hb.ne' hba.ne' M.eight M.available h

theorem no_free (h : M.jammed) (P : Points α β) : IsOfFinAddOrder P := by
  obtain ⟨hb,hba⟩ := M.positive
  by_contra hp
  exact h (from_point (hb.trans hba).ne' hb.ne' hba.ne' M.eight P hp M.available)

end Packet

theorem tiny_gate : StiffRule ↔ ∀ {α β : ℚ} (M : Packet α β), ¬M.jammed := by
  constructor
  · intro hs α β M h
    apply h
    have g := hs M.plan M.data M.ns M.depth
    rw [← M.first,← M.second] at g
    exact g
  intro hc A D a b pB pJ pI pH e l₁ l₂ r s u n t w q hp d hs he
  let m : Packet (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) :=
    ⟨A,D,a,b,pB,pJ,pI,pH,e,l₁,l₂,r,s,u,n,t,w,q,hp,d,hs,he,rfl,rfl⟩
  exact not_not.mp (hc m)

#print axioms Packet.positive
#print axioms Packet.available
#print axioms Packet.eight
#print axioms Packet.consequences
#print axioms Packet.no_free
#print axioms tiny_gate
end DotsLift.CrossPrime.Triad
