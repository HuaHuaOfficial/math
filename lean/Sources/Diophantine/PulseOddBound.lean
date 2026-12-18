import DotsPulseBridge
import DotsPulseCyclo

/-! CP2132–2159. On any decomposition subgroup over an odd rational
prime, restriction of two continuous binary classes detects at most one
bit. No Hasse principle or global counting assumption enters this file. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DotsCT.Tame
open DotsCurve.Tower Filter
open DotsCT.Block DotsCT.Repair
open AstraSelmer (Γ Ω)
open scoped Classical Topology

variable {G L:Type} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]

theorem odd_map {g:G} (hg:g∈TopOdd G) {e:G→*L} (he:Continuous e) : e g∈TopOdd L := by
  intro U
  let W:OpenNormalSubgroup G:=⟨⟨U.toSubgroup.comap e,U.isOpen.preimage he⟩,inferInstance⟩
  obtain ⟨d,hd,h⟩:=hg W
  refine ⟨d,hd,?_⟩
  rw [←map_pow]
  exact h

def along (e:G→*L) (c:L→L→ZMod 2):G→G→ZMod 2:=fun x y=>c (e x) (e y)

theorem along_form {e:G→*L} (he:Continuous e) {c:L→L→ZMod 2} (h:Form c) :
    Form (along e c) := by
  refine ⟨h.near.pre (he.prodMap he),?_,fun x hx y=>h.inert (e x) (odd_map hx he) (e y),?_⟩
  · intro x hx y _
    change x∈(⊥:Subgroup G) at hx
    have h' : e x=1:=by rw [Subgroup.mem_bot.mp hx,map_one]
    exact (h.inert _ (show e x∈TopOdd L by rw [h'];exact odd_unit) _).1
  intro x y z
  unfold along
  rw [map_mul,map_mul]
  exact h.eqn _ _ _

theorem pull_recover [T2Space L] [CompactSpace G] {e:G→*L}
    (he:Continuous e) (hb:Function.Bijective e) {c:L→L→ZMod 2}
    (h:SplitOn ⊤ (along e c)) : SplitOn ⊤ c := by
  let f:=MulEquiv.ofBijective e hb
  have h':Continuous f:=he
  have h'':Continuous f.symm:=by
    let v:=Continuous.homeoOfEquivCompactToT2 (f:=f.toEquiv) h'
    exact v.symm.continuous
  obtain ⟨b,bl,bd⟩:=h
  refine ⟨fun x=>b (f.symm x),bl.pre h'',?_⟩
  intro s _ t _
  have hc:=bd (f.symm s) trivial (f.symm t) trivial
  change c (f (f.symm s)) (f (f.symm t))=_ at hc
  rw [f.apply_symm_apply,f.apply_symm_apply] at hc
  dsimp only
  rw [map_mul]
  exact hc

theorem field_dichotomy (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (K:Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {c d:Γ K→Γ K→ZMod 2} (hc:Form c) (hd:Form d) :
    SplitOn ⊤ c ∨ SplitOn ⊤ d ∨ SplitOn ⊤ (c-d) := by
  obtain ⟨A⟩:=true_spiral p K ho
  exact A.dichotomy (true_rank p K ho) hc hd

theorem local_dichotomy (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p])))
    {c d:U→U→ZMod 2} (hc:Form c) (hd:Form d) :
    SplitOn ⊤ c ∨ SplitOn ⊤ d ∨ SplitOn ⊤ (c-d) := by
  let H:OpenSubgroup (Γ ℚ_[p]):=⟨U,ou⟩
  let C:ClosedSubgroup (Γ ℚ_[p]):=⟨U,H.isClosed⟩
  let K:=IntermediateField.fixedField C.toSubgroup
  have hK:K.fixingSubgroup=U:=InfiniteGalois.fixingSubgroup_fixedField C
  have :FiniteDimensional ℚ_[p] K:=(InfiniteGalois.isOpen_iff_finite K).mp (by rw [hK];exact ou)
  obtain ⟨i,e,_,he,hb⟩:=pull_absolute K
  suffices h : ∀c d:K.fixingSubgroup→K.fixingSubgroup→ZMod 2,Form c→Form d→
      SplitOn ⊤ c ∨ SplitOn ⊤ d ∨ SplitOn ⊤ (c-d) by
    rw [hK] at h
    exact h c d hc hd
  intro a b ha h
  rcases field_dichotomy p ho K (along_form he ha) (along_form he h) with h|h|h
  · exact Or.inl (pull_recover he hb h)
  · exact Or.inr (Or.inl (pull_recover he hb h))
  · exact Or.inr (Or.inr (pull_recover he hb h))

theorem split_sub {c d:G→G→ZMod 2} (h:SplitOn ⊤ c) (h':SplitOn ⊤ d) :
    SplitOn ⊤ (c-d) := by
  obtain ⟨b,bl,bd⟩:=h
  obtain ⟨a,al,ad⟩:=h'
  refine ⟨b-a,fun s=>?_,?_⟩
  · filter_upwards [bl s,al s] with t hb ha
    exact congrArg₂ (·-·) hb ha
  intro s hs t ht
  simp only [Pi.sub_apply,bd _ hs _ ht,ad _ hs _ ht]
  abel

theorem odd_bit (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p])))
    {e:U→*L} (he:Continuous e) {c d:L→L→ZMod 2} (hc:Form c) (hd:Form d)
    (hs:SplitOn ⊤ (along e c) ↔ SplitOn ⊤ (along e d)) : SplitOn ⊤ (along e (c-d)) := by
  rcases local_dichotomy p ho U ou (along_form he hc) (along_form he hd) with h|h|h
  · exact split_sub h (hs.mp h)
  · exact split_sub (hs.mpr h) h
  · exact h

#print axioms odd_map
#print axioms along_form
#print axioms pull_recover
#print axioms field_dichotomy
#print axioms local_dichotomy
#print axioms split_sub
#print axioms odd_bit
end DotsCT.Tame
end
