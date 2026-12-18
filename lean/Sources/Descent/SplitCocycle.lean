import DotsSubfieldKummer
import DotsKummerDescent

/-! Finite integral Kummer theory of a translated row of honest geometric
points. The row actions use the inverse translate on the coefficient index.
At augmentation the actual cocycle is a Kummer cocycle for the sum, not
only a prescribed class or a formal specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Integral
open AstraSelmer DotsCurve.Derivative Filter AddCommGroup
open scoped Classical DotsCurve.Center.System Topology

variable {B:Type} [AddCommGroup B] {D:System} {χ:Quad ℚ}
    {u:cutGroup χ→*Multiplicative B} {R Y:B→D.A} {n:ℕ}

def EqRow (D:System) (u:cutGroup χ→*Multiplicative B) (Y:B→D.A) : Prop :=
  ∀ (g:cutGroup χ) (s:B), D.ρ g.val (Y s)=Y (s+(u g).toAdd)

def cob (D:System) (u:cutGroup χ→*Multiplicative B) (R:B→D.A)
    (g:cutGroup χ) (s:B) := D.ρ g.val (R (s-(u g).toAdd))-R s

theorem cross (D:System) (u:cutGroup χ→*Multiplicative B) (R:B→D.A)
    (g t:cutGroup χ) (s:B) :
    cob D u R (g*t) s=D.ρ g.val (cob D u R t (s-(u g).toAdd))+cob D u R g s := by
  simp only [cob,Subgroup.coe_mul,map_mul,D.mul,map_sub]
  rw [show (u g*u t).toAdd=(u g).toAdd+(u t).toAdd from rfl, show s-((u g).toAdd+(u t).toAdd)=s-(u g).toAdd-(u t).toAdd by abel]
  abel

theorem locally_constant (D:System) (hu:IsLocallyConstant u) (R:B→D.A) (s:B) :
    IsLocallyConstant (fun g=>cob D u R g s) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hf:Tendsto (fun t:cutGroup χ=>(g⁻¹*t).val) (𝓝 g) (𝓝 (1:Γ ℚ)) := by
    simpa only [inv_mul_cancel,Subgroup.coe_one] using
      (show Continuous (fun t:cutGroup χ=>(g⁻¹*t).val) by fun_prop).tendsto g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hu g,
    hf.eventually (D.stable (R (s-(u g).toAdd)))] with t ht hv
  rw [cob,ht,cob]
  have h:=congrArg (D.ρ g.val) hv
  rw [←D.mul,←Subgroup.coe_mul,mul_inv_cancel_left] at h
  rw [h]

theorem killed (hy:EqRow D u Y) (hr:∀s,(2:ℕ)^n • R s=Y s)
    (g:cutGroup χ) (s:B) : (2:ℕ)^n • cob D u R g s = 0 := by
  rw [cob,smul_sub,←map_nsmul,hr,hr,hy g,sub_add_cancel,sub_self]

theorem at_every_place (D:System) (u:cutGroup χ→*Multiplicative B) (R:B→D.A)
    (v:Site) (a:Γ ℚ) :
    ∃Q:B→D.B v,∀ (σ:Γ (atSite v)) (g:cutGroup χ),
      g.val=a⁻¹*resGal (placeMap v) σ*a → ∀s:B,
        D.ρv v σ (Q (s-(u g).toAdd))-Q s =
          D.r v (D.ρ a (cob D u R g s)) := by
  refine ⟨fun t=>D.r v (D.ρ a (R t)),?_⟩
  intro σ g hg s
  rw [cob,map_sub,map_sub,←D.mul,hg,←mul_assoc,mul_inv_cancel_left,D.mul,D.equiv]

def halves {A:Type} [AddCommGroup A] (h₂:∀x:A,∃z:A,z+z=x) (x:A) : ℕ→A
  | 0 => x
  | i+1 => (h₂ (halves h₂ x i)).choose

theorem twice {A:Type} [AddCommGroup A] (h₂:∀x:A,∃z:A,z+z=x) (x:A) (n:ℕ) :
    (2:ℕ) • halves h₂ x (n+1)=halves h₂ x n := by
  rw [two_smul]
  exact (h₂ (halves h₂ x n)).choose_spec

theorem many {A:Type} [AddCommGroup A] (h₂:∀x:A,∃z:A,z+z=x) (x:A) (n:ℕ) :
    (2:ℕ)^n • halves h₂ x n=x := by
  induction n with
  | zero => simp [halves]
  | succ n ih => rw [pow_succ,mul_smul,twice,ih]

theorem tower (h₂:∀x:D.A,∃z:D.A,z+z=x) (u:cutGroup χ→*Multiplicative B)
    (Y:B→D.A) (n:ℕ) (g:cutGroup χ) (s:B) :
    (2:ℕ) • cob D u (fun t=>halves h₂ (Y t) (n+1)) g s =
      cob D u (fun t=>halves h₂ (Y t) n) g s := by
  rw [cob,smul_sub,←map_nsmul,twice,twice]
  rfl

variable [Fintype B]

theorem total (D:System) (u:cutGroup χ→*Multiplicative B) (R:B→D.A) (g:cutGroup χ) :
    (∑s,cob D u R g s) = D.hdiff χ (∑s,R s) g.val := by
  simp only [cob,Finset.sum_sub_distrib,←map_sum,D.hdiff_apply,ite_eq_left
    (show χ g.val=1 from g.property)]
  have h : (∑s,R (s-(u g).toAdd))=∑s,R s := Equiv.sum_comp (Equiv.subRight (u g).toAdd) R
  rw [h]

theorem augmentation (hy:EqRow D u Y) (hr:∀s,(2:ℕ)^n • R s=Y s) :
    ∃f:D.hcycles χ, (∀g:cutGroup χ,f.val g.val=∑s,cob D u R g s) ∧
      D.HLevel χ (∑s,Y s) n (D.hcls χ f) := by
  have hs : (2:ℕ)^n • (∑s,R s) = ∑s,Y s := by simp only [Finset.smul_sum,hr]
  let q:= ∑s,R s
  have hp (g:cutGroup χ) : D.ρ g.val (∑s,Y s)=∑s,Y s := by
    rw [map_sum]
    simp only [hy g]
    exact Equiv.sum_comp (Equiv.addRight (u g).toAdd) Y
  have hf : D.hdiff χ q ∈ D.hcycles χ := by
    refine ⟨fun σ h=>by rw [D.hdiff_apply,ite_eq_right h],?_,?_,?_,?_⟩
    · intro σ τ hx ht
      rw [D.hdiff_apply,D.hdiff_apply,D.hdiff_apply,ite_eq_left hx,ite_eq_left ht,
        ite_eq_left (by rw [map_mul,hx,ht,one_mul]),D.mul,map_sub]
      abel
    · filter_upwards [D.stable q] with σ hh
      simp [D.hdiff_apply,hh]
    · refine mem_primaryComponent.mpr ⟨n,?_⟩
      rw [←map_nsmul,show (2:ℕ)^n • q=∑s,Y s from hs]
      funext σ
      rw [D.hdiff_apply]
      split_ifs with h
      · exact sub_eq_zero.mpr (hp ⟨σ,h⟩)
      rfl
    intro v a
    refine ⟨D.r v (D.ρ a q),fun σ h=>?_⟩
    rw [D.hdiff_apply,ite_eq_left ((System.conj_sign _ _ _).trans h),map_sub,map_sub,←D.mul,
      ←mul_assoc,mul_inv_cancel_left,D.mul,D.equiv]
  exact ⟨⟨_,hf⟩,fun g=>(total D u R g).symm,q,⟨_,hf⟩,hs,rfl,rfl⟩

section Assemble
variable {J:Type} [Fintype J]

def pile {T:Type} [AddCommGroup T] (c:J→B) (Y:J→T) (s:B) : T :=
  ∑i,if c i=s then Y i else 0

omit [Fintype B] in
theorem pile_equivariant (D:System) (u:cutGroup χ→*Multiplicative B)
    (c:J→B) (X:J→D.A)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧
       D.ρ g.val (X i)=X (τ i)) :
    EqRow D u (pile c X) := by
  intro g s
  obtain ⟨τ,hτ⟩:=h g
  unfold pile
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp τ (fun i=>if c i=s+(u g).toAdd then X i else 0))
  refine Finset.sum_congr rfl fun i _=>?_
  rw [(hτ i).1,add_left_inj]
  split_ifs
  · exact (hτ i).2
  exact map_zero _

omit [AddCommGroup B] in
theorem pile_sum {T:Type} [AddCommGroup T] (c:J→B) (Y:J→T) :
    ∑s,pile c Y s=∑i,Y i := by
  unfold pile
  rw [Finset.sum_comm]
  simp

theorem true_points {m:ℚ} (hm:m≠0) (hl:m≠1)
    (u:cutGroup χ→*Multiplicative B) (hu:IsLocallyConstant u)
    (c:J→B) (X:J→Geom m)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧
       move m g (X i)=X (τ i)) :
    let D:=ordinary m
    let R:=fun (n:ℕ) (s:B)=>halves (AstraSelmer.geometric_half hm hl) (pile c X s) n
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
    many (AstraSelmer.geometric_half hm hl) _ _
  refine ⟨fun n=>killed hy (hr n),
    fun n=>tower (D:=D) (AstraSelmer.geometric_half hm hl) u (pile c X) n,
    fun n=>locally_constant D hu (R n),
    fun n=>cross D u (R n),fun n=>at_every_place D u (R n),?_⟩
  intro n
  obtain ⟨f,hf,hf'⟩:=augmentation hy (hr n)
  have he:=congrArg (fun x:D.A=>D.HLevel χ x n (D.hcls χ f)) (pile_sum c X)
  exact ⟨f,hf,he.mp hf'⟩
end Assemble

#print axioms true_points
#print axioms cross
#print axioms locally_constant
#print axioms at_every_place
#print axioms killed
#print axioms tower
#print axioms augmentation
end DotsCurve.Center.Receiver.CM.AxisPair.Integral