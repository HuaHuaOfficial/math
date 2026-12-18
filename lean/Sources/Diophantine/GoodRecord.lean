import DotsGoodBranch
import Mathlib.GroupTheory.Schreier
import Mathlib.NumberTheory.ModularForms.NormTrace

/-! Red76. The genuine Hecke primitives have periods in the *same*
lattice, and are bounded at every cusp. For arbitrary sums a finite
set of integer records thus suffices to detect the constants.
This is a statement on the full upper half-plane, not a finite test
of infinitely many Fourier coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsMod.Projector
open UpperHalfPlane Filter ModularForm SlashInvariantForm SlashInvariantFormClass
  CongruenceSubgroup DotsCurve.TateImage Cusp OnePoint
open scoped MatrixGroups Topology Manifold Classical

variable {M p : ℕ} [Fact p.Prime] {L : PeriodPair} {F H : ℍ → ℂ}

def mild : AddSubgroup (ℍ → ℂ) where
  carrier := { f | MDiff f ∧ ∀ γ : SL(2,ℤ),
    BoundedAtFilter atImInfty (fun z : ℍ => f (γ • z)) }
  zero_mem' := ⟨mdifferentiable_const,fun _ => const_boundedAtFilter _ _⟩
  add_mem' hx hy := ⟨hx.1.add hy.1,fun γ => (hx.2 γ).add (hy.2 γ)⟩
  neg_mem' hx := ⟨hx.1.neg,fun γ => Asymptotics.IsBigO.neg_left (hx.2 γ)⟩

def lifted (M : ℕ) (L : PeriodPair) : AddSubgroup (ℍ → ℂ) where
  carrier := { f | f ∈ mild ∧ Periods M L f }
  zero_mem' := ⟨mild.zero_mem,fun _ _ _ => by simp⟩
  add_mem' hx hy := ⟨mild.add_mem hx.1 hy.1,fun γ hg z => by
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact L.lattice.add_mem (hx.2 γ hg z) (hy.2 γ hg z)⟩
  neg_mem' hx := ⟨mild.neg_mem hx.1,fun γ hg z => by
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,←neg_sub]
    exact L.lattice.neg_mem (hx.2 γ hg z)⟩

lemma node_affine (p : ℕ) [Fact p.Prime] (i : Option (Fin p)) :
    ∃ (a b : ℝ) (h : 0<a), node p i = move a b h := by
  have hp := (Fact.out : p.Prime).pos
  cases i with
  | none =>
    refine ⟨p,0,by positivity,?_⟩
    funext z
    apply UpperHalfPlane.ext
    change (p:ℂ)*(z:ℂ) = ((p:ℝ):ℂ)*z+((0:ℝ):ℂ)
    simp
  | some i =>
    refine ⟨(p:ℝ)⁻¹,(i.val:ℝ)/p,by positivity,?_⟩
    funext z
    apply UpperHalfPlane.ext
    change ((z:ℂ)+i.val)/p = (((p:ℝ)⁻¹:ℝ):ℂ)*z+(((i.val:ℝ)/p:ℝ):ℂ)
    push_cast
    ring

lemma mild_node (hf : F ∈ mild) (i : Option (Fin p)) :
    (fun z => F (node p i z)) ∈ mild := by
  constructor
  · obtain ⟨a,b,ha,h⟩ := node_affine p i
    rw [h]
    intro z
    have h₁ : AnalyticAt ℂ (F ∘ ofComplex) (((a:ℂ)*(z:ℂ))+b) :=
      a_of_diff hf.1 (move a b ha z)
    have h₂ := h₁.comp (f:=fun w : ℂ => (a:ℂ)*w+b) (x:=(z:ℂ)) (by fun_prop)
    refine UpperHalfPlane.mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ?_)
    apply h₂.congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hm : ((a:ℂ)*w+b).im>0 := by
      simpa [Complex.im_ofReal_mul] using mul_pos ha (show 0<w.im from hw)
    simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos hm,move]
  intro γ
  obtain ⟨π,κ,hk,_⟩ := Branch.permute γ p
  obtain ⟨a,b,ha,h⟩ := node_affine p (π i)
  simp only [hk,h]
  exact Asymptotics.IsBigO.comp_tendsto (hf.2 (κ i)) (move_top (b:=b) ha)

theorem branch_lift (m : ℚ) (hp : ¬p∣M) (hf : F ∈ lifted M L) :
    defect m p F ∈ lifted M L := by
  constructor
  · let S : ℍ → ℂ := ∑ i, fun z => F (node p i z)
    have hs : S ∈ mild := mild.sum_mem (fun i _ => mild_node hf.1 i)
    have he : defect m p F = S - pointTrace m p • F := by
      ext z : 1
      simp only [defect,S,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
    rw [he]
    exact mild.sub_mem hs (mild.zsmul_mem hf.1 _)
  intro γ hg z
  obtain ⟨π,κ,hk,hℓ⟩ := Branch.permute γ p
  have hl (i : Option (Fin p)) := hf.2 (κ i) (hℓ M hp hg i) (node p (π i) z)
  have hs := L.lattice.sum_mem (t:=Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_sub_distrib,Equiv.sum_comp π (fun j => F (node p j z))] at hs
  have ht := L.lattice.smul_mem (pointTrace m p) (hf.2 γ hg z)
  rw [smul_sub] at ht
  rw [defect,defect,sub_sub_sub_comm]
  simp only [hk]
  exact L.lattice.sub_mem hs ht

private def stabilizer (F : ℍ → ℂ) : Subgroup SL(2,ℤ) where
  carrier := { γ | ∀ z, F (γ • z)=F z }
  one_mem' := fun _ => by rw [one_smul]
  mul_mem' {g h} hg hh := fun z => by rw [mul_smul,hg,hh]
  inv_mem' {g} hg := fun z => by
    have h := hg (g⁻¹ • z)
    rw [smul_inv_smul] at h
    exact h.symm

private theorem const_of_fixed [NeZero M] (hf : F ∈ mild)
    (hs : Gamma0 M ≤ stabilizer F) :
    ∃ c : ℂ, F = Function.const ℍ c := by
  let f : ModularForm (Gamma0 M) 0 :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨γ,hγ,rfl⟩
        funext z
        change (F ∣[(0:ℤ)] γ) z=F z
        rw [SL_slash_apply,hs hγ z,neg_zero,zpow_zero,mul_one]
      holo' := hf.1
      bdd_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [show (F ∣[(0:ℤ)] γ) = (fun z : ℍ => F (γ • z)) by
          funext z;rw [SL_slash_apply,neg_zero,zpow_zero,mul_one]]
        exact hf.2 γ }
  exact ModularForm.eq_const_of_weight_zero f

private def entry (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 M) : lifted M L →+ ℤ × ℤ :=
  L.latticeEquivProd.toAddMonoidHom.comp
    { toFun := fun f => ⟨f.val (γ • Cusp.base) - f.val Cusp.base,
        f.property.2 γ (mem_level.mp h) Cusp.base⟩
      map_zero' := Subtype.ext (sub_zero _)
      map_add' := fun _ _ => Subtype.ext (add_sub_add_comm ..) }

open ModularGroup in
theorem recorder (M : ℕ) [NeZero M] (L : PeriodPair) :
    ∃ (S : Finset SL(2,ℤ)) (r : lifted M L →+ (S → ℤ × ℤ)),
      ∀ f, r f=0 → ∃ c : ℂ, f.val=Function.const ℍ c := by
  letI : Group.FG SL(2,ℤ) := Group.fg_iff.mpr
    ⟨{ModularGroup.S,ModularGroup.T}, SpecialLinearGroup.SL2Z_generators,
      (Set.finite_singleton ModularGroup.T).insert ModularGroup.S⟩
  have hg : (Gamma0 M).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  obtain ⟨s,hs,hf⟩ := (Gamma0 M).fg_iff.mp hg
  have hm {γ} (h : γ ∈ hf.toFinset) : γ ∈ Gamma0 M :=
    hs ▸ Subgroup.subset_closure (hf.mem_toFinset.mp h)
  let r : lifted M L →+ (hf.toFinset → ℤ × ℤ) :=
    { toFun := fun f i => entry i.val (hm i.property) f
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  refine ⟨hf.toFinset,r,fun f h => const_of_fixed (M:=M) f.property.1 ?_⟩
  rw [←hs,Subgroup.closure_le]
  intro γ hγ
  let i : hf.toFinset := ⟨γ,hf.mem_toFinset.mpr hγ⟩
  have hz : entry γ (hm i.property) f = 0 := congrFun h i
  have hc : f.val (γ • Cusp.base) - f.val Cusp.base = 0 := by
    let d : L.lattice := ⟨_,f.property.2 γ (mem_level.mp (hm i.property)) Cusp.base⟩
    have : L.latticeEquivProd d = 0 := hz
    exact congrArg Subtype.val ((map_eq_zero_iff _ L.latticeEquivProd.injective).mp this)
  obtain ⟨a,ha⟩ := fixed_difference f.property.1.1.continuous f.property.2 γ
    (mem_level.mp (hm i.property))
  rw [ha,add_sub_cancel_left] at hc
  intro z
  rw [ha,hc,add_zero]

end DotsMod.Projector
#print axioms DotsMod.Projector.branch_lift
#print axioms DotsMod.Projector.recorder