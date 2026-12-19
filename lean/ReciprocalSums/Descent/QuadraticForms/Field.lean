import ReciprocalSums.Descent.QuadraticForms.Branch
import ReciprocalSums.Descent.QuadraticForms.Approx
import ReciprocalSums.Diophantine.CutField

/-! Fields in the relative cocycle descent are not required to be
normal over ℚ. They are the actual fixed fields of open subgroups,
and each step is a quadratic extension over its immediate parent. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer IntermediateField NumberField Module Fibre
open scoped Classical

variable {H:Subgroup G} {q:G→Scalar} {s:G}

theorem fixed_degree (ho:IsOpen (H:Set G)) :
    finrank ℚ (fixedField H)=H.index:=by
  have : FiniteDimensional ℚ (fixedField H):=fixed_finite ho
  rw [IntermediateField.finrank_eq_fixingSubgroup_index (Ω ℚ),
    show (fixedField H).fixingSubgroup=H from
      InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen ho⟩]

theorem cut_degree (ho:IsOpen (H:Set G)) (hq:IsBit H q) (hs:s∈H) (he:q s=1) :
    finrank ℚ (fixedField (cut hq))=2*finrank ℚ (fixedField H):=by
  have hm:(cut hq).relIndex H=2:=by
    apply Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    refine ⟨s,hs,fun h=>zero_ne_one (h.2.symm.trans he),?_⟩
    intro t ht
    rcases bit_dichotomy (q t) with h|h
    · exact Or.inr ⟨ht,h⟩
    exact Or.inl ⟨H.mul_mem ht hs,by rw [hq.2 _ ht _ hs,h,he];rfl⟩
  rw [fixed_degree (cut_open ho hq),fixed_degree ho,←hm,Subgroup.relIndex_mul_index (subcut hq)]

theorem no_real {K:Type} [Field K] [NumberField K] {d:ℚ}
    (hd:d<0) {r:K} (hr:r^2=algebraMap ℚ K d) : IsTotallyComplex K:=by
  constructor
  intro w
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hw
  let f:=InfinitePlace.embedding_of_isReal hw
  have hx:(f r)^2=(d:ℝ):=by rw [←map_pow,hr];simp
  exact (show (d:ℝ)<0 by exact_mod_cast hd).not_ge (hx ▸ sq_nonneg (f r))

theorem start {d:ℚ} {χ:Quad ℚ} [NumberField (Center.cutField χ)]
    (hd:d<0) (hχ:Cuts d χ) :
    IsTotallyComplex (Center.cutField χ) ∧ DefectZero (Center.cutField χ):=by
  have hn:∃s:G,χ s≠1:=by
    by_contra! h
    have he:χ=1:=ContinuousMonoidHom.ext h
    have hh:IsSquare d:=by simpa only [div_one] using (hχ.eq_iff cuts_one).mp he
    obtain ⟨b,hb⟩:=hh
    exact hd.not_ge (hb.symm ▸ mul_self_nonneg b)
  obtain ⟨s,hs⟩:=hn
  have : Algebra.IsQuadraticExtension ℚ (Center.cutField χ):=
    { toFree:=inferInstance, finrank_eq_two':=Center.degree_two χ hs }
  obtain ⟨r,_,hr,ha⟩:=hχ
  have hm:r∈Center.cutField χ:=(mem_fixedField_iff _ _).mpr fun g hg=>by
    rw [ha,show χ g=1 from hg,sign_one,one_mul]
  have he:(⟨r,hm⟩:Center.cutField χ)^2=algebraMap ℚ (Center.cutField χ) d:=
    Subtype.ext hr
  exact ⟨no_real hd he,imaginary hd he⟩

theorem advance (ho:IsOpen (H:Set G)) (hq:IsBit H q) (hs:s∈H) (he:q s=1)
    [NumberField (fixedField H)] [NumberField (fixedField (cut hq))]
    [IsTotallyComplex (fixedField H)] (h:DefectZero (fixedField H)) :
    IsTotallyComplex (fixedField (cut hq)) ∧ DefectZero (fixedField (cut hq)):=by
  let K:=fixedField H
  let L:=fixedField (cut hq)
  have hl:K≤L:=fun z hz=>(mem_fixedField_iff _ z).mpr
    (fun g hg=>(mem_fixedField_iff _ z).mp hz g (subcut hq hg))
  let f:=IntermediateField.inclusion hl
  letI : Algebra K L:=f.toAlgebra
  have : IsScalarTower ℚ K L:=IsScalarTower.of_algebraMap_eq fun a=>(f.commutes a).symm
  have hfree:Module.Free K L:=Module.Free.of_divisionRing (K:=K) (V:=L)
  have hqf:finrank K L=2:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0<finrank ℚ K from finrank_pos)
    rw [finrank_mul_finrank, mul_comm]
    exact cut_degree ho hq hs he
  have : Algebra.IsQuadraticExtension K L:={toFree:=hfree,finrank_eq_two':=hqf}
  obtain ⟨x,hx⟩:=char_eigen ho (q:=q) hq
  have hx':x∈L:=(mem_fixedField_iff _ _).mpr fun g hg=>by
    rw [hx.2 _ hg.1,hg.2];simp [sgnB]
  have hr:(⟨x,hx'⟩:L)^2=algebraMap K L (entry hx):=Subtype.ext rfl
  exact ⟨isTotallyComplex_of_algebra K L,tower (entry_nonsquare hx hs he) hr h⟩

end ReciprocalSums.EllipticCurves.Tower.Binary
