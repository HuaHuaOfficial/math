import DotsTensorKummer
import DotsArithmetic

/-! The full exact sequence at 2 on the actual groups used here.
No comparison map, local-global principle or finite Sha is postulated. -/
noncomputable section
namespace DotsCurve
open AddCommGroup AstraSelmer DotsCover
open scoped Classical
variable {m : ℚ}

/-- The two-primary subgroup of the actual kernel of all local restrictions. -/
abbrev ShaPrimary (m : ℚ) := primaryComponent (Sha m) 2

theorem sha_primary (m : ℚ) : TwoPrimary (ShaPrimary m) := by
  intro x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp x.property
  exact ⟨n,Subtype.ext hn⟩

def toShaPrimary (m : ℚ) : SelInf m →+ ShaPrimary m where
  toFun x :=
    ⟨⟨forgetPrimary m x.val,x.property⟩,by
      obtain ⟨n,hn⟩ := primary_member x.val
      apply mem_primaryComponent.mpr
      refine ⟨n,Subtype.ext ?_⟩
      change (2:ℕ)^n • forgetPrimary m x.val=0
      rw [←map_nsmul,hn,map_zero]⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero (forgetPrimary m)))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add (forgetPrimary m) _ _))

theorem toShaPrimary_val (x : SelInf m) :
    (toShaPrimary m x).val.val=forgetPrimary m x.val := rfl

theorem toShaPrimary_zero (x : SelInf m) :
    toShaPrimary m x=0 ↔ forgetPrimary m x.val=0 := by
  rw [Subtype.ext_iff,Subtype.ext_iff]
  rfl

/-- Lift a class annihilated by 2ⁿ, keeping the same class in H¹(E)
by changing its representative by the boundary of a 2ⁿ-division point. -/
theorem forget_lift (hm : m≠0) (hl : m≠1) {x : HOne m} {n : ℕ}
    (hx : (2:ℕ)^n • x=0) : ∃ y, forgetPrimary m y=x := by
  obtain ⟨f,rfl⟩ := cl_surjective x
  rw [←map_nsmul,cl_zero_iff] at hx
  obtain ⟨P,hP⟩ := hx
  have he : boundary m P=(2:ℕ)^n • f := Subtype.ext (funext hP)
  obtain ⟨R,hR⟩ := geometric_div hm hl n P
  have hz : f-boundary m R ∈ primaryZ m := by
    refine mem_primaryComponent.mpr ⟨n,?_⟩
    rw [smul_sub,←map_nsmul,hR,he,sub_self]
  refine ⟨primaryClass m ⟨_,hz⟩,?_⟩
  change cl m (f-boundary m R)=cl m f
  rw [map_sub,cl_boundary,sub_zero]

theorem toShaPrimary_surjective (hm : m≠0) (hl : m≠1) :
    Function.Surjective (toShaPrimary m) := by
  intro x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp x.property
  have hx : (2:ℕ)^n • x.val.val=0 := congrArg Subtype.val hn
  obtain ⟨y,hy⟩ := forget_lift hm hl hx
  have hs : y ∈ SelInf m := by
    change forgetPrimary m y ∈ Sha m
    rw [hy]
    exact x.val.property
  exact ⟨⟨y,hs⟩,Subtype.ext (Subtype.ext hy)⟩

section Exact
variable [AddGroup.FG (Points m)] (hm : m≠0) (hl : m≠1)

def inSelmer : FreeTensor (Points m) →+ SelInf m :=
  (tensorKummer hm hl).codRestrict (SelInf m) (by
    intro t
    change forgetPrimary m (tensorKummer hm hl t) ∈ Sha m
    rw [(tensorKummer_graph hm hl t).forget]
    exact (Sha m).zero_mem)

theorem inSelmer_injective : Function.Injective (inSelmer hm hl) :=
  fun _ _ h => tensorKummer_injective hm hl (congrArg Subtype.val h)

theorem inSelmer_exact : Function.Exact (inSelmer hm hl) (toShaPrimary m) := by
  intro x
  rw [toShaPrimary_zero,tensorKummer_exact hm hl x.val]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
  exact fun ⟨t,h⟩ => ⟨t,congrArg Subtype.val h⟩

theorem actual_exact :
    Function.Injective (inSelmer hm hl) ∧
    Function.Exact (inSelmer hm hl) (toShaPrimary m) ∧
    Function.Surjective (toShaPrimary m) :=
  ⟨inSelmer_injective hm hl,inSelmer_exact hm hl,toShaPrimary_surjective hm hl⟩

end Exact

theorem sample_exact {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    ∃ i : FreeTensor (Points m) →+ SelInf m, Function.Injective i ∧
      Function.Exact i (toShaPrimary m) ∧ Function.Surjective (toShaPrimary m) := by
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-⟩ := s.gates
  exact ⟨_,actual_exact hp.ne' hq.ne⟩

end DotsCurve
#print axioms DotsCurve.forget_lift
#print axioms DotsCurve.toShaPrimary_surjective
#print axioms DotsCurve.inSelmer_injective
#print axioms DotsCurve.inSelmer_exact
#print axioms DotsCurve.actual_exact
#print axioms DotsCurve.sample_exact
