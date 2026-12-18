import DotsKummerLevel

/-! The Kummer injection of the actual Mordell–Weil tensor product.
Its target is the cohomology of the 2-power torsion points, and its
image is the full kernel of the forgetful map to H¹ of all points. -/
noncomputable section
namespace DotsCurve
open AddCommGroup AstraSelmer
open scoped Classical
variable {m : ℚ} {t u : FreeTensor (Points m)} {x y : primaryH m}

def TensorGraph (t : FreeTensor (Points m)) (x : primaryH m) : Prop :=
  ∃ n P, fraction n P=t ∧ LevelGraph n P x

theorem TensorGraph.sub (h : TensorGraph t x) (g : TensorGraph u y) :
    TensorGraph (t-u) (x-y) := by
  obtain ⟨n,P,rfl,hp⟩ := h
  obtain ⟨k,Q,rfl,hq⟩ := g
  refine ⟨n+k,(2:ℕ)^k • P-(2:ℕ)^n • Q,?_,?_⟩
  · rw [fraction_sub,fraction_shift,add_comm n k,fraction_shift]
  exact (hp.shift k).sub (by rw [add_comm n k];exact hq.shift n)

theorem TensorGraph.forget (h : TensorGraph t x) : forgetPrimary m x=0 := by
  obtain ⟨_,_,_,g⟩ := h
  exact g.forget

theorem graph_exists (hm : m≠0) (hl : m≠1) (t : FreeTensor (Points m)) :
    ∃ x, TensorGraph t x := by
  obtain ⟨n,P,rfl⟩ := fraction_repr t
  obtain ⟨x,hx⟩ := level_exists hm hl n P
  exact ⟨x,n,P,rfl,hx⟩

theorem graph_image (x : primaryH m) :
    forgetPrimary m x=0 ↔ ∃ t, TensorGraph t x := by
  constructor
  · obtain ⟨f,rfl⟩ := primaryClass_surjective x
    rw [forget_class,cl_zero_iff]
    rintro ⟨R,hR⟩
    have hf : f.val=boundary m R := Subtype.ext (funext fun σ => (hR σ).symm)
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property
    rw [hf,←map_nsmul] at hn
    obtain ⟨P,hP⟩ := rational_of_boundary hn
    exact ⟨_,n,P,rfl,R,f,hP.symm,hf,rfl⟩
  exact fun ⟨_,h⟩ => h.forget

variable [AddGroup.FG (Points m)]

theorem TensorGraph.zero_iff (h : TensorGraph t x) : x=0 ↔ t=0 := by
  obtain ⟨_,_,rfl,g⟩ := h
  exact g.zero_iff

theorem TensorGraph.equal (h : TensorGraph t x) (g : TensorGraph u y) :
    x=y ↔ t=u := by
  rw [←sub_eq_zero,←sub_eq_zero (a:=t)]
  exact (h.sub g).zero_iff

variable (hm : m≠0) (hl : m≠1)

def tensorKummer : FreeTensor (Points m) →+ primaryH m :=
  let f := fun t => (graph_exists hm hl t).choose
  let hf : ∀ t, TensorGraph t (f t) := fun t => (graph_exists hm hl t).choose_spec
  { toFun := f
    map_zero' := ((hf 0).zero_iff).mpr rfl
    map_add' := fun a b =>
      sub_eq_iff_eq_add.mp (((hf (a+b)).sub (hf b)).equal (hf a) |>.mpr (add_sub_cancel_right a b)) }

theorem tensorKummer_graph (t : FreeTensor (Points m)) :
    TensorGraph t (tensorKummer hm hl t) := (graph_exists hm hl t).choose_spec

theorem tensorKummer_at_fraction {n : ℕ} {P : Points m} {x : primaryH m}
    (h : LevelGraph n P x) : tensorKummer hm hl (fraction n P)=x :=
  ((tensorKummer_graph hm hl _).equal ⟨n,P,rfl,h⟩).mpr rfl

theorem tensorKummer_injective : Function.Injective (tensorKummer hm hl) :=
  fun _ _ => ((tensorKummer_graph hm hl _).equal (tensorKummer_graph hm hl _)).mp

theorem tensorKummer_exact :
    Function.Exact (tensorKummer hm hl) (forgetPrimary m) := by
  intro x
  rw [graph_image]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,((tensorKummer_graph hm hl _).equal h).mpr rfl⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,tensorKummer_graph hm hl t⟩

end DotsCurve
#print axioms DotsCurve.graph_image
#print axioms DotsCurve.tensorKummer_at_fraction
#print axioms DotsCurve.tensorKummer_injective
#print axioms DotsCurve.tensorKummer_exact
