import DotsMatched

/-! CP253a. Primitive reduction of the actual distinguished vector
over a valuation ring. Surjectivity at the residue field must be
tested on this reduction, not the possibly zero reduction of y. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix IsLocalRing Evaluation
open scoped Classical

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [ValuationRing R]

omit [Fintype I] in
theorem minimum (y : I → R) (T : Finset I) (h : T.Nonempty) :
    ∃ i∈T, ∀ j∈T, y i∣y j := by
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h).elim
  | @insert i T _ ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨j,hj,hj'⟩ := ih ht
      rcases ValuationRing.dvd_total (y i) (y j) with h₁ | h₁
      · refine ⟨i,Finset.mem_insert_self ..,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact dvd_refl _
        exact h₁.trans (hj' k hk)
      · refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact h₁
        exact hj' k hk
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨i,by simp,by simp⟩

structure Primitive (d : Datum I R) where
  z : I → R
  a : R
  ha : a≠0
  formula : d.y=a • z
  cycle : d.M *ᵥ z=0
  unit : ∃ i, z i=1

variable (d : Datum I R)

theorem primitive_exists : Nonempty (Primitive d) := by
  have ht : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨i,_⟩ := Function.ne_iff.mp d.hn
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := minimum d.y Finset.univ ht
  choose v hv using fun j => hi j (Finset.mem_univ _)
  have he : d.y=d.y i • v := funext hv
  have hn : d.y i≠0 := by
    intro h
    rw [h,zero_smul] at he
    exact d.hn he
  have hv₀ := d.hy
  rw [he,mulVec_smul] at hv₀
  refine ⟨⟨v,d.y i,hn,he,?_,i,?_⟩⟩
  · funext j
    exact (mul_eq_zero.mp (congrFun hv₀ j)).resolve_left hn
  · exact mul_left_cancel₀ hn ((hv i).symm.trans (mul_one _).symm)

variable {d} [DecidableEq I] (z : Primitive d)

def Primitive.bar : (Matrix.toLin' (d.M.map (residue R))).ker :=
  ⟨fun i => residue R (z.z i),by
    change (d.M.map (residue R)) *ᵥ (fun i => residue R (z.z i))=0
    funext j
    have hh := congrArg (residue R) (congrFun z.cycle j)
    simpa [mulVec,dotProduct] using hh⟩

theorem Primitive.nonzero : z.bar ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := z.unit
  have he : residue R (z.z i)=0 := congrFun (congrArg Subtype.val h) i
  rw [hi,map_one] at he
  exact one_ne_zero he

theorem Primitive.detect {F : Matrix (Fin 2) I R}
    (h : finiteEval (d.M.map (residue R)) (F.map (residue R)) z.bar ≠ 0) :
    F *ᵥ d.y≠0 := by
  intro he
  rw [z.formula,mulVec_smul] at he
  apply h
  change (F.map (residue R)) *ᵥ (fun i => residue R (z.z i))=0
  funext i
  have hi : (F *ᵥ z.z) i=0 :=
    (mul_eq_zero.mp (congrFun he i)).resolve_left z.ha
  simpa [mulVec,dotProduct] using congrArg (residue R) hi

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.primitive_exists
#print axioms DotsCurve.Switch.Cone.Primitive.detect

/-! CP253b. Detection uses the primitive reduction and any enlarged
fiber kernel. It requires injectivity only into abstract crossed
classes, not linear independence or two classes as extra inputs. -/
noncomputable section
namespace DotsCurve.Evaluation
open Module
open scoped Classical

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    {ρ : G →* M k} {ι : W →ₗ[k] G → V k}

theorem accompany (hz : ∀ x, Boundary ρ (ι x) → x=0) (hd : 1<finrank k W)
    {x : W} (hx : x≠0) : ∃ y : W, Independent ρ (ι x) (ι y) := by
  have ht : Submodule.span k {x}≠⊤ := by
    intro h
    have he := finrank_span_singleton (K:=k) hx
    rw [h,finrank_top] at he
    exact hd.ne he.symm
  obtain ⟨y,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  refine ⟨y,?_⟩
  intro a b hab h
  have he : a • x+b • y=0 := hz _ (by rw [map_add,map_smul,map_smul];exact h)
  by_cases hb : b=0
  · rw [hb,zero_smul,add_zero] at he
    exact (hab.resolve_right (not_not.mpr hb)) ((smul_eq_zero.mp he).resolve_right hx)
  apply hy.2
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b⁻¹ * (-a),?_⟩
  have h' : b • y= -(a • x) := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact he)
  rw [mul_smul,neg_smul,←h',inv_smul_smul₀ hb]

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.accompany
