import DotsObstruction

/-! Every actual Selmer representative has zero local Bockstein.
The coefficient comparison is through the original embeddings of
algebraic closures, not a changed local geometric curve. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Filter
open scoped Classical Topology
variable {m : ℚ} (hm : m≠0) (hl : m≠1)

theorem geom_map_inj (v : Site) : Function.Injective (mapGeom (placeMap v) m) :=
  onPoints_injective (closureMap (placeMap v)) (over_base (placeMap v) m)

include hm hl in
theorem lift_geom_two (v : Site) (P : Geom (placeMap v m)) (hP : P+P=0) :
    ∃ T : GeomTwo m, mapGeom (placeMap v) m T.val=P := by
  have ha := place_ne_zero v hm
  have hb := place_ne_one v hl
  obtain ⟨a,b,e⟩ := torsion_surjective (emb_zero ha) (emb_one hb) P hP
  refine ⟨⟨geomTor hm hl a b,?_⟩,(mapGeom_torsion (placeMap v) hm hl ha hb a b).trans e⟩
  change (2:ℕ) • geomTor hm hl a b=0
  rw [two_smul]
  exact geomTor_double hm hl a b

theorem obstruction_local (f : ZOne m) (v : Site)
    (hv : resH (placeMap v) m (cl m f)=0) :
    CentralSplit (fun σ τ => bockstein2 hm hl f (resGal (placeMap v) σ)
      (resGal (placeMap v) τ)) := by
  rw [resH_cl] at hv
  obtain ⟨P,hP⟩ := (cl_zero_iff _).mp hv
  obtain ⟨R,hR⟩ := geometric_half (place_ne_zero v hm) (place_ne_one v hl) P
  let j := resGal (placeMap v)
  let M := mapGeom (placeMap v) m
  let L := fun σ => M (halfRep hm hl f (j σ))
  let D := boundary (placeMap v m) R
  have hd (σ) : L σ+L σ=D.val σ+D.val σ := by
    unfold L D M j
    rw [←map_add,halfRep_add,boundary_apply,sub_add_sub_comm,←act_add,hR,hP,resZ_apply]
  have hh (σ) : ∃ T : GeomTwo m, M T.val=L σ-D.val σ := by
    apply lift_geom_two hm hl
    rw [sub_add_sub_comm,hd,sub_self]
  choose b hb using hh
  refine ⟨b,?_,?_⟩
  · intro σ
    have hj : Tendsto j (𝓝 σ) (𝓝 (j σ)) := j.continuous.continuousAt
    filter_upwards [hj.eventually (halfRep_lc hm hl f (j σ)),
      cocycle_locally_constant D σ] with τ hτ hτ'
    apply Subtype.ext
    apply geom_map_inj v
    change M _=M _
    rw [hb,hb,hτ']
    unfold L
    rw [hτ]
  intro σ τ
  apply Subtype.ext
  apply geom_map_inj v
  change M (halfRep hm hl f (j σ)+act m (j σ) (halfRep hm hl f (j τ))-
    halfRep hm hl f (j σ*j τ))=M ((b σ).val+(b τ).val-(b (σ*τ)).val)
  have he : M (act m (j σ) (halfRep hm hl f (j τ)))=act (placeMap v m) σ (L τ) :=
    mapGeom_act (placeMap v) σ _
  have ht : act (placeMap v m) σ (L τ-D.val τ)=L τ-D.val τ := by
    rw [←hb]
    exact (mapGeom_act (placeMap v) σ (b τ).val).symm.trans
      (congrArg M (geom_two_fixed hm hl (b τ) (j σ)))
  rw [act_sub] at ht
  rw [map_sub,map_add,he,←map_mul,map_sub M ((b σ).val+(b τ).val),map_add,hb,hb,hb]
  change L σ+act (placeMap v m) σ (L τ)-L (σ*τ)=_
  rw [cocycle,sub_eq_iff_eq_add.mp ht]
  abel

end DotsCurve
#print axioms DotsCurve.lift_geom_two
#print axioms DotsCurve.obstruction_local
