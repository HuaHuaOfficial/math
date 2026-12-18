import DotsPrimaryModule

/-! The topologies used in the dyadic dual. Start with discrete
geometric coefficients and the actual Krull topology. Give cocycles
the induced compact-open topology, cohomology the quotient topology and
the localized kernel the subspace topology. Discreteness is a conclusion. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Topology
open scoped Classical Topology

theorem compact_maps_discrete (X Y : Type) [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] :
    DiscreteTopology C(X,Y) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have h : ({0} : Set C(X,Y)) =
      {f : C(X,Y) | Set.MapsTo f Set.univ ({0} : Set Y)} := by
    ext f
    constructor
    · rintro (rfl : f=0)
      exact fun _ _ => rfl
    intro hf
    exact ContinuousMap.ext (fun x => hf (Set.mem_univ x))
  rw [h]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)

theorem coinduced_discrete {X Y : Type} [t : TopologicalSpace X] [DiscreteTopology X]
    (f : X → Y) : @DiscreteTopology Y (TopologicalSpace.coinduced f t) := by
  let _ : TopologicalSpace Y := TopologicalSpace.coinduced f t
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  exact isOpen_discrete (f ⁻¹' {y})

section Galois
variable (m : ℚ)
local instance geomTop : TopologicalSpace (Geom m) := ⊥
local instance geomDiscrete : DiscreteTopology (Geom m) := discreteTopology_bot _

def cocycleMap (f : primaryZ m) : C(Γ ℚ,Geom m) :=
  ⟨f.val.val,((IsLocallyConstant.iff_eventually_eq _).mpr
    (cocycle_locally_constant f.val)).continuous⟩

theorem cocycleMap_injective : Function.Injective (cocycleMap m) :=
  fun _ _ h => Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun f : C(Γ ℚ,Geom m) => f σ) h))

@[instance_reducible] def cocycleTopology : TopologicalSpace (primaryZ m) :=
  TopologicalSpace.induced (cocycleMap m) inferInstance

theorem cocycle_discrete : @DiscreteTopology (primaryZ m) (cocycleTopology m) := by
  let _ := cocycleTopology m
  let _ := compact_maps_discrete (Γ ℚ) (Geom m)
  exact (Topology.IsEmbedding.induced (cocycleMap_injective m)).discreteTopology

@[instance_reducible] def primaryTopology : TopologicalSpace (primaryH m) :=
  TopologicalSpace.coinduced (primaryClass m) (cocycleTopology m)

theorem cohomology_discrete : @DiscreteTopology (primaryH m) (primaryTopology m) := by
  let _ := cocycleTopology m
  let _ := cocycle_discrete m
  exact coinduced_discrete (primaryClass m)

/-- All instances used in the comparison are scoped to DotsCurve. -/
scoped instance selmerTopology : TopologicalSpace (SelInf m) :=
  TopologicalSpace.induced (fun x : SelInf m => x.val) (primaryTopology m)

scoped instance selmer_discrete : DiscreteTopology (SelInf m) := by
  let _ := primaryTopology m
  let _ := cohomology_discrete m
  exact (Topology.IsEmbedding.induced
    (show Function.Injective (fun x : SelInf m => x.val) from Subtype.val_injective)).discreteTopology

scoped instance selmerModule : Module ℤ_[2] (SelInf m) := primaryModule (selmer_primary m)

scoped instance selmerAction : ContinuousSMul ℤ_[2] (SelInf m) :=
  continuous_primary (selmer_primary m)

end Galois

theorem lattice_eq : (PadicInt.subring 2).toAddSubgroup=lattice.toAddSubgroup :=
  AddSubgroup.ext (fun x => (mem_lattice x).symm)

def dyadicModuleEquiv : Dyadic ≃+ DyadicModule :=
  QuotientAddGroup.quotientAddEquivOfEq lattice_eq

theorem dyadicModuleEquiv_mk (x : ℚ_[2]) :
    dyadicModuleEquiv (dyadicClass x)=lattice.mkQ x := rfl

theorem module_primary : TwoPrimary DyadicModule := by
  intro x
  obtain ⟨y,rfl⟩ := dyadicModuleEquiv.surjective x
  obtain ⟨n,hn⟩ := dyadic_primary y
  exact ⟨n,by rw [←map_nsmul,hn,map_zero]⟩

scoped instance dyadicModuleDiscrete : DiscreteTopology DyadicModule := by
  apply QuotientAddGroup.discreteTopology (N:=lattice.toAddSubgroup)
  have h : (lattice.toAddSubgroup : Set ℚ_[2])=Metric.closedBall 0 1 := by
    ext x
    change x∈lattice ↔ _
    rw [mem_lattice,Metric.mem_closedBall,dist_zero_right]
  rw [h]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

scoped instance dyadicModuleAction : ContinuousSMul ℤ_[2] DyadicModule :=
  continuous_primary module_primary

end DotsCurve
#print axioms DotsCurve.cocycle_discrete
#print axioms DotsCurve.cohomology_discrete
#print axioms DotsCurve.selmer_discrete
#print axioms DotsCurve.selmerAction
#print axioms DotsCurve.dyadicModuleEquiv_mk
#print axioms DotsCurve.dyadicModuleDiscrete
#print axioms DotsCurve.dyadicModuleAction
