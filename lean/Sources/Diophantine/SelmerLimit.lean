import DotsSelmerStage

/-! Direct limit over the positive powers 2,4,8,... of the genuine
finite-level Selmer groups with their actual coefficient inclusions.
The transition maps are not assumed injective. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ}

abbrev positiveStage (m : ℚ) (i : ℕ) := SelStage m (i+1)
def positiveStep (m : ℚ) (i j : ℕ) (h : i≤j) : positiveStage m i →+ positiveStage m j :=
  raiseSelmer m (i+1) (j+1) (Nat.succ_le_succ h)

instance positive_system (m : ℚ) : DirectedSystem (positiveStage m)
    (fun i j h => positiveStep m i j h) where
  map_self := fun _ x => (stage_system m).map_self x
  map_map := fun _ _ _ h g x => (stage_system m).map_map (Nat.succ_le_succ h) (Nat.succ_le_succ g) x

abbrev SelDirect (m : ℚ) := AddCommGroup.DirectLimit (positiveStage m) (positiveStep m)
def fromStage (m : ℚ) (i : ℕ) : positiveStage m i →+ SelDirect m :=
  AddCommGroup.DirectLimit.of _ _ i

def directMap (m : ℚ) : SelDirect m →+ SelInf m :=
  AddCommGroup.DirectLimit.lift (positiveStage m) (positiveStep m) _
    (fun i => atSelmer m (i+1))
    (fun _ _ h x => atSelmer_compatible (Nat.succ_le_succ h) x)

theorem directMap_stage (i : ℕ) (x : positiveStage m i) :
    directMap m (fromStage m i x)=atSelmer m (i+1) x :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem directMap_inj : Function.Injective (directMap m) := by
  rw [injective_iff_map_eq_zero]
  intro z
  refine AddCommGroup.DirectLimit.induction_on z ?_
  intro i x hx
  change directMap m (fromStage m i x)=0 at hx
  rw [directMap_stage] at hx
  obtain ⟨j,hj,he⟩ := atSelmer_eventual_zero x hx
  cases j with
  | zero => omega
  | succ j =>
    have h := Nat.le_of_succ_le_succ hj
    have hh : positiveStep m i j h x=0 := he
    rw [←AddCommGroup.DirectLimit.of_f h x,hh,map_zero]

theorem directMap_surj : Function.Surjective (directMap m) := by
  intro x
  obtain ⟨f,hf⟩ := primaryClass_surjective x.val
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property
  let z : finiteZ m (n+1) := ⟨f.val,killed_later (Nat.le_succ n) hn⟩
  have he : intoPrimary m (n+1) (finiteClass m (n+1) z)=x.val := hf
  have hx : finiteClass m (n+1) z∈finiteSelmer m (n+1) := by
    change forgetPrimary m (intoPrimary m (n+1) (finiteClass m (n+1) z))∈Sha m
    rw [he]
    exact x.property
  exact ⟨fromStage m n ⟨_,hx⟩,(directMap_stage n _).trans (Subtype.ext he)⟩

def actualDirectLimit (m : ℚ) : SelDirect m ≃+ SelInf m :=
  AddEquiv.ofBijective (directMap m) ⟨directMap_inj,directMap_surj⟩

theorem stage_formula (i : ℕ) (x : positiveStage m i) :
    actualDirectLimit m (fromStage m i x)=atSelmer m (i+1) x := directMap_stage i x

end DotsCurve
#print axioms DotsCurve.positive_system
#print axioms DotsCurve.directMap_inj
#print axioms DotsCurve.directMap_surj
#print axioms DotsCurve.actualDirectLimit
#print axioms DotsCurve.stage_formula
