import DotsPatchPlaces
import DotsAffinePatch

/-! The intersection in the finite linear test is the image of the
actual first Selmer group. A correction in the sum of the two spaces
is applied to the same global cocycle, at every place. -/
noncomputable section
namespace DotsCurve
open AstraSelmer
open scoped Classical
variable {m : ℚ} (hm : m≠0) (hl : m≠1)
variable {n : ℕ}

def firstTrace : SelStage m 1 →+ QPair ℚ :=
  (MonoidHom.toAdditive (SelmerSub hm hl).subtype).comp
    (AddEquiv.ofBijective (firstFromChars hm hl)
      (firstFromChars_bijective hm hl)).symm.toAddMonoidHom

def traceOn (S : Finset Site) : SelStage m 1 →+ PatchSpace S :=
  (onSites S).comp (firstTrace hm hl)

theorem trace_range (S : Finset Site) (d : PatchSpace S) :
    d∈globalSpace hm hl S ⊓ localSpace hm hl S →
      ∃ z, traceOn hm hl S z=d := by
  rintro ⟨hA,hB⟩
  obtain ⟨w,hw,rfl⟩ := (mem_globalSpace hm hl S d).mp hA
  have hu : kummerToH hm hl w∈Sha m := by
    apply (all_places _).mpr
    intro v
    rw [←localTwo_res]
    by_cases hv : v∈S
    · exact (mem_localSpace hm hl S _).mp hB ⟨v,hv⟩
    exact (outsideSites_iff hm hl S w).mp hw v hv
  have hs : w.toMul∈SelmerSub hm hl := (in_selmer_iff hm hl _).mpr
    ⟨hu,kummerToH_two hm hl _⟩
  let g := AddEquiv.ofBijective (firstFromChars hm hl)
      (firstFromChars_bijective hm hl)
  let a : Additive (SelmerSub hm hl) := Additive.ofMul ⟨_,hs⟩
  refine ⟨g a,congrArg (onSites S) ?_⟩
  exact congrArg (MonoidHom.toAdditive (SelmerSub hm hl).subtype) (g.symm_apply_apply a)

def RawLift (x : SelStage m n) (g : finiteZ m (n+1)) : Prop :=
  finiteClass m n (lowerZ m n 1 g)=x.val

def Supported (S : Finset Site) (g : ZOne m) : Prop :=
  ∀ v : Site, v∉S → resH (placeMap v) m (cl m g)=0

def PatchData (S : Finset Site) (g : ZOne m) (d : PatchSpace S) : Prop :=
  ∀ v : S, localTwo hm hl v.val (d v)=resH (placeMap v.val) m (cl m g)

theorem local_error_exists {x : SelStage m n} {g : finiteZ m (n+1)}
    (hg : RawLift x g) (S : Finset Site) : ∃ d, PatchData hm hl S g.val d := by
  have hs : (2:ℕ) • cl m g.val ∈ Sha m := by
    have he : forgetPrimary m (intoPrimary m n (finiteClass m n (lowerZ m n 1 g))) ∈ Sha m :=
      by rw [hg];exact x.property
    rw [←map_nsmul,←pow_one (2:ℕ)]
    exact he
  have hv (v : S) : ∃ d, localTwo hm hl v.val d=resH (placeMap v.val) m (cl m g.val) := by
    have hh := (all_places _).mp hs v.val
    rw [map_nsmul,two_smul] at hh
    obtain ⟨z,hz⟩ := recover_two_class (place_ne_zero v.val hm) (place_ne_one v.val hl) _ hh
    exact ⟨Additive.ofMul z,hz⟩
  choose d hd using hv
  exact ⟨d,hd⟩

theorem correct_raw {x : SelStage m n} {g : finiteZ m (n+1)}
    (hg : RawLift x g) (S : Finset Site) (hs : Supported S g.val)
    {d : PatchSpace S} (hd : PatchData hm hl S g.val d)
    (hp : d∈globalSpace hm hl S ⊔ localSpace hm hl S) :
    x∈(lowerSel m n 1).range := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨w,hw,rfl⟩ := (mem_globalSpace hm hl S a).mp ha
  have hloc (v : Site) :
      resH (placeMap v) m (cl m g.val)=resH (placeMap v) m (kummerToH hm hl w) := by
    rw [←localTwo_res]
    by_cases hv : v∈S
    · let u : S := ⟨v,hv⟩
      have hu := hd u
      rw [Pi.add_apply,map_add,(mem_localSpace hm hl S b).mp hb u,add_zero] at hu
      exact hu.symm
    exact (hs v hv).trans ((outsideSites_iff hm hl S _).mp hw v hv).symm
  let f := signZ hm hl w.toMul
  have h2 : (2:ℕ)^1 • f=0 := by rw [pow_one,two_smul];exact signZ_two hm hl w.toMul
  let u : finiteZ m (n+1) := ⟨f,killed_later (Nat.succ_le_succ (Nat.zero_le n)) h2⟩
  have hzero : lowerZ m n 1 u=0 := Subtype.ext h2
  have hh : finiteClass m (n+1) (g-u)∈finiteSelmer m (n+1) := by
    change cl m (g.val-f)∈Sha m
    apply (all_places _).mpr
    intro v
    rw [map_sub,map_sub,sub_eq_zero]
    exact hloc v
  refine ⟨⟨_,hh⟩,Subtype.ext ?_⟩
  change finiteClass m n (lowerZ m n 1 (g-u))=x.val
  rw [map_sub,hzero,sub_zero]
  exact hg

end DotsCurve
#print axioms DotsCurve.trace_range
#print axioms DotsCurve.local_error_exists
#print axioms DotsCurve.correct_raw
