import AstraSha
import DotsDefect

/-!
# The explicit Dots obstruction group is the actual Sha[2]

We identify the additive law on local square-class pairs with
multiplication of continuous characters.  Its obstruction in H¹ is
surjective onto exactly the local kernel killed by two.  These statements
are all on the same coefficient m and the same point group.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve
open scoped Classical
variable {m : ℚ} (hm : m≠0) (hl : m≠1)

theorem ofRep_mul (u v : PairRep m) :
    ofRep hm hl (multiply hm hl u v) = ofRep hm hl u * ofRep hm hl v := by
  apply Subtype.ext
  let a := Units.mk0 u.val.1 u.property.1
  let b := Units.mk0 u.val.2 u.property.2.1
  let c := Units.mk0 v.val.1 v.property.1
  let d := Units.mk0 v.val.2 v.property.2.1
  have h₁ : Units.mk0 (multiply hm hl u v).val.1 (multiply hm hl u v).property.1 = a*c :=
    Units.ext rfl
  have h₂ : Units.mk0 (multiply hm hl u v).val.2 (multiply hm hl u v).property.2.1 = b*d :=
    Units.ext rfl
  change (character (Units.mk0 (multiply hm hl u v).val.1 _),
    character (Units.mk0 (multiply hm hl u v).val.2 _)) =
      (character a * character c,character b * character d)
  rw [h₁,h₂]
  exact Prod.ext (map_mul (charHom ℚ) a c) (map_mul (charHom ℚ) b d)

def localSelmerEquiv : LocalClasses m hm hl ≃+ Additive (SelmerSub hm hl) where
  toEquiv := (classesEquiv hm hl).trans Additive.ofMul
  map_add' x y := by
    refine Quotient.inductionOn₂ x y ?_
    exact fun u v => congrArg Additive.ofMul (ofRep_mul hm hl u v)

theorem localSelmer_loc (u : PairRep m) :
    localSelmerEquiv hm hl (loc hm hl u) = Additive.ofMul (ofRep hm hl u) := rfl

def obstructionOnClasses : LocalClasses m hm hl →+ ShaTwo m :=
  (obstruction hm hl).comp (localSelmerEquiv hm hl).toAddMonoidHom

theorem obstructionOnClasses_surjective :
    Function.Surjective (obstructionOnClasses hm hl) :=
  (obstruction_surjective hm hl).comp (localSelmerEquiv hm hl).surjective

theorem obstructionOnClasses_loc (u : PairRep m) :
    obstructionOnClasses hm hl (loc hm hl u) = 0 ↔ Cover m u.val.1 u.val.2 := by
  change obstruction hm hl (Additive.ofMul (ofRep hm hl u)) = 0 ↔ _
  rw [obstruction_zero_iff,trivialSub_iff]
  exact (cover_iff_trivial hm hl (cuts_character (Units.mk0 u.val.1 u.property.1))
    (cuts_character (Units.mk0 u.val.2 u.property.2.1))).symm

theorem obstructionOnClasses_ker :
    (obstructionOnClasses hm hl).ker = (descentHom hm hl).range := by
  ext x
  refine Quotient.inductionOn x ?_
  intro u
  change loc hm hl u ∈ (obstructionOnClasses hm hl).ker ↔ loc hm hl u ∈ (descentHom hm hl).range
  rw [AddMonoidHom.mem_ker,obstructionOnClasses_loc,loc_in_range]

def defectEquiv : Defect hm hl ≃+ ShaTwo m :=
  (QuotientAddGroup.quotientAddEquivOfEq (obstructionOnClasses_ker hm hl).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (obstructionOnClasses_surjective hm hl))

include hm hl in
theorem exact_card :
    Nat.card (Classes m) = Nat.card (ShaTwo m) * Nat.card (ModTwo m) := by
  rw [class_factorization hm hl,Nat.card_congr (defectEquiv hm hl).toEquiv]

include hm hl in
theorem actual_rank_card [Finite (Classes m)] :
    Nat.card (Classes m) = Nat.card (ShaTwo m) * (4 * 2^Module.finrank ℤ (Points m)) := by
  rw [exact_card hm hl,quotient_card hm hl]

include hm hl in
theorem actual_two_bound [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8) :
    Nat.card (ShaTwo m)≤2 := by
  rw [←Nat.card_congr (defectEquiv hm hl).toEquiv]
  exact defect_le_two hm hl h8

include hm hl in
theorem shaTwo_iff_split : Subsingleton (ShaTwo m) ↔ SplitHasse m := by
  rw [split_iff_defect_trivial hm hl]
  exact ⟨fun h => ⟨fun x y => (defectEquiv hm hl).injective (h.elim _ _)⟩,
    fun h => ⟨fun x y => (defectEquiv hm hl).symm.injective (h.elim _ _)⟩⟩

def shaTwoEquiv (m : ℚ) : ShaTwo m ≃+ (byTwo (Sha m)).ker where
  toFun x :=
    let y : Sha m := ⟨x.val,x.property.1⟩
    ⟨y,by
      change (2:ℕ) • y = 0
      rw [two_smul]
      exact Subtype.ext x.property.2⟩
  invFun y := ⟨y.val.val,y.val.property,by
    have h : (2:ℕ) • y.val=0 := y.property
    rw [two_smul] at h
    exact congrArg Subtype.val h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def actualShaMap : LocalClasses m hm hl →+ Sha m :=
  (byTwo (Sha m)).ker.subtype.comp
    ((shaTwoEquiv m).toAddMonoidHom.comp (obstructionOnClasses hm hl))

theorem actualShaMap_ker : (actualShaMap hm hl).ker = (descentHom hm hl).range := by
  rw [←obstructionOnClasses_ker hm hl]
  ext x
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  change ((shaTwoEquiv m) (obstructionOnClasses hm hl x)).val = 0 ↔ _
  rw [←show ((0 : (byTwo (Sha m)).ker).val : Sha m) = 0 from rfl,
    ←Subtype.ext_iff,←map_zero (shaTwoEquiv m),(shaTwoEquiv m).injective.eq_iff]

theorem actualShaMap_range : (actualShaMap hm hl).range = (byTwo (Sha m)).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ((shaTwoEquiv m) (obstructionOnClasses hm hl y)).property
  intro hx
  obtain ⟨q,hq⟩ := (shaTwoEquiv m).surjective ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := obstructionOnClasses_surjective hm hl q
  exact ⟨y,congrArg Subtype.val hq⟩

include hm hl in
theorem actual_rank_zero_iff (h8 : Nat.card (Classes m)=8) :
    Module.finrank ℤ (Points m)=0 ↔ Nat.card (ShaTwo m)=2 := by
  have hfin := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  rw [rank_zero_iff_defect_two hm hl h8,Nat.card_congr (defectEquiv hm hl).toEquiv]

theorem negative_iff_sha (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) (h8 : Nat.card (Classes m)=8)
    {b : ℚ} (hb : b<0) (he : Every m 1 b) :
    HasNegativeX m ↔ Subsingleton (ShaTwo m) := by
  have hfin := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  rw [shaTwo_iff_split hm hl.ne]
  exact (all_iff_negative hm hl hms hls ⟨hfin,h8.le⟩ hb
    ((every_one_iff hb.ne hl.ne).mp he)).symm

end AstraSelmer
#print axioms AstraSelmer.defectEquiv
#print axioms AstraSelmer.actualShaMap_ker
#print axioms AstraSelmer.actualShaMap_range
#print axioms AstraSelmer.actual_rank_zero_iff
#print axioms AstraSelmer.negative_iff_sha
