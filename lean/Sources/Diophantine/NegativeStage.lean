import DotsStageProjection

/-! The first level of the tower is exactly the project's eight
locally soluble pairs on the sample. The specified negative class
does not disappear when mapping to the infinite group. -/
noncomputable section
namespace DotsCurve
open WeierstrassCurve AddCommGroup AstraSelmer DotsCover
open scoped Classical
variable {m c : ℚ} (hm : m≠0) (hl : m≠1)

def stageSignZ (z : Quad ℚ × Quad ℚ) : finiteZ m 1 :=
  ⟨signZ hm hl z,by
    change (2:ℕ)^1 • signZ hm hl z=0
    rw [pow_one,two_smul,signZ_two]⟩

def firstFromChars : Additive (SelmerSub hm hl) →+ SelStage m 1 where
  toFun z := ⟨finiteClass m 1 (stageSignZ hm hl z.toMul.val),
    (selInf_sign hm hl _).mpr z.toMul.property⟩
  map_zero' := by
    have h : stageSignZ hm hl 1=0 := by
      apply Subtype.ext
      change signZ hm hl 1=0
      exact add_left_cancel ((signZ_mul hm hl 1 1).symm.trans
        (by rw [one_mul,add_zero]))
    exact Subtype.ext ((congrArg (finiteClass m 1) h).trans (map_zero _))
  map_add' z w := Subtype.ext (show finiteClass m 1
      (stageSignZ hm hl (z.toMul.val*w.toMul.val)) =
      finiteClass m 1 (stageSignZ hm hl z.toMul.val) +
      finiteClass m 1 (stageSignZ hm hl w.toMul.val) by
    rw [←map_add]
    exact congrArg (finiteClass m 1) (Subtype.ext (signZ_mul hm hl _ _)))

theorem firstFromChars_bijective : Function.Bijective (firstFromChars hm hl) := by
  constructor
  · intro z w h
    let f := stageSignZ hm hl z.toMul.val
    let g := stageSignZ hm hl w.toMul.val
    have he : finiteClass m 1 f=finiteClass m 1 g := congrArg Subtype.val h
    have hh : finiteClass m 1 (f-g)=0 := by rw [map_sub,he,sub_self]
    obtain ⟨P,hP,hf⟩ := (finiteClass_zero _).mp hh
    rw [pow_one,two_smul] at hP
    have hr : boundary m P=0 := Subtype.ext (funext fun σ => sub_eq_zero.mpr
      (geom_fixed_of_two hm hl P hP σ))
    have heq : f.val=g.val := sub_eq_zero.mp (hf.symm.trans hr)
    exact Additive.toMul.injective (Subtype.ext (signZ_injective hm hl heq))
  intro x
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  have ht : (2:ℕ)^1 • f.val=0 := f.property
  rw [pow_one,two_smul] at ht
  obtain ⟨z,hz⟩ := signZ_recover hm hl f.val ht
  have he : finiteClass m 1 (stageSignZ hm hl z)=x.val :=
    (congrArg (finiteClass m 1) (Subtype.ext hz)).trans hf
  have hs : z∈SelmerSub hm hl := by
    apply (selInf_sign hm hl _).mp
    change intoPrimary m 1 (finiteClass m 1 (stageSignZ hm hl z)) ∈ SelInf m
    rw [he]
    exact x.property
  exact ⟨Additive.ofMul ⟨z,hs⟩,Subtype.ext he⟩

def firstEquiv : LocalClasses m hm hl ≃+ SelStage m 1 :=
  (localSelmerEquiv hm hl).trans
    (AddEquiv.ofBijective (firstFromChars hm hl) (firstFromChars_bijective hm hl))

theorem firstEquiv_power (u : LocalClasses m hm hl) :
    atSelmer m 1 (firstEquiv hm hl u)=powerMap hm hl u := rfl

def negativePair (hc : c<0) (he : Every m 1 c) : PairRep m :=
  ⟨(1,c),one_ne_zero,hc.ne,he⟩

include hm in
theorem torsion_negative_impossible (hh : m<1) (hms : ¬IsSquare m) (hc : c<0)
    (P : Points m) (ht : (2:ℕ) • P=0) : ¬Represents P 1 c := by
  intro h
  obtain ⟨ha,hb⟩ := h
  have hs : 0 ≤ (pair P).2/c := IsSquare.nonneg hb
  cases P with
  | zero =>
    have h1 : (pair (0:Points m)).2/c<0 := div_neg_of_pos_of_neg one_pos hc
    exact (not_lt_of_ge hs) h1
  | some x y h =>
    rw [two_smul] at ht
    have he := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := by linear_combination he.2/2
    have hx : x=0 ∨ x=1 ∨ x=m := by
      simpa [hy,mul_eq_zero,sub_eq_zero,or_assoc] using (equation.mp h.1).symm
    rcases hx with hx|hx|hx
    · exact hms (by simpa [adjusted,hx] using ha)
    · have hneg : (1-m)/c<0 := div_neg_of_pos_of_neg (sub_pos.mpr hh) hc
      exact (not_lt_of_ge (by simpa [adjusted,hx] using hs)) hneg
    · exact hms (by simpa [adjusted,hx,hm] using ha)

theorem negative_nonbranch (hh : m<1) (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (hc : c<0) (he : Every m 1 c) :
    atSelmer m 1 (firstEquiv hm hl (loc hm hl (negativePair hc he)))≠0 := by
  rw [firstEquiv_power]
  intro hz
  obtain ⟨P,ht,h⟩ := (powerMap_zero hm hl (negativePair hc he)).mp hz
  exact torsion_negative_impossible hm hh hms hc P
    ((primary_torsion hm hl hms hls P).mp ht) h

end DotsCurve
#print axioms DotsCurve.firstFromChars_bijective
#print axioms DotsCurve.firstEquiv_power
#print axioms DotsCurve.negative_nonbranch
