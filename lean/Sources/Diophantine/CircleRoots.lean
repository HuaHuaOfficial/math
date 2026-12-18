import DotsDualRank

/-! The roots of unity needed for a genuine circle-valued Pontryagin
dual, as an additive group. The chosen isomorphism is not canonical. -/
noncomputable section
namespace DotsCurve
open AddCommGroup AstraSelmer
open scoped Classical

abbrev TwoRoots := primaryComponent (Additive Circle) 2

theorem roots_primary : TwoPrimary TwoRoots := by
  intro x
  obtain ⟨n,h⟩ := mem_primaryComponent.mp x.property
  exact ⟨n,Subtype.ext h⟩

theorem neg_square : (2:ℕ) • Additive.ofMul (-1:Circle)=0 := by
  change (-1:Circle)^2=1
  apply Circle.coe_injective
  rw [Circle.coe_pow,Circle.coe_neg,Circle.coe_one]
  norm_num

def minusOneRoot : TwoRoots :=
  ⟨Additive.ofMul (-1:Circle),mem_primaryComponent.mpr ⟨1,by rw [pow_one]; exact neg_square⟩⟩

theorem minusOneRoot_ne : minusOneRoot≠0 := by
  intro h
  have he : (-1:Circle)=1 := congrArg Subtype.val h
  have hc := congrArg Subtype.val he
  rw [Circle.coe_neg,Circle.coe_one] at hc
  norm_num at hc

theorem roots_two : Finite (byTwo TwoRoots).ker ∧ Nat.card (byTwo TwoRoots).ker≤2 := by
  let f : Bool → (byTwo TwoRoots).ker :=
    fun b => if b then ⟨minusOneRoot,Subtype.ext neg_square⟩ else 0
  have hs : Function.Surjective f := by
    intro x
    have h : x.val.val.toMul^2=1 := congrArg Subtype.val
      (show (2:ℕ) • x.val=0 from x.property)
    have he := congrArg Subtype.val h
    rw [Circle.coe_pow,Circle.coe_one,sq_eq_one_iff] at he
    rcases he with ho | hn
    · exact ⟨false,Subtype.ext (Subtype.ext (Circle.coe_injective
        (Circle.coe_one.trans ho.symm)))⟩
    exact ⟨true,Subtype.ext (Subtype.ext (Circle.coe_injective
      ((Circle.coe_neg 1).trans ((congrArg Neg.neg Circle.coe_one).trans hn.symm))))⟩
  exact ⟨Finite.of_surjective f hs,(Nat.card_le_card_of_surjective f hs).trans (by simp)⟩

theorem roots_divisible : Function.Surjective (byTwo TwoRoots) := by
  intro x
  obtain ⟨r,hr⟩ := Circle.exp_surjective x.val.toMul
  let y := Additive.ofMul (Circle.exp (r/2))
  have hy : (2:ℕ) • y=x.val := by
    change Circle.exp (r/2)^2=x.val.toMul
    rw [pow_two,←Circle.exp_add,add_halves,hr]
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp x.property
  exact ⟨⟨y,mem_primaryComponent.mpr ⟨n+1,by rw [pow_succ,mul_smul,hy,hn]⟩⟩,Subtype.ext hy⟩

theorem roots_infinite : Infinite TwoRoots := by
  constructor
  intro hf
  have hi := Finite.injective_iff_surjective.mpr roots_divisible
  exact minusOneRoot_ne (hi ((show byTwo TwoRoots minusOneRoot=0 from Subtype.ext neg_square).trans
    (map_zero _).symm))

def dyadicRoots : DyadicModule ≃+ TwoRoots :=
  let _ := roots_two.1
  let e := Classical.choice ((dyadic_dichotomy roots_primary roots_two.2).resolve_left
    roots_infinite.not_finite)
  dyadicModuleEquiv.symm.trans e.symm

end DotsCurve
#print axioms DotsCurve.roots_two
#print axioms DotsCurve.roots_infinite
#print axioms DotsCurve.dyadicRoots
