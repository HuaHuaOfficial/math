import AstraSha
import AstraFiniteImage

/-!
# The full 2-power Selmer group

Continuous two-primary cocycles are taken in the ambient group of
E-valued cocycles.  The equivalence with the pointwise condition follows
from compactness, and coboundaries are taken from E[2^∞], not all of E.
The local condition is vanishing in each H¹(k_v,E).
-/
noncomputable section
namespace AstraSelmer
open AddCommGroup DotsCurve
open scoped Classical
variable {k : Type} [Field k] {m : k}

abbrev primaryZ (m : k) := primaryComponent (ZOne m) 2
abbrev primaryB (m : k) :=
  ((primaryComponent (Geom m) 2).map (boundary m)).addSubgroupOf (primaryZ m)

abbrev primaryH (m : k) := ↥(primaryZ m) ⧸ primaryB m
def primaryClass (m : k) : primaryZ m →+ primaryH m := QuotientAddGroup.mk' _

theorem primaryClass_zero (f : primaryZ m) :
    primaryClass m f = 0 ↔ ∃ P : Geom m, P ∈ primaryComponent (Geom m) 2 ∧
      boundary m P = f.val := by
  change QuotientAddGroup.mk f = (0 : primaryH m) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_map

theorem primaryClass_surjective : Function.Surjective (primaryClass m) := by
  intro x
  exact QuotientAddGroup.induction_on x (fun z => ⟨z,rfl⟩)

def forgetPrimary (m : k) : primaryH m →+ HOne m :=
  QuotientAddGroup.lift _ ((cl m).comp (primaryZ m).subtype) (by
    intro f hf
    obtain ⟨P,_,hP⟩ := (primaryClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    change cl m f.val = 0
    rw [←hP,cl_boundary])

@[simp] theorem forget_class (f : primaryZ m) :
    forgetPrimary m (primaryClass m f) = cl m f.val := rfl

theorem primary_member (x : primaryH m) : ∃ n : ℕ, (2:ℕ)^n • x=0 := by
  obtain ⟨f,rfl⟩ := primaryClass_surjective x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property
  have h : (2:ℕ)^n • f=0 := Subtype.ext hn
  exact ⟨n,by rw [←map_nsmul,h,map_zero]⟩

variable [CharZero k] (hm : m≠0) (hl : m≠1)

def primarySign (z : Quad k × Quad k) : primaryZ m :=
  ⟨signZ hm hl z,mem_primaryComponent.mpr ⟨1,by rw [pow_one,two_smul,signZ_two]⟩⟩

def signToPrimary : Additive (Quad k × Quad k) →+ primaryH m where
  toFun z := primaryClass m (primarySign hm hl z.toMul)
  map_zero' := by
    have h : primarySign hm hl 1 = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext σ
      exact tor11 (emb_zero hm) (emb_one hl)
    exact (congrArg (primaryClass m) h).trans (map_zero _)
  map_add' z w := (congrArg (primaryClass m)
    (show primarySign hm hl (z.toMul*w.toMul) =
      primarySign hm hl z.toMul + primarySign hm hl w.toMul from
        Subtype.ext (signZ_mul hm hl z.toMul w.toMul))).trans (map_add _ _ _)

theorem signToPrimary_apply (z : Quad k × Quad k) :
    signToPrimary hm hl (Additive.ofMul z) = primaryClass m (primarySign hm hl z) := rfl

theorem forget_sign (z : Quad k × Quad k) :
    forgetPrimary m (signToPrimary hm hl (Additive.ofMul z)) =
      kummerToH hm hl (Additive.ofMul z) := rfl

theorem primary_sign_two (z : Quad k × Quad k) :
    signToPrimary hm hl (Additive.ofMul z)+signToPrimary hm hl (Additive.ofMul z)=0 := by
  rw [signToPrimary_apply,←map_add]
  have h : primarySign hm hl z + primarySign hm hl z=0 := Subtype.ext (signZ_two hm hl z)
  rw [h,map_zero]

theorem primary_recover (x : primaryH m) (h : x+x=0) :
    ∃ z : Quad k × Quad k, signToPrimary hm hl (Additive.ofMul z)=x := by
  obtain ⟨f,rfl⟩ := primaryClass_surjective x
  rw [←map_add] at h
  obtain ⟨P,hP,hf⟩ := (primaryClass_zero _).mp h
  change boundary m P = f.val+f.val at hf
  obtain ⟨R,hR⟩ := geometric_half hm hl P
  have hr : R ∈ primaryComponent (Geom m) 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp hP
    exact mem_primaryComponent.mpr ⟨n+1,by rw [pow_succ,mul_smul,two_smul,hR,hn]⟩
  have ht : f.val-boundary m R+(f.val-boundary m R)=0 := by
    rw [sub_add_sub_comm,←map_add,hR,hf,sub_self]
  obtain ⟨z,hz⟩ := signZ_recover hm hl _ ht
  refine ⟨z,?_⟩
  rw [signToPrimary_apply,eq_comm,←sub_eq_zero,←map_sub,primaryClass_zero]
  refine ⟨R,hr,?_⟩
  change boundary m R = f.val - signZ hm hl z
  rw [hz,sub_sub_cancel]

section Rational
variable {m : ℚ} (hm : m≠0) (hl : m≠1)

/-- The two-power Selmer group with its full usual local conditions. -/
def SelInf (m : ℚ) : AddSubgroup (primaryH m) := (Sha m).comap (forgetPrimary m)

theorem selInf_mem (x : primaryH m) :
    x ∈ SelInf m ↔
    resH (Rat.castHom ℝ) m (forgetPrimary m x) = 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], resH (Rat.castHom ℚ_[p]) m (forgetPrimary m x) = 0 := Iff.rfl

theorem selInf_sign (z : Quad ℚ × Quad ℚ) :
    signToPrimary hm hl (Additive.ofMul z) ∈ SelInf m ↔ z ∈ SelmerSub hm hl := by
  rw [SelInf,AddSubgroup.mem_comap,forget_sign,in_selmer_iff]
  exact ⟨fun h => ⟨h,kummerToH_two hm hl z⟩,fun h => h.1⟩

def toSelInf : Additive (SelmerSub hm hl) →+ SelInf m where
  toFun z := ⟨signToPrimary hm hl (Additive.ofMul z.toMul.val),
    (selInf_sign hm hl _).mpr z.toMul.property⟩
  map_zero' := Subtype.ext (map_zero (signToPrimary hm hl))
  map_add' z w := Subtype.ext (map_add (signToPrimary hm hl)
    (Additive.ofMul z.toMul.val) (Additive.ofMul w.toMul.val))

theorem toSelInf_val (z : SelmerSub hm hl) :
    (toSelInf hm hl (Additive.ofMul z)).val = signToPrimary hm hl (Additive.ofMul z.val) := rfl

theorem toSelInf_exact (x : SelInf m) :
    x ∈ (toSelInf hm hl).range ↔ x+x=0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact Subtype.ext (primary_sign_two hm hl z.toMul.val)
  intro h
  obtain ⟨z,hz⟩ := primary_recover hm hl x.val (congrArg Subtype.val h)
  have hs := (selInf_sign hm hl z).mp (hz.symm ▸ x.property)
  exact ⟨Additive.ofMul (⟨z,hs⟩ : SelmerSub hm hl),Subtype.ext hz⟩

theorem toSelInf_kernel (z : SelmerSub hm hl) :
    toSelInf hm hl (Additive.ofMul z) = 0 ↔
      ∃ P : Geom m, P ∈ primaryComponent (Geom m) 2 ∧ boundary m P = signZ hm hl z.val := by
  rw [Subtype.ext_iff,toSelInf_val,signToPrimary_apply]
  exact primaryClass_zero _

end Rational
end AstraSelmer
#print axioms AstraSelmer.primary_recover
#print axioms AstraSelmer.selInf_mem
#print axioms AstraSelmer.toSelInf_exact
#print axioms AstraSelmer.toSelInf_kernel
