import ReciprocalSums.SelmerCompanions.JHRes
import ReciprocalSums.SelmerCompanions.JHalf

/-!
# Two-primary Galois cohomology and the actual Selmer subgroup for J

The local maps use all geometric points as coefficients. The source
uses only two-primary points and their own coboundaries. Compactness
makes the exponent of each two-primary cocycle uniform.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer Filter AddCommGroup
open scoped Classical Topology
variable {k : Type} [Field k] {m D : k}

section Compact
variable [CharZero k]
theorem finite_image (f : ZOne m D) : (Set.range f.val).Finite :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr (cocycle_locally_constant f)).range_finite

theorem primary_cocycle_iff (f : ZOne m D) :
    f ∈ primaryComponent (ZOne m D) 2 ↔ ∀ σ, f.val σ ∈ primaryComponent (Geom m D) 2 := by
  simp only [mem_primaryComponent]
  constructor
  · rintro ⟨n,hn⟩ σ
    exact ⟨n,congrFun (congrArg Subtype.val hn) σ⟩
  intro hx
  let I := Set.range f.val
  have hf : Finite I := (finite_image f).to_subtype
  have h (x : I) : ∃ n : ℕ, (2:ℕ)^n • x.val = 0 := by
    obtain ⟨x,σ,rfl⟩ := x
    exact hx σ
  choose n hn using h
  obtain ⟨N,hN⟩ := (Set.finite_range n).exists_le
  refine ⟨N,Subtype.ext (funext fun σ => ?_)⟩
  let x : I := ⟨f.val σ,σ,rfl⟩
  have hle := hN (n x) ⟨x,rfl⟩
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 2 hle
  change (2:ℕ)^N • x.val = 0
  rw [hc,mul_comm,mul_smul,hn,smul_zero]

end Compact

abbrev primaryZ (m D : k) := primaryComponent (ZOne m D) 2
abbrev primaryB (m D : k) :=
  ((primaryComponent (Geom m D) 2).map (boundary m D)).addSubgroupOf (primaryZ m D)

abbrev primaryH (m D : k) := ↥(primaryZ m D) ⧸ primaryB m D
def primaryClass (m D : k) : primaryZ m D →+ primaryH m D := QuotientAddGroup.mk' _

theorem primaryClass_zero (f : primaryZ m D) :
    primaryClass m D f = 0 ↔ ∃ P : Geom m D, P ∈ primaryComponent (Geom m D) 2 ∧
      boundary m D P = f.val := by
  change QuotientAddGroup.mk f = (0 : primaryH m D) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_map

theorem primaryClass_surjective : Function.Surjective (primaryClass m D) := by
  intro x
  exact QuotientAddGroup.induction_on x (fun z => ⟨z,rfl⟩)

def forgetPrimary (m D : k) : primaryH m D →+ HOne m D :=
  QuotientAddGroup.lift _ ((cl m D).comp (primaryZ m D).subtype) (by
    intro f hf
    obtain ⟨P,_,hP⟩ := (primaryClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    change cl m D f.val = 0
    rw [←hP,cl_boundary])

@[simp] theorem forget_class (f : primaryZ m D) :
    forgetPrimary m D (primaryClass m D f) = cl m D f.val := rfl

theorem primary_member (x : primaryH m D) : ∃ n : ℕ, (2:ℕ)^n • x=0 := by
  obtain ⟨f,rfl⟩ := primaryClass_surjective x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property
  have h : (2:ℕ)^n • f=0 := Subtype.ext hn
  exact ⟨n,by rw [←map_nsmul,h,map_zero]⟩


theorem emb_zero {m : k} (hm : m≠0) : ι k m≠0 :=
  (map_ne_zero_iff _ (ι k).injective).mpr hm

theorem emb_one {m : k} (hm : m≠1) : ι k m≠1 :=
  fun h => hm ((ι k).injective (h.trans (map_one _).symm))

theorem primary_recover [CharZero k] (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (x : primaryH m D) (h : x+x=0) :
    ∃ f : primaryZ m D, f.val+f.val=0 ∧ primaryClass m D f=x := by
  obtain ⟨f,rfl⟩ := primaryClass_surjective x
  rw [←map_add] at h
  obtain ⟨P,hP,hf⟩ := (primaryClass_zero _).mp h
  change boundary m D P = f.val+f.val at hf
  obtain ⟨R,hR⟩ := geometric_half (emb_zero hm) (emb_one hl) (emb_zero hd) P
  have hr : R ∈ primaryComponent (Geom m D) 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp hP
    exact mem_primaryComponent.mpr ⟨n+1,by rw [pow_succ,mul_smul,two_smul,hR,hn]⟩
  have ht : f.val-boundary m D R+(f.val-boundary m D R)=0 := by
    rw [sub_add_sub_comm,←map_add,hR,hf,sub_self]

  let u : primaryZ m D := ⟨f.val-boundary m D R,
    mem_primaryComponent.mpr ⟨1,by rw [pow_one,two_smul,ht]⟩⟩
  refine ⟨u,ht,?_⟩
  rw [eq_comm,←sub_eq_zero,←map_sub,primaryClass_zero]
  exact ⟨R,hr,show boundary m D R = f.val-(f.val-boundary m D R) by rw [sub_sub_cancel]⟩

section Rational
variable {m D : ℚ}
/-- Kernel of localization on continuous H¹ with coefficients in all
geometric points, independently of the two-descent. -/
def Sha (m D : ℚ) : AddSubgroup (HOne m D) where
  carrier := { x | resH (Rat.castHom ℝ) m D x = 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], resH (Rat.castHom ℚ_[p]) m D x = 0 }
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨by rw [map_add,hx,hy,zero_add],fun p _ => by rw [map_add,fx p,fy p,zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨by rw [map_neg,hx,neg_zero],fun p _ => by rw [map_neg,fx p,neg_zero]⟩

/-- The two-power Selmer group with its full usual local conditions. -/
def SelInf (m D : ℚ) : AddSubgroup (primaryH m D) := (Sha m D).comap (forgetPrimary m D)

theorem selInf_mem (x : primaryH m D) :
    x ∈ SelInf m D ↔
    resH (Rat.castHom ℝ) m D (forgetPrimary m D x) = 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], resH (Rat.castHom ℚ_[p]) m D (forgetPrimary m D x) = 0 := Iff.rfl


theorem selinf_primary (x : SelInf m D) : ∃ n : ℕ, (2:ℕ)^n • x=0 := by
  obtain ⟨n,hn⟩ := primary_member x.val
  exact ⟨n,Subtype.ext hn⟩

end Rational
end ReciprocalSums.SelmerCompanions
