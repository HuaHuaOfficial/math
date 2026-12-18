import DotsPontryagin

/-! The actual finite-level Kummer Selmer groups at prime powers.
A cocycle in a finite level has coefficients in E[2^n], and is
identified modulo boundaries from precisely those same coefficients. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ} {n k j : ℕ}

theorem killed_later {G : Type} [AddCommGroup G] {a : G} (h : n≤k)
    (ha : (2:ℕ)^n • a=0) : (2:ℕ)^k • a=0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,pow_add,mul_smul,ha,smul_zero]

abbrev finiteZ (m : ℚ) (n : ℕ) := layer (ZOne m) n
abbrev finiteB (m : ℚ) (n : ℕ) :=
  ((layer (Geom m) n).map (boundary m)).addSubgroupOf (finiteZ m n)
abbrev finiteH (m : ℚ) (n : ℕ) := ↥(finiteZ m n) ⧸ finiteB m n

def finiteClass (m : ℚ) (n : ℕ) : finiteZ m n →+ finiteH m n := QuotientAddGroup.mk' _

theorem finiteClass_zero (f : finiteZ m n) :
    finiteClass m n f=0 ↔ ∃ P : Geom m, (2:ℕ)^n • P=0 ∧ boundary m P=f.val :=
  (QuotientAddGroup.eq_zero_iff f).trans AddSubgroup.mem_map

theorem finiteClass_surjective : Function.Surjective (finiteClass m n) :=
  QuotientAddGroup.mk'_surjective _

def finiteRaise (h : n≤k) : finiteZ m n →+ finiteZ m k :=
  AddSubgroup.inclusion (fun _ hx => killed_later h hx)

def finiteEmbed (m : ℚ) (n : ℕ) : finiteZ m n →+ primaryZ m :=
  AddSubgroup.inclusion (fun _ hx => mem_primaryComponent.mpr ⟨n,hx⟩)

def intoPrimary (m : ℚ) (n : ℕ) : finiteH m n →+ primaryH m :=
  QuotientAddGroup.lift _ ((primaryClass m).comp (finiteEmbed m n)) (by
    intro f hf
    obtain ⟨P,hP,r⟩ := (finiteClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    exact (primaryClass_zero _).mpr ⟨P,mem_primaryComponent.mpr ⟨n,hP⟩,r⟩)

def raiseH (m : ℚ) (n k : ℕ) (h : n≤k) : finiteH m n →+ finiteH m k :=
  QuotientAddGroup.lift _ ((finiteClass m k).comp (finiteRaise h)) (by
    intro f hf
    obtain ⟨P,hP,r⟩ := (finiteClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    exact (finiteClass_zero _).mpr ⟨P,killed_later h hP,r⟩)

theorem raiseH_compatible (h : n≤k) (x : finiteH m n) :
    intoPrimary m k (raiseH m n k h x)=intoPrimary m n x := by
  obtain ⟨f,rfl⟩ := finiteClass_surjective x
  rfl

def finiteSelmer (m : ℚ) (n : ℕ) :=
  (Sha m).comap ((forgetPrimary m).comp (intoPrimary m n))

theorem finiteSelmer_mem (x : finiteH m n) :
    x ∈ finiteSelmer m n ↔
      resH (Rat.castHom ℝ) m (forgetPrimary m (intoPrimary m n x)) = 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        resH (Rat.castHom ℚ_[p]) m (forgetPrimary m (intoPrimary m n x)) = 0 := Iff.rfl

def atSelmer (m : ℚ) (n : ℕ) : finiteSelmer m n →+ SelInf m :=
  ((intoPrimary m n).comp (finiteSelmer m n).subtype).codRestrict _
    (fun x => x.property)

def raiseSelmer (m : ℚ) (n k : ℕ) (h : n≤k) : finiteSelmer m n →+ finiteSelmer m k :=
  ((raiseH m n k h).comp (finiteSelmer m n).subtype).codRestrict _ (by
    intro x
    change forgetPrimary m (intoPrimary m k (raiseH m n k h x.val)) ∈ Sha m
    rw [raiseH_compatible]
    exact x.property)

theorem atSelmer_compatible (h : n≤k) (x : finiteSelmer m n) :
    atSelmer m k (raiseSelmer m n k h x)=atSelmer m n x :=
  Subtype.ext (raiseH_compatible h x.val)

abbrev SelStage (m : ℚ) (n : ℕ) := ↥(finiteSelmer m n)

instance stage_system (m : ℚ) : DirectedSystem (SelStage m)
    (fun n k h => raiseSelmer m n k h) where
  map_self := by
    intro i x
    apply Subtype.ext
    change raiseH m i i _ x.val=x.val
    obtain ⟨z,hz⟩ := finiteClass_surjective x.val
    rw [←hz]
    rfl
  map_map := by
    intro k j i h g x
    apply Subtype.ext
    change raiseH m j k g (raiseH m i j h x.val)=raiseH m i k _ x.val
    obtain ⟨z,hz⟩ := finiteClass_surjective x.val
    rw [←hz]
    rfl

theorem atSelmer_eventual_zero (x : SelStage m n) (hx : atSelmer m n x=0) :
    ∃ j, ∃ hij : n≤j, raiseSelmer m n j hij x=0 := by
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  have hx : intoPrimary m n x.val=(0:primaryH m) := congrArg Subtype.val hx
  rw [←hf] at hx
  obtain ⟨P,hP,he⟩ := (primaryClass_zero (finiteEmbed m n f)).mp hx
  obtain ⟨k,hk⟩ := mem_primaryComponent.mp hP
  refine ⟨max n k,le_max_left _ _,Subtype.ext ?_⟩
  change raiseH m n _ _ x.val=0
  rw [←hf]
  exact (finiteClass_zero (finiteRaise (le_max_left n k) f)).mpr
    ⟨P,killed_later (le_max_right n k) hk,he⟩

theorem atSelmer_image (hm : m≠0) (hl : m≠1) (x : SelInf m) :
    x ∈ (atSelmer m n).range ↔ (2:ℕ)^n • x=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    have hy : (2:ℕ)^n • y.val=0 := by
      obtain ⟨f,hf⟩ := finiteClass_surjective y.val
      have hf' : (2:ℕ)^n • f=0 := Subtype.ext f.property
      rw [←hf,←map_nsmul,hf',map_zero]
    rw [←map_nsmul,show (2:ℕ)^n • y=0 from Subtype.ext hy,map_zero]
  intro hx
  obtain ⟨f,hf⟩ := primaryClass_surjective x.val
  have hz : (2:ℕ)^n • x.val=0 := congrArg Subtype.val hx
  rw [←hf,←map_nsmul,primaryClass_zero] at hz
  obtain ⟨P,hP,he⟩ := hz
  obtain ⟨R,hR⟩ := geometric_div hm hl n P
  obtain ⟨k,hk⟩ := mem_primaryComponent.mp hP
  have hr : R∈primaryComponent (Geom m) 2 :=
    mem_primaryComponent.mpr ⟨k+n,by rw [pow_add,mul_smul,hR,hk]⟩
  let z : finiteZ m n := ⟨f.val-boundary m R,by
    change (2:ℕ)^n • (f.val-boundary m R)=0
    rw [smul_sub,←map_nsmul,hR,he]
    exact sub_self _⟩
  have hb : f-finiteEmbed m n z ∈ primaryB m :=
    AddSubgroup.mem_map.mpr ⟨R,hr,by
      change boundary m R=f.val-(f.val-boundary m R)
      rw [sub_sub_cancel]⟩
  have eq : intoPrimary m n (finiteClass m n z)=x.val := by
    have h0 : primaryClass m (f-finiteEmbed m n z)=0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hb
    rw [map_sub,sub_eq_zero,hf] at h0
    exact h0.symm
  refine ⟨⟨finiteClass m n z,?_⟩,Subtype.ext eq⟩
  change forgetPrimary m (intoPrimary m n (finiteClass m n z)) ∈ Sha m
  rw [eq]
  exact x.property

end DotsCurve
#print axioms DotsCurve.stage_system
#print axioms DotsCurve.finiteSelmer_mem
#print axioms DotsCurve.atSelmer_compatible
#print axioms DotsCurve.atSelmer_eventual_zero
#print axioms DotsCurve.atSelmer_image
