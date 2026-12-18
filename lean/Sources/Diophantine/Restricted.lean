import DotsCharacterSystems

/-! CP120. The primary Selmer group on the actual subgroup H=ker χ.
A function on H is stored on Γ by extension by zero. The local condition
uses every embedding, with the restricted local Galois group. Only
globally primary primitives are killed by the quotient. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology
variable (D : System) (χ : Quad ℚ)

def restrictedLocal (f : Γ ℚ → D.A) : Prop :=
  ∀ v (a : Γ ℚ), ∃ P : D.B v, ∀ σ : Γ (atSite v), χ (resGal (placeMap v) σ) = 1 →
    D.ρv v σ P - P = D.r v (D.ρ a (f (a⁻¹ * resGal (placeMap v) σ * a)))

def hcycles : AddSubgroup (Γ ℚ → D.A) where
  carrier := {f | (∀ σ, χ σ ≠ 1 → f σ = 0) ∧
    (∀ σ τ, χ σ = 1 → χ τ = 1 → f (σ*τ) = D.ρ σ (f τ) + f σ) ∧
    (∀ᶠ σ in 𝓝 1, f σ = 0) ∧ f ∈ primaryComponent (Γ ℚ → D.A) 2 ∧ D.restrictedLocal χ f}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,fun _ _ _ _ => ?_,Eventually.of_forall fun _ => rfl,
      (primaryComponent _ 2).zero_mem, fun _ _ => ⟨0,fun _ _ => ?_⟩⟩ <;> simp
  add_mem' := by
    rintro f g ⟨hf,hf',h0,ht,hv⟩ ⟨hg,hg',h1,hu,hw⟩
    refine ⟨?_,?_,?_,(primaryComponent _ 2).add_mem ht hu,?_⟩
    · intro σ h
      rw [Pi.add_apply,hf σ h,hg σ h,zero_add]
    · intro σ τ hs hh
      simp only [Pi.add_apply,hf' σ τ hs hh,hg' σ τ hs hh,map_add]
      abel
    · filter_upwards [h0,h1] with σ hx hy
      rw [Pi.add_apply,hx,hy,zero_add]
    intro v a
    obtain ⟨P,hP⟩ := hv v a
    obtain ⟨Q,hQ⟩ := hw v a
    exact ⟨P+Q,fun σ h => by rw [Pi.add_apply,map_add,map_add,map_add,←hP σ h,←hQ σ h];abel⟩
  neg_mem' := by
    rintro f ⟨hf,hf',h0,ht,hv⟩
    refine ⟨?_,?_,?_,(primaryComponent _ 2).neg_mem ht,?_⟩
    · intro σ h
      rw [Pi.neg_apply,hf σ h,neg_zero]
    · intro σ τ hs hh
      simp only [Pi.neg_apply,hf' σ τ hs hh,map_neg]
      abel
    · filter_upwards [h0] with σ hx
      rw [Pi.neg_apply,hx,neg_zero]
    intro v a
    obtain ⟨P,hP⟩ := hv v a
    exact ⟨-P,fun σ h => by rw [Pi.neg_apply,map_neg,map_neg,map_neg,←hP σ h];abel⟩

def hdiff : D.A →+ (Γ ℚ → D.A) where
  toFun P σ := if χ σ = 1 then D.ρ σ P - P else 0
  map_zero' := by ext; simp
  map_add' P Q := by
    ext σ
    by_cases h : χ σ = 1 <;> simp [h]
    abel

theorem hdiff_apply (P : D.A) (σ : Γ ℚ) :
    D.hdiff χ P σ = if χ σ = 1 then D.ρ σ P - P else 0 := rfl

theorem conj_sign (a σ : Γ ℚ) : χ (a⁻¹ * σ * a) = χ σ := by
  rw [map_mul,map_mul,map_inv,mul_assoc,mul_comm (χ σ),inv_mul_cancel_left]

theorem hdiff_cycle {P : D.A} (hp : P ∈ primaryComponent D.A 2) :
    D.hdiff χ P ∈ D.hcycles χ := by
  refine ⟨fun σ h => by rw [hdiff_apply,ite_eq_right h],?_,?_,?_,?_⟩
  · intro σ τ hs ht
    rw [hdiff_apply,hdiff_apply,hdiff_apply,ite_eq_left hs,ite_eq_left ht,
      ite_eq_left (by rw [map_mul,hs,ht,one_mul]),D.mul,map_sub]
    abel
  · filter_upwards [D.stable P] with σ hh
    simp [hdiff_apply,hh]
  · obtain ⟨n,hn⟩ := mem_primaryComponent.mp hp
    exact mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hn,map_zero]⟩
  intro v a
  refine ⟨D.r v (D.ρ a P),fun σ h => ?_⟩
  rw [hdiff_apply,ite_eq_left ((conj_sign _ _ _).trans h),map_sub,map_sub,←D.mul,
    ←mul_assoc, mul_inv_cancel_left,D.mul,D.equiv]

abbrev hbounds := ((primaryComponent D.A 2).map (D.hdiff χ)).addSubgroupOf (D.hcycles χ)
abbrev HSel := ↥(D.hcycles χ) ⧸ D.hbounds χ
def hcls : D.hcycles χ →+ D.HSel χ := QuotientAddGroup.mk' (D.hbounds χ)

theorem hcls_zero (f : D.hcycles χ) : D.hcls χ f = 0 ↔
    ∃ P : D.A, P ∈ primaryComponent D.A 2 ∧ D.hdiff χ P = f.val := by
  change QuotientAddGroup.mk f = (0 : D.HSel χ) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_map

theorem hcls_surj : Function.Surjective (D.hcls χ) := fun x =>
  QuotientAddGroup.induction_on x fun f => ⟨f,rfl⟩

theorem hprimary : TwoPrimary (D.HSel χ) := by
  intro x
  obtain ⟨f,rfl⟩ := D.hcls_surj χ x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.2.1
  have he : (2:ℕ)^n • f = 0 := Subtype.ext hn
  exact ⟨n,by rw [←map_nsmul,he,map_zero]⟩

scoped instance hselmerModule : Module ℤ_[2] (D.HSel χ) := primaryModule (D.hprimary χ)

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.hdiff_cycle
#print axioms DotsCurve.Center.System.hcls_zero
#print axioms DotsCurve.Center.System.hprimary
