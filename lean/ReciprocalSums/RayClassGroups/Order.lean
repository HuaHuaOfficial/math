import ReciprocalSums.RayClassGroups.Linear
import ReciprocalSums.Ramification.Character

/-!
# Upper bound for the tame quotient

The kernel of a signed character is normal even over the rational
field. This lets us compute the actual order of inertia from the finite
Frobenius and the relative cyclicity alone.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open scoped Classical Pointwise

variable {H : Subgroup GI} [H.Normal] {n r : ℕ} {φ : H →* Digit n}

theorem normal_ker (hu : ∀ x ∈ relations H r, φ x=1) :
    (φ.ker.map H.subtype).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ u
  refine ⟨adj H u x,?_,rfl⟩
  change φ x=1 at hx
  change φ (adj H u x)=1
  by_cases h : u∈H
  · let a : H := ⟨u,h⟩
    have he : adj H u x=a*x*a⁻¹ := rfl
    rw [he,map_mul,map_inv,map_mul,hx,mul_one,mul_inv_cancel]
  have he := hu (x*adj H u x) (Or.inr ⟨u,h,x,adj H u x,rfl,rfl⟩)
  rwa [map_mul,hx,one_mul] at he

theorem absolute_kernel (ho : IsOpen (H:Set GI)) (hc : Continuous φ)
    (hu : ∀ x ∈ relations H r, φ x=1) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L) (_ : Normal ℚ L),
      ((AlgEquiv.restrictNormalHom L).comp H.subtype).ker = φ.ker := by
  let N := φ.ker.map H.subtype
  let : N.Normal := normal_ker hu
  have hh : IsOpen (φ.ker : Set H) :=
    (isOpen_discrete ({1} : Set (Digit n))).preimage hc
  have hn : IsOpen (N : Set GI) := ho.isOpenMap_subtype_val _ hh
  let L := fixedField N
  have he : L.fixingSubgroup=N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen hn⟩
  let : Normal ℚ L := by dsimp only [L];infer_instance
  refine ⟨L,finite_fixed hn,inferInstance,?_⟩
  ext x
  change x.val∈(AlgEquiv.restrictNormalHom L).ker ↔ _
  rw [L.restrictNormalHom_ker,he]
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [←show y=x from Subtype.ext he]
  exact fun hx => ⟨x,hx,rfl⟩

theorem inertia_power (ho : IsOpen (H:Set GI)) (hc : Continuous φ)
    (hu : ∀ x ∈ relations H r, φ x=1)
    (hp : r.Prime) (h2 : ¬r∣2) (hs : ∀ g : GI, AbsoluteFrob r g → g∈H)
    {τ : H} (ht : AtInertia r τ.val) : (φ τ)^(r-1)=1 := by
  have : Fact r.Prime := ⟨hp⟩
  obtain ⟨L,hL,hN,hker⟩ := absolute_kernel ho hc hu
  let π : H →* (L ≃ₐ[ℚ] L) := (AlgEquiv.restrictNormalHom L).comp H.subtype
  have he (u v : H) : π u=π v ↔ φ u=φ v := by
    rw [←inv_mul_eq_one,←map_inv,←map_mul,←MonoidHom.mem_ker,show π.ker=φ.ker from hker,
      MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  obtain ⟨Q,hQ,hq,hτ⟩ := ht
  obtain ⟨g,hg⟩ := abs_frob_at (p:=r) Q
  let σ : H := ⟨g,hs g ⟨Q,hQ,hq,hg⟩⟩
  let k := FractionRing (ZI ⧸ Q)
  let : CharP k r := IsFractionRing.charP (ZI ⧸ Q) r
  let κ := algebraMap (ZI ⧸ Q) k
  let ρ := (κ.comp (Ideal.Quotient.mk Q)).comp (algebraMap (𝓞 L) ZI)
  have hn : (2:k)≠0 := by simpa using mt (CharP.cast_eq_zero_iff k r 2).mp h2
  have hi : ∀ x, ρ (sigmaInt (π τ) x)=ρ x := by
    intro x
    simp only [ρ,π,RingHom.comp_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
      restrict_integer,hτ]
  have hr : ∀ x, ρ (sigmaInt (π σ) x)=ρ x^r := by
    intro x
    simp only [ρ,π,σ,RingHom.comp_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
      restrict_integer,hg,map_pow]
  have hst : π σ*π τ=π τ*π σ := by
    rw [←map_mul,←map_mul,he,map_mul,map_mul,mul_comm]
  have ht' : (π τ)^(2^n:ℕ)=1 := by
    rw [←map_pow,←map_one π,he,map_pow,map_one]
    have hcard : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : φ τ ^ Nat.card (Digit n)=1 := pow_card_eq_one'
    rwa [hcard] at hh
  rw [←map_pow,←map_one φ,←he,map_pow,map_one]
  exact ReciprocalSums.TameRamification.finite_tame hp.pos hn hr hi hst ht'

end ReciprocalSums.RayClassGroups
