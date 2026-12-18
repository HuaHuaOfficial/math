import AstraOneUnitControl

/-! The full unit quotient detects all finite anticyclotomic
abelian quotients. In particular restriction to just one dyadic
inertia group determines the global action. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

variable {H : Subgroup GI} {ω : ZI} {θ : H →* Dyadic} {η : ℤ_[2]ˣ →* Dyadic}
  {D : H →* ℤ_[2]ˣ} {n : ℕ}

def MaximalDirection (D : H →* ℤ_[2]ˣ) : Prop :=
  ∀ (n : ℕ) (B : Type) [CommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B],
    (∀ y : B, y^(2^n:ℕ)=1) → ∀ φ : H →* B, Anti φ →
      ∃! u : (ZMod (2^(n+2)))ˣ →* B, φ=u.comp ((unitLevel n).comp D)

theorem OneSide.maximal {δ : ZI} [hn : (base δ).Normal] (A : OneSide δ ω)
    {d : ℕ} (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {φ : base δ →* Dyadic} (hc : Reversed φ) (hs : Function.Surjective φ)
    (h : LocalFormula ω φ η) :
    MaximalDirection (h.1.signed φ) := by
  intro n B _ _ _ _ hp f hf
  apply factor_unique ((unitLevel n).comp (h.1.signed φ))
    ((unitLevel_onto n).comp (h.signed_surj hm hr rfl)) f
  intro x hx
  exact A.unit_controls hd hm hr hc hs h.1 hp hf (congrArg Units.val hx)

theorem MaximalDirection.at_one_prime (h : MaximalDirection D)
    {Q : Ideal ZI} (hs : Function.Surjective (D.comp (localInertia Q H).subtype))
    {B : Type} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (hp : ∀ y : B, y^(2^n:ℕ)=1)
    {φ ψ : H →* B} (hφ : Anti φ) (hψ : Anti ψ)
    (he : ∀ x ∈ localInertia Q H, φ x=ψ x) : φ=ψ := by
  obtain ⟨a,ha,_⟩ := h n B hp φ hφ
  obtain ⟨b,hb,_⟩ := h n B hp ψ hψ
  apply MonoidHom.ext
  intro x
  obtain ⟨y,hy⟩ := hs (D x)
  have ht := he y.val y.property
  change D y.val=D x at hy
  simp only [ha,hb,MonoidHom.comp_apply,hy] at ht
  rw [ha,hb]
  exact ht

theorem unitLevel_cont (n : ℕ) : Continuous (unitLevel n) := by
  refine continuous_of_open_subgroup _ (V:=(unitLevel n).ker) ?_ le_rfl
  have hc : Continuous (digits (n+2)) := shave_cont _
  have he : ((unitLevel n).ker:Set ℤ_[2]ˣ)=
      (fun u : ℤ_[2]ˣ => digits (n+2) u.val) ⁻¹' {1} := by
    ext u
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [he]
  exact (isOpen_discrete _).preimage (hc.comp Units.continuous_val)

theorem unitLevel_power (n : ℕ) (v : (ZMod (2^(n+2)))ˣ) : v^(2^(n+1):ℕ)=1 := by
  obtain ⟨u,rfl⟩ := unitLevel_onto n v
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (digits (n+2) u.val)^(2^(n+1):ℕ)=1
  rw [←map_pow,pow_succ' (2:ℕ) n,pow_mul]
  exact lower_unity (by omega : n+2≤n+3) (square_power _ _)

theorem MaximalDirection.at_one_prime_units (h : MaximalDirection D)
    {Q : Ideal ZI} (hs : Function.Surjective (D.comp (localInertia Q H).subtype))
    {φ ψ : H →* ℤ_[2]ˣ} (hφ : Anti φ) (hψ : Anti ψ)
    (he : ∀ x ∈ localInertia Q H, φ x=ψ x) : φ=ψ := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have ha := h.at_one_prime hs (unitLevel_power n) (hφ.comp _ (unitLevel_cont n))
    (hψ.comp _ (unitLevel_cont n)) (by intro y hy;rw [MonoidHom.comp_apply,
      MonoidHom.comp_apply,he y hy])
  have hb : digits (n+2) (φ x).val=digits (n+2) (ψ x).val :=
    congrArg Units.val (DFunLike.congr_fun ha x)
  exact (digit_ratio _ _ n).mp
    (lower_unity (by omega : n≤n+2) ((digit_ratio _ _ _).mpr hb))

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.maximal
#print axioms G5.AstraOnePlace.MaximalDirection.at_one_prime
#print axioms G5.AstraOnePlace.MaximalDirection.at_one_prime_units
