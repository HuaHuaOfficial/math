import AstraOneCoherent

/-! An actual continuous two-adic character, normalized on one
specified element, obtained from the compatible finite characters. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Filter AstraTate
open scoped Classical Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : G} {I : Set G}

abbrev Dyadic := Multiplicative ℤ_[2]

omit [Group G] [IsTopologicalGroup G] in
theorem digit_cont (f : G → ℤ_[2]) (h : ∀ n, Continuous (fun g => digits n (f g))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  have ht : ∀ᶠ y in 𝓝 x, digits n (f y)=digits n (f x) :=
    (h n).continuousAt.preimage_mem_nhds ((isOpen_discrete {digits n (f x)}).mem_nhds (Set.mem_singleton _))
  filter_upwards [ht] with y hy
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hy

omit [IsTopologicalGroup G] in
theorem onto_unit [CompactSpace G] (φ : G →* Dyadic)
    (hc : Continuous φ) (h : IsUnit (φ s).toAdd) : Function.Surjective φ := by
  obtain ⟨u,hu⟩ := h
  let f := fun g : G => (φ g).toAdd * ↑(u⁻¹)
  have h₁ : Continuous (fun g => (φ g).toAdd) := hc
  have hf : Continuous f := h₁.mul continuous_const
  have hi : Set.range (Nat.cast : ℕ → ℤ_[2]) ⊆ Set.range f := by
    rintro _ ⟨n,rfl⟩
    refine ⟨s^n,?_⟩
    change (φ (s^n)).toAdd * ↑(u⁻¹) = _
    rw [map_pow]
    change (n • (φ s).toAdd) * ↑(u⁻¹) = _
    rw [nsmul_eq_mul,←hu,mul_assoc,Units.mul_inv,mul_one]
  intro y
  have he := closure_minimal hi (isCompact_range hf).isClosed
  obtain ⟨g,hg⟩ := he (PadicInt.denseRange_natCast (y.toAdd * ((u⁻¹:ℤ_[2]ˣ):ℤ_[2])))
  exact ⟨g,Multiplicative.toAdd.injective ((u⁻¹).isUnit.mul_right_cancel hg)⟩

theorem HasLayers.dyadic [CompactSpace G]
    (h : HasLayers I) (hi : Stable I) (hs : TestAt I s) :
    ∃ φ : G →* Dyadic, Continuous φ ∧ (∀ i ∈ I, φ i=1) ∧
      φ s=Multiplicative.ofAdd 1 ∧ Function.Surjective φ := by
  choose φ hc hu he using h.digit hi hs
  choose f hf using fun x => padic_value (fun n => (φ n x).toAdd)
    (fun n => hs.compat _ _ (hc _) (hc _) (hu _) (hu _) (he _) (he _) x)
  have hf1 : f 1 = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change digits n (f 1) = _
    rw [hf,map_one,map_zero]
    rfl
  have hfm (g k : G) : f (g*k) = f g + f k := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change digits n (f (g*k)) = digits n (f g + f k)
    rw [hf,map_add,hf,hf,map_mul]
    rfl
  let ψ : G →* Dyadic :=
    { toFun := fun g => Multiplicative.ofAdd (f g)
      map_one' := congrArg Multiplicative.ofAdd hf1
      map_mul' := fun g k => congrArg Multiplicative.ofAdd (hfm g k) }
  have hψ : Continuous ψ := by
    suffices hh : Continuous f from hh
    apply digit_cont
    intro n
    have hh : (fun g => digits n (f g)) = fun g => (φ n g).toAdd :=
      funext fun g => hf g n
    rw [hh]
    exact hc n
  have h₀ : ψ s=Multiplicative.ofAdd 1 := by
    apply congrArg Multiplicative.ofAdd
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change digits n (f s) = _
    rw [hf,he,map_one (PadicInt.toZModPow n)]
    rfl
  refine ⟨ψ,hψ,?_,h₀,onto_unit (s:=s) ψ hψ (by rw [h₀];exact isUnit_one)⟩
  intro i hi
  change Multiplicative.ofAdd (f i)=Multiplicative.ofAdd 0
  apply congrArg Multiplicative.ofAdd
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change digits n (f i) = _
  rw [hf,hu n i hi,map_zero]
  rfl

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.onto_unit
#print axioms G5.AstraOnePlace.HasLayers.dyadic

