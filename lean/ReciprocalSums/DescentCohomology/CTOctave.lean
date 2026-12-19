import ReciprocalSums.DescentCohomology.CTInduce
import ReciprocalSums.DescentCohomology.CTBoth

/-!
# Counting the real places and support above the same cyclic quartic cut

The first layer inside the cyclic quartic extension is the old field in
the labels. Every old odd place has at least one lift, and the moving
prime has eight distinct lifts disjoint from all of them.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Quartet
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Decomposition ReciprocalSums.DescentCohomology.Tame ReciprocalSums.TateModule
open scoped Pointwise Classical Topology

variable {K L W : IntermediateField ℚ AA}
  {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {N n p d : ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}
  {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}

theorem quartic_field (ho : IsOpen (K.fixingSubgroup : Set GI))
    (hθ : Visible K.fixingSubgroup S θ) :
    ∃ (W : IntermediateField ℚ AA) (_ : NumberField W),
      Cut ρ (ind (dir ρ θ 2)) W := by
  have hopen : IsOpen (((shave 2).comp θ).ker : Set K.fixingSubgroup) :=
    ((shave_cont 2).comp hθ.1).isOpen_preimage _ (isOpen_discrete ({1}:Set (Digit 2)))
  obtain ⟨W,hW,hle,hf⟩ := open_field ho hopen
  exact ⟨W,hW,hle,fun σ => (ind_zero (ξ:=dir ρ θ 2) σ).trans (hf (ρ σ))⟩

theorem on_four (he : Intertwines i ρ) (hc : Cut ρ (ind (dir ρ θ 2)) W)
    (u : K.fixingSubgroup) :
    shave 2 (θ u)=1 ↔ u.val∈W.fixingSubgroup := by
  obtain ⟨σ,rfl⟩ := he.bijective.2 u
  exact (ind_zero (ξ:=dir ρ θ 2) σ).symm.trans (hc.2 σ)

theorem normal_four [hn : K.fixingSubgroup.Normal] (he : Intertwines i ρ)
    (hc : Cut ρ (ind (dir ρ θ 2)) W) (hθ : Visible K.fixingSubgroup S θ) :
    W.fixingSubgroup.Normal := by
  constructor
  intro x hx y
  have hx' : x∈K.fixingSubgroup := fixingSubgroup_le hc.1 hx
  let u : K.fixingSubgroup := ⟨x,hx'⟩
  let v : K.fixingSubgroup := ⟨y*x*y⁻¹,hn.conj_mem x hx' y⟩
  have h₀ := (on_four he hc u).mpr hx
  apply (on_four he hc v).mp
  by_cases h : y∈K.fixingSubgroup
  · let w : K.fixingSubgroup := ⟨y,h⟩
    rw [show v=w*u*w⁻¹ from Subtype.ext rfl,character_conj,h₀]
  rw [hθ.2.2.1 y h u v rfl,map_inv,h₀,inv_one]

theorem degree_eight (he : Intertwines i ρ)
    (hc : Cut ρ (ind (dir ρ θ 2)) W) (hθ : Visible K.fixingSubgroup S θ)
    (hK : K.fixingSubgroup.index=2) : W.fixingSubgroup.index=8 := by
  have htwo : W.fixingSubgroup.relIndex K.fixingSubgroup=4 := by
    have hev : W.fixingSubgroup.subgroupOf K.fixingSubgroup=((shave 2).comp θ).ker :=
      SetLike.ext fun u => (on_four he hc u).symm
    have hs : Function.Surjective ((shave 2).comp θ) := by
      intro t
      obtain ⟨v,hv⟩ := shave_onto 2 t
      obtain ⟨u,rfl⟩ := hθ.2.1 v
      exact ⟨u,hv⟩
    rw [Subgroup.relIndex,hev,Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr hs,Subgroup.card_top]
    change Nat.card (Multiplicative (ZMod (2^2)))=4
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    norm_num
  rw [←Subgroup.relIndex_mul_index (fixingSubgroup_le hc.1),htwo,hK]

theorem over_first (he : Intertwines i ρ) (hl : Cut ρ (bit ρ θ) L)
    (hc : Cut ρ (ind (dir ρ θ 2)) W) : L≤W := by
  conv_rhs => rw [←InfiniteGalois.fixedField_fixingSubgroup W]
  intro a ha
  apply (mem_fixedField_iff _ _).mpr
  intro x hx
  let u : K.fixingSubgroup := ⟨x,fixingSubgroup_le hc.1 hx⟩
  have h₀ := (on_four he hc u).mpr hx
  have hh : phase θ u=0 := by
    change digits 2 (θ u).toAdd=0 at h₀
    rw [phase,digits,←PadicInt.cast_toZModPow (p:=2) 1 2 (by decide) (θ u).toAdd]
    rw [show PadicInt.toZModPow 2 (θ u).toAdd=0 from h₀,ZMod.cast_zero]
  exact (mem_fixingSubgroup_iff L x).mp ((cut_on he hl u).mp hh) _ ha

variable [NumberField W]

theorem infinity_eight (hi : W.fixingSubgroup.index=8) :
    4 ≤ Fintype.card (InfinitePlace W) := by
  rw [←IntermediateField.finrank_eq_fixingSubgroup_index] at hi
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hf := InfinitePlace.card_add_two_mul_card_eq_rank W
  omega

theorem eight_places [K.fixingSubgroup.Normal]
    (he : Intertwines i ρ) (hc : Cut ρ (ind (dir ρ θ 2)) W)
    (hθ : Visible K.fixingSubgroup S θ) (hK : K.fixingSubgroup.index=2) {δ : ZI}
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ)
    (hp : p.Prime) (ho : ¬p∣2) (hd : ¬p∣d)
    (x : K.fixingSubgroup) (hf : AbsoluteFrob p x.val) (hv : shave 2 (θ x)=1) :
    Nat.card (Above W p)=8 := by
  let : W.fixingSubgroup.Normal := normal_four he hc hθ
  obtain ⟨Q,hQ,hq,hf⟩ := hf
  have hi : ∀ g, InQ Q g → g∈W.fixingSubgroup := by
    intro g hg
    have hI : AtInertia p g := ⟨Q,hQ,hq,hg⟩
    have hgc : g∈K.fixingSubgroup := by
      rw [hb]
      change g • δ=δ
      exact hI.root ho hd ⟨-δ,by rw [mul_neg,←sq,hδ,neg_neg]⟩
        (by rw [hδ,smul_neg,i_nat])
    let y : K.fixingSubgroup := ⟨g,hgc⟩
    apply (on_four he hc y).mp
    rw [hθ.2.2.2.1 y ⟨hgc,p,hp,ho,hI⟩,map_one]
  rw [split_count hp (show At p Q x.val from hf) ((on_four he hc x).mp hv) hi,
    degree_eight he hc hθ hK]

variable [NumberField L]

theorem lift_places [Algebra L W] (w : OddPlaces L N) :
    ∃ a : Place W, a.asIdeal.under (𝓞 L)=w.val.asIdeal ∧
      (N:𝓞 W)∈a.asIdeal ∧ (2:𝓞 W)∉a.asIdeal := by
  obtain ⟨P,hP,he⟩ := w.val.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S:=𝓞 W) (by simp)
  have hv : P≠⊥ := by
    intro hP'
    rw [hP',Ideal.under_bot] at he
    exact w.val.ne_bot he.symm
  have hh : (N:𝓞 W)∈P := by
    have h := w.property.1
    rwa [←he,mem_under,map_natCast] at h
  have hh' : (2:𝓞 W)∉P := by
    have h := w.property.2
    rwa [←he,mem_under,map_ofNat] at h
  exact ⟨⟨P,hP,hv⟩,he,hh,hh'⟩

theorem support_size (hN : N≠0) (hp : p.Prime) (ho : ¬p∣2) (hf : ¬p∣N)
    (hl : L≤W) (hs : Nat.card (Above W p)=8) :
    Nat.card (OddPlaces L N)+8 ≤ Nat.card (OddPlaces W (N*p)) := by
  let : Algebra L W := (IntermediateField.inclusion hl).toRingHom.toAlgebra
  let : Finite (OddPlaces L N) := Label.finite_places hN
  let : Finite (OddPlaces W (N*p)) := Label.finite_places (mul_ne_zero hN hp.ne_zero)
  let : Finite (Above W p) := Nat.finite_of_card_ne_zero (by rw [hs];decide)
  choose f hfe hfu hfo using fun w : OddPlaces L N => lift_places (W:=W) w
  let old (w : OddPlaces L N) : OddPlaces W (N*p) :=
    ⟨f w,by rw [Nat.cast_mul]; exact (f w).asIdeal.mul_mem_right _ (hfu w),hfo w⟩
  let fresh (w : Above W p) : OddPlaces W (N*p) :=
    ⟨w.val,by rw [Nat.cast_mul];exact w.val.asIdeal.mul_mem_left _ w.property,by
      exact fun h => ho ((divides w.val hp w.prop 2).mp (by simpa using h))⟩
  have hs' (w : OddPlaces L N) (a : Above W p) : old w≠fresh a := by
    intro h
    have he : f w=a.val := congrArg Subtype.val h
    exact hf ((divides a.val hp a.prop N).mp (he ▸ hfu w))
  have hi : Function.Injective (Sum.elim old fresh) := by
    rintro (x|x) (y|y) h
    · have he : f x=f y := congrArg Subtype.val h
      have hh := congrArg (fun t : Place W => t.asIdeal.under (𝓞 L)) he
      change (f x).asIdeal.under (𝓞 L)=(f y).asIdeal.under (𝓞 L) at hh
      rw [hfe,hfe] at hh
      exact congrArg Sum.inl (Subtype.ext (HeightOneSpectrum.ext hh))
    · exact (hs' _ _ h).elim
    · exact (hs' _ _ h.symm).elim
    · have he : x.val=y.val := congrArg (fun a : OddPlaces W (N*p) => a.val) h
      exact congrArg Sum.inr (Subtype.ext he)
  have hc := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_sum,hs] at hc

theorem plus_two (hN : N≠0)
    (huv : ∃ u v : Place W, u≠v ∧ (2:𝓞 W)∈u.asIdeal ∧ (2:𝓞 W)∈v.asIdeal) :
    ∃ U : Finset (Place W), U.card=Nat.card (OddPlaces W N)+2 ∧
      ∀ w∈U, (2:𝓞 W)*N∈w.asIdeal := by
  let : Finite (OddPlaces W N) := Label.finite_places hN
  let := Fintype.ofFinite (OddPlaces W N)
  let J := Finset.univ.image (Subtype.val : OddPlaces W N → Place W)
  have hc : J.card=Nat.card (OddPlaces W N) := by
    unfold J
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_univ,Nat.card_eq_fintype_card]
  have hm (w) (hw : w∈J) : (N:𝓞 W)∈w.asIdeal ∧ (2:𝓞 W)∉w.asIdeal := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
    exact y.prop
  obtain ⟨u,v,huv,hu,hv⟩ := huv
  have hu' : u∉J := fun h => (hm _ h).2 hu
  have hv' : v∉J := fun h => (hm _ h).2 hv
  refine ⟨insert u (insert v J),?_,?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [huv,hu']),
      Finset.card_insert_of_notMem hv',hc]
  intro w h
  rcases Finset.mem_insert.mp h with h|h
  · subst w; exact u.asIdeal.mul_mem_right _ hu
  rcases Finset.mem_insert.mp h with h|h
  · subst w; exact v.asIdeal.mul_mem_right _ hv
  exact w.asIdeal.mul_mem_left _ (hm _ h).1

open ReciprocalSums.QuadraticOrders

/-- At the same marked prime as the two geometric rows, each scalar copy
has binary size at least the old number of labels plus eight. -/
theorem actual_size [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] {δ ω : 𝓞 K}
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hK : K.fixingSubgroup.index=2)
    (hop : IsOpen (K.fixingSubgroup : Set GI)) (hz : Separated ρ F) (hn : 2≤n)
    (hl : Cut ρ (bit ρ θ) L)
    (hd : d.Prime) (hm : d%16=7)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hN : N≠0) (hp : p.Prime) (ho : ¬p∣2) (hp' : ¬p∣d) (hf : ¬p∣N)
    (x : K.fixingSubgroup) (hfr : AbsoluteFrob p x.val) (hv : shave 2 (θ x)=1)
    [Finite (Tame.Scalar 3 (series (dir ρ θ n)) ρ (N*p) F)] :
    2^(Nat.card (OddPlaces L N)+8) ≤
      Nat.card (Tame.Scalar 3 (series (dir ρ θ n)) ρ (N*p) F) := by
  obtain ⟨W,hW,hc⟩ := quartic_field (ρ:=ρ) hop hθ
  have hδ' : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by
    rw [←map_pow,hδ,map_neg,map_natCast]
  have hi := infinity_eight (degree_eight he hc hθ hK)
  have hs := eight_places he hc hθ hK hδ' hb hp ho hp' x hfr hv
  have hh := support_size hN hp ho hf (over_first he hl hc) hs
  let : Algebra K W := (IntermediateField.inclusion hc.1).toRingHom.toAlgebra
  obtain ⟨hu,hv⟩ := dyadic_norm hd (by omega : d%8=7) hδ hw
  obtain ⟨U,hU,hU'⟩ := plus_two (W:=W) (mul_ne_zero hN hp.ne_zero) (two_places hu hv)
  have h₀ := lower he hρ hθ hz hn hc U hU'
  have hpow : 2^((Nat.card (OddPlaces L N)+8)+6) ≤
      (2:ℕ)^(Fintype.card (InfinitePlace W)+U.card) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hpow
  omega

end ReciprocalSums.DescentCohomology.Quartet
end
