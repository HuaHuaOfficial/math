import ReciprocalSums.DescentCohomology.CTCensus
import ReciprocalSums.DescentCohomology.CTGeneration
import ReciprocalSums.ScalarActions.Character

/-!
# The actual one-coordinate strict and relaxed character counts

The support is exactly the inertia set in the placed problem. In particular
the ramified prime of K is not inserted into the old-prime allowance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.First
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support
open ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Wires
open scoped Pointwise Classical Topology

variable {K : IntermediateField ℚ AA} [NumberField K] {i : AA ≃ₐ[K] Ω K}
  {ρ : Γ K →* K.fixingSubgroup} {d N r : ℕ} {δ : ZI} {F : K →+* ℚ_[2]}
  {S : Finset ℕ}

theorem of_supported (he : Intertwines i ρ)
    (z : Classes K) (hz : ∀ w : Place K, (2:𝓞 K)*N∉w.asIdeal → V w z=1) :
    ∀ τ∈away ρ N, squareEquiv K z τ=1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Squares K) z
  obtain ⟨u,hu,hx,ha⟩ := cuts_character x
  let q := ReciprocalSums.TameSymbols.bits (character x)
  have hr : Ray ρ 0 q (i.symm u) := by
    refine ⟨(map_ne_zero_iff _ i.symm.injective).mpr hu,fun σ _=>?_⟩
    apply i.injective
    rw [he,map_mul,i.apply_symm_apply,ha,←bits_sign]
    change sgnB K (q σ)*u = i (sgnB ℚ (q σ))*u
    unfold sgnB
    split <;> simp
  have hp : (i.symm u)^2=((x:K):AA) := by
    rw [←map_pow,hx]
    exact i.symm.commutes (x:K)
  have hc : Cut ρ 0 K := ⟨le_rfl,fun σ=>⟨fun _=>(ρ σ).prop, fun _=>rfl⟩⟩
  intro σ hσ
  have h : q σ=0 := lower_ram (N:=N)
    (fun w hw=>(val_mod_iff w x).mp (hz w hw)) hc hr hp (fun _ _=>rfl) σ hσ
  change character x σ=1
  by_contra hn
  have hh : q σ=1 := ite_eq_right hn
  exact zero_ne_one (h.symm.trans hh)

omit [NumberField K] in
theorem outside_away (hS : ∀ p∈S,p.Prime ∧ ¬p∣2) :
    outside ρ r S ⊆ away ρ (r*∏p∈S,p) := by
  simpa only [plain,unram,away,Nat.cast_mul,mul_assoc] using
    (subset_plain (ρ:=ρ) (r:=r) hS)

theorem scalar_onto (he : Intertwines i ρ) (hS : ∀ p∈S,p.Prime ∧ ¬p∣2)
    (hf : Function.Bijective (ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F)) (r : ℕ)
    (η : Quad ℚ_[2]) : ∃ χ : Quad K,
      (∀ g∈outside ρ r S,χ g=1) ∧ ∀ σ,χ (resGal F σ)=η σ := by
  obtain ⟨χ,⟨⟨x,hx,rfl⟩,hh⟩,_⟩ := character_unique F hf η
  refine ⟨squareEquiv K x,fun g hg=>?_,fun σ=>?_⟩
  · exact of_supported he x (fun w hw=>hx w
      (show (2:𝓞 K)∉w.asIdeal from fun hv=>hw (w.asIdeal.mul_mem_right _ hv)))
      g (outside_away hS hg)
  · exact DFunLike.congr_fun hh σ

abbrev ScalarKer (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ) (F:K→+*ℚ_[2]) :=
  {χ:Quad K // (∀g∈outside ρ r S,χ g=1) ∧ ∀s,χ (resGal F s)=1}

theorem scalar_upper (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hS : ∀ p∈S,p.Prime ∧ ¬p∣2) (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ)
    (hf : Function.Injective (ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F))
    (U : Finset (Place K))
    (hu : ∀w: Place K, ((r*∏p∈S,p : ℕ):𝓞 K)∈w.asIdeal → (2:𝓞 K)∉w.asIdeal → w∈U) :
    Finite (ScalarKer ρ r S F) ∧ Nat.card (ScalarKer ρ r S F)≤2^U.card := by
  let B := ScalarKer ρ r S F
  let z : B → Classes K := fun χ=>(squareEquiv K).symm χ.val
  have hz (χ:B) : squareEquiv K (z χ)=χ.val := (squareEquiv K).apply_symm_apply _
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by rw [hb]; exact base_open _
  have hs (χ:B) : Wires.Bit (plain ρ r S) F (ReciprocalSums.TameSymbols.bits χ.val) := by
    refine ⟨bits_char _,fun τ ht=>?_,fun σ=>ite_eq_left (χ.prop.2 σ)⟩
    exact ite_eq_left (off_generates he.bijective hS hδ hb
      (V:=χ.val.toMonoidHom.ker) (fun τ h=>χ.prop.1 τ h) ht)
  have hq (χ:B) := Wires.support (N:=∏p∈S,p) (r:=r) ho he hρ (hs χ) (z χ)
    (by intro σ; rw [hz])
  let t : B → (↥U→ZMod 2) := fun χ v => (V v.val (z χ)).toAdd
  have hi : Function.Injective t := by
    intro χ ψ hh
    have hh' : z χ / z ψ ∈ ReciprocalSums.Arithmetic.Scalar.Dyadic (𝓞 K) K := by
      intro v hv
      change V v (z χ / z ψ)=1
      rw [map_div,div_eq_one]
      by_cases h : ((r*∏p∈S,p:ℕ):𝓞 K)∈v.asIdeal
      · exact congrArg Multiplicative.ofAdd (congrFun hh ⟨v,hu v h hv⟩)
      have hm : (2:𝓞 K)*r*((∏p∈S,p:ℕ):𝓞 K)∉v.asIdeal := by
        rw [mul_assoc,←Nat.cast_mul]
        exact fun h' => h ((v.isPrime.mem_or_mem h').resolve_left hv)
      exact ((hq χ).2 v hm).trans ((hq ψ).2 v hm).symm
    have heq : ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F ⟨z χ/z ψ,hh'⟩=1 := by
      change classPush F (z χ/z ψ)=1
      rw [map_div,(hq χ).1,(hq ψ).1,div_one]
    have hz' : z χ=z ψ := div_eq_one.mp (congrArg Subtype.val (hf (heq.trans (map_one _).symm)))
    exact Subtype.ext ((hz χ).symm.trans ((congrArg (squareEquiv K) hz').trans (hz ψ)))
  have ht := Nat.card_le_card_of_injective t hi
  have hc : Nat.card (↥U→ZMod 2)=2^U.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_coe]
  rw [hc] at ht
  exact ⟨Finite.of_injective t hi,ht⟩

theorem scalar_lower (he : Intertwines i ρ) (hS : ∀ p∈S,p.Prime ∧ ¬p∣2)
    (hf : Function.Bijective (ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F))
    (h8 : Nat.card (ReciprocalSums.Arithmetic.Scalar.Dyadic (𝓞 K) K)=8)
    (U : Finset (Place K))
    (hu : ∀w∈U,(2:𝓞 K)*((r*∏p∈S,p:ℕ):𝓞 K)∈w.asIdeal) [Finite (ScalarKer ρ r S F)] :
    2^(Fintype.card (InfinitePlace K)+U.card) ≤ Nat.card (ScalarKer ρ r S F)*8 := by
  let N := r*∏p∈S,p
  let D := ReciprocalSums.Arithmetic.Scalar.Dyadic (𝓞 K) K
  let _ : Finite D := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  let a := Equiv.ofBijective _ hf
  let j : Classes K → D := fun z=>a.symm (classPush F z)
  obtain ⟨W,hw,hW⟩ := support_lower K U
  let z : ↥W→Classes K := fun w=>w.val/(j w.val).val
  have hz (w:↥W) : classPush F (z w)=1 := by
    rw [show z w=w.val/(j w.val).val from rfl,map_div,div_eq_one]
    exact (a.apply_symm_apply (classPush F w.val)).symm
  have hP (w:↥W) (v:Place K) (hv:(2:𝓞 K)*N∉v.asIdeal) : V v (z w)=1 := by
    rw [show z w=w.val/(j w.val).val from rfl,map_div,div_eq_one]
    have h₁ : V v w.val=1 := hW _ w.prop v (fun h=>hv (hu v h))
    have h₂ : V v (j w.val).val=1 :=
      (j w.val).prop v (show (2:𝓞 K)∉v.asIdeal from fun h=>hv (v.asIdeal.mul_mem_right _ h))
    exact h₁.trans h₂.symm
  let code : ↥W → ScalarKer ρ r S F := fun w=>⟨squareEquiv K (z w),
    fun τ h=>of_supported he _ (hP w) τ (outside_away hS h),fun σ=>by
      have h : ReciprocalSums.Selmer.restrict F (squareEquiv K (z w))=1 := by
        rw [restrict_class,hz,map_one]
      exact DFunLike.congr_fun h σ⟩
  let t : ↥W → ScalarKer ρ r S F × D := fun w=>(code w,j w.val)
  have hi : Function.Injective t := by
    intro x y h
    have h₁ : z x=z y := (squareEquiv K).injective
      (congrArg Subtype.val (congrArg Prod.fst h))
    have h₂ : j x.val=j y.val := congrArg Prod.snd h
    unfold z at h₁
    rw [h₂] at h₁
    apply Subtype.ext
    have hh:=congrArg (fun z:Classes K=>z*(j y.val).val) h₁
    simpa only [div_mul_cancel] using hh
  have hle:=Nat.card_le_card_of_injective t hi
  rw [Nat.card_prod,show Nat.card ↥D=8 from h8,Nat.card_eq_fintype_card,Fintype.card_coe,hw] at hle
  exact hle

theorem scalar_count (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hS : ∀ p∈S,p.Prime ∧ ¬p∣2) (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ)
    (hf : Function.Bijective (ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F))
    (h8 : Nat.card (ReciprocalSums.Arithmetic.Scalar.Dyadic (𝓞 K) K)=8)
    (huv : ∃u v:Place K, u≠v ∧ (2:𝓞 K)∈u.asIdeal ∧ (2:𝓞 K)∈v.asIdeal)
    (hr : r≠0) :
    Nat.card (ScalarKer ρ r S F)=2^Nat.card (OddPlaces K (r*∏p∈S,p)) := by
  let N := r*∏p∈S,p
  have hN : N≠0 := mul_ne_zero hr
    (Finset.prod_ne_zero_iff.mpr fun p hp=>(hS p hp).1.ne_zero)
  have h : (span {(N : 𝓞 K)} : Ideal (𝓞 K))≠0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN)
  have hv := Ideal.finite_factors h
  simp_rw [Ideal.dvd_span_singleton] at hv
  let V := {w : Place K | (N:𝓞 K)∈w.asIdeal ∧ (2:𝓞 K)∉w.asIdeal}
  have hV : V.Finite := hv.subset fun _ hh => hh.1
  let U := hV.toFinset
  have hU (w) : w∈U ↔ (N:𝓞 K)∈w.asIdeal ∧ (2:𝓞 K)∉w.asIdeal := hV.mem_toFinset
  have hc' : Nat.card (OddPlaces K (r*∏p∈S,p))=U.card := by
    change Nat.card V=U.card
    have hV' : V=↑U := hV.coe_toFinset.symm
    rw [hV']
    change Nat.card ↥U=U.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc']
  obtain ⟨hfin,hhi⟩ := scalar_upper (r:=r) he hρ hS hδ hb hf.1 U
    (fun w hw h₂ => (hU w).mpr ⟨hw,h₂⟩)
  obtain ⟨u,v,huv,hu,hw⟩ := huv
  have hu' : u∉U := fun h => ((hU _).mp h).2 hu
  have hw' : v∉U := fun h => ((hU _).mp h).2 hw
  let T := insert u (insert v U)
  have hT : T.card=U.card+2 := by
    rw [show T=insert u (insert v U) from rfl,
      Finset.card_insert_of_notMem (by simp [huv,hu']),Finset.card_insert_of_notMem hw']
  have hlo : 2^(Fintype.card (InfinitePlace K)+T.card) ≤ Nat.card (ScalarKer ρ r S F)*8 := by
    apply scalar_lower he hS hf h8 T
    intro w hm
    rcases Finset.mem_insert.mp hm with h|h
    · subst w;exact u.asIdeal.mul_mem_right _ hu
    rcases Finset.mem_insert.mp h with h|h
    · subst w;exact v.asIdeal.mul_mem_right _ hw
    exact w.asIdeal.mul_mem_left _ ((hU w).mp h).1
  have h₀ := Fintype.card_pos (α:=InfinitePlace K)
  have hpow : 2^(U.card+3)≤(2:ℕ)^(Fintype.card (InfinitePlace K)+T.card) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hpow
  exact Nat.le_antisymm hhi (by omega)

open ReciprocalSums.QuadraticOrders ReciprocalSums.Primary
open ReciprocalSums.EllipticCurves.Center (cutField)
theorem cut_scalar {χ : Quad ℚ} (hp : d.Prime) (hm : d%16=7) (hp7 : 7<d)
    (hχ : Cuts (-(d:ℚ)) χ)
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    (he : Intertwines i ρ) (hc : Continuous ρ)
    (hS : ∀ p∈S,p.Prime ∧ ¬p∣2) (hr : r≠0) (F : cutField χ →+* ℚ_[2]) :
    letI := cut_number_field hχ
    Nat.card (ScalarKer ρ r S F)=2^Nat.card (OddPlaces (cutField χ) (r*∏p∈S,p)) ∧
    ∀η:Quad ℚ_[2], ∃ φ:Quad (cutField χ),
      (∀g∈outside ρ r S,φ g=1) ∧ ∀s, φ (resGal F s)=η s := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨a,ha⟩ := cut_root hχ
  obtain ⟨t,ω,_,ht,hw⟩ := integral_pair (by omega : d%4=3) ha
  obtain ⟨hu,hv⟩ := dyadic_norm hp (by omega : d%8=7) ht hw
  obtain ⟨_,_,h8,_,hf⟩ := cut_localization hp hm hp7 hχ
  have hδ : (algebraMap (𝓞 (cutField χ)) ZI t)^2= -(d:ZI) := by
    rw [←map_pow,ht,map_neg,map_natCast]
  have hb := (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hδ).symm
  exact ⟨scalar_count he hc hS hδ hb (hf F) h8 (two_places hu hv) hr,
    scalar_onto he hS (hf F) r⟩

end ReciprocalSums.DescentCohomology.First
end
