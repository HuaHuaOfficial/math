import ReciprocalSums.DescentCohomology.CTField
import ReciprocalSums.ScalarActions.Cut

/-!
# Exact scalar width at the first genuine quadratic field

The upper and lower bounds use the *same* action, support and dyadic
trivialization. The field label at w is the parity of the Kummer class
of the restriction to the true subgroup. No independent local choices
are needed, and no parity assumption on the class group of L is used.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.First
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two
open scoped Pointwise Classical Topology

variable {K L : IntermediateField ℚ AA} [NumberField K] [NumberField L]
  {θ : Γ K → ZMod 2} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {z : AA} {q : Γ K → ZMod 2} {N : ℕ} {F : K →+* ℚ_[2]} {s : Γ K}

theorem base_zero (ho : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hf : Function.Injective (ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F))
    (hq : Wires.Bit (away ρ 1) F q) : ∀ σ, q σ=0 := by
  have ha : Wires.Bit (Wires.unram ρ 1 1) F q := by simpa [Wires.unram,away] using hq
  obtain ⟨u,hu⟩ := bits_class hq.1
  obtain ⟨hc,hs⟩ := Wires.support ho he hρ ha u hu
  have ha' : u∈ReciprocalSums.Arithmetic.Scalar.Dyadic (𝓞 K) K := by
    intro v hv
    exact hs v (by simpa using (show (2:𝓞 K)∉v.asIdeal from hv))
  have hh : ReciprocalSums.Arithmetic.Scalar.localize (𝓞 K) F ⟨u,ha'⟩=1 := hc
  have hu' : u=1 := congrArg Subtype.val (hf (hh.trans (map_one _).symm))
  exact fun σ => (hu σ).trans ((bits_trivial _).mpr hu' σ)

abbrev Separated (ρ : Γ K →* K.fixingSubgroup) (F : K →+* ℚ_[2]) :=
  ∀ q : Γ K → ZMod 2, Wires.Bit (away ρ 1) F q → ∀ σ, q σ=0

omit [NumberField K] in
theorem local_nonzero (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hr : ∀ σ∈away ρ 1, θ σ=0) :
    ∃ σ, θ (resGal F σ)≠0 := by
  by_contra! h
  exact zero_ne_one ((hz θ ⟨hθ,hr,h⟩ s).symm.trans hs)

omit [NumberField K] in
theorem two_zero (hz : Separated ρ F) (x : Cell θ)
    (hx : quiet (away ρ 1) x) (hl : Two.localize θ F x=0) : x=0 := by
  have ha : ∀ σ, x.val.1 σ=0 := by
    apply hz
    exact ⟨x.property.1,fun σ hσ => (hx σ hσ).1,fun σ =>
      congrArg (fun y => y.val.1 σ) hl⟩
  have hb : ∀ σ, x.val.2 σ=0 := by
    apply hz
    refine ⟨⟨x.property.2.1,fun σ _ τ _ => ?_⟩,fun σ hσ => (hx σ hσ).2,fun σ =>
      congrArg (fun y => y.val.2 σ) hl⟩
    have h := x.property.2.2 σ τ
    rw [ha τ,mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  exact Subtype.ext (Prod.ext (funext ha) (funext hb))

abbrev Strict (ρ : Γ K →* K.fixingSubgroup) (θ : Γ K → ZMod 2) (N : ℕ)
    (F : K →+* ℚ_[2]) := {x : Cell θ // quiet (away ρ N) x ∧ Two.localize θ F x=0}

theorem upper (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hr : ∀ σ∈away ρ 1, θ σ=0)
    (U : Finset (Place L)) (hu : ∀ w : Place L, (N:𝓞 L)∈w.asIdeal → (2:𝓞 L)∉w.asIdeal → w∈U) :
    Finite (Strict ρ θ N F) ∧ Nat.card (Strict ρ θ N F)≤2^U.card := by
  let C := Strict ρ θ N F
  choose z hz' using fun x : C => from_cell he hθ x.val
  choose y hy using fun x : C => (hz' x).down he hc
  let code : C → (↥U → ZMod 2) :=
    fun x w => ((w.val.valuationOfNeZero (y x)).toAdd : ZMod 2)
  have hi : Function.Injective code := by
    intro x v hv
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply two_zero hz
    · apply quiet_of_restriction hs (fun σ hσ => ⟨hr σ hσ,away_conj hσ s⟩)
      intro σ hσ
      have hp := parity hc (hz' x) (hy x) (hz' v) (hy v) hr (N:=N)
        (fun τ hτ => (x.property.1 _ hτ).2.trans (v.property.1 _ hτ).2.symm)
        (fun w hw h2 => congrFun hv ⟨w,hu w hw h2⟩) σ hσ
      exact sub_eq_zero.mpr hp
    rw [map_sub,x.property.2,v.property.2,sub_zero]
  have hn := Nat.card_le_card_of_injective code hi
  have hcard : Nat.card (↥U → ZMod 2)=2^U.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_coe]
  rw [hcard] at hn
  exact ⟨Finite.of_injective code hi,hn⟩

omit [NumberField K] in
theorem smaller {σ : Γ K} (hσ : σ ∈ away ρ N) : σ ∈ away ρ 1 := by
  obtain ⟨Q,hQ,hp,hg⟩ := hσ
  refine ⟨Q,hQ,?_,hg⟩
  rw [Nat.cast_one,mul_one]
  exact fun h => hp (Q.mul_mem_right _ h)

omit [NumberField K] in
theorem loc_bits (hθ : CharOn ⊤ θ) (F : K →+* ℚ_[2]) :
    CharOn ⊤ (fun σ => θ (resGal F σ)) := by
  refine ⟨hθ.1.pre (resGal F).continuous,fun σ _ τ _ => ?_⟩
  dsimp only
  rw [map_mul]
  exact hθ.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem fiber_lower {Z : Type} [Nonempty Z]
    (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hr : ∀ σ∈away ρ 1, θ σ=0)
    [Finite (Strict ρ θ N F)]
    (x : Z → Cell θ) (hi : Function.Injective x) (hx : ∀ z, quiet (away ρ N) (x z)) :
    Nat.card Z ≤ Nat.card (Strict ρ θ N F)*32 := by
  let f := fun z => Two.localize θ F (x z)
  let b := fun z => Function.invFun f (f z)
  have hb (z : Z) : Two.localize θ F (x (b z))=Two.localize θ F (x z) :=
    Function.invFun_eq (f:=f) (b:=f z) ⟨z,rfl⟩
  let a (z : Z) : Strict ρ θ N F := ⟨x z-x (b z),by
    constructor
    · intro σ hσ
      exact ⟨sub_eq_zero.mpr ((hx z σ hσ).1.trans (hx (b z) σ hσ).1.symm),
        sub_eq_zero.mpr ((hx z σ hσ).2.trans (hx (b z) σ hσ).2.symm)⟩
    rw [map_sub,hb,sub_self]⟩
  have hin : Function.Injective (fun z => (a z,f z)) := by
    intro z w h
    have he : b z=b w := congrArg (Function.invFun f) (congrArg Prod.snd h)
    have hd : x z-x (b z)=x w-x (b w) :=
      congrArg (fun p => p.1.val) h
    rw [he] at hd
    apply hi
    simpa only [sub_add_cancel] using congrArg (fun t => t+x (b w)) hd
  obtain ⟨hfin,hle⟩ := five (loc_bits hθ F) (local_nonzero hz hθ hs hr)
  have ha := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_prod] at ha
  exact ha.trans (Nat.mul_le_mul_left _ hle)

theorem lower (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hr : ∀ σ∈away ρ 1, θ σ=0)
    (S : Finset (Place L)) (hu : ∀ w∈S, (2:𝓞 L)*N∈w.asIdeal)
    [Finite (Strict ρ θ N F)] :
    2^(Fintype.card (InfinitePlace L)+S.card)*2 ≤ Nat.card (Strict ρ θ N F)*32 := by
  obtain ⟨W,hw,hW⟩ := many L S
  have hpos := Fintype.card_pos (α:=InfinitePlace L)
  rw [NumberField.Units.rank,Nat.sub_add_cancel hpos] at hw
  have hWpos : W.Nonempty := Finset.card_pos.mp (by rw [hw]; positivity)
  let : Nonempty ↥W := by obtain ⟨w,h⟩ := hWpos;exact ⟨⟨w,h⟩⟩
  choose u hu' hu'' using fun a : ↥W => hW a.prop
  choose z q hm using fun a => make he hc hθ (u a)
  have h₀ : ∀ σ∈away ρ N, θ σ=0 := fun σ h => hr σ (smaller h)
  have hram (a : ↥W) : ∀ σ∈away ρ N, q a σ=0 := by
    refine lower_ram ?_ hc (hm a).2.1 (hm a).1 h₀
    intro w h
    rw [show (w.valuationOfNeZero (u a)).toAdd=0 from
      neg_eq_zero.mp (hu' a _ (fun h' => h (hu w h')))]
    exact dvd_zero _
  obtain ⟨x,hi,hx⟩ := family hθ hs (fun σ h => ⟨h₀ σ h,away_conj h s⟩)
    q (fun a => (hm a).2.2) hram (fun a b h => Subtype.ext
      ((hu'' a).symm.trans (((hm a).2.1.class_eq (hm b).2.1
        (hm a).1 (hm b).1 he hc h).trans (hu'' b))))
  have hl := fiber_lower hz hθ hs hr x hi hx
  rwa [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,
    Nat.card_eq_fintype_card,ZMod.card,hw] at hl

open ReciprocalSums.QuadraticOrders

/-- Two distinct places over 2 also exist upstairs, without assuming a
prescribed splitting or ramification law for the quadratic extension. -/
theorem two_places [Algebra K L] {ω : 𝓞 K}
    (h₀ : absNorm (dyadic ω)=2) (h₁ : absNorm (dyadic (1-ω))=2) :
    ∃ u v : Place L, u≠v ∧ (2:𝓞 L)∈u.asIdeal ∧ (2:𝓞 L)∈v.asIdeal := by
  have lift {t : 𝓞 K} (ht : absNorm (dyadic t)=2) :
      ∃ w : Place L, dyadic t≤w.asIdeal.under (𝓞 K) ∧ (2:𝓞 L)∈w.asIdeal := by
    have h : dyadic t≠⊤ := absNorm_eq_one_iff.not.mp (by rw [ht];decide)
    obtain ⟨P,hP,hPt⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) P
    have hp : dyadic t≤Q.under (𝓞 K) := hPt.trans_eq (Ideal.over_def Q P)
    have hq : (2:𝓞 L)∈Q := by
      have ha := hp (dyadic_two t)
      rwa [mem_under,map_ofNat] at ha
    exact ⟨⟨Q,hQ.isPrime,by intro hz;rw [hz,Ideal.mem_bot] at hq;exact two_ne_zero hq⟩,hp,hq⟩
  obtain ⟨u,hu,h₂⟩ := lift h₀
  obtain ⟨v,hv,h₂'⟩ := lift h₁
  refine ⟨u,v,?_,h₂,h₂'⟩
  intro he
  subst v
  have hm : (1:𝓞 K)∈u.asIdeal.under (𝓞 K) := by
    have ha := sup_le hu hv
    rw [dyadic_sup] at ha
    exact ha (Submodule.mem_top : (1:𝓞 K) ∈ (⊤:Ideal (𝓞 K)))
  rw [mem_under,map_one] at hm
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)

omit [NumberField K] in
theorem two_inf (hc : Cut ρ θ L) (hs : θ s=1) (hd : Module.finrank ℚ K=2) :
    2 ≤ Fintype.card (InfinitePlace L) := by
  have h : 2 < Module.finrank ℚ L := by
    by_contra! ht
    have hh : K=L := IntermediateField.eq_of_le_of_finrank_le hc.1 (ht.trans_eq hd.symm)
    have hz : θ s=0 := (hc.2 s).mpr (by rw [←hh]; exact (ρ s).property)
    exact zero_ne_one (hz.symm.trans hs)
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hf := InfinitePlace.card_add_two_mul_card_eq_rank L
  omega

abbrev OddPlaces (L : IntermediateField ℚ AA) [NumberField L] (N : ℕ) :=
  {w : Place L // (N:𝓞 L)∈w.asIdeal ∧ (2:𝓞 L)∉w.asIdeal}

theorem census (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hr : ∀ σ∈away ρ 1, θ σ=0)
    (hd : Module.finrank ℚ K=2) (hN : N≠0)
    (huv : ∃ u v : Place L, u≠v ∧ (2:𝓞 L)∈u.asIdeal ∧ (2:𝓞 L)∈v.asIdeal) :
    Finite (Strict ρ θ N F) ∧ Nat.card (Strict ρ θ N F)=2^Nat.card (OddPlaces L N) := by
  have h : (span {(N : 𝓞 L)} : Ideal (𝓞 L))≠0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN)
  have hv := Ideal.finite_factors h
  simp_rw [Ideal.dvd_span_singleton] at hv
  let V := {w : Place L | (N:𝓞 L)∈w.asIdeal ∧ (2:𝓞 L)∉w.asIdeal}
  have hV : V.Finite := hv.subset fun _ hh => hh.1
  let U := hV.toFinset
  have hU (w) : w∈U ↔ (N:𝓞 L)∈w.asIdeal ∧ (2:𝓞 L)∉w.asIdeal := hV.mem_toFinset
  have hc' : Nat.card (OddPlaces L N)=U.card := by
    change Nat.card V=U.card
    have hV' : V=↑U := hV.coe_toFinset.symm
    rw [hV']
    change Nat.card ↥U=U.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc']
  obtain ⟨hfin,hhi⟩ := upper he hc hz hθ hs hr U (fun w hw h₂ => (hU w).mpr ⟨hw,h₂⟩)
  obtain ⟨u,v,huv,hu,hw⟩ := huv
  have hu' : u∉U := fun h => ((hU _).mp h).2 hu
  have hw' : v∉U := fun h => ((hU _).mp h).2 hw
  let S := insert u (insert v U)
  have hS : S.card=U.card+2 := by
    rw [show S=insert u (insert v U) from rfl,
      Finset.card_insert_of_notMem (by simp [huv,hu']),Finset.card_insert_of_notMem hw']
  have hlo : 2^(Fintype.card (InfinitePlace L)+S.card)*2 ≤ Nat.card (Strict ρ θ N F)*32 := by
    apply lower he hc hz hθ hs hr S
    intro w hm
    rcases Finset.mem_insert.mp hm with h|h
    · subst w;exact u.asIdeal.mul_mem_right _ hu
    rcases Finset.mem_insert.mp h with h|h
    · subst w;exact v.asIdeal.mul_mem_right _ hw
    exact w.asIdeal.mul_mem_left _ ((hU w).mp h).1
  have h2 := two_inf hc hs hd
  have hpow : 2^(U.card+4)≤(2:ℕ)^(Fintype.card (InfinitePlace L)+S.card) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hpow
  exact ⟨hfin,Nat.le_antisymm hhi (by omega)⟩

omit [NumberField K] in
theorem first_field (ho : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines i ρ) (hρ : Continuous ρ) (hθ : CharOn ⊤ θ) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L), Cut ρ θ L := by
  obtain ⟨L,hL,hle,hf⟩ := open_field ho
    (he.open_image hρ (cutOver_open (by simp) hθ))
  refine ⟨L,hL,hle,fun σ => ?_⟩
  rw [←hf]
  exact ⟨fun h => ⟨σ,⟨Subgroup.mem_top _,h⟩,rfl⟩,by
    rintro ⟨τ,hτ,eq⟩
    exact (he.bijective.1 eq) ▸ hτ.2⟩

open ReciprocalSums.EllipticCurves.Center (cutField)

set_option maxHeartbeats 900000 in
theorem cut_census {d : ℕ} {χ : Quad ℚ} (hp : d.Prime) (hm : d%16=7)
    (hp7 : 7<d) (hχ : Cuts (-(d:ℚ)) χ)
    (ho : IsOpen ((cutField χ).fixingSubgroup : Set GI))
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    {θ : Γ (cutField χ) → ZMod 2} (hθ : CharOn ⊤ θ)
    (hs : ∃ s, θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L), Cut ρ θ L ∧
      ∀ N : ℕ, N ≠ 0 → ∀ F : cutField χ →+* ℚ_[2],
      Finite (Strict ρ θ N F) ∧ Nat.card (Strict ρ θ N F)=2^Nat.card (OddPlaces L N) := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨s,hs⟩ := hs
  obtain ⟨L,hL,hc⟩ := first_field ho he hρ hθ
  let : Algebra (cutField χ) L := (IntermediateField.inclusion hc.1).toRingHom.toAlgebra
  obtain ⟨a,ha⟩ := cut_root hχ
  obtain ⟨r,ω,_,hr',hw⟩ := integral_pair (by omega : d%4=3) ha
  obtain ⟨hu,hv⟩ := dyadic_norm hp (by omega : d%8=7) hr' hw
  obtain ⟨_,_,_,_,hf⟩ := cut_localization hp hm hp7 hχ
  refine ⟨L,hL,hc,fun N hN F => ?_⟩
  exact census he hc (fun _ => base_zero ho he hρ (hf F).1) hθ hs hr
    (cut_degree hχ) hN (two_places hu hv)

end ReciprocalSums.DescentCohomology.First
