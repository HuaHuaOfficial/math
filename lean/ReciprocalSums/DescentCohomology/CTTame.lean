import ReciprocalSums.DescentCohomology.CTCensus
import ReciprocalSums.RayClassGroups.OddInertia
import ReciprocalSums.LocalFields.OneVisible

/-!
# Exact stabilization at the second anti-cyclotomic digit

Every old odd inertia is tested in its own decomposition group. We use
the actual action of the finite anti-cyclotomic character on continuous
cochains; in particular no freely chosen values on abstract generators
are substituted for the ramification conditions.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open PowerSeries ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower NumberField Ideal ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.First
open scoped Classical Topology Pointwise

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {N n j : ℕ} {S : Finset ℕ} {F : K →+* ℚ_[2]}
  {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic} {ξ : Γ K →* Digit n}
  {P c : Γ K → PS}

def bit (ρ : Γ K →* K.fixingSubgroup) (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (σ : Γ K) : ZMod 2 := digits 1 (θ (ρ σ)).toAdd

def dir (ρ : Γ K →* K.fixingSubgroup) (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (n : ℕ) : Γ K →* Digit n := (shave n).comp (θ.comp ρ)

theorem shave_bit (hn : 0<n) (σ : Γ K) :
    coeff 1 (series (dir ρ θ n) σ)=bit ρ θ σ := by
  change digit 1 (series (dir ρ θ n)) σ=_
  rw [linear_digit hn]
  exact PadicInt.cast_toZModPow (p:=2) 1 n hn (θ (ρ σ)).toAdd

theorem first_bit (hρ : Continuous ρ) (hθ : Visible K.fixingSubgroup S θ) :
    CharOn ⊤ (bit ρ θ) := by
  have hc : Continuous (dir ρ θ 3) := (shave_cont 3).comp (hθ.1.comp hρ)
  have he : bit ρ θ=digit 1 (series (dir ρ θ 3)) :=
    funext fun σ => (shave_bit (by decide : 0<3) σ).symm
  rw [he]
  exact linear_char (action_to hc (by decide))

theorem first_nonzero (hρ : Function.Bijective ρ) (hθ : Visible K.fixingSubgroup S θ) :
    ∃ σ, bit ρ θ σ=1 := by
  obtain ⟨g,hg⟩ := hθ.2.1 (Multiplicative.ofAdd 1)
  obtain ⟨σ,hσ⟩ := hρ.2 g
  exact ⟨σ,by rw [bit,hσ,hg];exact map_one (digits 1)⟩

theorem odd_one (hθ : Visible K.fixingSubgroup S θ)
    {τ : Γ K} (hτ : τ∈away ρ 1) : θ (ρ τ)=1 := by
  obtain ⟨Q,hQ,hp,h⟩ := hτ
  rw [Nat.cast_one,mul_one] at hp
  by_cases hq : Q=⊥
  · subst Q
    rw [show ρ τ=1 from Subtype.ext (Wires.zero_prime h),map_one]
  obtain ⟨p,hp',hpq⟩ := Wires.downstairs hq
  have hodd : ¬p∣2 := by
    rintro ⟨a,ha⟩
    apply hp
    have h2 := congrArg (fun n : ℕ => (n:ZI)) ha
    push_cast at h2
    rw [h2]
    exact Q.mul_mem_right _ hpq
  exact hθ.2.2.2.1 _ ⟨(ρ τ).property,p,hp',hodd,Q,hQ,prime_char hp' hpq,h⟩

theorem first_unram (hθ : Visible K.fixingSubgroup S θ) :
    ∀ τ∈away ρ 1, bit ρ θ τ=0 := by
  intro τ hτ
  rw [bit,odd_one hθ hτ]
  exact map_zero (digits 1)

theorem no_four (hn : 2≤n) {x : ReciprocalSums.OnePlace.Dyadic} (hx : shave 2 x≠1) :
    ¬(4:ℕ) ∣ (shave n x).toAdd.val := by
  intro hd
  apply hx
  apply Multiplicative.toAdd.injective
  let u := ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2^2))
  have he : u (shave n x).toAdd=(shave 2 x).toAdd := PadicInt.cast_toZModPow (p:=2) 2 n hn x.toAdd
  rw [←he,←ZMod.natCast_zmod_val (shave n x).toAdd,map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ (2^2)).mpr hd

theorem fourth {a : ℕ} (hm : ¬(4:ℕ)∣a)
    (h₁ : coeff 1 (twist a)=0) (h₂ : coeff 2 (twist a)=0) : False := by
  rw [twist_one] at h₁
  obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp h₁
  rw [(twist_even b).2] at h₂
  obtain ⟨d,hd⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp h₂
  exact hm ⟨d,by omega⟩

theorem ker_char (hc : CocTo j (series ξ) c) {a : ℕ} (ha : a≤j) :
    CharOn ξ.ker (fun σ => coeff a (c σ)) := by
  refine ⟨(hc a ha).1,fun σ hσ τ _ => ?_⟩
  dsimp only
  rw [(hc a ha).2,series_one (show ξ σ=1 from hσ),one_mul,map_add]

theorem fixed (hξ : Continuous ξ) (he : Intertwines i ρ)
    {p : ℕ} {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p] (ho : ¬p∣2)
    {σ τ : Γ K}
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    (hg : InQ Q (ρ τ).val) (hτ : ξ τ=1) (hc : CocTo j (series ξ) c) :
    ∀ a≤j, coeff a (series ξ σ*c τ)=coeff a (c τ) := by
  have hop : IsOpen (ξ.ker : Set (Γ K)) :=
    (isOpen_discrete ({1}:Set (Digit n))).preimage hξ
  have hτ' : σ⁻¹*τ*σ∈ξ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hτ,mul_one,inv_mul_cancel]
  have ha (a) (ha : a≤j) := he.inertia_bit hop (ker_char hc ha) ho hf hg (show τ∈ξ.ker from hτ) hτ'
  intro a h
  have h₁ := (hc a h).2 σ (σ⁻¹*τ*σ)
  have h₂ := (hc a h).2 τ σ
  have hh := coeff_right (a:=c τ) (a':=c (σ⁻¹*τ*σ)) (n:=a) (fun k hk => ha k (hk.trans h)) (series ξ σ)
  rw [mul_comm _ (series ξ σ),mul_comm _ (series ξ σ)] at hh
  rw [←mul_assoc,mul_inv_cancel_left,h₂,series_one hτ,one_mul,map_add,map_add,←hh] at h₁
  exact add_left_cancel (h₁.symm.trans (add_comm _ _))

theorem vanish_on {x y : PS} {a : ℕ} (h : x=twist a)
    (hm : ¬(4:ℕ)∣a)
    (h₁ : coeff 1 (x*y)=coeff 1 y)
    (h₂ : coeff 2 (x*y)=coeff 2 y) : coeff 0 y=0 := by
  subst x
  rw [mul1,twist_zero,one_mul,add_eq_left] at h₁
  by_contra hne
  have ha := (mul_eq_zero.mp h₁).resolve_right hne
  rw [mul2,twist_zero,one_mul,ha,zero_mul,add_zero,add_eq_left] at h₂
  exact fourth hm ha ((mul_eq_zero.mp h₂).resolve_right hne)

theorem zero_main (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hn : 2≤n)
    (hN : N≠0) (hs : ReciprocalSums.ResidualRepresentations.divisors N⊆S)
    (hc : CocTo 2 (series (dir ρ θ n)) c)
    (hu : ∀ τ∈away ρ N, coeff 0 (c τ)=0) :
    ∀ τ∈away ρ 1, coeff 0 (c τ)=0 := by
  intro τ hτ
  have ht : dir ρ θ n τ=1 := by
    rw [dir,MonoidHom.comp_apply,MonoidHom.comp_apply,odd_one hθ hτ,map_one]
  have hd : Continuous (dir ρ θ n) := (shave_cont _).comp (hθ.1.comp hρ)
  obtain ⟨Q,hQ,h2,hg⟩ := hτ
  rw [Nat.cast_one,mul_one] at h2
  by_cases hq : (N:ZI)∈Q
  · obtain ⟨p,hp,hpN,hpq⟩ := prime_factor_in hN hq
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (ZI ⧸ Q) p := prime_char hp hpq
    have hne : p≠2 := by intro h;subst p;exact h2 (by simpa using hpq)
    have hps := hs (Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,hpN,hN⟩⟩)
    have hp2 : ¬p∣2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr hne
    obtain ⟨g,hf⟩ := abs_frob_at (p:=p) Q
    have hF : AbsoluteFrob p g := ⟨Q,hQ,inferInstance,hf⟩
    obtain ⟨hK,htest,_⟩ := hθ.2.2.2.2.2 p hps
    obtain ⟨σ,hσ⟩ := he.bijective.2 ⟨g,hK g hF⟩
    have hσ' : (ρ σ).val=g := congrArg Subtype.val hσ
    have heq := fixed hd he (p:=p) (Q:=Q) (σ:=σ) hp2 (by rw [hσ'];exact hf) hg ht hc
    have h4 := no_four hn (htest (ρ σ) (by rw [hσ'];exact hF)).1
    exact vanish_on (x:=series (dir ρ θ n) σ) rfl h4 (heq 1 (by decide)) (heq 2 le_rfl)
  exact hu τ ⟨Q,hQ,fun h => hq ((hQ.mem_or_mem h).resolve_left h2),hg⟩

/-- One loss of two powers, valid at every finite precision. -/
theorem width_two (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hn : 2≤n)
    (hN : N≠0) (hs : ReciprocalSums.ResidualRepresentations.divisors N⊆S)
    (hz : Separated ρ F)
    (hc : CocTo (j+2) (series (dir ρ θ n)) c)
    (hu : ∀ τ∈away ρ N, ∀ a≤j, coeff a (c τ)=0)
    (hf : ∀ σ, ∀ a≤j, coeff a (c (resGal F σ))=0) :
    ∀ σ, X^(j+1) ∣ c σ := by
  have aux (a : ℕ) (ha : a≤j) : ∀ σ, coeff a (c σ)=0 := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      have hv (σ : Γ K) : X^a ∣ c σ :=
        X_pow_dvd_iff.mpr fun l hl => ih l hl (by omega) σ
      choose u hu' using hv
      have hu'' : CocTo 2 (series (dir ρ θ n)) u := divide_coc (coc_lower hc (by omega)) hu'
      have hb (σ : Γ K) : coeff a (c σ)=coeff 0 (u σ) := by
        simpa only [zero_add] using (show coeff (0+a) (c σ)=coeff 0 (u σ) by
          rw [hu',coeff_X_pow_mul])
      have hu₀ : ∀ τ∈away ρ N, coeff 0 (u τ)=0 :=
        fun τ hτ => (hb τ).symm.trans (hu τ hτ a ha)
      have hd : Continuous (dir ρ θ n) := (shave_cont _).comp (hθ.1.comp hρ)
      have hx : ActTo 0 (series (dir ρ θ n)) := action_to hd (by positivity)
      have ht := hz _ ⟨coc_constant hx hu'',zero_main he hρ hθ hn hN hs hu'' hu₀,
        fun σ => (hb _).symm.trans (hf σ a ha)⟩
      exact fun σ => (hb _).trans (ht σ)
  exact fun σ => X_pow_dvd_iff.mpr fun a ha => aux a (by omega) σ

abbrev Scalar (r : ℕ) (P : Γ K → PS) (ρ : Γ K →* K.fixingSubgroup)
    (N : ℕ) (F : K →+* ℚ_[2]) :=
  {c : Γ K → PS // CocTo r P c ∧
      (∀ τ∈away ρ N, c τ=0) ∧ (∀ σ, c (resGal F σ)=0) ∧
      ∀ σ i, r < i → coeff i (c σ)=0}

theorem shift (hc : CocTo 1 P c) (k : ℕ) :
    CocTo (k+1) P (fun σ => X^k*c σ) := by
  intro a ha
  by_cases h : a<k
  · have hz (x : PS) := X_pow_dvd_iff.mp (dvd_mul_right (X^k) x) a h
    constructor
    · intro σ
      exact Eventually.of_forall fun τ => (hz _).trans (hz _).symm
    intro σ τ
    rw [mul_left_comm (P σ),←mul_add,hz,hz]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
  constructor
  · intro σ
    filter_upwards [(hc l (by omega)).1 σ] with τ hτ
    rw [coeff_X_pow_mul,coeff_X_pow_mul,hτ]
  intro σ τ
  rw [mul_left_comm (P σ),←mul_add,coeff_X_pow_mul,coeff_X_pow_mul,(hc l (by omega)).2]

def shape (a b : ZMod 2) : PS := C a + X*C b

theorem shape0 (a b : ZMod 2) : coeff 0 (shape a b)=a := by
  simp [shape,coeff_zero_eq_constantCoeff]

theorem shape1 (a b : ZMod 2) : coeff 1 (shape a b)=b := by
  simp [shape]

theorem shape_high (a b : ZMod 2) (j : ℕ) (h : 1<j) : coeff j (shape a b)=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤j by omega)
  rw [shape,map_add,coeff_succ_X_mul]
  simp [coeff_C,show j≠0 from by omega]

theorem shape_eq {u : PS} (h : ∀ j, 1<j → coeff j u=0) :
    u=shape (coeff 0 u) (coeff 1 u) := by
  apply PowerSeries.ext
  intro j
  by_cases hj : 1<j
  · rw [h j hj,shape_high _ _ j hj]
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl|rfl
  · rw [shape0]
  rw [shape1]

theorem write_low {β : Γ K → ZMod 2}
    (h₀ : ∀ σ, coeff 0 (P σ)=1) (h₁ : ∀ σ, coeff 1 (P σ)=β σ) (x : Two.Cell β) :
    CocTo 1 P (fun σ => shape (x.val.1 σ) (x.val.2 σ)) := by
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl|rfl
  · constructor
    · simpa only [shape0] using x.property.1.1
    intro σ τ
    rw [map_add,mul0,h₀,one_mul,shape0,shape0,shape0]
    exact x.property.1.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)
  constructor
  · simpa only [shape1] using x.property.2.1
  intro σ τ
  rw [map_add,mul1,h₀,h₁,one_mul,shape1,shape1,shape1,shape0,x.property.2.2]
  exact (by decide : ∀ a b c : ZMod 2, c=a+(b+(a+b-c))) _ _ _

def topPair (k : ℕ) {β : Γ K → ZMod 2}
    (h₀ : ∀ σ, coeff 0 (P σ)=1) (h₁ : ∀ σ, coeff 1 (P σ)=β σ)
    (x : First.Strict ρ β N F) :
    Scalar (k+1) P ρ N F :=
  ⟨fun σ => X^k * shape (x.val.val.1 σ) (x.val.val.2 σ),
    shift (write_low h₀ h₁ x.val) k,by
      intro τ hτ
      obtain ⟨hz,hz'⟩ := x.property.1 τ hτ
      simp [shape,hz,hz'],by
      intro σ
      have ha : x.val.val.1 (resGal F σ)=0 :=
        congrArg (fun y => y.val.1 σ) x.property.2
      have hb : x.val.val.2 (resGal F σ)=0 :=
        congrArg (fun y => y.val.2 σ) x.property.2
      simp [shape,ha,hb],by
      intro σ j hj
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show k≤j by omega)
      rw [coeff_X_pow_mul,shape_high _ _ _ (by omega)]⟩

theorem topPair_injective (k : ℕ) {β : Γ K → ZMod 2}
    (h₀ : ∀ σ, coeff 0 (P σ)=1) (h₁ : ∀ σ, coeff 1 (P σ)=β σ) :
    Function.Injective (topPair (F:=F) (N:=N) (ρ:=ρ) k h₀ h₁) := by
  intro x y h
  have ht (σ : Γ K) : shape (x.val.val.1 σ) (x.val.val.2 σ)=
      shape (y.val.val.1 σ) (y.val.val.2 σ) :=
    mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R:=ZMod 2)))
      (congrFun (congrArg Subtype.val h) σ)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · funext σ
    simpa only [shape0] using congrArg (coeff 0) (ht σ)
  funext σ
  simpa only [shape1] using congrArg (coeff 1) (ht σ)

theorem topPair_onto (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hn : 2≤n)
    (hN : N≠0) (hs : ReciprocalSums.ResidualRepresentations.divisors N⊆S)
    (hz : Separated ρ F) (k : ℕ) :
    Function.Surjective (topPair (ρ:=ρ) (F:=F) (N:=N)
      (P:=series (dir ρ θ n)) k (fun _ => twist_zero _)
      (shave_bit (ρ:=ρ) (θ:=θ) (n:=n) (by omega))) := by
  intro x
  have hd : Continuous (dir ρ θ n) := (shave_cont _).comp (hθ.1.comp hρ)
  have hp : ActTo 0 (series (dir ρ θ n)) := action_to hd (by positivity)
  have hv (σ : Γ K) : X^k ∣ x.val σ := by
    cases k with
    | zero => simp
    | succ j =>
      refine width_two (j:=j) he hρ hθ hn hN hs hz x.property.1 ?_ ?_ σ
      · intro τ hτ a _
        rw [x.property.2.1 τ hτ,map_zero]
      intro τ a _
      rw [x.property.2.2.1 τ,map_zero]
  choose c hc using hv
  have hc' : CocTo 1 (series (dir ρ θ n)) c := divide_coc
    (by rw [Nat.add_comm];exact x.property.1) hc
  let a := fun σ => coeff 0 (c σ)
  let b := fun σ => coeff 1 (c σ)
  have hh (σ : Γ K) (j : ℕ) (hj : 1<j) : coeff j (c σ)=0 := by
    have h := x.property.2.2.2 σ (j+k) (by omega)
    rwa [hc,coeff_X_pow_mul] at h
  let y : Two.Cell (bit ρ θ) := ⟨(a,b),coc_constant hp hc',(hc' 1 le_rfl).1,by
    intro σ τ
    change bit ρ θ σ*coeff 0 (c τ)=coeff 1 (c σ)+coeff 1 (c τ)-coeff 1 (c (σ*τ))
    rw [(hc' 1 le_rfl).2,map_add,mul1,hp.1,one_mul,shave_bit (by omega : 0<n)]
    exact (by decide : ∀ a b c : ZMod 2, c=a+b-(a+(b+c))) _ _ _⟩
  have hzero (σ : Γ K) (h : x.val σ=0) : a σ=0 ∧ b σ=0 := by
    rw [hc] at h
    have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero k X_ne_zero)
    simp [a,b,h']
  have hu : Two.quiet (away ρ N) y :=
    fun τ hτ => hzero _ (x.property.2.1 τ hτ)
  have hloc : Two.localize (bit ρ θ) F y=0 :=
    Subtype.ext (Prod.ext (funext fun σ => (hzero _ (x.property.2.2.1 σ)).1)
      (funext fun σ => (hzero _ (x.property.2.2.1 σ)).2))
  refine ⟨⟨y,hu,hloc⟩,Subtype.ext (funext fun σ => ?_)⟩
  change X^k * shape (coeff 0 (c σ)) (coeff 1 (c σ))=x.val σ
  exact (congrArg (fun u : PS => X^k*u) (shape_eq (hh σ)).symm).trans (hc σ).symm

open ReciprocalSums.EllipticCurves.Center (cutField)

set_option maxHeartbeats 1000000 in
theorem stable {d : ℕ} {χ : Quad ℚ} (hp : d.Prime) (hm : d%16=7)
    (hp7 : 7<d) (hχ : Cuts (-(d:ℚ)) χ)
    (ho : IsOpen ((cutField χ).fixingSubgroup : Set GI))
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    {θ : (cutField χ).fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    (hθ : Visible (cutField χ).fixingSubgroup S θ) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L), Cut ρ (bit ρ θ) L ∧
      ∀ N : ℕ, N ≠ 0 → ReciprocalSums.ResidualRepresentations.divisors N⊆S →
      ∀ (F : cutField χ →+* ℚ_[2]) (n k : ℕ), 2≤n → k+1<2^n →
      let P := series (dir ρ θ n)
      ActTo (k+1) P ∧ Finite (Scalar (k+1) P ρ N F) ∧
      Nat.card (Scalar (k+1) P ρ N F)=2^Nat.card (OddPlaces L N) := by
  let := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  obtain ⟨L,hL,hc,hcard⟩ := cut_census hp hm hp7 hχ ho he hρ (first_bit hρ hθ)
    (first_nonzero he.bijective hθ) (first_unram hθ)
  obtain ⟨_,_,_,_,hf⟩ := ReciprocalSums.Arithmetic.Scalar.cut_localization hp hm hp7 hχ
  refine ⟨L,hL,hc,fun N hN hs F n k hn hk => ?_⟩
  have hd : Continuous (dir ρ θ n) := (shave_cont _).comp (hθ.1.comp hρ)
  have ha := action_to hd hk
  have hz : Separated ρ F := fun _ => base_zero ho he hρ (hf F).1
  obtain ⟨hfin,hsize⟩ := hcard N hN F
  let e : First.Strict ρ (bit ρ θ) N F ≃ Scalar (k+1) (series (dir ρ θ n)) ρ N F :=
    Equiv.ofBijective (topPair k ha.1 (shave_bit (ρ:=ρ) (θ:=θ) (n:=n) (by omega)))
      ⟨topPair_injective _ _ _,topPair_onto he hρ hθ hn hN hs hz k⟩
  exact ⟨ha,Finite.of_equiv _ e,(Nat.card_congr e.symm).trans hsize⟩

end ReciprocalSums.DescentCohomology.Tame
