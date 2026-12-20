import ReciprocalSums.DescentCohomology.CTSupport
import ReciprocalSums.DescentCohomology.CTDyadic
import ReciprocalSums.DescentCohomology.CTInertia

/-!
# The inertia test for the degree-two scalar module

Use the same closure and the actual first quadratic field L of the
anti-cyclotomic character. A square root of an L-rational element of
even valuation is fixed at that odd place. Nothing is required of the
class number of L.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.First
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two
open scoped Pointwise Classical Topology WithZero

variable {K L : IntermediateField ℚ AA} [NumberField L]
  {Q : Ideal ZI} [Q.IsPrime] {g : GI} {w : Place L}

theorem clear_unit {x : L} (h : w.valuation L x=1) :
    ∃ a b : 𝓞 L, a∉w.asIdeal ∧ b∉w.asIdeal ∧
      x*algebraMap (𝓞 L) L b=algebraMap (𝓞 L) L a := by
  obtain ⟨a,⟨b,hb⟩,he⟩ := w.exists_primeCompl_mul_eq_of_integer x h.le
  have hb' : b∉w.asIdeal := hb
  refine ⟨a,b,?_,hb',he⟩
  apply (w.valuation_eq_one_iff_notMem (K:=L)).mp
  change x*algebraMap (𝓞 L) L b=algebraMap (𝓞 L) L a at he
  rw [←he,map_mul,h,one_mul]
  exact (w.valuation_eq_one_iff_notMem (K:=L)).mpr hb'

theorem fixed_unit (h₂ : (2:ZI)∉Q)
    (hg : ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t)
    (hf : g∈L.fixingSubgroup) (hw : Q.under (𝓞 L)=w.asIdeal)
    {x : L} (h : w.valuation L x=1) {z : AA} (hz : z^2=(x:AA)) :
    g z=z := by
  obtain ⟨a,b,ha,hb,he⟩ := clear_unit h
  let j := algebraMap (𝓞 L) ZI
  have hab : j (a*b)∉Q := by
    change algebraMap (𝓞 L) ZI (a*b) ∉ Q
    rw [←mem_under,hw]
    exact fun hmem => hb ((w.isPrime.mem_or_mem hmem).resolve_left ha)
  have hk : z^2*((j b:ZI):AA)^2=(j (a*b):AA) := by
    have ht : (x:AA)*(j b:AA)=(j a:AA) := by
      change (x:AA)*((b:L):AA)=((a:L):AA)
      exact congrArg (algebraMap L AA) he
    rw [hz,sq,←mul_assoc,ht,map_mul];rfl
  let y : ZI := ⟨z*(j b:AA),IsIntegral.of_pow (n:=2) (by decide)
    (by rw [mul_pow,hk];exact (j (a*b)).property)⟩
  have hy : y^2=j (a*b) := by
    apply RingOfIntegers.ext
    change (z*(j b:AA))^2=_
    rw [mul_pow,hk]
  have hfix (t : 𝓞 L) : g • j t=j t :=
    RingOfIntegers.ext ((mem_fixingSubgroup_iff L _).mp hf _ (t:L).property)
  have hold := odd_fixed (z:=y) (π:=j (a*b)) (j:=1) inferInstance h₂ hg hab
    (by rw [hy,pow_one]) (by rw [hy];exact hfix _)
  have hc : g (z*(j b:AA))=z*(j b:AA) :=
    congrArg (fun t : ZI => (t:AA)) hold
  rw [map_mul,show g (j b:AA)=(j b:AA) from congrArg (fun t : ZI => (t:AA)) (hfix b)] at hc
  apply mul_right_cancel₀ _ hc
  intro hb'
  apply hab
  rw [map_mul,show j b=0 from RingOfIntegers.ext hb',mul_zero]
  exact Q.zero_mem

theorem fixed_even (h₂ : (2:ZI)∉Q)
    (hg : ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t)
    (hf : g∈L.fixingSubgroup) (hw : Q.under (𝓞 L)=w.asIdeal)
    {x : Lˣ} (h : (2:ℤ)∣(w.valuationOfNeZero x).toAdd)
    {z : AA} (hz : z^2=((x:L):AA)) : g z=z := by
  obtain ⟨k,hk⟩ := h
  have he : w.valuationOfNeZero x=(Multiplicative.ofAdd k)^2 := by
    apply Multiplicative.toAdd.injective
    rw [sq,toAdd_mul,hk,two_mul]
    <;> rfl
  obtain ⟨y,hy⟩ := w.valuation_surjective L ((Multiplicative.ofAdd k : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  have hne : y≠0 := by
    intro e
    rw [e,map_zero] at hy
    exact WithZero.coe_ne_zero hy.symm
  have hv : w.valuation L ((x:L)/y^2)=1 := by
    rw [map_div₀,map_pow,hy,←w.valuationOfNeZero_eq x,he,←WithZero.coe_pow]
    exact div_self WithZero.coe_ne_zero
  have hu := fixed_unit h₂ hg hf hw hv (z:=z/(y:AA)) (by rw [div_pow,hz] <;> rfl)
  rw [map_div₀,(mem_fixingSubgroup_iff L _).mp hf _ y.property] at hu
  exact (div_left_inj₀ ((map_ne_zero_iff _ (algebraMap L AA).injective).mpr hne)).mp hu

end ReciprocalSums.DescentCohomology.First

namespace ReciprocalSums.DescentCohomology.First
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two
open scoped Pointwise Classical Topology

variable {K L : IntermediateField ℚ AA} {θ : Γ K → ZMod 2}
  {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {z : AA} {q : Γ K → ZMod 2}

def Cut (ρ : Γ K →* K.fixingSubgroup) (θ : Γ K → ZMod 2)
    (L : IntermediateField ℚ AA) : Prop :=
  K≤L ∧ ∀ σ : Γ K, θ σ=0 ↔ (ρ σ).val∈L.fixingSubgroup

def Ray (ρ : Γ K →* K.fixingSubgroup) (θ q : Γ K → ZMod 2) (z : AA) : Prop :=
  z≠0 ∧ ∀ σ, θ σ=0 → (ρ σ).val z=sgnB ℚ (q σ)*z

theorem descend (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (h : ∀ σ, θ σ=0 → (ρ σ).val z=z) : z ∈ L := by
  rw [←InfiniteGalois.fixedField_fixingSubgroup L]
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  have hK : g∈K.fixingSubgroup :=
    (mem_fixingSubgroup_iff K _).mpr fun x hx => (mem_fixingSubgroup_iff L _).mp hg x (hc.1 hx)
  obtain ⟨σ,hσ⟩ := he.bijective.2 ⟨g,hK⟩
  have hz := h σ ((hc.2 σ).mpr (by rw [hσ];exact hg))
  rw [hσ] at hz
  exact hz

theorem Ray.down (h : Ray ρ θ q z) (he : Intertwines i ρ) (hc : Cut ρ θ L) :
    ∃ x : Lˣ, z^2=((x:L):AA) := by
  have h₂ : z^2∈L := by
    apply descend he hc
    intro σ hσ
    rw [map_pow,h.2 _ hσ,mul_pow,sgnB_sq,one_mul]
  have hne : (⟨z^2,h₂⟩ : L)≠0 := fun hz =>
    (pow_ne_zero 2 h.1) (congrArg (fun t : L => (t:AA)) hz)
  exact ⟨Units.mk0 ⟨z^2,h₂⟩ hne,rfl⟩

theorem Ray.class_eq {z' : AA} {q' : Γ K → ZMod 2} {x y : Lˣ}
    (h : Ray ρ θ q z) (h' : Ray ρ θ q' z')
    (hx : z^2=((x:L):AA)) (hy : z'^2=((y:L):AA))
    (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (hd : ∀ σ, θ σ=0 → q σ=q' σ) :
    classMap L x=classMap L y := by
  have ht : z/z' ∈ L := by
    apply descend he hc
    intro σ hσ
    rw [map_div₀,h.2 σ hσ,h'.2 σ hσ,hd σ hσ]
    apply mul_div_mul_left
    unfold sgnB
    split <;> simp
  let t : L := ⟨z/z',ht⟩
  have ht' : t≠0 := fun hz => div_ne_zero h.1 h'.1 (congrArg (fun w : L => (w:AA)) hz)
  let w := Units.mk0 t ht'
  apply div_eq_one.mp
  apply (map_div (classMap L) x y).symm.trans
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨w,Units.ext ?_⟩
  rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
  apply (algebraMap L AA).injective
  rw [map_pow,map_div₀]
  change (z/z')^2=((x:L):AA)/((y:L):AA)
  rw [div_pow,hx,hy]

theorem from_cell (he : Intertwines i ρ) (hθ : CharOn ⊤ θ) (x : Cell θ) :
    ∃ z : AA, Ray ρ θ x.val.2 z := by
  have hq : CharOn (cutOver hθ) x.val.2 := by
    refine ⟨x.property.2.1,fun σ hs τ _ => ?_⟩
    have h := x.property.2.2 σ τ
    rw [hs.2,zero_mul] at h
    exact (sub_eq_zero.mp h.symm).symm
  obtain ⟨b,hb,hc⟩ := char_eigen (cutOver_open (by simp) hθ) hq
  refine ⟨i.symm b,(map_ne_zero_iff i.symm i.symm.injective).mpr hb,fun σ hσ => ?_⟩
  apply i.injective
  rw [he,map_mul,i.apply_symm_apply,hc _ ⟨Subgroup.mem_top _,hσ⟩]
  unfold sgnB
  split <;> simp

theorem loc_eval (he : Intertwines i ρ) (z : AA) :
    Loc (fun σ => (ρ σ).val z) := by
  intro σ
  have hcont : Continuous (fun τ : Γ K => σ⁻¹*τ) := continuous_const.mul continuous_id
  have he' := (stabilizer_isOpen_of_isIntegral (K:=K) (i z)).mem_nhds
    (show σ⁻¹*σ∈MulAction.stabilizer (Γ K) (i z) from by rw [inv_mul_cancel];exact one_mem _)
  filter_upwards [hcont.continuousAt.eventually he'] with τ hτ
  have hτ' : (σ⁻¹*τ) (i z)=i z := hτ
  have hh := congrArg σ hτ'
  rw [←AlgEquiv.mul_apply,mul_inv_cancel_left] at hh
  apply i.injective
  rw [he,he]
  exact hh

theorem make (he : Intertwines i ρ) (hc : Cut ρ θ L) (hθ : CharOn ⊤ θ)
    (x : Lˣ) :
    ∃ (z : AA) (q : Γ K → ZMod 2), z^2=((x:L):AA) ∧ Ray ρ θ q z ∧ CharOn (cutOver hθ) q := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x:L):AA) (by decide : 0 < (2:ℕ))
  have hz' : z≠0 := by
    intro h
    exact (map_ne_zero_iff _ (algebraMap L AA).injective).mpr x.ne_zero (by
      change ((x:L):AA)=0
      rw [←hz,h,zero_pow (by decide : (2:ℕ)≠0)])
  let q : Γ K → ZMod 2 := fun σ => if (ρ σ).val z=z then 0 else 1
  have hq : Ray ρ θ q z := by
    refine ⟨hz',fun σ hσ => ?_⟩
    have heq : ((ρ σ).val z)^2=z^2 := by
      rw [←map_pow,hz]
      exact (mem_fixingSubgroup_iff L _).mp ((hc.2 σ).mp hσ) _ (x:L).property
    by_cases hx : (ρ σ).val z=z
    · simp [q,sgnB,hx]
    exact ((sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left hx).trans
      (by simp [q,sgnB,hx])
  refine ⟨z,q,hz,hq,⟨?_,?_⟩⟩
  · intro σ
    filter_upwards [loc_eval he z σ] with τ hτ
    unfold q
    rw [hτ]
  intro σ hσ τ hτ
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ hz'
  rw [←hq.2 _ ((cutOver hθ).mul_mem hσ hτ).2,map_mul,Subgroup.coe_mul,
      AlgEquiv.mul_apply,hq.2 _ hτ.2,map_mul,sgnB_map,hq.2 _ hσ.2,sgnB_add]
  ring

def away (ρ : Γ K →* K.fixingSubgroup) (N : ℕ) : Set (Γ K) :=
  {σ | Off (2*(N:ZI)) (ρ σ).val}

theorem away_conj {N : ℕ} {σ : Γ K} (h : σ∈away ρ N) (τ : Γ K) :
    τ*σ*τ⁻¹∈away ρ N := by
  obtain ⟨Q,hQ,hp,hg⟩ := h
  change Off _ _
  rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  refine ⟨(ρ τ).val • Q,inferInstance,?_,InQ.conj hg _⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem,i_mul,i_nat,
    show ((ρ τ).val)⁻¹ • (2:ZI)=2 from i_nat _ 2]
  exact hp

variable [NumberField L] {N : ℕ}

theorem lower_ram {x : Lˣ} (hx : ∀ w : Place L, (2:𝓞 L)*N∉w.asIdeal →
    (2:ℤ)∣(w.valuationOfNeZero x).toAdd)
    (hc : Cut ρ θ L) (hr : Ray ρ θ q z) (hz : z^2=((x:L):AA))
    (h₀ : ∀ σ ∈ away ρ N, θ σ=0) :
    ∀ σ ∈ away ρ N, q σ=0 := by
  intro σ hσ
  have hg : (ρ σ).val z=z := by
    have hs := (hc.2 σ).mp (h₀ σ hσ)
    obtain ⟨Q,hQ,hp,hg⟩ := hσ
    by_cases hq : Q=⊥
    · subst Q
      rw [Wires.zero_prime hg]
      rfl
    obtain ⟨p,hpr,hpq⟩ := Wires.downstairs hq
    have hp' : (p:𝓞 L)∈Q.under (𝓞 L) := by
      rw [mem_under,map_natCast]
      exact hpq
    let w : Place L := ⟨Q.under (𝓞 L),inferInstance,by
      intro he
      rw [he,Ideal.mem_bot] at hp'
      exact (Nat.cast_ne_zero.mpr hpr.ne_zero : (p:𝓞 L)≠0) hp'⟩
    have hv : (2:𝓞 L)*N∉w.asIdeal := by
      change (2:𝓞 L)*N∉Q.under (𝓞 L)
      rw [mem_under,map_mul,map_ofNat,map_natCast]
      exact hp
    exact fixed_even (fun h => hp (Q.mul_mem_right _ h)) hg hs rfl (hx w hv) hz
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ hr.1
  rw [←hr.2 σ (h₀ σ hσ),hg]
  simp [sgnB]

theorem Ray.mul {z' : AA} {q' : Γ K → ZMod 2} (hr : Ray ρ θ q z)
    (hr' : Ray ρ θ q' z') :
    Ray ρ θ (fun σ => q σ+q' σ) (z*z') := by
  refine ⟨mul_ne_zero hr.1 hr'.1,fun σ hσ => ?_⟩
  rw [map_mul,hr.2 _ hσ,hr'.2 _ hσ,sgnB_add]
  ring

theorem parity {x y : Lˣ} {z' : AA} {q' : Γ K → ZMod 2}
    (hc : Cut ρ θ L) (hr : Ray ρ θ q z) (hz : z^2=((x:L):AA))
    (hr' : Ray ρ θ q' z') (hz' : z'^2=((y:L):AA))
    (h₀ : ∀ σ ∈ away ρ 1, θ σ=0)
    (hquiet : ∀ σ ∈ away ρ N, q σ=q' σ)
    (hpar : ∀ w : Place L, (N:𝓞 L)∈w.asIdeal → (2:𝓞 L)∉w.asIdeal →
      ((w.valuationOfNeZero x).toAdd : ZMod 2)=((w.valuationOfNeZero y).toAdd : ZMod 2)) :
    ∀ σ∈away ρ 1, q σ=q' σ := by
  intro σ hσ
  have hθσ := h₀ σ hσ
  have hs := (hc.2 σ).mp hθσ
  obtain ⟨Q,hQ,hp,hg⟩ := hσ
  rw [Nat.cast_one,mul_one] at hp
  by_cases hn : (N:ZI) ∈ Q
  · have hh : (ρ σ).val (z*z')=z*z' := by
      by_cases hq : Q=⊥
      · subst Q
        rw [Wires.zero_prime hg]
        rfl
      obtain ⟨p,hpr,hpq⟩ := Wires.downstairs hq
      have hp' : (p:𝓞 L)∈Q.under (𝓞 L) := by
        rw [mem_under,map_natCast]
        exact hpq
      let w : Place L := ⟨Q.under (𝓞 L),inferInstance,by
        intro he
        rw [he,Ideal.mem_bot] at hp'
        exact (Nat.cast_ne_zero.mpr hpr.ne_zero : (p:𝓞 L)≠0) hp'⟩
      have hv := hpar w (by
        change (N:𝓞 L)∈Q.under (𝓞 L)
        rw [mem_under,map_natCast]
        exact hn) (by
        change (2:𝓞 L)∉Q.under (𝓞 L)
        rw [mem_under,map_ofNat]
        exact hp)
      have ht : (2:ℤ)∣(w.valuationOfNeZero (x*y)).toAdd := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [map_mul,toAdd_mul,Int.cast_add,hv]
        exact (by decide : ∀ b : ZMod 2, b+b=0) _
      exact fixed_even hp hg hs rfl ht (by rw [mul_pow,hz,hz'];rfl)
    have hq := (hr.mul hr').2 σ hθσ
    rw [hh] at hq
    have h : q σ+q' σ=0 := by
      apply sgnB_inj (k:=ℚ)
      apply mul_right_cancel₀ (mul_ne_zero hr.1 hr'.1)
      rw [←hq]
      simp [sgnB]
    exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ h
  exact hquiet _ ⟨Q,hQ,fun h => hn ((hQ.mem_or_mem h).resolve_left hp),hg⟩

end ReciprocalSums.DescentCohomology.First
