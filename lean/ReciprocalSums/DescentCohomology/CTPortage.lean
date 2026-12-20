import ReciprocalSums.LocalOperators.Nudge
import ReciprocalSums.DescentCohomology.CTApproach
import ReciprocalSums.WeilPairing.Motion
import ReciprocalSums.Descent.LocalPlaces

/-!
# The constant entry of a real family of cut-field rows

All local prices below are incurred in the same precision. The finite
set of bad odd places and the *one* mobile place use a single maximum
of prices. Everywhere else the geometric primitive is allowed to be
deeper, as required in the definition of the restricted Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.Clock ReciprocalSums.DescentCohomology.OddBound Filter ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.DescentCohomology.Repair ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open scoped Pointwise
open scoped Classical Topology ReciprocalSums.EllipticCurves.Center.System

variable {m ε:ℚ} {χ:Quad ℚ} {e r c p ℓ:ℕ} {S:Finset ℕ}

theorem real_zero [Fact ℓ.Prime] (hχ:Cuts (-(ℓ:ℚ)) χ)
    (g:Γ ℝ) (hg:χ (resGal (Rat.castHom ℝ) g)=1) : g=1 := by
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  have hh:Nat.card (Γ ℝ)=2:=
    (Nat.card_congr (IsAlgClosure.equiv ℝ (Ω ℝ) ℂ).autCongr.toEquiv).trans
      ((IsGalois.card_aut_eq_finrank ℝ ℂ).trans Complex.finrank_real_complex)
  by_contra hn
  have h0:ReciprocalSums.Selmer.restrict (Rat.castHom ℝ) χ=1:=by
    ext z : 1
    change χ (resGal (Rat.castHom ℝ) z)=1
    by_cases hz:z=1
    · rw [hz,map_one,map_one]
    have heq:=((Nat.card_eq_two_iff' (1:Γ ℝ)).mp hh).unique hz hn
    subst z
    exact hg
  have hn':=((hχ.restrict (Rat.castHom ℝ)).eq_iff cuts_one).mp h0
  rw [div_one] at hn'
  obtain ⟨t,ht⟩:=(isSquare_iff_exists_sq _).mp hn'
  rw [map_neg,map_natCast] at ht
  have hp:0<(ℓ:ℝ):=by exact_mod_cast (Fact.out (p:=ℓ.Prime)).pos
  linarith [sq_nonneg t]

def ceiling (m:ℚ) (χ:Quad ℚ) (p c:ℕ) : Prop :=
  ∀ [Fact p.Prime],p≠2→∀(a:GI)(e:ℕ),
    Nat.card (Fixed (m:ℚ_[p]) ((cutGroup χ).comap (atVertex p a).toMonoidHom) e)≤c

theorem ceiling_mono {c':ℕ} (hx:ceiling m χ p c) (hh:c≤c') : ceiling m χ p c':=
  fun ho a e=>(hx ho a e).trans hh

theorem ceiling_fixed {k:ℕ} (sm:Sample k ε m) (χ:Quad ℚ) (p:ℕ) :
    ∃c,ceiling m χ p c:=by
  by_cases h:p.Prime ∧ p≠2
  · let _ : Fact p.Prime:=⟨h.1⟩
    obtain ⟨c,hc⟩:=ReciprocalSums.WeilPairing.Moving.constant_place sm χ p h.2
    exact ⟨c,fun _=>hc⟩
  · exact ⟨0,by intro hp ho;exact False.elim (h ⟨hp.out,ho⟩)⟩

def Ceiling (m:ℚ) (χ:Quad ℚ) (S:Finset ℕ) (r c:ℕ) : Prop:=
  ∀q:ℕ,q∈S ∨ q=r→ceiling m χ q c

theorem joint_ceiling {k:ℕ} (sm:Sample k ε m) (S:Finset ℕ)
    {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])
    (hχ:Cuts (-(ℓ:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>J_matrix sm (g i).val) L (𝓝 (J_matrix sm τ)))
    (hd:(J_matrix sm τ).det=1) (hτ:(J_matrix sm τ).trace≠2) :
    ∃c:ℕ,∀ᶠi in L, Ceiling m χ S (r i) c := by
  choose f hu using ceiling_fixed sm χ
  obtain ⟨c,hc⟩:=ReciprocalSums.WeilPairing.Moving.uniform sm hp hr hχ hf hg hd hτ
  refine ⟨max (S.sup f) c,?_⟩
  filter_upwards [hc] with i hi
  rintro q (hq|rfl)
  · exact ceiling_mono (hu q) ((Finset.le_sup (f:=f) hq).trans (le_max_left _ _))
  · exact ceiling_mono (show ceiling m χ (r i) c from fun _=>hi) (le_max_right _ _)

structure Portage (m:ℚ) (χ:Quad ℚ) (S:Finset ℕ) (r e:ℕ) (y:GI→Geom m) : Prop where
  zero : ∀σ,χ σ≠1→y σ=0
  sum : ∀σ∈cutGroup χ,∀τ∈cutGroup χ,y (σ*τ)=act m σ (y τ)+y σ
  seen : Loc y
  cap : ∀σ,(2:ℕ)^e • y σ=0
  away : ∀σ∈cutGroup χ,Off (2*(r:ZI)) σ→(∀q∈S,¬AtInertia q σ)→y σ=0

variable {y:GI→Geom m}

theorem Portage.one (h:Portage m χ S r e y) : y 1=0:=by
  have h0:=h.sum 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [one_mul,act_one] at h0
  exact add_left_cancel (h0.symm.trans (add_zero (y 1)).symm)

theorem Portage.off_prime [hp:Fact p.Prime] (h:Portage m χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    {x:GI} (hx:x∈cutGroup χ) (hi:AtInertia p x) : y x=0:=by
  obtain ⟨Q,hQ,hq,hx'⟩:=hi
  have hp2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hnr:(2:ZI)*r∉Q:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_natCast]
    exact mul_ne_zero (by simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp2)
      (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p r).mp hr)
  by_cases ha:∀q∈S,¬AtInertia q x
  · exact h.away _ hx ⟨Q,hQ,hnr,hx'⟩ ha
  push Not at ha
  obtain ⟨l,hl,hl'⟩:=ha
  obtain ⟨v,s,hv,hs,hw⟩:=turn_prime ho Q hρ
  have eq {g:GI} {q:ℕ} (aq:q∈S) (ag:AtInertia q g) : g • v=v :=
    prime_away (p:=p) (hS q aq).1 (fun hq=>hn (hq ▸ aq)) ag hv
  have cut (g:GI) (hg:g∈cutGroup χ) (hy:InQ Q g) (hb:g • v≠v) : y g=0:=
    h.away g hg ⟨Q,hQ,hnr,hy⟩ (fun _ hk hky=>hb (eq hk hky))
  have hm:(ρ s).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ s).property
  have hz:=cut _ ((cutGroup χ).mul_mem hm hx) (atInertia_mul Q hs hx')
    (by rw [mul_smul,eq hl hl'];exact hw)
  rw [h.sum _ hm _ hx,cut _ hm hs hw,add_zero] at hz
  have hz':=congrArg (act m (ρ s).val⁻¹) hz
  rw [←act_mul,inv_mul_cancel,act_one,show act m (ρ s).val⁻¹ 0=0 from map_zero (actHom m (ρ s).val⁻¹)] at hz'
  exact hz'

def toll (c:ℕ) : ℕ:=(2:ℕ)^(c^2)

theorem Portage.odd_branch {k:ℕ} [hp:Fact p.Prime] [Fact r.Prime]
    (sm:Sample k ε m) (h:Portage m χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m)⊆S)
    (hc:Ceiling m χ S r c) (ho:p≠2) (a:GI) :
    ∃P:Geom (m:ℚ_[p]), ∀σ:Γ ℚ_[p],χ (resGal (Rat.castHom ℚ_[p]) σ)=1→
      act (m:ℚ_[p]) σ P-P=
        mapGeom (Rat.castHom ℚ_[p]) m
          (act m a ((toll c • y) (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*a))) := by
  let A:=a⁻¹
  let U:Subgroup (Γ ℚ_[p]):=(cutGroup χ).comap (atVertex p A).toMonoidHom
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=(cut_open χ).preimage (atVertex p A).continuous
  let z:Γ ℚ_[p]→Geom m:=fun g=>y (atVertex p A g)
  have hz (g:Γ ℚ_[p]) (hg:g∈U) (f:Γ ℚ_[p]) (hf:f∈U) :
      z (g*f)=z g+act m (atVertex p A g) (z f):=by
    dsimp only [z]
    rw [map_mul,h.sum (atVertex p A g) hg (atVertex p A f) hf,add_comm]
  have hl:Loc z:=fun g=>((atVertex p A).continuous.tendsto g).eventually (h.seen _)
  have hU (σ:Γ ℚ_[p]) (hs:χ (resGal (Rat.castHom ℚ_[p]) σ)=1):σ∈U:=by
    change χ (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*(a⁻¹)⁻¹)=1
    rw [inv_inv,System.conj_sign,hs]
  have heq (σ:Γ ℚ_[p]) : toll c • put m p A (z σ)=
      mapGeom (Rat.castHom ℚ_[p]) m
        (act m a ((toll c • y) (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*a))) := by
    rw [←map_nsmul]
    change mapGeom (Rat.castHom ℚ_[p]) m
      (act m (a⁻¹)⁻¹ (toll c • y (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*(a⁻¹)⁻¹)))=_
    rw [inv_inv]
    rfl
  by_cases hh:p∈S ∨ p=r
  · have hm:(m:ℚ_[p])≠0:=by exact_mod_cast sm.gates.1.ne'
    have hm':(m:ℚ_[p])≠1:=by exact_mod_cast sm.gates.2.1.ne
    have hw:=open_price p ho ou hm hm' (hc p hh ho A e)
    obtain ⟨P,_,hP⟩:=hw (fun g=>put m p A (z g))
      (fun g hg f hf=>by rw [hz _ hg _ hf,map_add,put_act])
      (fun g _=>by rw [←map_nsmul,show (2:ℕ)^e • z g=0 from h.cap _,map_zero])
      (fun g=>(hl g).mono fun _ hv=>congrArg (put m p A) hv)
    exact ⟨P,fun σ hs=>(hP σ (hU σ hs)).trans (heq σ)⟩
  push Not at hh
  have hr:¬p∣r:=mt (Nat.prime_dvd_prime_iff_eq hp.out Fact.out).mp hh.2
  have h2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hb:¬p∣Geometry.bad m:=fun hv=>hh.1 (hB (Finset.mem_erase.mpr
    ⟨ho,Nat.mem_primeFactors.mpr ⟨hp.out,hv,Geometry.bad_ne sm⟩⟩))
  obtain ⟨d,hd⟩:=ReciprocalSums.WeilPairing.Moving.constant_place sm χ p ho
  obtain ⟨P,hP⟩:=unramified (e:=e) sm h2 hb ou A (hd A) (fun g:U=>z g.val)
    (fun g f=>hz g.val g.property f.val f.property)
    (fun _=>h.cap _)
    (fun g=> (continuous_subtype_val.tendsto g).eventually (hl g.val))
    (fun g hg=>h.off_prime hρ hS ho hh.1 hr g.property hg)
  refine ⟨toll c • P,fun σ hs=>?_⟩
  rw [←heq,←hP ⟨σ,hU σ hs⟩,smul_sub]
  exact congrArg (fun T=>T-toll c • P) (map_nsmul (actHom (m:ℚ_[p]) σ) (toll c) P)

theorem Portage.register {k:ℕ} [Fact ℓ.Prime] [Fact r.Prime]
    (sm:Sample k ε m) (hχ:Cuts (-(ℓ:ℚ)) χ) (h:Portage m χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m)⊆S)
    (hc:Ceiling m χ S r c)
    (h₂:∀a:GI, ∃P:Geom (m:ℚ_[2]),∀σ:Γ ℚ_[2],
      LocalTwo.branchAt m a (y (a⁻¹*resGal (Rat.castHom ℚ_[2]) σ*a))=act (m:ℚ_[2]) σ P-P) :
    toll c • y ∈ (ordinary m).hcycles χ := by
  refine ⟨fun σ hs=>?_,fun σ τ hs ht=>?_,?_,?_,?_⟩
  · rw [Pi.smul_apply,h.zero _ hs,smul_zero];rfl
  · simp only [Pi.smul_apply,h.sum _ hs _ ht,smul_add]
    exact congrArg (fun w=>w+toll c • y σ) (map_nsmul (actHom m σ) (toll c) (y τ)).symm
  · exact (h.seen 1).mono (fun σ hs=>by rw [Pi.smul_apply,hs,h.one,smul_zero];rfl)
  · refine AddCommGroup.mem_primaryComponent.mpr ⟨e,?_⟩
    funext σ
    change (2:ℕ)^e • ((toll c) • y σ)=0
    rw [smul_comm,h.cap,smul_zero]
  intro v a
  cases v with
  | none =>
    refine ⟨0,fun σ hs=>?_⟩
    have he:σ=1:=real_zero hχ σ hs
    subst σ
    rw [map_one,map_zero,sub_zero,mul_one,inv_mul_cancel,Pi.smul_apply,h.one,
      smul_zero]
    exact ((congrArg ((ordinary m).r none) (map_zero ((ordinary m).ρ a))).trans
      (map_zero ((ordinary m).r none))).symm
  | some q =>
    obtain ⟨p,hp⟩:=q
    let _ : Fact p.Prime:=⟨hp⟩
    by_cases ho:p=2
    · subst p
      obtain ⟨P,hP⟩:=h₂ a
      have hp' (σ:Γ ℚ_[2]):actHom (m:ℚ_[2]) σ (toll c • P)-toll c • P=
          LocalTwo.branchAt m a (toll c • y (a⁻¹*resGal (Rat.castHom ℚ_[2]) σ*a)):=by
        rw [map_nsmul,map_nsmul,←smul_sub,hP]
        rfl
      exact ⟨toll c • P,fun σ _=>hp' σ⟩
    exact h.odd_branch sm hρ hS hB hc ho a

end ReciprocalSums.DescentCohomology.Bank
end

/-! # Arithmetic labels at the last occupied address
The passage between the algebraic closures uses the same equivariant
isomorphism for every place and for every index. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open WeierstrassCurve Filter
open scoped Classical Topology ReciprocalSums.EllipticCurves.Center.System
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {S:Finset ℕ} {r n e p c ℓ:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}

theorem here_exact (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ) :
    Function.Bijective (here i m) := by
  have h₁:i.toRingHom (ι ℚ m)=ι (cutField χ) (m:cutField χ):=by simp
  have h₂:i.symm.toRingHom (ι (cutField χ) (m:cutField χ))=ι ℚ m:=by simp
  refine ⟨onPoints_injective i.toRingHom h₁,fun P=>⟨onPoints i.symm.toRingHom h₂ P,?_⟩⟩
  change onPoints i.toRingHom h₁ (onPoints i.symm.toRingHom h₂ P)=P
  cases P with
  | zero=>rfl
  | some x y hx=>
    rw [onPoints_some,onPoints_some,Affine.Point.some.injEq]
    exact ⟨i.apply_symm_apply x,i.apply_symm_apply y⟩

theorem here_act (he:Intertwines i ρ) (σ:Γ (cutField χ)) (P:Geom m) :
    here i m (act m (ρ σ).val P)=act (m:cutField χ) σ (here i m P) := by
  have h₁:i.toRingHom (ι ℚ m)=ι (cutField χ) (m:cutField χ):=by simp
  change onPoints i.toRingHom h₁ (act m (ρ σ).val P)=
    act (m:cutField χ) σ (onPoints i.toRingHom h₁ P)
  cases P with
  | zero=>rfl
  | some x y hx=>
    rw [act_some,onPoints_some,onPoints_some,act_some,Affine.Point.some.injEq]
    exact ⟨he σ x,he σ y⟩

theorem reached (he:Intertwines i ρ) {a:GI} (ha:a∈cutGroup χ) :
    ∃σ:Γ (cutField χ),(ρ σ).val=a := by
  rw [←cut_fixing] at ha
  obtain ⟨σ,hσ⟩:=he.bijective.surjective ⟨a,ha⟩
  exact ⟨σ,congrArg Subtype.val hσ⟩

theorem relabel (he:Intertwines i ρ) (hc:Continuous ρ)
    {x:Γ (cutField χ)→Geom (m:cutField χ)}
    (hx:∀σ τ,x (σ*τ)=act (m:cutField χ) σ (x τ)+x σ)
    (hl:Loc x) (hk:∀σ,(2:ℕ)^e • x σ=0)
    (ho:∀σ∈outside ρ r S,x σ=0) :
    ∃y:GI→Geom m,Portage m χ S r e y ∧ ∀σ,here i m (y (ρ σ).val)=x σ := by
  let w:Γ (cutField χ) ≃ₜ (cutField χ).fixingSubgroup:=
    (Equiv.ofBijective ρ he.bijective).toHomeomorphOfContinuousClosed hc
      (fun _ hs=>(hs.isCompact.image hc).isClosed)
  let E:=Equiv.ofBijective (here i m) (here_exact i m)
  let y:GI→Geom m:=fun g=>if h:g∈(cutField χ).fixingSubgroup then
    E.symm (x (w.symm ⟨g,h⟩)) else 0
  have read (σ:Γ (cutField χ)) : here i m (y (ρ σ).val)=x σ:=by
    dsimp only [y]
    rw [dite_eq_left (ρ σ).property]
    change E (E.symm (x (w.symm (w σ))))=x σ
    rw [E.apply_symm_apply,w.symm_apply_apply]
  have hz (g:GI) (h:χ g≠1):y g=0:=by
    have h':g∉(cutField χ).fixingSubgroup:=by rw [cut_fixing];exact h
    exact dite_eq_right h'
  have inj:=(here_exact i m).1
  refine ⟨y,⟨hz,?_,?_,?_,?_⟩,read⟩
  · intro g hg f hf
    obtain ⟨σ,rfl⟩:=reached he hg
    obtain ⟨τ,rfl⟩:=reached he hf
    apply inj
    rw [←Subgroup.coe_mul,←map_mul,read,hx,map_add,here_act he,read,read]
  · intro g
    by_cases h:g∈cutGroup χ
    · obtain ⟨σ,rfl⟩:=reached he h
      have hp:IsOpen ((cutField χ).fixingSubgroup:Set GI):=by rw [cut_fixing];exact cut_open _
      have hop:IsOpenMap (fun σ:Γ (cutField χ)=>(ρ σ).val):=
        hp.isOpenMap_subtype_val.comp w.isOpenMap
      refine Filter.Eventually.filter_mono (isOpenMap_iff_nhds_le.mp hop σ) ?_
      rw [Filter.eventually_map]
      exact (hl σ).mono fun τ hτ=>inj (by rw [read,read,hτ])
    have ho':IsOpen (cutGroup χ:Set GI)ᶜ:=((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isOpen_compl
    exact (ho'.eventually_mem h).mono fun a ha=>(hz a ha).trans (hz _ h).symm
  · intro g
    by_cases h:g∈cutGroup χ
    · obtain ⟨σ,rfl⟩:=reached he h
      apply inj
      rw [map_nsmul,read,hk,map_zero]
    rw [hz _ h,smul_zero]
  · intro g hg hu hv
    obtain ⟨σ,rfl⟩:=reached he hg
    apply inj
    rw [read,ho σ ⟨hu,hv⟩,map_zero]

theorem last_labels [Fact ℓ.Prime] [Fact r.Prime] {τ:GI}
    (sm:Sample p ε m) (h:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ)
    (hχ:Cuts (-(ℓ:ℚ)) χ) (hs:χ τ≠1) (hd:LocalTwo.Splits χ)
    (he:Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F')
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m)⊆S)
    (ht:Ceiling m χ S r c)
    {I:Type} (x:I→Γ (cutField χ)→Geom (m:cutField χ))
    (hx:∀j σ τ,x j (σ*τ)=act (m:cutField χ) σ (x j τ)+x j σ)
    (hl:∀j,Loc (x j)) (hk:∀j σ,(2:ℕ)^e • x j σ=0)
    (ho:∀j,∀σ∈outside ρ r S,x j σ=0)
    (h₁:∀j,∃P:Geom (m:k),∀σ:Γ k,place m F (x j (resGal F σ))=act (m:k) σ P-P)
    (h₂:∀j,∃P:Geom (m:k),∀σ:Γ k,place m F' (x j (resGal F' σ))=act (m:k) σ P-P) :
    ∃φ:I→Fin (2^e),∀j l,φ j=φ l→∃Q:Geom (m:cutField χ),
      (2:ℕ)^e • Q=0 ∧ ∀σ,act (m:cutField χ) σ Q-Q=
        (2:ℕ)^(4+c^2) • (x j σ-x l σ):=by
  choose y hy hu using fun j=>relabel he hc (hx j) (hl j) (hk j) (ho j)
  have reg (j:I):toll c • y j∈(ordinary m).hcycles χ:=
    (hy j).register sm hχ he.bijective.surjective hS hB ht
      (both_places he hf (hu j) (hy j).sum (h₁ j) (h₂ j))
  let X:I→(ordinary m).hcycles χ:=fun j=>⟨toll c • y j,reg j⟩
  have bound (j:I):(2:ℕ)^e • X j=0:=by
    apply Subtype.ext
    change (2:ℕ)^e • (toll c • y j)=0
    rw [smul_comm,show (2:ℕ)^e • y j=0 by funext σ;exact (hy j).cap σ,smul_zero]
  obtain ⟨φ,hφ⟩:=class_marks sm h hχ hs hd X bound
  refine ⟨φ,fun j l hj=>?_⟩
  obtain ⟨Q,hq,hQ⟩:=hφ j l hj
  refine ⟨here i m Q,by rw [←map_nsmul,hq,map_zero],fun σ=>?_⟩
  have hin:χ (ρ σ).val=1:=by
    change (ρ σ).val∈cutGroup χ
    rw [←cut_fixing]
    exact (ρ σ).property
  have hh:=congrFun hQ (ρ σ).val
  change (if χ (ρ σ).val=1 then act m (ρ σ).val Q-Q else 0)=
    (16:ℕ) • ((toll c) • y j (ρ σ).val-(toll c) • y l (ρ σ).val) at hh
  rw [ite_eq_left hin] at hh
  change act m (ρ σ).val Q-Q=
    (16:ℕ) • ((toll c) • y j (ρ σ).val-(toll c) • y l (ρ σ).val) at hh
  rw [←here_act he,←map_sub,hh,map_nsmul,map_sub,map_nsmul,map_nsmul,hu,hu,
      ←smul_sub,pow_add,mul_smul]
  rfl

end ReciprocalSums.DescentCohomology.Bank
end
