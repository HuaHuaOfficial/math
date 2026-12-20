import ReciprocalSums.PrincipalSeries.Steady
import ReciprocalSums.Modularity.CrossB
import ReciprocalSums.Diophantine.WeightApprox

/-! The same two integral comparison matrices act on every address.
Finite precision costs 3 bits in one direction, 1 in the other. There
is no uniform bound on the number, size or scaling of the natural coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]

section
variable {G J:Type*} [AddCommGroup G] {U:Axes G} {a:ℕ}

def pointForm (U:Axes G) (a:ℕ):V ℤ→+G:=
  AddMonoidHom.mk' (ipoint U a) (by
    intro x y
    simp only [ipoint,Pi.add_apply,ReciprocalSums.TateModule.combine,add_smul]
    abel)

def form (B:M ℤ):V ℤ→+V ℤ:=AddMonoidHom.mk' (B *ᵥ ·) (mulVec_add B)

lemma transports_zero (B:M ℤ) {w:V ℤ} (hw:pointForm U a w=0) :
    pointForm U a (form B w)=0:=by
  have he:ipoint U a ((1:M ℤ) *ᵥ w)=(0:ℕ) • ipoint U a w:=by
    rw [one_mulVec,zero_smul];exact hw
  have hd:∀j,(2:ℤ)^a∣w j:=fun j=>by simpa using ReciprocalSums.EllipticCurves.Inert.point_dvd he j
  choose z hz using hd
  have h:w=(2:ℤ)^a • z:=funext hz
  rw [h,map_zsmul,map_zsmul]
  have hh:=ipoint_tors U a (form B z)
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

lemma collapse [Fintype J] (U:Axes G) (a:ℕ) (f:J→ℕ)
    (X Y:J→G) (hx:∀j,(2:ℕ)^a • X j=0) (hy:∀j,(2:ℕ)^a • Y j=0)
    {B:M ℤ} {d:ℕ}
    (h:∀j,∀v w:V ℤ,ipoint U a v=X j→ipoint U a w=Y j→
      ipoint U a (B *ᵥ w)=d • ipoint U a v)
    (n:ℕ) (hz:n • (∑j,f j • Y j)=0) :
    (n*d) • (∑j,f j • X j)=0:=by
  let w (j:J):V ℤ:=integral U a (Y j)
  have hw (j:J):pointForm U a (w j)=Y j:=integral_spec U (hy j)
  have hx' (j:J):pointForm U a (form B (w j))=d • X j:=by
    exact (h j _ _ (integral_spec U (hx j)) (hw j)).trans (congrArg (d • ·) (integral_spec U (hx j)))
  have h0:pointForm U a (n • ∑j,f j • w j)=0:=by
    simp only [map_nsmul,map_sum,hw,hz]
  have h1:=transports_zero B h0
  rw [mul_smul]
  simp only [map_nsmul,map_sum,hx'] at h1
  rw [Finset.smul_sum]
  rw [show ∑j,d • (f j • X j)=∑j,f j • (d • X j) from Finset.sum_congr rfl (fun _ _=>smul_comm _ _ _)]
  exact h1
end

variable {m:ℚ} {I:Type} {J:I→Type} [∀i,Fintype (J i)] {a:I→ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {X Y:∀i,J i→Geom m}

def weighted (f:∀i,J i→ℕ) (X:∀i,J i→Geom m) (i:I):Geom m:=∑j,f i j • X i j

theorem weighted_cap (f:∀i,J i→ℕ)
    (hx:∀ᶠ i in (u:Filter I),∀j,(2:ℕ)^(a i) • X i j=0):
    BoundedAt u a (weighted f X):=by
  filter_upwards [hx] with i hi
  unfold weighted
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _=>by rw [smul_comm,hi,smul_zero]

lemma limiting (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,J i→ℕ) (d:ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃B:M ℤ,∀j,∀v w:V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ipoint U (a i) (B *ᵥ w)=(2:ℕ)^d • ipoint U (a i) v)
    (hz:residue U u a (weighted f Y)=0):
    residue U u a (weighted f X)=0:=by
  apply slot_ext U
  intro b
  have hx:=weighted_cap f (hh.mono (fun _ h=>h.1))
  have hy:=weighted_cap f (hh.mono (fun _ h=>h.2.1))
  obtain ⟨i,hi,he,hx',hy'⟩:=(hh.and ((ha.eventually (eventually_ge_atTop (b+d))).and
    ((residue_event U ha hx b).and (residue_event U ha hy (b+d))))).exists
  rw [hz,map_zero] at hy'
  rw [hx',map_zero,show a i-b=(a i-(b+d))+d by omega,pow_add]
  obtain ⟨A,hA⟩:=hi.2.2
  exact collapse U (a i) (f i) _ _ hi.1 hi.2.1 hA _ hy'.symm

theorem same_kernel (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,J i→ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃A B:M ℤ,∀j,∀v w:V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ReciprocalSums.EllipticCurves.Inert.Reads U (a i) A B v w):
    residue U u a (weighted f Y)=0 ↔ residue U u a (weighted f X)=0:=by
  constructor
  · refine limiting U ha f 3 ?_
    filter_upwards [hh] with i hi
    obtain ⟨hx,hy,A,B,hAB⟩:=hi
    exact ⟨hx,hy,B,fun j v w hv hw=>(hAB j v w hv hw).2⟩
  · refine limiting U ha f 1 ?_
    filter_upwards [hh] with i hi
    obtain ⟨hx,hy,A,B,hAB⟩:=hi
    exact ⟨hy,hx,A,fun j w v hw hv=>(hAB j v w hv hw).1⟩


section
variable {χ:Quad ℚ} {R:Type} [CommRing R] [Algebra O R]
    {L:I→cutGroup χ→R} {lam0:(I→cutGroup χ)→R}
    {g h:I→cutGroup χ} {z z':I→cutGroup χ→R→+Geom m}

/-- If the clock and the action both reduce to the identity then the
coboundary vanishes *at this reading*, not at the other places. -/
theorem normalized_at (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (hz:Tracks u a L z) (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hh:lam0 h= -1) (hg:lam0 g=1)
    (hi:∀ᶠ i in (u:Filter I),∀y:Geom m,(2:ℕ)^(a i) • y=0→move m (g i) y=y) (t:R):
    orientAt U u h (register U u a z) (g,t)=
      (TateImage.limit u (overCut U χ) h+1).det • register U u a z (g,t):=by
  have he (x:V O):TateImage.limit u (overCut U χ) g *ᵥ x=x:=by
    apply slot_ext U
    intro b
    obtain ⟨i,hi',hi'',hi'''⟩:=(hi.and ((ha.eventually (eventually_ge_atTop b)).and
      (slot_motion (u:=u) U b g x))).exists
    refine hi'''.trans (hi' _ ?_)
    obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hi''
    rw [hc,add_comm b c,pow_add,mul_smul,slot_tors,smul_zero]
  rw [orientAt_value (hz.inside (U:=U) ha hl) h hh,hg,one_mul,he,sub_self,add_zero]

theorem raw_at (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,R→J i→ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃A B:M ℤ,∀j,∀v w:V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ReciprocalSums.EllipticCurves.Inert.Reads U (a i) A B v w)
    (hx:∀ᶠ i in (u:Filter I),∀t,z i (g i) t=∑j,f i t j • X i j)
    (hy:∀ᶠ i in (u:Filter I),∀t,z' i (h i) t=∑j,f i t j • Y i j)
    (t:R) :
    register U u a z' (h,t)=0 ↔ register U u a z (g,t)=0:=by
  let w:=fun i=>f i t
  have fx :register U u a z (g,t)=residue U u a (weighted w X):=by
    have hX:=weighted_cap w (hh.mono fun _ h=>h.1)
    have hZ:BoundedAt u a (fun i=>z i (g i) t):=by
      filter_upwards [hx,hX] with i hi ht
      rw [hi]
      exact ht
    apply (residue_iff U ha hZ hX).mpr
    intro e
    filter_upwards [hx] with i hi
    rw [hi]; rfl
  have fy :register U u a z' (h,t)=residue U u a (weighted w Y):=by
    have hY:=weighted_cap w (hh.mono fun _ h=>h.2.1)
    have hZ:BoundedAt u a (fun i=>z' i (h i) t):=by
      filter_upwards [hy,hY] with i hi ht
      rw [hi]
      exact ht
    apply (residue_iff U ha hZ hY).mpr
    intro e
    filter_upwards [hy] with i hi
    rw [hi]; rfl
  rw [fx,fy]
  exact same_kernel U ha w hh
end

end ReciprocalSums.DescentCohomology.Shore.Compare
end


/-! Propagate a splitting from one true stabilizer to every branch at
the inert prime.  The inner-conjugation correction applies to an arbitrary
cocycle; neither individual factor is required to be unramified. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Weave.Previous
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace NumberField ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.FixedOdd
open Ideal MulAction Filter IntermediateField
open scoped Classical Topology Pointwise
variable {G:Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {p:ℕ} [Fact p.Prime]

lemma closed_group (Q:Ideal ZI) : IsClosed (stabilizer GI Q : Set GI) := by
  let :TopologicalSpace ZI:=⊥
  let :DiscreteTopology ZI:=⟨rfl⟩
  let :ContinuousSMul GI ZI:=integer_continuous
  have eq : (stabilizer GI Q:Set GI) = ⋂t:ZI,{g:GI|g⁻¹ • t∈Q ↔ t∈Q}:=by
    ext g
    rw [Set.mem_iInter]
    change g • Q=Q ↔ ∀t:ZI,g⁻¹ • t∈Q ↔ t∈Q
    rw [SetLike.ext_iff]
    simp only [mem_pointwise_smul_iff_inv_smul_mem]
  rw [eq]
  apply isClosed_iInter
  intro t
  have hc : Continuous (fun g:GI=>g⁻¹ • t):=continuous_inv.smul continuous_const
  exact (isClosed_discrete {y:ZI|y∈Q ↔ t∈Q}).preimage hc

lemma finite_powers {k:Type} [Field k] [Algebra (ZMod p) k]
    (ha:∀x:k,IsIntegral (ZMod p) x)
    (τ:G→*Gal(k/ZMod p)) (hl:∀x:k,Loc (fun g=>τ g x))
    (γ:G) (hγ:∀x:k,τ γ x=x^p) (V:Set G) (hv:IsOpen V) (hw:(τ.ker:Set G)⊆V)
    (g:G) : ∃n:ℕ,g*(γ^n)⁻¹∈V:=by
  obtain ⟨T,hT⟩:=finite_eyes τ hl hv hw
  let E:=IntermediateField.adjoin (ZMod p) (T:Set k)
  have :FiniteDimensional (ZMod p) E:=IntermediateField.finiteDimensional_adjoin (fun x _=>ha x)
  have :Finite E:=Module.finite_of_finite (ZMod p)
  let f:G→*Gal(E/ZMod p):=(AlgEquiv.restrictNormalHom E).comp τ
  have hh (g:G) (x:E):((f g x:E):k)=τ g (x:k):=
    AlgEquiv.restrictNormal_commutes (τ g) E x
  have hF:f γ=FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E:=by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [hh,hγ]
    change (x:k)^p=((x^Fintype.card (ZMod p):E):k)
    rw [ZMod.card]; rfl
  obtain ⟨n,hn⟩:=(FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) E).2 (f g)
  have hfg:f (g*(γ^n.val)⁻¹)=1:=by
    change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ n.val=f g at hn
    rw [map_mul,map_inv,map_pow,hF,hn,mul_inv_cancel]
  refine ⟨n.val,hT _ ?_⟩
  intro x hx
  let t:E:=⟨x,IntermediateField.subset_adjoin _ _ hx⟩
  have h:=hh (g*(γ^n.val)⁻¹) t
  rw [hfg] at h
  exact h.symm

lemma prime_powers (ε:G→*GI) (hc:Continuous ε) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hs:∀g,ε g∈stabilizer GI Q)
    (γ:G) (hγ:∀x:ZI,Ideal.Quotient.mk Q (ε γ • x)=(Ideal.Quotient.mk Q x)^p)
    (V:Set G) (hv:IsOpen V) (hw:{g:G|InQ Q (ε g)}⊆V)
    (g:G) : ∃n:ℕ,g*(γ^n)⁻¹∈V := by
  let _ : Q.IsMaximal:=maximal_above (p:=p) Q
  let _ := Ideal.Quotient.field Q
  let k:=ZI ⧸ Q
  let _ : Algebra (ZMod p) k:=(ZMod.castHom (dvd_refl p) k).toAlgebra
  let P:=Q.under ℤ
  let : Q.LiesOver P:=⟨rfl⟩
  let t (g:G):Gal(k/ZMod p):={
    __:=Ideal.Quotient.stabilizerHom Q P GI ⟨ε g,hs g⟩
    commutes':=by
      intro x
      rw [←ZMod.natCast_zmod_val x,map_natCast]
      exact map_natCast (Ideal.Quotient.stabilizerHom Q P GI ⟨ε g,hs g⟩) x.val }
  have ht (g:G) (x:ZI):t g (Ideal.Quotient.mk Q x)=Ideal.Quotient.mk Q (ε g • x):=rfl
  let τ:G→*Gal(k/ZMod p):={
    toFun:=t
    map_one':=by
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      rw [ht,map_one,one_smul];rfl
    map_mul':=by
      intro g h
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      rw [AlgEquiv.mul_apply,ht,ht,ht,map_mul,mul_smul] }
  have e:{g:G|InQ Q (ε g)}=(τ.ker:Set G):=by
    ext g
    constructor
    · intro hg
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      exact hg a
    · intro hg x
      exact DFunLike.congr_fun (show τ g=1 from hg) (Ideal.Quotient.mk Q x)
  rw [e] at hw
  refine finite_powers (p:=p) ?_ τ ?_ γ ?_ V hv hw g
  · intro x
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    exact IsIntegral.map_of_comp_eq (algebraMap ℤ (ZMod p)) (Ideal.Quotient.mk Q)
      (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral a)
  · intro x g
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    let :TopologicalSpace ZI:=⊥
    let :DiscreteTopology ZI:=⟨rfl⟩
    let :ContinuousSMul GI ZI:=integer_continuous
    have hu:Continuous (fun y=>ε y • a):=hc.smul continuous_const
    filter_upwards [(hu.tendsto g).eventually ((isOpen_discrete ({ε g • a}:Set ZI)).eventually_mem
      (Set.mem_singleton _))] with y hy
    exact congrArg (Ideal.Quotient.mk Q) (show ε y • a=ε g • a from hy)
  intro x
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact hγ a


open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.WeilPairing
local notation "O" => ℤ_[2]
variable {m:ℚ} {I V:Type} [AddCommGroup I] [CommRing V] [Algebra O V]
    {e:ℕ} {a:I→V} {b:GI→I} {X:GI→V→+Geom m} {H:Subgroup GI} {γ:GI}

lemma step_null (c:V) (h:GI):step m c h 0=0:=by
  apply AddMonoidHom.ext
  intro v
  rw [step_at,AddMonoidHom.zero_apply,act_zero,AddMonoidHom.zero_apply]

lemma stable_frob (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (hf:∀x:ZI,Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^p):
    γ∈stabilizer GI Q:=by
  change γ • Q=Q
  apply SetLike.ext
  intro t
  rw [mem_pointwise_smul_iff_inv_smul_mem,←Ideal.Quotient.eq_zero_iff_mem,
    ←Ideal.Quotient.eq_zero_iff_mem]
  have he:=hf (γ⁻¹ • t)
  rw [smul_inv_smul] at he
  rw [he,pow_eq_zero_iff (Fact.out:p.Prime).ne_zero]

variable {χ:Quad ℚ}

lemma shift_stable {Q T:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p] [T.IsPrime]
    [CharP (ZI ⧸ T) p] (hs:γ∈stabilizer GI Q) (hγ:γ∉cutGroup χ) :
    ∃u∈cutGroup χ,u • Q=T:=by
  obtain ⟨u,hu⟩:=conjugate_prime (P:=Q) (Q:=T) (p:=p)
  by_cases hh:u∈cutGroup χ
  · exact ⟨u,hh,hu⟩
  have eu:χ u= -1:=(Int.units_eq_one_or (χ u)).resolve_left hh
  have eγ:χ γ= -1:=(Int.units_eq_one_or (χ γ)).resolve_left hγ
  refine ⟨u*γ,?_,by rw [mul_smul,show γ • Q=Q from hs,hu]⟩
  change χ (u*γ)=1
  rw [map_mul,eu,eγ,neg_mul_neg,one_mul]

open ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower.Binary.Compass

lemma read_subset {Q:Ideal ZI} {N:ℕ} {c:GI→GI→AAˣ} (d:GI)
    (hQ:∀g,atVertex p d g ∈ stabilizer GI Q)
    (hs:Split (stabilizer GI Q ⊓ H) N c) :
    Split (Braid.subPlace H p d) N (localValue (vertex p) d c):=by
  obtain ⟨b,hb,he⟩:=hs
  let B:=Units.map (twistedMap (vertex p) d).toMonoidHom
  let t:=atVertex p d
  have hB (g:Γ ℚ_[p]) (x:AAˣ) :
      B (actU (t g) x)=actU g (B x):=Units.ext (twisted_scalar (vertex p) d g x.val)
  refine ⟨fun g=>B (b (t g)),?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · intro g
    exact ((hb.pre t.continuous) g).mono (fun y hy=>congrArg B hy)
  · exact (map_pow B (b (t g)) N).symm.trans
      ((congrArg B (he (t g) ⟨hQ g,hg⟩).1).trans (map_one B))
  change B (c (t g) (t f))=_
  rw [(he _ ⟨hQ g,hg⟩).2 _ ⟨hQ f,hf⟩,ReciprocalSums.WeilPairing.Descent.boundary,
    map_div,map_mul,hB,←map_mul t]
  rfl

/-- Conjugation of the *full* two-cocycle, without assuming that it is
normalized at the identity or that either one-row is unramified. -/
theorem all_places (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {N:ℕ} {c:GI→GI→AAˣ}
    (hc:Cycle (cutGroup χ) N c) (hγQ:γ∈stabilizer GI Q) (hγ:γ∉cutGroup χ)
    (hs:Split (stabilizer GI Q ⊓ cutGroup χ) N c) (d:GI):
    Split (Braid.subPlace (cutGroup χ) p d) N (localValue (vertex p) d c):=by
  obtain ⟨T,hT,hp',hT'⟩:=chosen_prime (p:=p) d
  obtain ⟨z,hz,ht⟩:=shift_stable (p:=p) (Q:=Q) (T:=T) hγQ hγ
  apply read_subset d hT'
  let H:=cutGroup χ
  let r:GI→*GI:=(MulAut.conj z⁻¹).toMonoidHom
  have hr (g:GI):r g=z⁻¹*g*z:=by
    change z⁻¹ * g * (z⁻¹)⁻¹=_
    rw [inv_inv]
  have hr' (g:GI):g*z=z*r g:=by rw [hr]; group
  have rh:Continuous r:=by
    change Continuous (fun g=>r g)
    simp only [hr]
    fun_prop
  have hrH (g:GI) (hg:g∈H):r g ∈ H:=by
    rw [hr]
    exact H.mul_mem (H.mul_mem (H.inv_mem hz) hg) hz
  have hrQ (g:GI) (hg:g∈stabilizer GI T ⊓ H):r g∈stabilizer GI Q ⊓ H:=by
    refine ⟨?_,hrH g hg.2⟩
    change r g • Q=Q
    rw [hr,mul_smul,ht,mul_smul,show g • T=T from hg.1,←ht,inv_smul_smul]
  obtain ⟨b,hb,he⟩:=hs
  let v:GI→AAˣ:=fun g=>actU z (b (r g))
  let w:GI→AAˣ:=fun g=>c g z/c z (r g)
  have hv:Loc v:=fun g=>((hb.pre rh) g).mono (fun f hf=>congrArg (actU z) hf)
  have hw:Loc w:=by
    intro g
    filter_upwards [hc.1.pre (continuous_id.prodMk (continuous_const (y:=z))) g,
      hc.1.pre ((continuous_const (y:=z)).prodMk rh) g] with f h₁ h₂
    exact congrArg₂ (·/·) h₁ h₂
  refine ⟨fun g=>v g*w g,?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · intro g
    filter_upwards [hv g,hw g] with f h₀ h₁
    exact congrArg₂ (·*·) h₀ h₁
  · change (actU z (b (r g))*(c g z/c z (r g)))^N=1
    rw [mul_pow,←map_pow,(he _ (hrQ g hg)).1,map_one,div_pow,(hc.2 _ hg.2 _ hz).1,
      (hc.2 _ hz _ (hrH g hg.2)).1,div_one,mul_one]
  have hbd:actU z (c (r g) (r f))=ReciprocalSums.WeilPairing.Descent.boundary v g f:=by
    rw [(he _ (hrQ g hg)).2 _ (hrQ f hf),ReciprocalSums.WeilPairing.Descent.boundary,map_div,map_mul,
      ←actU_product z (r g),←hr',actU_product,←map_mul r]
    rfl
  rw [change_rep hc hz (hrH g hg.2) (hrH f hf.2) hg.2 hf.2 (hr' g) (hr' f),
    hbd,←map_mul r,d_mul]
  rfl

end ReciprocalSums.DescentCohomology.Weave.Previous
end
