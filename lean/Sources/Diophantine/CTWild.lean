import DotsCTWidth

/-!
# Integral tame Frobenius on the actual absolute inertia subgroup

At a prime p away from two, the relation Fr τ Fr⁻¹ = τ^p holds on
every locally constant 2-primary abelian quotient of the same absolute
inertia group.  No presentation of local Galois groups is assumed: the
argument uses a finite weighted sum on the fixed field of the character
kernel and the nonvanishing residue-ratio lemma.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCT.TameLift
open AstraRay G5.AstraFrob G5.AstraOnePlace NumberField AstraSelmer DotsCurve.Tower
open IntermediateField InfiniteGalois Ideal Filter
open scoped Classical Pointwise Topology
variable {K : Type} [Field K] [CharZero K] {H : Subgroup (Γ K)}
    {n : ℕ} [NeZero n]

section Eigen
variable {q : H → ZMod n} {ξ : Ω K}

theorem same_pow (hξ : ξ^n=1) {a b : ℕ} (h : (a:ZMod n)=(b:ZMod n)) : ξ^a=ξ^b :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp h) hξ

set_option maxHeartbeats 750000 in
/-- Notice that the character need not be primitive or surjective. -/
theorem eigen (hH : IsClosed (H:Set (Γ K))) (hc : Continuous q)
    (hq : ∀ x y, q (x*y)=q x+q y) (hξ : ξ^n=1)
    (hf : ∀ g : H, g.val ξ=ξ) :
    ∃ z : Ω K, z≠0 ∧ ∀ x : H, x.val z=ξ^(q x).val*z := by
  have h₀ : q 1=0 := by
    have he := hq 1 1
    rw [one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  let φ : H →* Multiplicative (ZMod n) := {
    toFun := fun x => Multiplicative.ofAdd (q x)
    map_one' := congrArg Multiplicative.ofAdd h₀
    map_mul' := fun x y => congrArg Multiplicative.ofAdd (hq x y) }
  let N := φ.ker.map H.subtype
  have hc' : IsClosed {x : H | q x=0} := isClosed_eq hc continuous_const
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hN : IsClosed (N : Set (Γ K)) :=
    (hc'.isCompact.image continuous_subtype_val).isClosed
  let E := fixedField N
  have fix (g : H) : (∀ x : E, g.val x=x) ↔ φ g=1 := by
    have he : (∀ x : E, g.val x=x) ↔ g.val∈E.fixingSubgroup :=
      ⟨fun h => (mem_fixingSubgroup_iff _ _).mpr fun x hx => h ⟨x,hx⟩,
        fun h x => (mem_fixingSubgroup_iff _ _).mp h _ x.property⟩
    rw [he,show E.fixingSubgroup=N from fixingSubgroup_fixedField ⟨N,hN⟩]
    refine ⟨?_,fun h => ⟨g,h,rfl⟩⟩
    rintro ⟨x,hx,hx'⟩
    rw [←show x=g from Subtype.ext hx']
    exact hx
  have hiff (g h : H) : (∀ x : E, g.val x=h.val x) ↔ φ g=φ h := by
    have he : (∀ x : E, g.val x=h.val x) ↔ (∀ x : E, (h⁻¹*g).val x=x) := by
      refine forall_congr' fun x => ?_
      change g.val x=h.val x ↔ h.val⁻¹ (g.val x)=x
      exact (AlgEquiv.symm_apply_eq h.val).symm
    rw [he,fix,map_mul,map_inv,inv_mul_eq_one,eq_comm]
  choose rep hr using fun u : φ.range => u.property
  let y (u : φ.range) : E →* Ω K :=
    (rep u).val.toRingEquiv.toRingHom.toMonoidHom.comp (algebraMap E (Ω K)).toMonoidHom
  have hy : Function.Injective y := by
    intro u v h
    have he := (hiff (rep u) (rep v)).mp fun x => DFunLike.congr_fun h x
    rw [hr,hr] at he
    exact Subtype.ext he
  let w (u : φ.range) := ξ^(-u.val.toAdd).val
  let F (v : E) := ∑ u : φ.range, w u * y u v
  have hn : ∃ v, F v≠0 := by
    by_contra! h
    have hz : ∑ u : φ.range, w u • (y u : E → Ω K)=0 := by
      funext x
      rw [Finset.sum_apply]
      exact h x
    have hx := (linearIndependent_iff'.mp ((linearIndependent_monoidHom E (Ω K)).comp y hy))
      _ _ hz 1 (Finset.mem_univ _)
    have h1 : w 1=1 := by
      change ξ^(-(0:ZMod n)).val=1
      rw [neg_zero,ZMod.val_zero,pow_zero]
    exact one_ne_zero (h1.symm.trans hx)
  obtain ⟨v,hv⟩ := hn
  refine ⟨F v,hv,fun g => ?_⟩
  let b : φ.range := ⟨φ g,g,rfl⟩
  have hold (u : φ.range) : g.val (y u v)=y (b*u) v := by
    refine ((hiff (g*rep u) (rep (b*u))).mpr ?_) v
    rw [map_mul,hr,hr];rfl
  have weight (u : φ.range) : w u=ξ^(q g).val*w (b*u) := by
    unfold w
    rw [←pow_add]
    apply same_pow hξ
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    change -u.val.toAdd=q g+ -(q g+u.val.toAdd)
    abel
  unfold F
  rw [map_sum,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft b)
    (fun u : φ.range => ξ^(q g).val*(w u*y u v)))
  apply Finset.sum_congr rfl
  intro u _
  rw [map_mul,hold,show g.val (w u)=w u by unfold w;rw [map_pow,hf],weight u,mul_assoc]
  rfl
end Eigen

section Circle
variable {M : Type} [AddCommGroup M]

theorem as_digit {X : Type} [Group X] [TopologicalSpace X] {f : X → M}
    (hf : Loc f) (ha : ∀ x y, f (x*y)=f x+f y) (hn : ∀ x, n • f x=0)
    (l : Dual.Char M) :
    ∃ q : X → ZMod n, Continuous q ∧ (∀ x y, q (x*y)=q x+q y) ∧
      ∀ x y (b : ℕ), q x=b • q y → l (f x)=b • l (f y) := by
  let : Fact ((0:ℚ)<1) := ⟨zero_lt_one⟩
  let e : Dual.Circle := ↑((1:ℚ)/n)
  have he : orderOf (Multiplicative.ofAdd e)=n :=
    AddCircle.addOrderOf_period_div (p:=(1:ℚ)) (NeZero.pos n)
  have hm (a b : ℕ) : (a:ZMod n)=(b:ZMod n) ↔ a • e=b • e := by
    rw [ZMod.natCast_eq_natCast_iff]
    have ht := pow_eq_pow_iff_modEq (x:=Multiplicative.ofAdd e) (n:=a) (m:=b)
    rw [he] at ht
    exact ht.symm
  choose d hd using fun x => Dual.circle_generator (NeZero.pos n) (l (f x))
    (by rw [←map_nsmul,hn,map_zero])
  change ∀ x, d x • e=l (f x) at hd
  refine ⟨fun x => (d x : ZMod n),?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (tendsto_congr' (show (fun _ : X => (d x:ZMod n)) =ᶠ[𝓝 x] fun y =>
      (d y:ZMod n) from (hf x).mono fun y hy => (hm _ _).mpr
        (by rw [hd,hd,hy]))).mp tendsto_const_nhds
  · intro x y
    rw [←Nat.cast_add,hm,add_smul,hd,hd,hd,ha,map_add]
  intro x y b hh
  rw [nsmul_eq_mul,←Nat.cast_mul,hm,mul_smul,hd,hd] at hh
  exact hh

end Circle

section Local
variable {p a : ℕ} [Fact p.Prime] {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {K' : IntermediateField ℚ AA} {i : AA ≃ₐ[K'] Ω K'} {ρ : Γ K' →* K'.fixingSubgroup}
    {σ τ : Γ K'} {M : Type} [AddCommGroup M] {f : Γ K' → M}

def inertia (ρ : Γ K' →* K'.fixingSubgroup) (Q : Ideal ZI) : Subgroup (Γ K') :=
  (localInertia Q K'.fixingSubgroup).comap ρ

theorem conjugate (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=
      (Ideal.Quotient.mk Q x)^p) (hg : InQ Q (ρ τ).val) :
    InQ Q (ρ (σ⁻¹*τ*σ)).val := by
  have hs : (ρ σ).val⁻¹ • Q=Q := by
    apply SetLike.ext
    intro v
    rw [mem_pointwise_smul_iff_inv_smul_mem,inv_inv,
      ← Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,hf,
      pow_eq_zero_iff (Fact.out (p:=p.Prime)).ne_zero]
  have h := hg.conj (ρ σ).val⁻¹
  rw [hs,inv_inv] at h
  simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using h

set_option maxHeartbeats 1000000 in
theorem inertia_digit (he : Intertwines i ρ) (hρ : Continuous ρ)
    (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    {q : inertia ρ Q → ZMod (2^a)} (hc : Continuous q)
    (hq : ∀ x y, q (x*y)=q x+q y)
    {x y : inertia ρ Q} (hy : y.val=σ⁻¹*x.val*σ) : q x=p • q y := by
  have hd : ¬p∣(2:ℕ)^a := fun h => ho ((Fact.out (p:=p.Prime)).dvd_of_dvd_pow h)
  obtain ⟨ζ,hζ⟩ := integral_unity (show 0<(2:ℕ)^a by positivity)
  have hH : IsClosed (inertia ρ Q : Set (Γ K')) :=
    (inertia_closed Q K'.fixingSubgroup).preimage hρ
  have hx : (i (ζ:AA))^((2:ℕ)^a)=1 := by
    have hz : (ζ:AA)^((2:ℕ)^a)=1 := congrArg (fun z : ZI => (z:AA)) hζ.pow_eq_one
    rw [←map_pow,hz,map_one]
  have hfξ (g : inertia ρ Q) : g.val (i (ζ:AA))=i (ζ:AA) := by
    have hv : AtInertia p (ρ g.val).val := ⟨Q,inferInstance,inferInstance,g.property⟩
    rw [←he]
    exact congrArg i (congrArg (fun z : ZI => (z:AA)) (hv.cyclotomic ho a hζ.pow_eq_one))
  obtain ⟨w,hw,hw'⟩ := eigen hH hc hq hx hfξ
  let z := i.symm w
  have hz : z≠0 := (map_ne_zero_iff i.symm i.symm.injective).mpr hw
  have eq (g : inertia ρ Q) : (ρ g.val).val z=(ζ^(q g).val:ZI)*z := by
    apply i.injective
    rw [he,map_mul,show i z=w from i.apply_symm_apply _,hw' g]
    change i (ζ:AA)^(q g).val*w=i ((ζ:AA)^(q g).val)*w
    rw [map_pow]
  let k := FractionRing (ZI ⧸ Q)
  let : CharP k p := IsFractionRing.charP (ZI ⧸ Q) p
  let κ := algebraMap (ZI ⧸ Q) k
  let r := κ.comp (Ideal.Quotient.mk Q)
  have hF (v : ZI) (hv : r v≠0) : r ((ρ σ).val • v)≠0 := by
    rw [RingHom.comp_apply,hf,map_pow]
    exact pow_ne_zero _ hv
  have hG (v : ZI) : r ((ρ x.val).val • v)=r v := congrArg κ (x.property v)
  have hY := congrArg (ρ σ).val (eq y)
  simp only [hy,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] at hY
  rw [←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,
    AlgEquiv.mul_apply] at hY
  have hr : r (ζ^(q x).val)=r ((ρ σ).val • (ζ^(q y).val)) :=
    equal_signs hF hG hz (eq x) hY
  have heq (v : ZI) : r ((ρ σ).val • v)=r v^p := by
    rw [RingHom.comp_apply,hf,map_pow];rfl
  rw [heq,map_pow,map_pow,←pow_mul] at hr
  have hu := reduce_primitive r (mt (CharP.cast_eq_zero_iff k p _).mp hd) hζ
  have hh := (hu.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq.mp hr
  rw [←hu.eq_orderOf,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,mul_comm] at hh
  rwa [nsmul_eq_mul]

set_option maxHeartbeats 600000 in
/-- No finite-dimensional hypothesis on M. -/
theorem inertia_integral (he : Intertwines i ρ) (hρ : Continuous ρ)
    (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    (hτ : InQ Q (ρ τ).val) (hl : Loc f)
    (ha : ∀ x y, InQ Q (ρ x).val → InQ Q (ρ y).val → f (x*y)=f x+f y)
    (hk : ∀ x, (2:ℕ)^a • f x=0) :
    f τ=p • f (σ⁻¹*τ*σ) := by
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨l,lne⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
  let L : Dual.Char M := l
  let H := inertia ρ Q
  let c (g : H) := f g.val
  let x : H := ⟨τ,hτ⟩
  let y : H := ⟨σ⁻¹*τ*σ,conjugate hf hτ⟩
  have hc : Loc c := hl.pre continuous_subtype_val
  have hadd (x y : H) : c (x*y)=c x+c y := ha _ _ x.property y.property
  obtain ⟨q,hq,hq',hL⟩ := as_digit (n:=(2:ℕ)^a) hc hadd (fun g => hk g.val) L
  have ht := inertia_digit he hρ ho hf hq hq' (x:=x) (y:=y) rfl
  apply lne
  change L (c x-p • c y)=0
  rw [map_sub,map_nsmul,hL x y p ht,sub_self]

/-- For the local unramified coefficient system this is the actual
Frobenius relation on a cocycle, not only on its parity reduction. -/
theorem local_relation (he : Intertwines i ρ) (hρ : Continuous ρ)
    (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    (hτ : InQ Q (ρ τ).val) (hl : Loc f)
    (hu : ∀ x y, InQ Q (ρ x).val → f (x*y)=f x+f y)
    (hk : ∀ x, (2:ℕ)^a • f x=0)
    (F : M →+ M) (hs : ∀ y, f (σ*y)=f σ+F (f y)) :
    F (f τ)=p • f τ := by
  have h := inertia_integral he hρ ho hf hτ hl (fun x y ha _ => hu x y ha) hk
  have e := hs (σ⁻¹*τ*σ)
  rw [←mul_assoc,mul_inv_cancel_left,hu _ _ hτ] at e
  have h₀ : F (f (σ⁻¹*τ*σ))=f τ := add_left_cancel (e.symm.trans (add_comm _ _))
  exact (congrArg F h).trans (by rw [map_nsmul,h₀])

end Local
end DotsCT.TameLift
#print axioms DotsCT.TameLift.eigen
#print axioms DotsCT.TameLift.as_digit
#print axioms DotsCT.TameLift.inertia_digit
#print axioms DotsCT.TameLift.inertia_integral
#print axioms DotsCT.TameLift.local_relation
end