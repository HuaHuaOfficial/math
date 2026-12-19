import ReciprocalSums.DescentCohomology.CTDetector
import ReciprocalSums.DescentCohomology.CTSpread

/-!
# Two Frobenius-compatible probes on the same quadratic absolute group

At p split in the given quadratic cut K, use the supplied rational
Frobenius and its conjugate. No splitting of character families:
one ordered pair of probes tests *all* torsion boards simultaneously.
Neither member, nor either chosen Frobenius nor the twisting character,
depends on their precision or on the class.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.TameLift
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open Ideal IntermediateField ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Support Filter ReciprocalSums.DescentCohomology.Wires
open scoped Classical Pointwise Topology

variable {p a d N : ℕ} {Q : Ideal ZI}
  {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
  {ρ : Γ K →* K.fixingSubgroup} {δ : ZI} {u g : GI}

def Stamped (p : ℕ) (ρ : Γ K →* K.fixingSubgroup) (σ τ : Γ K) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧ Tests ρ Q τ ∧
    ∀ y : ZI, Ideal.Quotient.mk Q ((ρ σ).val • y)=(Ideal.Quotient.mk Q y)^p

def Pair (p : ℕ) (ρ : Γ K →* K.fixingSubgroup) (σ τ : Bool → Γ K) : Prop :=
  (∀ b, Stamped p ρ (σ b) (τ b)) ∧
  ∀ {M : Type} [AddCommGroup M] {a : ℕ} (f : Γ K → M), Loc f →
    (∀ x y, AtInertia p (ρ x).val → f (x*y)=f x+f y) →
    (∀ x y, f y=0 → f (x*y)=f x) →
    (∀ x, (2:ℕ)^a • f x=0) → (∀ j, f (τ j)=0) →
    ∀ h, AtInertia p (ρ h).val → f h=0

theorem lift_zero {M : Type} [AddCommGroup M] {a : ℕ} {τ z : Γ K}
    {f : Γ K → M} [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (ht : Tests ρ Q τ) (hl : Loc f)
    (ha : ∀ x y, AtInertia p (ρ x).val → f (x*y)=f x+f y)
    (hb : ∀ x y, f y=0 → f (x*y)=f x)
    (hk : ∀ x, (2:ℕ)^a • f x=0) (he : f τ=0)
    (h : AtInertia p (ρ z).val) (r : Γ K) (hr : InQ ((ρ r).val • Q) (ρ z).val) :
    f z=0 := by
  have hq : InQ Q (ρ (r⁻¹*z*r)).val := by
    have hy := hr.conj (ρ r).val⁻¹
    rw [inv_smul_smul,inv_inv] at hy
    simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using hy
  have hf := ht.2 hl (fun x y hx _ => ha x y ⟨Q,inferInstance,inferInstance,hx⟩)
    hk he _ hq
  have hx := hb r _ hf
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,ha _ _ h] at hx
  exact add_right_cancel (hx.trans (zero_add _).symm)

theorem conjugate_frob
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (g • x)=(Ideal.Quotient.mk Q x)^p)
    (u : GI) (x : ZI) :
    Ideal.Quotient.mk (u • Q) ((u*g*u⁻¹) • x)=(Ideal.Quotient.mk (u • Q) x)^p := by
  rw [←map_pow,Ideal.Quotient.eq,mem_pointwise_smul_iff_inv_smul_mem,smul_sub,
    mul_smul,mul_smul,inv_smul_smul,i_pow,←Ideal.Quotient.eq,map_pow]
  exact hf _

set_option maxHeartbeats 620000 in
theorem pair_exists (he : Intertwines i ρ) (hc : Continuous ρ) (hρ : Function.Surjective ρ)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ)
    (hu : u ∉ K.fixingSubgroup) (hg : g∈K.fixingSubgroup)
    (hp : p.Prime) (ho : ¬p∣2) (hd : ¬p∣d) (hf : AbsoluteFrob p g) :
    ∃ σ τ : Bool → Γ K, Pair p ρ σ τ ∧ (ρ (σ false)).val=g ∧
      (ρ (σ true)).val=u*g*u⁻¹ := by
  obtain ⟨Q,hQ,hP,hF⟩ := hf
  have hcP : CharP (ZI ⧸ (u • Q)) p := by
    refine ⟨fun m => ?_⟩
    rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      mem_pointwise_smul_iff_inv_smul_mem,i_nat,
      ←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ p]
  obtain ⟨t₀,ht₀⟩ := detector he hc hρ hδ hb hp ho hd Q
  obtain ⟨t₁,ht₁⟩ := detector he hc hρ hδ hb hp ho hd (u • Q)
  have hn : K.fixingSubgroup.Normal := by rw [hb]; exact base_normal hδ
  obtain ⟨x,hx⟩ := hρ ⟨g,hg⟩
  obtain ⟨y,hy⟩ := hρ ⟨u*g*u⁻¹,hn.conj_mem g hg u⟩
  refine ⟨(fun b => cond b y x),(fun b => cond b t₁ t₀),⟨?_,?_⟩,
    congrArg Subtype.val hx,congrArg Subtype.val hy⟩
  · intro b
    cases b
    · refine ⟨Q,hQ,hP,ht₀,?_⟩
      change ∀ z : ZI, Ideal.Quotient.mk Q ((ρ x).val • z)=_
      rw [hx]; exact hF
    refine ⟨u • Q,inferInstance,hcP,ht₁,?_⟩
    change ∀ z : ZI, Ideal.Quotient.mk (u • Q) ((ρ y).val • z)=_
    rw [hy]; exact conjugate_frob hF u
  intro M inst a f hl ha hk he' ht z hz
  obtain ⟨P,hpi,hpc,hz'⟩ := hz
  have hh : AtInertia p (ρ z).val := ⟨P,hpi,hpc,hz'⟩
  obtain ⟨v,hv⟩ := conjugate_prime (P:=Q) (Q:=P) (p:=p)
  by_cases hm : v∈K.fixingSubgroup
  · obtain ⟨r,hr⟩ := hρ ⟨v,hm⟩
    refine lift_zero ht₀ hl ha hk he' (ht false) hh r ?_
    rw [hr];change InQ (v • Q) _
    rw [hv];exact hz'
  have hvu : v*u⁻¹∈K.fixingSubgroup := by
    rw [hb] at hm hu ⊢
    exact outside_mul hδ hm (fun h => hu (by simpa using (ReciprocalSums.Frobenius.base δ).inv_mem h))
  obtain ⟨r,hr⟩ := hρ ⟨v*u⁻¹,hvu⟩
  refine lift_zero ht₁ hl ha hk he' (ht true) hh r ?_
  rw [hr];change InQ ((v*u⁻¹) • (u • Q)) _
  rw [mul_smul,inv_smul_smul,hv];exact hz'

theorem drop_prime {M : Type} [Zero M] (f : Γ K → M) (hp : p.Prime)
    (he : ∀ h∈away ρ (N*p), f h=0)
    (ha : ∀ h, AtInertia p (ρ h).val → f h=0) :
    ∀ h∈away ρ N, f h=0 := by
  rintro h ⟨P,hP,hoff,hI⟩
  by_cases hv : (p:ZI) ∈ P
  · exact ha h ⟨P,hP,ReciprocalSums.ResidualRepresentations.prime_char hp hv,hI⟩
  refine he h ⟨P,hP,?_,hI⟩
  rw [Nat.cast_mul,←mul_assoc]
  intro hh
  exact (hP.mem_or_mem hh).elim hoff hv

end ReciprocalSums.DescentCohomology.TameLift

namespace ReciprocalSums.DescentCohomology.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.TameLift ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.TateModule
open scoped Classical
variable {K : IntermediateField ℚ AA} {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]} {σ τ : Bool → Γ K}
    {v : Γ K → ℕ} {A : Axes (Geom m)} {L : Fin 2 → Dual.Char (Geom m)}

theorem pair_zero (z : Sample k ε m) (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L)
    (x : Strict m ρ (Artin.project (Tame.dir ρ θ d)) v (away ρ (N*p)) F a b n)
    (hu : U x=0)
    (ht : ∀ w j i, i≤b → eval (τ w) (L j) ((T^i) x)=0) :
    ∀ y∈away ρ N, x.val y=0 := by
  refine drop_prime (p:=p) x.val Fact.out x.property.2.2.2.1 ?_
  obtain ⟨_,hdet⟩ := h
  refine hdet (M:=Board m) (a:=a) x.val (near x) ?_ ?_ ?_ ?_
  · intro g y hg
    have h0 := hθ.2.2.2.1 _ ⟨(ρ g).property,p,Fact.out,ho,hg⟩
    refine inert x hu ?_ (Geometry.at_odd z ho hb hg) y
    rw [Artin.project,Tame.dir,MonoidHom.comp_apply,MonoidHom.comp_apply,h0,map_one]
    exact ZMod.val_zero
  · intro g y hy
    rw [x.property.2.2.2.2.2 g y,hy,map_zero,add_zero]
  · intro g
    exact funext fun i => funext fun j => x.property.1 g i j
  intro w
  funext i j
  by_cases he : j=0
  · subst j
    by_cases hi : i≤b
    · apply hL.detect (x.property.1 _ _ _)
      intro r
      have hw := ht w r i hi
      change L r (((T^i) x).val (τ w) 0 0)=0 at hw
      rwa [t_power,Nat.zero_add] at hw
    exact x.property.2.1 _ _ _ (Or.inl (lt_of_not_ge hi))
  exact narrow x hu _ i j (Nat.pos_of_ne_zero he)

/-- Two rows at each of the two places, using exactly the given
Frobenius and its conjugate. This tests the integral U-kernel,
not only the socle of the residual system. -/
theorem pair_rows (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L)
    (x : Strict m ρ (Artin.project (Tame.dir ρ θ d)) v I F a b n) (hu : U x=0)
    (w : Bool) (i : Fin 2) :
    Wing.row (shifts m ρ (Artin.project (Tame.dir ρ θ d)) v I F a b n)
      (fun j => eval (τ w) (L j))
      (twistBlock (matrix A (ReciprocalSums.Shear.rho m) (ρ (σ w)).val)
        (Artin.project (Tame.dir ρ θ d) (σ w)) p i) x=0 := by
  obtain ⟨Q,hQ,hcP,ht,hf⟩ := h.1 w
  exact relation hL x hu (inertia_equation z he hc hθ ho hb hf ht.1 x hu) i

end ReciprocalSums.DescentCohomology.Spread
end


/-!
# Compatible row lifting across the two transverse specializations

An old relation holds only modulo 2, and only after dropping the
new places. A new Euler relation holds integrally on U=0.
Both are assembled at the *same* precision on the *same* group.
The resulting matrix has a genuinely prescribed triangular
specialization at u=0 and a nonvanishing digit modulo (2,t).
No assertion about a basis of the entire relation module is made.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Glue
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Wing PowerSeries Matrix ReciprocalSums.TameSymbols
open scoped Classical
set_option maxHeartbeats 580000

section Circles
variable {M V : Type} [AddCommGroup M] [AddCommGroup V] {J : Type} [Fintype J]

theorem split_pair (f : Dual.Char (M × V)) :
    ∃ g : Dual.Char M, ∃ h : Dual.Char V, ∀ x y, f (x,y)=g x+h y := by
  let g : Dual.Char M := {
    toFun x := f (x,0)
    map_zero' := f.map_zero
    map_add' x y := by rw [←map_add,Prod.mk_add_mk,zero_add] }
  let h : Dual.Char V := {
    toFun x := f (0,x)
    map_zero' := f.map_zero
    map_add' x y := by rw [←map_add,Prod.mk_add_mk,zero_add] }
  refine ⟨g,h,fun x y => ?_⟩
  change f (x,y)=f (x,0)+f (0,y)
  rw [←map_add,Prod.mk_add_mk,zero_add,add_zero]

theorem image_span {a : ℕ} (ht : ∀ x : M, (2:ℕ)^a • x=0)
    (p : M →+ (J → Dual.Circle)) (h : Dual.Char (J → Dual.Circle)) :
    ∃ r : J → ℕ, ∀ x, h (p x)=∑ j, r j • p x j := by
  have hk (w : p.range) : (2:ℕ)^a • w=0 := by
    obtain ⟨x,hx⟩ := w.property
    apply Subtype.ext
    change (2:ℕ)^a • w.val=0
    rw [←hx,←map_nsmul,ht,map_zero]
  obtain ⟨r,hr⟩ := Dual.expand (pow_pos (by decide : 0 < (2:ℕ)) a)
    hk p.range.subtype Subtype.val_injective (h.comp p.range.subtype)
  exact ⟨r,fun x => hr ⟨p x,x,rfl⟩⟩

end Circles

variable {M : Type} [AddCommGroup M] (D : Datum M)
  {I J : Type} [Fintype I] [Fintype J]
  (H : I → Dual.Char M) (L : J → Dual.Char M)

theorem compensate (f : Dual.Char M)
    (hf : ∀ x, D.U x=0 → (2:ℕ) • x=0 →
      (∀ j i, i≤D.b → L j ((D.T^i) x)=0) → f x=0) :
    ∃ g : Dual.Char M, ∃ r : J → Sheet, ∀ x, D.U x=0 →
      f x=(2:ℕ) • g x+Wing.row D L r x := by
  let p := Dual.probes D.T L (D.b+1)
  let h := D.U.toAddMonoidHom.prod (((2:ℕ) • AddMonoidHom.id M).prod p)
  have hk (x : M) (hx : h x=0) : f x=0 := by
    refine hf x (congrArg Prod.fst hx) (congrArg Prod.fst (congrArg Prod.snd hx)) ?_
    intro j i hi
    exact congrFun (congrArg Prod.snd (congrArg Prod.snd hx)) (j,⟨i,by omega⟩)
  obtain ⟨l,hl⟩ := Dual.descend h f hk
  obtain ⟨v,k,hk⟩ := split_pair l
  obtain ⟨g,w,hw⟩ := split_pair k
  obtain ⟨s,hs⟩ := image_span D.killed p w
  let r : J → Sheet := fun j => ∑ i : Fin (D.b+1), X^i.val*(s (j,i) : Sheet)
  refine ⟨g,r,fun x hx => ?_⟩
  rw [←hl]
  change l (D.U x,((2:ℕ) • x,p x))=_
  rw [hk,hx,map_zero,zero_add,hw,map_nsmul,hs]
  simp only [r,Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,paired_pow,
    paired_nat,Fintype.sum_prod_type,p,Dual.probes]

theorem row_split (w : I ⊕ J → Sheet) (x : M) :
    Wing.row D (Sum.elim H L) w x =
      Wing.row D H (fun j => w (.inl j)) x+Wing.row D L (fun j => w (.inr j)) x := by
  simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr]

theorem row_sub (w v : J → Sheet) (x : M) :
    Wing.row D L (fun i => w i-v i) x=Wing.row D L w x-Wing.row D L v x := by
  simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sub,Finset.sum_sub_distrib]

theorem row_twice (w : J → Sheet) (x : M) :
    Wing.row D L (fun i => 2*w i) x=(2:ℕ) • Wing.row D L w x := by
  simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,two_mul,map_add,
    Finset.sum_add_distrib,two_smul]

theorem repair (h : Wing.Sees D (Sum.elim H L)) (w : I → Sheet)
    (hw : ∀ x, D.U x=0 → (2:ℕ) • x=0 →
      (∀ j i, i≤D.b → L j ((D.T^i) x)=0) → Wing.row D H w x=0) :
    ∃ (g : I → Sheet) (r : J → Sheet), ∀ x, D.U x=0 →
      Wing.row D H (fun j => w j-2*g j) x+Wing.row D L r x=0 := by
  obtain ⟨f,t,ht⟩ := compensate D L (Wing.row D H w) hw
  obtain ⟨z,hz⟩ := Wing.span D _ h f
  refine ⟨fun j => z (.inl j),fun j => -t j-2*z (.inr j),fun x hx => ?_⟩
  have hte : Wing.row D L (fun j => -t j) x= -Wing.row D L t x := by
    simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_neg,Finset.sum_neg_distrib]
  rw [row_sub,row_sub,row_twice,row_twice,hte,ht x hx,←hz,row_split,two_smul,
    two_smul,two_smul]
  abel

variable [DecidableEq I] [DecidableEq J]
theorem assemble (h : Wing.Sees D (Sum.elim H L))
    (A : Matrix I I Sheet) (B : Matrix J J Sheet)
    (ho : ∀ i x, D.U x=0 → (2:ℕ) • x=0 →
      (∀ j k, k≤D.b → L j ((D.T^k) x)=0) → Wing.row D H (A i) x=0)
    (hn : ∀ j x, D.U x=0 → Wing.row D L (B j) x=0) :
    ∃ (G : Matrix I I Sheet) (R : Matrix I J Sheet),
      ∀ i x, D.U x=0 → Wing.row D (Sum.elim H L)
        (fromBlocks (A-2*G) R 0 B i) x=0 := by
  choose g r hx using fun i => repair D H L h _ (ho i)
  refine ⟨Matrix.of g,Matrix.of r,?_⟩
  rintro (i|j) x hu <;> rw [row_split]
  · have hg : 2*(Matrix.of g : Matrix I I Sheet)=(2:ℕ) • Matrix.of g := by
      rw [two_mul,two_smul]
    rw [hg]
    simpa only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.of_apply,Matrix.add_apply,two_smul,two_mul] using hx i x hu
  have hz : Wing.row D H (fun _ => 0) x=0 := by
    simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_zero,Finset.sum_const_zero]
  simp only [fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,hz,zero_add,hn j x hu]

/-- The anti-cyclotomic edge: specialize the inner variable u to zero.
This is not the outer constant coefficient used by Nine.residual. -/
def edge : Sheet →+* PowerSeries ℤ_[2] := PowerSeries.map constantCoeff

theorem edge_X : edge (C X)=0 := by simp [edge]

theorem edge_eq {x y : Sheet} (h : C X ∣ x-y) : edge x=edge y := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  obtain ⟨q,hq⟩ := h
  rw [hq,map_mul,edge_X,zero_mul]

theorem corners (h : Wing.Sees D (Sum.elim H L))
    (q : ℕ) (hkill : ∀ x, (2:ℕ) • x=0 → D.T x=0 → (D.U^q) x=0)
    (A : Matrix I I Sheet) (B : Matrix J J Sheet)
    (ho : ∀ i x, D.U x=0 → (2:ℕ) • x=0 →
      (∀ j k, k≤D.b → L j ((D.T^k) x)=0) → Wing.row D H (A i) x=0)
    (hn : ∀ j x, D.U x=0 → Wing.row D L (B j) x=0) :
    ∃ (G : Matrix I I Sheet) (R : Matrix (I ⊕ J) (I ⊕ J) Sheet),
      (∀ i x, Wing.row D (Sum.elim H L) (R i) x=0) ∧
      edge R.det=edge (A-2*G).det*edge B.det ∧
      coeff (Fintype.card (I ⊕ J)+q*Fintype.card (I ⊕ J)) (Nine.residual R.det)=1 := by
  obtain ⟨G,r,hg⟩ := assemble D H L h A B ho hn
  obtain ⟨R,hr,he,ht⟩ := Wing.integral D _ h q hkill (fromBlocks (A-2*G) r 0 B) hg
  refine ⟨G,R,hr,?_,ht⟩
  let L₀ := fromBlocks (A-2*G) r 0 B
  have hx : R.map edge=L₀.map edge := Matrix.ext fun i j => edge_eq (he i j)
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hx,←RingHom.mapMatrix_apply,←RingHom.map_det]
  rw [show L₀.det=(A-2*G).det*B.det by exact det_fromBlocks_zero₂₁ _ _ _,map_mul]

end ReciprocalSums.DescentCohomology.Glue
end


/-!
# Both residual directions on the very same E(m) cochains

The integral 2-power board carries genuine rational Tate action. On
the kernel of 2 its entries can be read as two scalar cochains.
Both readings use the same geometric group and the same local maps.
The reversal in the bounded board is important: the entry at the
origin reads the *last* coefficient, not the first.
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.DescentCohomology.First (away Separated)
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine NumberField
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N r : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    {s v : Γ K → ℕ} {x : Strict m ρ s v I F a b n}

def modTwo (x : Strict m ρ s v I F a b n) (h : (2:ℕ) • x=0)
    (σ : Γ K) (i j : ℕ) : GeomTwo m :=
  ⟨x.val σ i j, congrArg (fun z : Strict m ρ s v I F a b n => z.val σ i j) h⟩

theorem modTwo_zero {h : (2:ℕ) • x=0} {σ : Γ K} {i j : ℕ}
    (hx : x.val σ i j=0) : modTwo x h σ i j=0 := Subtype.ext hx

theorem modTwo_add (z : Sample k ε m) (h : (2:ℕ) • x=0) (hu : U x=0)
    (σ τ : Γ K) (i : ℕ) :
    modTwo x h (σ*τ) i 0 = modTwo x h σ i 0 +
      ∑ l ∈ Finset.range (b+1), (s σ).choose l • modTwo x h τ (i+l) 0 := by
  apply Subtype.ext
  change x.val (σ*τ) i 0=x.val σ i 0+(byTwo (Geom m)).ker.subtype
    (∑ l ∈ Finset.range (b+1), (s σ).choose l • modTwo x h τ (i+l) 0)
  rw [x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,only_anti x hu,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_nsmul,geom_fixed_of_two z.gates.1.ne' z.gates.2.1.ne (x.val τ (i+l) 0)
    (by rw [←two_smul ℕ];exact (modTwo x h τ (i+l) 0).property) (ρ σ).val]
  rfl

theorem modTwo_mul (z : Sample k ε m) (h : (2:ℕ) • x=0) (ht : T x=0)
    (σ τ : Γ K) (j : ℕ) :
    modTwo x h (σ*τ) 0 j = modTwo x h σ 0 j +
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • modTwo x h τ 0 (j+l) := by
  apply Subtype.ext
  change x.val (σ*τ) 0 j=x.val σ 0 j+(byTwo (Geom m)).ker.subtype
    (∑ l ∈ Finset.range (n+1), (v σ).choose l • modTwo x h τ 0 (j+l))
  rw [x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,only_tame x ht,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_nsmul,geom_fixed_of_two z.gates.1.ne' z.gates.2.1.ne (x.val τ 0 (j+l))
    (by rw [←two_smul ℕ];exact (modTwo x h τ 0 (j+l)).property) (ρ σ).val]
  rfl

theorem twist_at (a i : ℕ) : coeff i (ReciprocalSums.TameSymbols.twist a)=(a.choose i : ZMod 2) := by
  have h : ReciprocalSums.TameSymbols.twist a=(((1:Polynomial (ZMod 2))+Polynomial.X)^a).toPowerSeries :=
    by simp [ReciprocalSums.TameSymbols.twist]
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

section Board
variable {M : Type} [AddCommGroup M]
   (e : M ≃+ (Bool → ZMod 2)) (w : Bool) (y : Γ K → ℕ → M)

def axis (r : ℕ) (σ : Γ K) : PS :=
  PowerSeries.mk (fun i => if i≤r then e (y σ (r-i)) w else 0)

theorem axis_at (σ : Γ K) (i : ℕ) (hi : i≤r) :
    coeff i (axis e w y r σ)=e (y σ (r-i)) w := by
  rw [axis,coeff_mk,ite_eq_left hi]

theorem axis_flip (σ : Γ K) (i : ℕ) (hi : i≤r) :
    coeff (r-i) (axis e w y r σ)=e (y σ i) w := by
  rw [axis_at _ _ _ _ _ (Nat.sub_le _ _),Nat.sub_sub_self hi]

theorem axis_off (σ : Γ K) (hy : ∀ i, y σ i=0) : axis e w y r σ=0 := by
  ext j
  simp [axis,hy]

theorem axis_coc (s : Γ K → ℕ)
    (hc : ∀ i, Loc (fun σ => y σ i))
    (hy : ∀ σ i, r < i → y σ i=0)
    (he : ∀ σ τ i, y (σ*τ) i=y σ i+
      ∑ l ∈ Finset.range (r+1), (s σ).choose l • y τ (i+l)) :
    CocTo r (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) (axis e w y r) := by
  intro i hi
  constructor
  · intro σ
    filter_upwards [hc (r-i) σ] with τ hτ
    rw [axis_at _ _ _ _ _ hi,axis_at _ _ _ _ _ hi,hτ]
  intro σ τ
  rw [axis_at _ _ _ _ _ hi,he,map_add,Pi.add_apply,map_sum,Finset.sum_apply,
    map_add,axis_at _ _ _ _ _ hi,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l k => coeff l (ReciprocalSums.TameSymbols.twist (s σ))*coeff k (axis e w y r τ))]
  congr 1
  rw [←Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) (f:=fun l =>
    e ((s σ).choose l • y τ (r-i+l)) w) (by
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [hy _ _ (by omega),smul_zero,map_zero,Pi.zero_apply])]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul,twist_at,axis_at _ _ _ _ _ (by omega),
    show r-(i-l)=r-i+l by omega]

end Board

theorem modTwo_loc {h : (2:ℕ) • x=0} (i j : ℕ) : Loc (fun σ => modTwo x h σ i j) := by
  intro σ
  filter_upwards [x.property.2.2.1 i j σ] with τ ht
  exact Subtype.ext ht

def signs (z : Sample k ε m) : GeomTwo m ≃+ (Bool→ZMod 2) :=
  Split.signs z.gates.1.ne' z.gates.2.1.ne

open ReciprocalSums.DescentCohomology.Tame
def on_old (z : Sample k ε m) (h : (2:ℕ) • x=0) (hu : U x=0)
    (ho : ∀ σ∈away ρ N,x.val σ=0) (w : Bool) :
    Scalar b (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F := by
  let y := fun σ i => modTwo x h σ i 0
  refine ⟨axis (signs z) w y b,axis_coc (signs z) w y s (fun i => modTwo_loc i 0)
    (fun σ i hi => modTwo_zero (x.property.2.1 _ _ _ (.inl hi))) (modTwo_add z h hu),?_,?_,?_⟩
  · exact fun σ hσ => axis_off _ _ _ σ (fun i => modTwo_zero (by rw [ho σ hσ];rfl))
  · exact fun σ => axis_off _ _ _ _ (fun i => modTwo_zero
      (by rw [x.property.2.2.2.2.1];rfl))
  intro σ j hj
  rw [axis,coeff_mk,ite_eq_right (not_le.mpr hj)]

section Old
variable {K₁ : IntermediateField ℚ AA} [NumberField K₁]
    {Q : First.OddPlaces K₁ N → Ideal ZI} {g : First.OddPlaces K₁ N → Γ K}
    {e : First.OddPlaces K₁ N → First.OddPlaces K₁ N} {σ : Γ K}
    {y : Strict m ρ (Artin.project (dir ρ θ d)) v I F a (b+1) n}

theorem pair_reading (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ho : ∀ v∈away ρ N, y.val v=0) (w : Bool) :
    ∃ c : First.Strict ρ (bit ρ θ) N F,
      (∀ t, Label.value c t=signs z (modTwo y h t 0 0) w) ∧
      (∀ t, c.val.val.1 t=signs z (modTwo y h t 1 0) w) := by
  let r := on_old z h hu ho w
  obtain ⟨c,hr⟩ := topPair_onto he hc hθ hd hN hs hz b r
  refine ⟨c,fun t => ?_,fun t => ?_⟩
  · have ht := congrArg (fun y => y.val t) hr
    change X^b * shape (c.val.val.1 t) (c.val.val.2 t)=
      axis (signs z) w (fun σ i => modTwo y h σ i 0) (b+1) t at ht
    have h₁ := congrArg (coeff (1+b)) ht
    rw [coeff_X_pow_mul,shape1,axis_at _ _ _ _ _ (by omega),
      show b+1-(1+b)=0 by omega] at h₁
    exact h₁
  have ht := congrArg (fun y => y.val t) hr
  change X^b * shape (c.val.val.1 t) (c.val.val.2 t)=
    axis (signs z) w (fun σ i => modTwo y h σ i 0) (b+1) t at ht
  have h₁ := congrArg (coeff (0+b)) ht
  rw [coeff_X_pow_mul,shape0,axis_at _ _ _ _ _ (by omega),
    show b+1-(0+b)=1 by omega] at h₁
  exact h₁

theorem pair_relation (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hw : Label.Deck σ ρ (bit ρ θ) N F Q g e)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ho : ∀ v∈away ρ N, y.val v=0)
    (j : First.OddPlaces K₁ N) : y.val (g (e j)) 0 0=y.val (g j) 0 0+y.val (g j) 1 0 := by
  suffices hv : modTwo y h (g (e j)) 0 0=modTwo y h (g j) 0 0+modTwo y h (g j) 1 0 from
    congrArg Subtype.val hv
  apply (signs z).injective
  funext w
  obtain ⟨c,hc,ht⟩ := pair_reading z he hc hθ hd hN hs hz h hu ho w
  rw [map_add,Pi.add_apply,←hc,←hc,←ht]
  exact (hw.2 j).2 c

theorem pair_injective (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hz' : Label.Tests ρ (bit ρ θ) N F Q g)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ht : T y=0)
    (ho : ∀ v∈away ρ N, y.val v=0) (hy : ∀ j, y.val (g j) 0 0=0) : y=0 := by
  apply Subtype.ext
  funext v i j
  by_cases hi : i=0
  · by_cases hj : j=0
    · subst i;subst j
      suffices he' : modTwo y h v 0 0=0 from congrArg Subtype.val he'
      apply (signs z).injective
      funext w
      obtain ⟨c,hc',_⟩ := pair_reading z he hc hθ hd hN hs hz h hu ho w
      let o : First.Strict ρ (bit ρ θ) N F := ⟨0,fun _ _ => ⟨rfl,rfl⟩,rfl⟩
      have hv : c=o := by
        apply hz'.2.1.1
        funext j
        change Label.value c (g j)=0
        rw [hc',modTwo_zero (hy j),map_zero];rfl
      rw [←hc',hv,map_zero]
      rfl
    exact narrow y hu _ i j (Nat.pos_of_ne_zero hj)
  exact frozen y ht _ i j (Nat.pos_of_ne_zero hi)

end Old

section Tame
open ReciprocalSums.Primary

theorem away_out (hS : ∀ t∈S, t.Prime ∧ ¬t∣2) (eN : N=∏ t∈S,t)
    {c : Γ K → PS} (h : ∀ σ ∈ away ρ (N*p), c σ=0) :
    OutsideOld ρ p S r c := by
  intro τ hτ hu i _
  have hb := subset_plain (r:=p) (ρ:=ρ) hS (show τ∈outside ρ p S from ⟨hτ,hu⟩)
  have hh : τ∈away ρ (N*p) := by
    change Off (2*((↑(N*p)):ZI)) (ρ τ).val
    rw [Nat.cast_mul,mul_comm (N:ZI),←mul_assoc,eN]
    exact hb
  rw [h τ hh,map_zero]

variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {δ ω α x₀ : 𝓞 K} {γ : GI} {j : ℕ}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit r}
    [Fact p.Prime] {f : 𝓞 K →+* ZMod p}

theorem tame_four (z : Sample k ε m)
    (hψ : Signed p w ψ) (hop : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) (eN : N=∏ q ∈ S,q)
    (hp : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x₀)
    (hb : ScalarBound f (ψ.comp ρ)) (hj : j+4<2^r)
    (x : Strict m ρ s (Artin.project (ψ.comp ρ)) (away ρ (N*p)) F a b (j+4))
    (h : (2:ℕ) • x=0) (ht : T x=0) : (U^4) x=0 := by
  let y := fun σ i => modTwo x h σ 0 i
  have ho (w : Bool) (σ : Γ K) : X^(j+1) ∣ axis (signs z) w y (j+4) σ := by
    have hc' : CocTo (j+4) (series (ψ.comp ρ)) (axis (signs z) w y (j+4)) :=
      axis_coc (signs z) w y _ (fun i => modTwo_loc 0 i)
        (fun τ i hi => modTwo_zero (x.property.2.1 _ _ _ (.inr hi))) (modTwo_mul z h ht)
    have hu : ∀ τ∈away ρ (N*p),axis (signs z) w y (j+4) τ=0 :=
      fun τ hτ => axis_off _ _ _ _ (fun i => modTwo_zero
        (by rw [x.property.2.2.2.1 τ hτ];rfl))
    have hh := hψ.old_bound hop he hc hθ hS hp hb F hj 0 hc' (away_out hS eN hu)
      (fun τ l _ => by
        rw [mul_zero,axis_off _ _ _ _ (fun i => modTwo_zero
          (by rw [x.property.2.2.2.2.1];rfl))]) σ
    simpa only [mul_zero,sub_zero] using hh
  apply Subtype.ext
  funext σ i l
  rw [u_power]
  by_cases hi : i=0
  · subst i
    by_cases hl : l+4≤j+4
    · suffices hy : y σ (l+4)=0 from congrArg Subtype.val hy
      apply (signs z).injective
      funext w
      have h₀ := X_pow_dvd_iff.mp (ho w σ) (j+4-(l+4)) (by omega)
      rw [axis_flip _ _ _ _ _ hl] at h₀
      rw [map_zero]; exact h₀
    exact x.property.2.1 σ _ _ (.inr (lt_of_not_ge hl))
  exact frozen x ht σ _ _ (Nat.pos_of_ne_zero hi)

end Tame
end ReciprocalSums.DescentCohomology.Spread
end
