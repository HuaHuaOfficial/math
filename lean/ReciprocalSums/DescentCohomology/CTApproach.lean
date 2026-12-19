import ReciprocalSums.Diophantine.CompanionTrace
import ReciprocalSums.DescentCohomology.CTQuay
import ReciprocalSums.DescentCohomology.CTSplitLocal
import ReciprocalSums.DescentCohomology.CTOddPrice
import ReciprocalSums.LocalOperators.Outer
import ReciprocalSums.DescentCohomology.CTGood

/-!
# A uniform arithmetic label for the ordinary top entry

This is a statement about genuine cocycles on the subgroup cut out
by χ.  The integral Shapiro isomorphism is used before taking the
trace.  The anti-trace is killed by two (not zero), and the trace
transfer costs another factor two.  Finally making a primary primitive
live at the *same* precision costs four by the local torsion bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer AddCommGroup
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

local notation "k" => ℚ_[2]
variable {m ε:ℚ} {p ℓ e:ℕ} {χ:Quad ℚ} {τ:Γ ℚ}

def extracted (m:ℚ) (hs:χ τ≠1) : (ordinary m).HSel χ →+ SelInf m :=
  (traceSel m χ).comp ((ordinary m).shapiroIso χ hs).symm.toAddMonoidHom

theorem trace_paid [Fact ℓ.Prime] (sm:Sample p ε m)
    (h:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ) (hχ:Cuts (-(ℓ:ℚ)) χ)
    (hs:χ τ≠1) (x:(ordinary m).HSel χ) (hx:extracted m hs x=0) :
    (4:ℕ) • x = 0 := by
  let E:=((ordinary m).shapiroIso χ hs).symm
  have ht:((ordinary m).tr χ).onSel (E x)=0:=by
    apply (ordinaryIso m).injective
    exact hx.trans (map_zero _).symm
  apply E.injective
  rw [map_nsmul,map_zero,show (4:ℕ)=2*2 by decide,mul_smul,
    ← (ordinary m).projectors χ (E x),ht,map_zero,zero_add,←map_nsmul,
    companion_exponent sm h hχ,map_zero]

theorem paid_primitive (sm:Sample p ε m) (hd:LocalTwo.Splits χ)
    (Q:Geom m) (hq:Q∈primaryComponent (Geom m) 2)
    (he:(2:ℕ)^e • (ordinary m).hdiff χ Q=0) :
    (2:ℕ)^e • ((4:ℕ) • Q)=0 := by
  obtain ⟨j,hj⟩:=mem_primaryComponent.mp hq
  have hfix:∀σ:Γ k,act m (resGal (Rat.castHom k) σ) ((2:ℕ)^e • Q)=(2:ℕ)^e • Q:=by
    intro σ
    have hσ:=congrFun he (resGal (Rat.castHom k) σ)
    let a:=resGal (Rat.castHom k) σ
    change (2:ℕ)^e • (if χ a=1 then act m a Q-Q else 0)=0 at hσ
    rw [if_pos (hd σ),smul_sub,sub_eq_zero] at hσ
    change actHom m (resGal (Rat.castHom k) σ) ((2:ℕ)^e • Q)=_
    rw [map_nsmul]
    exact hσ
  have hbound:=@frozen ℚ _ m ε p j sm (Rat.castHom k)
  simp only [Rat.cast_id] at hbound
  rw [smul_comm]
  exact hbound (P:=(2:ℕ)^e • Q) (by rw [smul_comm,hj,smul_zero]) hfix

theorem class_marks [Fact ℓ.Prime] (sm:Sample p ε m)
    (h:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ) (hχ:Cuts (-(ℓ:ℚ)) χ)
    (hs:χ τ≠1) (hd:LocalTwo.Splits χ)
    {I:Type} (x:I→(ordinary m).hcycles χ) (he:∀i,(2:ℕ)^e • x i=0) :
    ∃φ:I→Fin (2^e), ∀i j, φ i=φ j →
      ∃Q:Geom m, (2:ℕ)^e • Q=0 ∧
        (ordinary m).hdiff χ Q=(16:ℕ) • ((x i).val-(x j).val) := by
  obtain ⟨hf,hc⟩:=(sample_power_control sm).2.1 e
  let _:=Fintype.ofFinite (layer (SelInf m) e)
  have hl:Fintype.card (layer (SelInf m) e)≤2^e:=by
    simpa only [Nat.card_eq_fintype_card] using hc
  let f:layer (SelInf m) e ↪ Fin (2^e):=
    (Fintype.equivFin (layer (SelInf m) e)).toEmbedding.trans
      ⟨fun t=>⟨t.val,t.isLt.trans_le hl⟩,fun x y h=>Fin.ext (congrArg (fun t:Fin (2^e)=>t.val) h)⟩
  let α:=(extracted m hs).comp ((ordinary m).hcls χ)
  let g:I→layer (SelInf m) e:=fun i=>⟨α (x i),by
    change (2:ℕ)^e • α (x i)=0
    rw [←map_nsmul,he,map_zero]⟩
  refine ⟨fun i=>f (g i),fun i j hij=>?_⟩
  have h₀:α (x i)=α (x j):=congrArg Subtype.val (f.injective hij)
  have hz:α (x i-x j)=0 := by rw [map_sub,h₀,sub_self]
  have ht:=trace_paid sm h hχ hs ((ordinary m).hcls χ (x i-x j)) hz
  rw [←map_nsmul] at ht
  obtain ⟨Q,hq,hQ⟩:=((ordinary m).hcls_zero χ _).mp ht
  have hq':(2:ℕ)^e • (ordinary m).hdiff χ Q=0:=by
    rw [hQ]
    exact congrArg Subtype.val (show (2:ℕ)^e • ((4:ℕ) • (x i-x j))=0 from by
      rw [smul_comm,smul_sub,he,he,sub_zero,smul_zero])
  refine ⟨(4:ℕ) • Q,paid_primitive sm hd Q hq hq',?_⟩
  rw [map_nsmul,hQ,show (16:ℕ)=4*4 by decide,mul_smul]
  rfl

end ReciprocalSums.DescentCohomology.Bank
end

/-!
# The condition at all good odd places, without a product of losses

The primitive is not required to be killed at the input precision.
On the geometric primary subgroup its depth can depend on the place.
The action and the cocycle are put into one cyclic quotient, at a
precision enlarged by the (place-dependent) bound for fixed points.
No place-dependent multiple is applied to the given cocycle.
-/

noncomputable section
set_option maxHeartbeats 2100000
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower Tame Filter ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open scoped Classical Topology
variable {G V:Type} [Group G] [AddCommGroup V] {R:G→*AddMonoid.End V}
    {z:G→V} {c e:ℕ}

theorem quotient_price [Finite V] (u:V→+V) :
    Nat.card (V ⧸ u.range)=Nat.card u.ker := by
  apply mul_left_cancel₀ (show Nat.card u.range ≠ 0 from Nat.card_pos.ne')
  rw [mul_comm,←u.range.card_eq_card_quotient_mul_card_addSubgroup,←rank_nullity]

theorem solve_circle [Finite V] (hz:Law R z)
    (he:∀x:V,(2:ℕ)^e • x=0)
    (hc:Nat.card {x:V // ∀g:G,R g x=x}≤c)
    (f:G) (hf:∀g:G,∃j:ℕ,z (f^j)=z g ∧ R (f^j)=R g)
    (y:V) (hy:(2:ℕ)^c • y=z f) : ∃x:V,∀g:G,R g x-x=z g := by
  let r:V→+V:=R f
  let u:V→+V:=r-AddMonoidHom.id V
  have hk:Nat.card u.ker≤c:=by
    have hx (x:u.ker) (g:G):R g x.val=x.val:=by
      have h0:R f x.val=x.val:=sub_eq_zero.mp x.property
      obtain ⟨j,_,h⟩:=hf g
      rw [←h,fixed_iter R f h0]
    exact le_trans (Nat.card_le_card_of_injective
      (fun x:u.ker=>(⟨x.val,hx x⟩:{x:V // ∀g:G,R g x=x}))
      (fun _ _ h=>Subtype.ext (congrArg (fun y:{x:V // ∀g:G,R g x=x}=>y.val) h))) hc
  have hh:=exponent (a:=e) (QuotientAddGroup.mk' u.range y)
    (by rw [←map_nsmul,he,map_zero]) ((quotient_price u).trans_le hk)
  rw [←map_nsmul,hy,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at hh
  obtain ⟨x,hx⟩:=hh
  have h₁:R f x-x=(1:ℕ) • z f:=by rw [one_smul];exact hx
  refine ⟨x,fun g=>?_⟩
  obtain ⟨j,hj,hj'⟩:=hf g
  rw [←hj,←hj',hz.path h₁,one_smul]

theorem joint_circle [Finite V] [TopologicalSpace G] {I:Set G} (hi:Rings I)
    (hz:Law R z) (hc:Loc z) (ht:∀x:V,Loc (fun g=>R g x))
    (ha:∀g∈I,z g=0) (hb:∀g∈I,∀x:V,R g x=x) :
    ∃f:G,∀g:G,∃j:ℕ,z (f^j)=z g ∧ R (f^j)=R g := by
  let q:=(affine hz).rangeRestrict
  have ho:IsOpen (q.ker:Set G):=by
    refine isOpen_iff_mem_nhds.mpr fun g hg=>?_
    exact Filter.mem_of_superset (affine_near hz hc ht g) (fun v hv=>
      MonoidHom.mem_ker.mpr (hv.trans (MonoidHom.mem_ker.mp hg)))
  have hs:I⊆q.ker:=by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change z g+R g x=x
    rw [ha _ hg,hb _ hg,zero_add]
  obtain ⟨P,hP,hf,p,_,hp,hc,_,hk⟩:=hi _ ho hs
  obtain ⟨f,h⟩:=ring_cover hp
  refine ⟨f,fun g=>?_⟩
  obtain ⟨j,hj⟩:=h g
  have hd:f^j*g⁻¹∈p.ker:=by rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,hj,mul_inv_cancel]
  have he:=MonoidHom.mem_ker.mp (show f^j*g⁻¹∈q.ker from hk hd)
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  exact ⟨j,affine_cut hz he⟩

variable {m:ℚ} {a:GI} {p:ℕ} [Fact p.Prime] {U:Subgroup (Γ ℚ_[p])}
local notation "k" => ℚ_[p]
theorem root_exists (hm:m≠0) (hl:m≠1) (z:Geom m) (e:ℕ) :
    ∃y:Geom m,(2:ℕ)^e • y=z := by
  induction e with
  | zero=>exact ⟨z,by simp⟩
  | succ e ih=>
    obtain ⟨y,hy⟩:=ih
    obtain ⟨x,hx⟩:=geometric_half hm hl y
    exact ⟨x,by rw [pow_succ,mul_smul,two_smul,hx,hy]⟩

def put (m:ℚ) (p:ℕ) [Fact p.Prime] (a:GI) : Geom m→+Geom (m:ℚ_[p]) :=
  (mapGeom (Rat.castHom ℚ_[p]) m).comp (actHom m a⁻¹)

theorem put_injective (m:ℚ) (p:ℕ) [Fact p.Prime] (a:GI) :
    Function.Injective (put m p a) := by
  intro P Q h
  have h':act m a⁻¹ P=act m a⁻¹ Q:=
    onPoints_injective (closureMap (Rat.castHom ℚ_[p])) (over_base (Rat.castHom ℚ_[p]) m) h
  have hd:=congrArg (act m a) h'
  rwa [←act_mul,←act_mul,mul_inv_cancel,act_one,act_one] at hd

theorem put_act (a:GI) (g:Γ k) (P:Geom m) :
    put m p a (act m (atVertex p a g) P)=act (m:k) g (put m p a P) := by
  change mapGeom (Rat.castHom k) m
    (act m a⁻¹ (act m (a*resGal (Rat.castHom k) g*a⁻¹) P))=_
  rw [←act_mul,←mul_assoc,inv_mul_cancel_left,act_mul,mapGeom_act]
  rfl

theorem put_count (hm:m≠0) (hl:m≠1) (a:GI)
    (hc:Nat.card {x:Vect (m:k) e // ∀g∈U,act (m:k) g x.val=x.val}≤c) :
    Nat.card {x:Vect m e // ∀g:U,act m (atVertex p a g.val) x.val=x.val}≤c := by
  let _:=finite_vectors ((Rat.cast_ne_zero (α:=k)).mpr hm)
    (show (m:k)≠1 from fun h=>hl (Rat.cast_injective (α:=k) (h.trans Rat.cast_one.symm))) e
  have hp (x:Vect m e):(2:ℕ)^e • put m p a x.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]
  let r:=fun x:Vect m e=>(⟨put m p a x.val,hp x⟩:Vect (m:k) e)
  have hu (x:Vect m e) (hx:∀g:U,act m (atVertex p a g.val) x.val=x.val)
      (g:Γ k) (hg:g∈U) : act (m:k) g (r x).val=(r x).val:=
    (put_act a g x.val).symm.trans (congrArg (put m p a) (hx ⟨g,hg⟩))
  refine le_trans (Nat.card_le_card_of_injective
    (fun x:{x:Vect m e // ∀g:U,act m (atVertex p a g.val) x.val=x.val}=>
      (⟨r x.val,hu x.val x.property⟩:{x:Vect (m:k) e // ∀g∈U,act (m:k) g x.val=x.val})) ?_) hc
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply put_injective m p a
  exact congrArg (fun t:{x:Vect (m:k) e // ∀g∈U,act (m:k) g x.val=x.val}=>t.val.val) he

theorem unramified {n:ℕ} {ε:ℚ} (sm:Sample n ε m)
    (ho:¬p∣2) (hb:¬p∣Geometry.bad m)
    (ou:IsOpen (U:Set (Γ k))) (a:GI)
    (hc:∀j:ℕ,Nat.card {x:Vect (m:k) j // ∀g∈U,act (m:k) g x.val=x.val}≤c)
    (z:U→Geom m) (hz:∀g h,z (g*h)=z g+act m (atVertex p a g.val) (z h))
    (he:∀g,(2:ℕ)^e • z g=0) (hloc:Loc z)
    (hoff:∀g:U,AtInertia p (atVertex p a g.val)→z g=0) :
    ∃x:Geom (m:k),∀g:U, act (m:k) g.val x-x=put m p a (z g) := by
  have hm:=sm.gates.1.ne'
  have hl:=sm.gates.2.1.ne
  have hcl:IsClosed (U:Set (Γ k)):=U.isClosed_of_isOpen ou
  let _:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  let _:=finite_vectors hm hl (e+c)
  obtain ⟨Q,hq,hp,hs⟩:=chosen_prime (p:=p) a
  let A:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hA:Continuous A:=(atVertex p a).continuous.comp continuous_subtype_val
  let I:Set U:={x|InQ Q (A x)}
  have hr:Rings I:=prime_rings (p:=p) A hA Q (fun g=>hs g.val)
  have hi (x:U) (hx:x∈I) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  let R:U→*AddMonoid.End (Vect m (e+c)):=(vectors m (e+c)).comp A
  let w:U→Vect m (e+c):=fun g=>⟨z g,by
    change (2:ℕ)^(e+c) • z g=0
    rw [pow_add,mul_comm,mul_smul,he,smul_zero]⟩
  have hw:Law R w:=fun g h=>Subtype.ext (hz g h)
  have hn:Loc w:=fun g=>(hloc g).mono fun _ h=>Subtype.ext h
  have ht (x:Vect m (e+c)):Loc (fun g=>R g x):=fun g=>
    (hA.tendsto g).eventually (vectors_near x (A g))
  have ha (g:U) (hg:g∈I):w g=0:=Subtype.ext (hoff g (hi g hg))
  have hB (g:U) (hg:g∈I) (x:Vect m (e+c)):R g x=x:=
    Subtype.ext (Geometry.at_odd sm ho hb (hi g hg) x.val (a:=e+c) x.property)
  obtain ⟨f,hf⟩:=joint_circle hr hw hn ht ha hB
  have hfix:Nat.card {x:Vect m (e+c) // ∀g:U,R g x=x}≤c:=by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x:{x:Vect m (e+c) // ∀g:U,R g x=x}=>
        (⟨x.val,fun g=>congrArg Subtype.val (x.property g)⟩:
          {x:Vect m (e+c) // ∀g:U,act m (atVertex p a g.val) x.val=x.val})) ?_)
          (put_count hm hl a (hc (e+c)))
    exact fun _ _ h=>Subtype.ext (congrArg
      (fun x:{x:Vect m (e+c) // ∀g:U,act m (atVertex p a g.val) x.val=x.val}=>x.val) h)
  obtain ⟨y,hy⟩:=root_exists hm hl (z f) c
  let Y:Vect m (e+c):=⟨y,by
    change (2:ℕ)^(e+c) • y=0
    rw [pow_add,mul_smul,hy,he]⟩
  obtain ⟨x,hx⟩:=solve_circle hw (stop (e:=e+c)) hfix f hf Y (Subtype.ext hy)
  refine ⟨put m p a x.val,fun g=>?_⟩
  have heq:act m (atVertex p a g.val) x.val-x.val=z g:=congrArg Subtype.val (hx g)
  rw [←put_act,←map_sub,heq]

end ReciprocalSums.DescentCohomology.OddBound
end
