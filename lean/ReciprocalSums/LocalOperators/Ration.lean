import ReciprocalSums.LocalOperators.Colony
import ReciprocalSums.LocalOperators.Voice
import ReciprocalSums.DescentCohomology.CTOddPrice
import ReciprocalSums.LocalOperators.Capture

/-! A strict row at any finite depth, tested at the same
global elements as the strict quadratic characters.  Nilpotence is
derived from the two actual coefficient rotations rather than by a
change of conductor. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair
open scoped Classical Topology

section Ideals
variable {V:Type} [CommRing V] {J:Ideal V} {x u v:V} {k:ℕ}

lemma last_live (hx:x∉J) (hk:u^k*x∈J) :
    ∃y:V,x∣y ∧ y∉J ∧ u*y∈J:=by
  induction k generalizing x with
  | zero => rw [pow_zero,one_mul] at hk;exact False.elim (hx hk)
  | succ k ih =>
    by_cases h:u*x∈J
    · exact ⟨x,dvd_refl _,hx,h⟩
    rw [pow_succ,mul_assoc] at hk
    obtain ⟨y,hy,hn,ht⟩:=ih h hk
    exact ⟨y,dvd_trans (dvd_mul_left x u) hy,hn,ht⟩

lemma live_mul (h:u*x∈J) (d:x∣v):u*v∈J:=by
  obtain ⟨t,rfl⟩:=d
  rw [←mul_assoc]
  exact J.mul_mem_right _ h

lemma live_times (hu:(u-1)*x∈J) (hv:(v-1)*x∈J):
    (u*v-1)*x∈J:=by
  rw [show (u*v-1)*x=v*((u-1)*x)+(v-1)*x by ring]
  exact J.add_mem (J.mul_mem_left v hu) hv

lemma live_power (hu:(u-1)*x∈J) (m:ℕ):
    (u^m-1)*x∈J:=by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ];exact live_times ih hu

lemma gap_square (u:V) (a:ℕ):
    (2:V)∣(u-1)^(2^a:ℕ)-(u^(2^a:ℕ)-1):=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul u]
    let z:=(u-1)^(2^a:ℕ)
    let t:=u^(2^a:ℕ)
    change (2:V)∣z^2-(t^2-1)
    rw [show z^2-(t^2-1)=(z-(t-1))*(z+(t-1))-2*(t-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

lemma live_socle (hne:(1:V)∉J) (ht:(2:V)^k∈J)
    (hu:∃a:ℕ,(2:V)∣u^(2^a:ℕ)-1) (hv:∃b:ℕ,(2:V)∣v^(2^b:ℕ)-1):
    ∃x:V,x∉J ∧ (2:V)*x∈J ∧ (u-1)*x∈J ∧ (v-1)*x∈J:=by
  obtain ⟨a,ha⟩:=hu
  obtain ⟨b,hb⟩:=hv
  obtain ⟨z,_,hz,hz₂⟩:=last_live hne (show (2:V)^k*1∈J by rw [mul_one];exact ht)
  have step {x w:V} {t:ℕ} (hx:(2:V)*x∈J) (hw:(2:V)∣w^(2^t:ℕ)-1):
      (w-1)^(2^t:ℕ)*x∈J:=by
    have he:(2:V)∣(w-1)^(2^t:ℕ):=by
      simpa using dvd_add (gap_square w t) hw
    obtain ⟨y,hy⟩:=he
    rw [hy,mul_comm (2:V),mul_assoc]
    exact J.mul_mem_left y hx
  obtain ⟨t,htz,htn,htu⟩:=last_live hz (step hz₂ ha)
  have ht₂:=live_mul hz₂ htz
  obtain ⟨x,hx,hxn,hxv⟩:=last_live htn (step ht₂ hb)
  exact ⟨x,hxn,live_mul ht₂ hx,live_mul htu hx,hxv⟩

variable {G A:Type} [AddCommGroup A]

def silence (X:G→V→+A):Ideal V where
  carrier:={x|∀g y,X g (x*y)=0}
  zero_mem':=fun _ _=>by rw [zero_mul,map_zero]
  add_mem':=by
    intro x y hx hy g z
    rw [add_mul,map_add,hx g z,hy g z,zero_add]
  smul_mem':=by
    intro v x hx g y
    rw [smul_eq_mul,mul_comm v x,mul_assoc]
    exact hx g _

lemma silent_live (X:G→V→+A) (hx:X≠0) {e:ℕ} (ht:∀g x,(2:ℕ)^e • X g x=0)
    (hu:∃a:ℕ,(2:V)∣u^(2^a:ℕ)-1) (hv:∃b:ℕ,(2:V)∣v^(2^b:ℕ)-1):
    ∃x:V,(∃g,X g x≠0) ∧ (∀g,(2:ℕ) • X g x=0) ∧
      ∀g (a b:ℕ),X g ((u^a*v^b)*x)=X g x:=by
  have hn:(1:V)∉silence X:=by
    intro h
    apply hx
    funext g
    apply AddMonoidHom.ext
    intro x
    change X g x=0
    simpa only [one_mul] using (show X g (1*x)=0 from h g x)
  have hh:(2:V)^e∈silence X:=by
    intro g x
    rw [show (2:V)^e=(((2:ℕ)^e:ℕ):V) by simp,←nsmul_eq_mul,map_nsmul,ht]
  obtain ⟨z,hz,h₂,h₁,h₀⟩:=live_socle hn hh hu hv
  change ¬∀g y,X g (z*y)=0 at hz
  push Not at hz
  obtain ⟨g,y,hg⟩:=hz
  refine ⟨z*y,⟨g,hg⟩,fun f=>?_,fun f a b=>?_⟩
  · rw [←map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,←mul_assoc]
    exact h₂ f y
  rw [←sub_eq_zero,←map_sub,←sub_one_mul,←mul_assoc]
  exact (live_times (live_power h₁ a) (live_power h₀ b)) f y

end Ideals

section StrictRow
open ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin ReciprocalSums.WeilPairing
variable {K:Type} [Field K] [CharZero K] {m:K} {n e k:ℕ}
    {s v:Γ K→ℕ} {p:ArithmeticFiber n} {Q:Lens p} {F:K→+*ℚ_[2]}
    {I:Set (Γ K)} {X Y:Tape m (Q.raised k)}

theorem Strict.difference (hx:Strict m s v I F (Q.raised k) e X)
    (hy:Strict m s v I F (Q.raised k) e Y):
    Strict m s v I F (Q.raised k) e (X-Y):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,fun g f x=>?_⟩
  · simp only [Pi.sub_apply,AddMonoidHom.sub_apply,smul_sub,hx.capped,hy.capped,sub_self]
  · filter_upwards [hx.continuousAt x g,hy.continuousAt x g] with f hf hf'
    simp only [Pi.sub_apply,AddMonoidHom.sub_apply,hf,hf']
  · rw [Pi.sub_apply,hx.outside g hg,hy.outside g hg,sub_self]
  · rw [Pi.sub_apply,hx.strict,hy.strict,sub_self]
  simp only [Pi.sub_apply,AddMonoidHom.sub_apply,hx.rule,hy.rule]
  rw [show ∀u w,act m g (u-w)=act m g u-act m g w from fun u w=>map_sub (actHom m g) u w]
  abel

theorem Strict.times (hx:Strict m s v I F (Q.raised k) e X) (c:ℕ):
    Strict m s v I F (Q.raised k) e (c • X):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,fun g f x=>?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,smul_comm,hx.capped,smul_zero]
  · exact (hx.continuousAt x g).mono fun f hf=>congrArg (c • ·) hf
  · rw [Pi.smul_apply,hx.outside g hg,smul_zero]
  · rw [Pi.smul_apply,hx.strict,smul_zero]
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hx.rule,smul_add]
  exact congrArg (c • X g x + ·) (map_nsmul (actHom m g) c (X f (phase (Q.raised k) s v g*x))).symm

lemma Strict.pinpoint (hx:Strict m s v I F (Q.raised k) e X)
    (hk:0<k) (hX:X≠0):
    ∃x:Q.space k,(∃g,X g x≠0) ∧ (∀g,(2:ℕ) • X g x=0) ∧
      ∀g f,X f (phase (Q.raised k) s v g*x)=X f x:=by
  have hu:∃a:ℕ,(2:Q.space k)∣(1+AdjoinRoot.root (Q.raised k))^(2^a:ℕ)-1:=by
    simpa only [pow_one] using (Q.turns hk 1).exists
  have hv:∃a:ℕ,(2:Q.space k)∣AdjoinRoot.of (Q.raised k) (zeta n)^(2^a:ℕ)-1:=by
    refine ⟨n+1,?_⟩
    rw [←map_pow,zeta,(character_primitive ℤ_[2] n).pow_eq_one,map_one,sub_self]
    exact dvd_zero _
  obtain ⟨x,hg,h₂,h⟩:=silent_live X hX hx.capped hu hv
  refine ⟨x,hg,h₂,fun g f=>?_⟩
  rw [phase,map_pow]
  exact h f _ _

theorem Strict.bit (hm:m≠0) (hl:m≠1) (hx:Strict m s v I F (Q.raised k) e X)
    (hk:0<k) (hX:X≠0):
    ∃φ:Quad K, (∀g∈I,φ g=1) ∧ (∀s,φ (resGal F s)=1) ∧
      (∃g,φ g≠1) ∧ ∀g,X g=0→φ g=1:=by
  obtain ⟨x,⟨σ,hσ⟩,h₂,hact⟩:=hx.pinpoint hk hX
  let w:Γ K→Vect m 1:=fun g=>⟨X g x,by change (2:ℕ)^1 • X g x=0;rw [pow_one,h₂]⟩
  have ha (g f:Γ K):w (g*f)=w g+w f:=by
    apply Subtype.ext
    change X (g*f) x=X g x+X f x
    rw [hx.rule,hact]
    exact congrArg (X g x + ·) (geom_fixed_of_two hm hl (X f x)
      ((two_smul ℕ _).symm.trans (h₂ f)) g)
  letI:Module (ZMod 2) (Vect m 1):=AddCommGroup.zmodModule
    (fun y=>by simpa only [pow_one] using (stop y))
  let B:=Module.Free.chooseBasis (ZMod 2) (Vect m 1)
  have nz:∃j,B.repr (w σ) j≠0:=by
    by_contra! h
    apply hσ
    have hz:w σ=0:=B.repr.injective (by ext j;rw [h,map_zero];rfl)
    exact congrArg Subtype.val hz
  obtain ⟨j,hj⟩:=nz
  let c:Γ K→ZMod 2:=fun g=>B.repr (w g) j
  have hc:Loc c:=by
    intro g
    filter_upwards [hx.continuousAt x g] with f hf
    exact congrArg (fun y=>B.repr y j) (show w f=w g from Subtype.ext hf)
  have he (g f:Γ K):c (g*f)=c g+c f:=by
    simp only [c,ha,map_add,Finsupp.add_apply]
  let φ:=speak c hc he
  have ht (g:Γ K) (hg:X g=0):φ g=1:=by
    apply speak_zero
    have hh:w g=0:=Subtype.ext (by change X g x=0;rw [hg];rfl)
    change B.repr (w g) j=0
    rw [hh,map_zero];rfl
  refine ⟨φ,fun g hg=>ht g (hx.outside g hg),fun g=>ht _ (hx.strict _),⟨σ,?_⟩,ht⟩
  intro h
  have hh:=heard_one φ h
  change (ReciprocalSums.DescentCohomology.Tame.speaker.symm (ReciprocalSums.DescentCohomology.Tame.speaker (Multiplicative.ofAdd (c σ)))).toAdd=0 at hh
  rw [MulEquiv.symm_apply_apply] at hh
  exact hj hh

end StrictRow
end ReciprocalSums.DescentCohomology.Radial
end

/-! Uniformly bound the actual set of strict test characters:
a varying odd prime contributes at most two places of the cut field.
No uniformity in the degree of a splitting extension is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField NumberField Fibre
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField cut_fixing)
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.First
open scoped Classical Topology

variable {χ:Quad ℚ} {r:ℕ} {S:Finset ℕ}

lemma same_copy {a b:G} (h:heard χ a=heard χ b) (v:Site) :
    localCopy (cutGroup χ) v a=localCopy (cutGroup χ) v b:=by
  have he:χ a=χ b:=ReciprocalSums.DescentCohomology.Tame.speaker.symm.injective
    (congrArg Multiplicative.ofAdd h)
  have hm:b*a⁻¹∈(cutField χ).fixingSubgroup:=by
    rw [cut_fixing]
    change χ (b*a⁻¹)=1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  apply AlgHom.ext
  intro x
  change closureMap (placeMap v) (a⁻¹ x.val)=closureMap (placeMap v) (b⁻¹ x.val)
  apply congrArg (closureMap (placeMap v))
  have hz:b (a⁻¹ x.val)=x.val:=hm x
  apply b.injective
  rw [hz,←AlgEquiv.mul_apply,mul_inv_cancel];rfl

lemma same_label [NumberField (cutField χ)]
    {a b:G} {p q:ℕ} (hp:Fact p.Prime) (hq:Fact q.Prime)
    (he:p=q) (h:heard χ a=heard χ b) :
    prime (spot (localCopy (cutGroup χ) (@site p hp) a))=
    prime (spot (localCopy (cutGroup χ) (@site q hq) b)):=by
  subst q
  rw [same_copy h]

lemma prime_member {p:ℕ} (hp:p.Prime) (hS:∀q∈S,q.Prime)
    (h:p∣∏q∈S,q) : p∈S:=by
  induction S using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using h))
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq] at h
    rcases hp.dvd_mul.mp h with h|h
    · exact Finset.mem_insert.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_insert_self _ _))).mp h))
    exact Finset.mem_insert_of_mem (ih (fun x hx=>hS x (Finset.mem_insert_of_mem hx)) h)

theorem census_pair [NumberField (cutField χ)] (hr:r.Prime) (hS:∀q∈S,q.Prime) :
    Nat.card (OddPlaces (cutField χ) (r*∏q∈S,q))≤(S.card+1)*2:=by
  let H:=cutGroup χ
  let N:=r*∏q∈S,q
  let K:=fixedField H
  let E:=ReciprocalSums.DescentCohomology.First.OddPlaces K N
  have ha (i:E) : ∃p:ℕ,∃h:Fact p.Prime,∃a:G,
      p≠2 ∧ p∣N ∧ prime (spot (localCopy H (@site p h) a))=i.val:=by
    let p:=base i.val
    let _ : Fact p.Prime:=⟨base_prime i.val⟩
    obtain ⟨v,hv⟩:=prime_onto (p:=p) i.val rfl
    obtain ⟨a,hh⟩:=exhaust (site p) (head v)
    refine ⟨p,inferInstance,a,?_,?_,?_⟩
    · intro he
      have h:(p:𝓞 K)∈i.val.asIdeal:=base_mem i.val
      rw [he] at h
      exact i.property.2 (by simpa using h)
    · have hu (w:PrimeAt K) (h:(N:𝓞 K)∈w.asIdeal) : base w∣N:=by
        rw [←Int.cast_natCast,Int.cast_mem_ideal_iff,Int.natCast_dvd_natCast] at h
        exact h
      exact hu i.val i.property.1
    rw [hh]
    change prime (spot (head v)) = i.val
    exact (congrArg (prime (p:=p) (K:=K)) (realized v)).trans hv
  choose p hp a hn hd he using ha
  have hm (i:E):p i∈insert r S:=by
    rcases (hp i).out.dvd_mul.mp (hd i) with h|h
    · exact Finset.mem_insert.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq (hp i).out hr).mp h))
    exact Finset.mem_insert_of_mem (prime_member (hp i).out hS h)
  let key:E→(↑(insert r S):Type)×ZMod 2:=fun i=>(⟨p i,hm i⟩,heard χ (a i))
  have hi:Function.Injective key:=by
    intro i j hij
    have hq:p i=p j:=congrArg Subtype.val (congrArg Prod.fst hij)
    have ht:heard χ (a i)=heard χ (a j):=congrArg Prod.snd hij
    exact Subtype.ext ((he i).symm.trans
      ((same_label (hp i) (hp j) hq ht).trans (he j)))
  have hh:=Nat.card_le_card_of_injective key hi
  rw [Nat.card_prod,show Nat.card (↑(insert r S):Type)=(insert r S).card by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe],
    show Nat.card (ZMod 2)=2 by rw [Nat.card_eq_fintype_card,ZMod.card]] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Finset.card_insert_le _ _))

end ReciprocalSums.EllipticCurves.Tower.Binary

namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.DescentCohomology.First
open ReciprocalSums.ResidualRepresentations ReciprocalSums.QuadraticOrders ReciprocalSums.Primary
open ReciprocalSums.EllipticCurves.Center (cutField)
open scoped Classical Topology

theorem pin_count {χ:Quad ℚ} {d r:ℕ} {S:Finset ℕ}
    (hp:d.Prime) (hm:d%16=7) (hp7:7<d) (hχ:Cuts (-(d:ℚ)) χ)
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (he:Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r.Prime) (F:cutField χ→+*ℚ_[2]) :
    Finite (ScalarKer ρ r S F) ∧ Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2):=by
  letI := cut_number_field hχ
  have hx:=(cut_scalar hp hm hp7 hχ he hc hS hr.ne_zero F).1
  refine ⟨Nat.finite_of_card_ne_zero (hx.trans_ne (by positivity)),?_⟩
  rw [hx]
  exact Nat.pow_le_pow_right (by decide) (census_pair hr (fun q h=>(hS q h).1))

end ReciprocalSums.DescentCohomology.Radial
end

/-! A fixed 2-power paid on the genuine strict group is a
constant loss, even as the auxiliary odd prime and the depth change. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField ReciprocalSums.Frobenius
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]

section Compression
variable {K:Type} [Field K] [CharZero K] {m:K} {e:ℕ}
    {V:Type} [CommRing V] [Algebra O V]

lemma fee_scalar (f:V→+Vect m e) (c:O) (v:V) :
    f (c • v)=c • f v:=by
  let r:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(r:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  rw [act_cap,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←sub_smul,show c-((PadicInt.toZModPow e c).val:O)=_ from ht,mul_smul,
    ←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,stop]

def fee_linear (f:V→+Geom m) (hf:∀x,(2:ℕ)^e • f x=0):V→ₗ[O]Vect m e:=by
  let g:V→+Vect m e:=
    { toFun:=fun x=>⟨f x,hf x⟩
      map_zero':=Subtype.ext (map_zero f)
      map_add':=fun x y=>Subtype.ext (map_add f x y) }
  exact { toFun:=g, map_add':=map_add g, map_smul':=fee_scalar g }

theorem fee_linear_inj (f g:V→+Geom m) (hf:∀x,(2:ℕ)^e • f x=0)
    (hg:∀x,(2:ℕ)^e • g x=0) (h:fee_linear f hf=fee_linear g hg):f=g:=by
  apply AddMonoidHom.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun h x)
end Compression

variable {n a k r e:ℕ} {S:Finset ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {K:IntermediateField ℚ AA} {m:K} {F:K→+*ℚ_[2]}
    {ρ:Γ K→*K.fixingSubgroup} {s v:Γ K→ℕ} {ι J:Type}

def fixed_loss (Q:Lens p) (k:ℕ) (S:Finset ℕ) (m:K) (a:ℕ):ℕ:=
  Nat.card (Vect m a)^(Fintype.card (Q.Index k)*2^((S.card+1)*2))

theorem speakers (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ) (F:K→+*ℚ_[2]):
    ∃w:ScalarKer ρ r S F→Γ K,∀φ:ScalarKer ρ r S F,
      (∃g,φ.val g≠1)→φ.val (w φ)≠1:=by
  have h (φ:ScalarKer ρ r S F):∃g:Γ K,(∃f,φ.val f≠1)→φ.val g≠1:=by
    by_cases he:∃g,φ.val g≠1
    · obtain ⟨g,hg⟩:=he;exact ⟨g,fun _=>hg⟩
    exact ⟨1,fun hf=>False.elim (he hf)⟩
  choose w hw using h
  exact ⟨w,hw⟩

theorem Strict.by_samples (hm:m≠0) (hl:m≠1) (hk:0<k)
    {X:Tape m (Q.raised k)}
    (hx:Strict m s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e X)
    {w:ScalarKer ρ r S F→Γ K}
    (hw:∀φ:ScalarKer ρ r S F,(∃g,φ.val g≠1)→φ.val (w φ)≠1)
    (h:∀φ,X (w φ)=0):X=0:=by
  by_contra hn
  obtain ⟨φ,ho,hs,he,hφ⟩:=hx.bit hm hl hk hn
  let f:ScalarKer ρ r S F:=⟨φ,ho,hs⟩
  exact hw f he (hφ _ (h f))

theorem charged_family [Fintype ι] [Fintype J] (hm:m≠0) (hl:m≠1) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape m (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict m s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e (X i))
    (q:ι→J) (hq:∀i j,q i=q j→(2:ℕ)^a • X i=(2:ℕ)^a • X j):
    Fintype.card ι≤Fintype.card J*2^fixed_loss Q k S m a:=by
  letI:=Fintype.ofFinite (ScalarKer ρ r S F)
  letI:=finite_vectors hm hl a
  letI:=Fintype.ofFinite (Vect m a)
  obtain ⟨w,hw⟩:=speakers ρ r S F
  obtain ⟨B⟩:=Q.register k
  choose f hf using fun z:Set.range q=>z.property
  let base:ι→ι:=fun i=>f ⟨q i,i,rfl⟩
  have hb (i:ι):q (base i)=q i:=hf ⟨q i,i,rfl⟩
  let Z:ι→Tape m (Q.raised k):=fun i=>X i-X (base i)
  have hz (i:ι):Strict m s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e (Z i):=
    (hx i).difference (hx _)
  have hz' (i:ι) (g:Γ K) (x:Q.space k):(2:ℕ)^a • Z i g x=0:=by
    have h:(2:ℕ)^a • Z i=0:=by
      rw [show Z i=X i-X (base i) from rfl,smul_sub,hq (base i) i (hb i),sub_self]
    rw [←AddMonoidHom.nsmul_apply,←Pi.smul_apply,h];rfl
  let key (i:ι):J×(ScalarKer ρ r S F→Q.Index k→Vect m a):=
    (q i,fun c l=>fee_linear (Z i (w c)) (hz' i (w c)) (B l))
  have hin:Function.Injective key:=by
    intro i j hij
    have he:q i=q j:=congrArg Prod.fst hij
    have he':base i=base j:=congrArg f (Subtype.ext he)
    have hZ:Z i=Z j:=by
      apply sub_eq_zero.mp
      apply ((hz i).difference (hz j)).by_samples hm hl hk hw
      intro c
      rw [Pi.sub_apply]
      apply sub_eq_zero.mpr
      apply fee_linear_inj _ _ (hz' i (w c)) (hz' j (w c))
      apply B.ext
      intro l
      exact congrFun (congrFun (congrArg Prod.snd hij) c) l
    apply hi
    have hX:=congrArg (· + X (base j)) hZ
    simpa only [Z,he',sub_add_cancel] using hX
  have hcard:=Fintype.card_le_of_injective key hin
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,←pow_mul] at hcard
  apply hcard.trans
  apply Nat.mul_le_mul_left
  have hc':Fintype.card (ScalarKer ρ r S F)≤2^((S.card+1)*2):=by
    rwa [←Nat.card_eq_fintype_card]
  apply le_trans (Nat.pow_le_pow_right (Fintype.card_pos (α:=Vect m a))
    (Nat.mul_le_mul_left (Fintype.card (Q.Index k)) hc'))
  unfold fixed_loss
  rw [Nat.card_eq_fintype_card]
  exact Nat.lt_two_pow_self.le

end ReciprocalSums.DescentCohomology.Radial
end
