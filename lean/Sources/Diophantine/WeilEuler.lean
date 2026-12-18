import DotsWeilTame

/- Red 186 / DotsWeilSingular: static source joined before first elaboration. -/
/-! The singular observation of a 1-cocycle is the value at the actual
tame generator modulo (t-1)V. The Frobenius action there is p, not 1.
Vanishing means unramified up to a coboundary, not a local boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame DotsCT.OddBound AstraSelmer MulAction Filter Finset
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {G V:Type} [Group G] [AddCommGroup V]

variable (R:G→*AddMonoid.End V) (t:G)

def skewImage : AddSubgroup V := ((show V→+V from R t)-AddMonoidHom.id V).range

theorem skewImage_mem {x:V}:x∈skewImage R t ↔ ∃y:V,R t y-y=x:=Iff.rfl

theorem step_image (n:ℕ) (x:V) : R (t^n) x-x∈skewImage R t:=by
  induction n with
  | zero=>rw [pow_zero,map_one];change x-x∈_;rw [sub_self];exact zero_mem _
  | succ i hi=>
    have h:R t (R (t^i) x)-R (t^i) x∈skewImage R t:=
      (skewImage_mem R t).mpr ⟨_,rfl⟩
    rw [pow_succ',mul_run]
    have hm:=(skewImage R t).add_mem h hi
    rwa [sub_add_sub_cancel] at hm

theorem tube_image (n:ℕ) (x:V) : tube R t n x-n • x∈skewImage R t:=by
  have h:(∑i ∈ range n,(R (t^i) x-x))∈skewImage R t:=
    (skewImage R t).sum_mem (fun i _=>step_image R t i x)
  simpa only [tube,sum_sub_distrib,sum_const,card_range] using h

theorem frob_image (f:G) (q:ℕ)
    (hr:∀y:V,R f (R t y)=R (t^q) (R f y))
    {x:V} (hx:x∈skewImage R t):R f x∈skewImage R t:=by
  obtain ⟨y,rfl⟩:=(skewImage_mem R t).mp hx
  rw [map_sub,hr]
  exact step_image R t q (R f y)

variable {R t} {z:G→V} {f:G}

theorem singular (hz:Law R z) (hr:z (f*t)=z (t^p*f)) :
    R f (z t)-p • z t ∈ skewImage R t :=by
  rw [hz f t,hz (t^p) f,hz.iterate] at hr
  have h:R f (z t)-p • z t=(tube R t p (z t)-p • z t)+(R (t^p) (z f)-z f):=by
    calc
      _=(z f+R f (z t))-p • z t-z f:=by abel
      _=_:=by rw [hr];abel
  rw [h]
  exact (skewImage R t).add_mem (tube_image _ _ _ _) (step_image _ _ _ _)

theorem singular_iff (hz:Law R z) (I:Set G)
    (ht:t∈I) (hi:∀g∈I,∃i:ℕ,z g=z (t^i) ∧ R g=R (t^i)) (k:ℕ) :
    k • z t ∈ skewImage R t ↔ ∃x:V,∀g∈I,R g x-x=k • z g:=by
  constructor
  · intro h
    obtain ⟨x,hx⟩:=(skewImage_mem R t).mp h
    refine ⟨x,fun g hg=>?_⟩
    obtain ⟨i,hg,hg'⟩:=hi g hg
    rw [hg,hg']
    exact hz.path hx i
  rintro ⟨x,hx⟩
  exact (skewImage_mem R t).mpr ⟨x,hx t ht⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.frob_image
#print axioms DotsWeil.FixedOdd.singular
#print axioms DotsWeil.FixedOdd.singular_iff
end

/- Red 187 / DotsWeilSeen: static source joined before first elaboration. -/
/-! Use the same generator t for the representation and the affine
cocycle, to read and test the singular quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame DotsCT.OddBound AstraSelmer MulAction Filter Finset
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {G V:Type} [Group G] [AddCommGroup V]

variable [Finite V]
variable {R:Γ ℚ_[p]→*AddMonoid.End V} {z:Γ ℚ_[p]→V}

structure Seen (b:GI) (Q:Ideal ZI) (R:Γ ℚ_[p]→*AddMonoid.End V)
    (z:Γ ℚ_[p]→V) (f t:Γ ℚ_[p]) : Prop where
  ramified:InQ Q (atVertex p b t)
  ray:∀g:Γ ℚ_[p], InQ Q (atVertex p b g)→∃i:ℕ,z g=z (t^i) ∧ R g=R (t^i)
  full:∀g:Γ ℚ_[p],∃i j:ℕ,z g=z (t^i*f^j) ∧ R g=R (t^i*f^j)
  relation:∀x:V,R f (R t x)=R (t^p) (R f x)
  singular_class:R f (z t)-p • z t∈skewImage R t
  exact_class:∀k:ℕ,k • z t∈skewImage R t ↔
    ∃x:V,∀g:Γ ℚ_[p], InQ Q (atVertex p b g)→R g x-x=k • z g

theorem see (ho:p≠2) (b:GI) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (f:Γ ℚ_[p]) (hf:∀x:ZI,Ideal.Quotient.mk Q (atVertex p b f • x)=Ideal.Quotient.mk Q x ^p)
    (hz:Law R z) (hc:Loc z) (ht:∀x:V,Loc (fun g=>R g x)) (he:∀x:V,(2:ℕ)^e • x=0)
    (ha:∀(g:Γ ℚ_[p]) (x:V),R (g^(2^a:ℕ)) x=x) :
    ∃t:Γ ℚ_[p], Seen b Q R z f t:=by
  have hpow:∀x:(affine hz).range,x^(2^(a+e):ℕ)=1:=by
    rintro ⟨u,f,rfl⟩
    let t:=f^(2^a:ℕ)
    have rt (i:ℕ) (x:V):R (t^i) x=x:=fixed_iter R t (ha f x) i
    have hw:z (t^(2^e:ℕ))=0:=by
      rw [hz.iterate,tube]
      simp only [rt,sum_const,card_range,he]
    apply Subtype.ext
    change affine hz f ^ (2^(a+e):ℕ)=1
    rw [←map_pow,pow_add (2:ℕ) a e,pow_mul]
    apply Equiv.ext
    intro x
    change z (t^(2^e:ℕ))+R (t^(2^e:ℕ)) x=x
    rw [hw,zero_add,rt]
  obtain ⟨t,hit,hi,gen,rel⟩:=prescribed_pair ho b Q hs f hf _
    (affine_near hz hc ht) hpow
  have hi' (g:Γ ℚ_[p]) (hg:InQ Q (atVertex p b g)) :
      ∃i:ℕ,z g=z (t^i) ∧ R g=R (t^i):=by
    obtain ⟨i,h⟩:=hi g hg
    rw [←map_pow] at h
    exact ⟨i,affine_cut hz h⟩
  rw [←map_pow,←map_mul,←map_mul] at rel
  obtain ⟨hr,hr'⟩:=affine_cut hz rel
  refine ⟨t,hit,hi',?_,?_,singular hz hr,singular_iff hz {g:Γ ℚ_[p]|InQ Q (atVertex p b g)} hit hi'⟩
  · intro g
    obtain ⟨i,j,h⟩:=gen g
    rw [←map_pow,←map_pow,←map_mul] at h
    exact ⟨i,j,affine_cut hz h⟩
  intro x
  rw [←mul_run,hr',mul_run]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.see
end

/- Red 189 / DotsWeilEuler: static source joined before first elaboration. -/
/-! Normalized local Euler equations. Here the positive coordinate acts
by precomposition with λ; the contragredient character uses λ⁻¹. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame DotsCT.OddBound AstraSelmer MulAction Filter Finset
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {G V:Type} [Group G] [AddCommGroup V]

variable {B:Type} [CommRing B] {q:ℕ} {A T:V→+V}
    {R:G→*AddMonoid.End (B→+V)} {f t:G} {x:B→+V} {u:B} {r:ℤ}

def pre (u:B) (x:B→+V) : B→+V:=x.comp (AddMonoidHom.mulLeft u)

lemma pre_apply (u:B) (x:B→+V) (y:B) : pre u x y=x (u*y):=rfl

theorem good_factor (ho:Odd p) (he:∀x:V,(2:ℕ)^e • x=0)
    (hf:∀(v:B→+V)(y:B),R f v y=A (v (u*y)))
    (ht:∀v:B→+V,R t v=v)
    (hchar:∀x:V,A (A x)-r • A x+p • x=0)
    (hs:R f x-p • x∈skewImage R t) :
    pre ((p:B)-(r:B)*u+u^2) x=0:=by
  obtain ⟨v,hv⟩:=(skewImage_mem R t).mp hs
  rw [ht,sub_self,eq_comm,sub_eq_zero] at hv
  have hx (y:B) : A (x (u*y))=p • x y:=by
    rw [←hf x y,hv,AddMonoidHom.nsmul_apply]
  apply AddMonoidHom.ext
  intro y
  change x (((p:B)-(r:B)*u+u^2)*y)=0
  have h₀:=hchar (x (u*(u*y)))
  rw [hx (u*y),map_nsmul,hx y,smul_comm r p] at h₀
  have hd:p • x (((p:B)-(r:B)*u+u^2)*y)=0:=by
    rw [add_mul,sub_mul,mul_assoc (r:B),sq,mul_assoc u u,
      ←nsmul_eq_mul,←zsmul_eq_mul,map_add,map_sub,map_nsmul,map_zsmul,
      smul_add,smul_sub]
    exact h₀
  have hi:=Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hd)
    (addOrderOf_dvd_of_nsmul_eq_zero (he _))
  rw [((Nat.coprime_two_right.mpr ho).pow_right e).gcd_eq_one] at hi
  simpa only [one_smul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hi)

theorem multiplicative_factor
    (hf:∀(v:B→+V)(y:B),R f v y=A (v (u*y)))
    (ht:∀(v:B→+V)(y:B),R t v y=T (v y))
    (hchar:∃J:V→+V,∀x:V,T (J x)-J x=q • (A x-r • x))
    (hs:R f x-p • x∈skewImage R t) :
    q • pre ((p:B)-(r:B)*u) x∈skewImage R t:=by
  obtain ⟨J,hJ⟩:=hchar
  obtain ⟨v,hv⟩:=(skewImage_mem R t).mp hs
  refine (skewImage_mem R t).mpr ⟨J.comp (pre u x)-q • v,?_⟩
  apply AddMonoidHom.ext
  intro y
  have hy:=DFunLike.congr_fun hv y
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,hf,ht] at hy
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,AddMonoidHom.comp_apply,
    ht,pre_apply,map_sub,map_nsmul]
  rw [sub_mul,mul_assoc (r:B),←nsmul_eq_mul,←zsmul_eq_mul,map_sub,map_nsmul,map_zsmul]
  calc
    _=(T (J (x (u*y)))-J (x (u*y)))-q • (T (v y)-v y):=by rw [smul_sub];abel
    _=_:=by rw [hJ,hy,←smul_sub];congr 1;abel

theorem additive_factor
    (ht:∀(v:B→+V)(y:B),R t v y=T (v y))
    (hchar:∃J:V→+V,∀x:V,T (J x)-J x=q • x) :
    q • x∈skewImage R t:=by
  obtain ⟨J,hJ⟩:=hchar
  refine (skewImage_mem R t).mpr ⟨J.comp x,?_⟩
  apply AddMonoidHom.ext
  intro y
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,AddMonoidHom.comp_apply,ht,hJ]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.good_factor
#print axioms DotsWeil.FixedOdd.multiplicative_factor
#print axioms DotsWeil.FixedOdd.additive_factor
end
