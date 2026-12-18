import DotsWeilOpen

/- Red 230 / DotsWeilTangent: static source joined before first elaboration. -/
/-! Finite additive rows over arbitrary characteristic-zero fields.
Adapted from ReceiverDuoTangent, but using the identical Vect at any place. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open DotsCurve.Tower DotsCT DotsCT.OddBound DotsCT.Bank AstraSelmer Filter
open scoped Classical Topology DotsCT.Bank
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K]
abbrev Tangent (V:Type) [CommRing V] (m:K) (e:ℕ):=V→+Vect m e

variable {V:Type} [CommRing V] [Algebra O V]
  {J:Type} [Fintype J] {m:K} {e:ℕ} {I:Type} [AddCommGroup I]

theorem scalar_appr (f:Tangent V m e) (c:O) (v:V) :
    f (c • v)=c • f v:=by
  let r:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(r:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  rw [act_cap,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←sub_smul,show c-((PadicInt.toZModPow e c).val:O)=_ from ht,mul_smul,
    ←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,stop]

theorem residue (f:Tangent V m e) {x y:V} (hx:(2:V)^e ∣ x-y) :
    f x=f y:=by
  obtain ⟨v,hv⟩:=hx
  rw [←sub_eq_zero,←map_sub,hv,show (2:V)^e=(((2:ℕ)^e:ℕ):V) by simp,
    ←nsmul_eq_mul,map_nsmul,stop]

def coord (f:Tangent V m e) : V→ₗ[O]Vect m e where
  toFun:=f
  map_add':=map_add f
  map_smul':=scalar_appr f

theorem unique (b:Module.Basis J O V) {f g:Tangent V m e}
    (h:∀i,f (b i)=g (b i)) : f=g:=
  congrArg LinearMap.toAddMonoidHom (show coord f=coord g from b.ext h)

theorem finite_tangent (b:Module.Basis J O V) (hm:m≠0) (hl:m≠1) (e:ℕ) :
    Finite (Tangent V m e):=by
  letI:=finite_vectors hm hl e
  exact Finite.of_injective (fun f:Tangent V m e=>fun j=>f (b j))
    (fun f g h=>unique b (congrFun h))

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.scalar_appr
#print axioms DotsWeil.FixedOdd.finite_tangent
#print axioms DotsWeil.FixedOdd.residue
end

/- Red 231 / DotsWeilRotary: static source joined before first elaboration. -/
/-! Ordinary coefficient clocks on the true two-primary group.
No kernel-size hypothesis and no uniform bound on their finite exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open DotsCurve.Tower DotsCT DotsCT.OddBound DotsCT.Bank AstraSelmer Filter
open scoped Classical Topology DotsCT.Bank
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K]
variable {V:Type} [CommRing V] [Algebra O V]
  {J:Type} [Fintype J] {m:K} {e:ℕ} {I:Type} [AddCommGroup I]

structure Wave (e:ℕ) (a:I → V) : Prop where
  origin : a 0=1
  shift : ∀i j,(2:V)^e ∣ a (i+j)-a i*a j

structure Hand (s:(Γ K) → I) : Prop where
  near : Loc s
  add : ∀g f,s (g*f)=s g+s f
  high : ∃r:ℕ,∀g,(2:ℕ)^r • s g=0

variable {a:I → V}
variable {s : (Γ K) → I}
lemma Hand.origin (hs:Hand s) : s 1=0:=by
  have h:=hs.add 1 1
  rw [one_mul] at h
  exact add_left_cancel (show s 1+s 1=s 1+0 from h.symm.trans (add_zero _).symm)

def spin (a:I → V) (s:(Γ K) → I) (m:K) (e:ℕ) (g:(Γ K)) : Tangent V m e→+Tangent V m e:=
  AddMonoidHom.mk' (fun f:Tangent V m e=>(vectors m e g).comp
    (f.comp (AddMonoidHom.mulLeft (a (s g)))))
    (fun f h=>AddMonoidHom.ext fun _=>map_add (vectors m e g) _ _)

theorem spin_at (f:Tangent V m e) (g:(Γ K)) (x:V) :
    spin a s m e g f x=vectors m e g (f (a (s g)*x)):=rfl

theorem spin_one (ha:Wave e a) (hs:Hand s) (f:Tangent V m e) : spin a s m e 1 f=f:=by
  apply AddMonoidHom.ext
  intro x
  rw [spin_at,hs.origin,ha.origin,one_mul,map_one]
  rfl

theorem spin_mul (ha:Wave e a) (hs:Hand s) (g u:(Γ K)) (f:Tangent V m e) :
    spin a s m e (g*u) f=spin a s m e g (spin a s m e u f):=by
  apply AddMonoidHom.ext
  intro x
  rw [spin_at,spin_at,spin_at,map_mul]
  have h:(2:V)^e∣a (s (g*u))*x-a (s u)*(a (s g)*x):=by
    rw [hs.add,add_comm (s g),←mul_assoc,←sub_mul]
    exact dvd_mul_of_dvd_left (ha.shift _ _) _
  rw [residue f h]
  rfl

theorem vector_near (hm:m≠0) (hl:m≠1) (e:ℕ) : Loc (vectors m e):=by
  letI:=finite_vectors hm hl e
  intro g
  filter_upwards [eventually_all.mpr fun v:Vect m e=>vectors_near v g] with u h
  exact AddMonoidHom.ext h

theorem square_vector (hm:m≠0) (hl:m≠1) (g:(Γ K)) (x:Vect m e) (j:ℕ)
    (hx:(2:ℕ)^j • x=0) : vectors m e (g^(2^j:ℕ)) x=x:=by
  induction j generalizing x with
  | zero=>simp at hx;rw [hx,map_zero]
  | succ j ih=>
    rw [pow_succ,mul_smul] at hx
    let t:=vectors m e (g^(2^j:ℕ))
    have hh:(2:ℕ) • (t x-x)=0:=by
      rw [nsmul_sub,←map_nsmul,show t ((2:ℕ) • x)=_ from ih _ hx,sub_self]
    have h:t (t x-x)=t x-x:=vectors_mod_two hm hl _ _ hh
    rw [map_sub] at h
    have h':t x-x= -(t x-x):=by
      apply eq_neg_of_add_eq_zero_left
      rwa [←two_smul ℕ]
    have ht:t (t x)-t x=x-t x:= h.trans (h'.trans (neg_sub _ _))
    rw [pow_succ,pow_mul,pow_two,map_mul]
    exact sub_left_inj.mp ht

theorem spin_near (hm:m≠0) (hl:m≠1) (hs:Hand s) : Loc (spin a s m e):=by
  intro g
  filter_upwards [vector_near hm hl e g,hs.near g] with u hu h
  apply AddMonoidHom.ext;intro f
  apply AddMonoidHom.ext;intro x
  rw [spin_at,spin_at,h,hu]

def rotary (m:K) (ha:Wave e a) (hs:Hand s) : (Γ K) →* AddMonoid.End (Tangent V m e) where
  toFun:=spin a s m e
  map_one':=AddMonoidHom.ext (fun f=>spin_one ha hs f)
  map_mul' g u:=AddMonoidHom.ext (fun f=>spin_mul ha hs g u f)

theorem rotary_at (ha:Wave e a) (hs:Hand s) (g:(Γ K)) (v:Tangent V m e) (x:V) :
    rotary m ha hs g v x=vectors m e g (v (a (s g)*x)):=rfl

theorem rotary_near (hm:m≠0) (hl:m≠1) (ha:Wave e a) (hs:Hand s) (v:Tangent V m e) :
    Loc (fun g=>rotary m ha hs g v):=by
  intro g
  filter_upwards [spin_near (a:=a) (e:=e) hm hl hs g] with u hu
  exact DFunLike.congr_fun hu v

theorem rotary_power (hm:m≠0) (hl:m≠1) (ha:Wave e a) (hs:Hand s) :
    ∃r:ℕ,∀g v,rotary m ha hs (g^(2^r:ℕ)) v=v:=by
  obtain ⟨r,hr⟩:=hs.high
  have pow (z:(Γ K)) (n:ℕ):s (z^n)=n • s z:=by
    induction n with
    | zero=>rw [pow_zero,hs.origin,zero_smul]
    | succ n ih=>rw [pow_succ,hs.add,ih,succ_nsmul]
  refine ⟨r+e,fun z v=>?_⟩
  apply AddMonoidHom.ext
  intro x
  have hz:s (z^(2^(r+e):ℕ))=0:=by
    rw [pow,pow_add,mul_comm,mul_smul,hr,smul_zero]
  rw [rotary_at,hz,ha.origin,one_mul,pow_add,pow_mul]
  exact square_vector hm hl _ _ _ (stop _)

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.spin_mul
#print axioms DotsWeil.FixedOdd.square_vector
#print axioms DotsWeil.FixedOdd.rotary_near
#print axioms DotsWeil.FixedOdd.rotary_power
end
