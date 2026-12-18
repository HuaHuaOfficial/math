import DotsCrossGOddPrice
import DotsWeilPureClock

/-! Arbitrary-place test module for a true split cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open DotsCurve.Tower OddBound DotsCT.Bank Filter
open AstraSelmer (Γ Ω ι)
open DotsWeil.FixedOdd (Wave Hand)
open scoped Classical Topology DotsCT.Bank
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K]
abbrev Tangent (V:Type) [CommRing V] (α β:K) (e:ℕ):=V→+Vect α β e

variable {V:Type} [CommRing V] [Algebra O V]
  {J:Type} [Fintype J] {α β:K} {e:ℕ} {I:Type} [AddCommGroup I]

theorem scalar_appr (f:Tangent V α β e) (c:O) (v:V) :
    f (c • v)=c • f v:=by
  let r:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(r:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  rw [act_cap,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←sub_smul,show c-((PadicInt.toZModPow e c).val:O)=_ from ht,mul_smul,
    ←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,stop]

theorem residue (f:Tangent V α β e) {x y:V} (hx:(2:V)^e ∣ x-y) :
    f x=f y:=by
  obtain ⟨v,hv⟩:=hx
  rw [←sub_eq_zero,←map_sub,hv,show (2:V)^e=(((2:ℕ)^e:ℕ):V) by simp,
    ←nsmul_eq_mul,map_nsmul,stop]

def coord (f:Tangent V α β e) : V→ₗ[O]Vect α β e where
  toFun:=f
  map_add':=map_add f
  map_smul':=scalar_appr f

theorem unique (b:Module.Basis J O V) {f g:Tangent V α β e}
    (h:∀i,f (b i)=g (b i)) : f=g:=
  congrArg LinearMap.toAddMonoidHom (show coord f=coord g from b.ext h)

theorem finite_tangent (b:Module.Basis J O V) (hα:α≠0) (hm:β≠0) (hl:α≠β) (e:ℕ) :
    Finite (Tangent V α β e):=by
  letI:=finite_vectors hα hm hl e
  exact Finite.of_injective (fun f:Tangent V α β e=>fun j=>f (b j))
    (fun f g h=>unique b (congrFun h))

variable {a:I → V}
variable {s : (Γ K) → I}
def spin (a:I → V) (s:(Γ K) → I) (α β:K) (e:ℕ) (g:(Γ K)) : Tangent V α β e→+Tangent V α β e:=
  AddMonoidHom.mk' (fun f:Tangent V α β e=>(vectors α β e g).comp
    (f.comp (AddMonoidHom.mulLeft (a (s g)))))
    (fun f h=>AddMonoidHom.ext fun _=>map_add (vectors α β e g) _ _)

theorem spin_at (f:Tangent V α β e) (g:(Γ K)) (x:V) :
    spin a s α β e g f x=vectors α β e g (f (a (s g)*x)):=rfl

theorem spin_one (ha:Wave e a) (hs:Hand s) (f:Tangent V α β e) : spin a s α β e 1 f=f:=by
  apply AddMonoidHom.ext
  intro x
  rw [spin_at,hs.origin,ha.origin,one_mul,map_one]
  rfl

theorem spin_mul (ha:Wave e a) (hs:Hand s) (g u:(Γ K)) (f:Tangent V α β e) :
    spin a s α β e (g*u) f=spin a s α β e g (spin a s α β e u f):=by
  apply AddMonoidHom.ext
  intro x
  rw [spin_at,spin_at,spin_at,map_mul]
  have h:(2:V)^e∣a (s (g*u))*x-a (s u)*(a (s g)*x):=by
    rw [hs.add,add_comm (s g),←mul_assoc,←sub_mul]
    exact dvd_mul_of_dvd_left (ha.shift _ _) _
  rw [residue f h]
  rfl

theorem vector_near (hα:α≠0) (hm:β≠0) (hl:α≠β) (e:ℕ) : Loc (vectors α β e):=by
  letI:=finite_vectors hα hm hl e
  intro g
  filter_upwards [eventually_all.mpr fun v:Vect α β e=>vectors_near v g] with u h
  exact AddMonoidHom.ext h

theorem square_vector (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:(Γ K)) (x:Vect α β e) (j:ℕ)
    (hx:(2:ℕ)^j • x=0) : vectors α β e (g^(2^j:ℕ)) x=x:=by
  induction j generalizing x with
  | zero=>simp at hx;rw [hx,map_zero]
  | succ j ih=>
    rw [pow_succ,mul_smul] at hx
    let t:=vectors α β e (g^(2^j:ℕ))
    have hh:(2:ℕ) • (t x-x)=0:=by
      rw [nsmul_sub,←map_nsmul,show t ((2:ℕ) • x)=_ from ih _ hx,sub_self]
    have h:t (t x-x)=t x-x:=vectors_mod_two hα hm hl _ _ hh
    rw [map_sub] at h
    have h':t x-x= -(t x-x):=by
      apply eq_neg_of_add_eq_zero_left
      rwa [←two_smul ℕ]
    have ht:t (t x)-t x=x-t x:= h.trans (h'.trans (neg_sub _ _))
    rw [pow_succ,pow_mul,pow_two,map_mul]
    exact sub_left_inj.mp ht

theorem spin_near (hα:α≠0) (hm:β≠0) (hl:α≠β) (hs:Hand s) : Loc (spin a s α β e):=by
  intro g
  filter_upwards [vector_near hα hm hl e g,hs.near g] with u hu h
  apply AddMonoidHom.ext;intro f
  apply AddMonoidHom.ext;intro x
  rw [spin_at,spin_at,h,hu]

def rotary (α β:K) (ha:Wave e a) (hs:Hand s) : (Γ K) →* AddMonoid.End (Tangent V α β e) where
  toFun:=spin a s α β e
  map_one':=AddMonoidHom.ext (fun f=>spin_one ha hs f)
  map_mul' g u:=AddMonoidHom.ext (fun f=>spin_mul ha hs g u f)

theorem rotary_at (ha:Wave e a) (hs:Hand s) (g:(Γ K)) (v:Tangent V α β e) (x:V) :
    rotary α β ha hs g v x=vectors α β e g (v (a (s g)*x)):=rfl

theorem rotary_near (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s) (v:Tangent V α β e) :
    Loc (fun g=>rotary α β ha hs g v):=by
  intro g
  filter_upwards [spin_near (a:=a) (e:=e) hα hm hl hs g] with u hu
  exact DFunLike.congr_fun hu v

theorem rotary_power (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s) :
    ∃r:ℕ,∀g v,rotary α β ha hs (g^(2^r:ℕ)) v=v:=by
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
  exact square_vector hα hm hl _ _ _ (stop _)

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.spin_mul
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.square_vector
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.rotary_near
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.rotary_power
end

