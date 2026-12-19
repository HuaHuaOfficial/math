import ReciprocalSums.Descent.QuadraticPairs.Tangent
import ReciprocalSums.GaloisActions.CrossGOddPrice

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (byTwo layer_growth)
open ReciprocalSums.DescentCohomology.Bank OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Hand Wave Mode Deep)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
abbrev Tangent (V:Type) [CommRing V] (α β:k) (e:ℕ):=V→+Vect α β e

variable {V:Type} [CommRing V] [Algebra O V]
  {J:Type} [Fintype J] {α β:k} {e:ℕ} {I:Type} [AddCommGroup I]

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

theorem order_tangent (b:Module.Basis J O V) (hα:α≠0) (hm:β≠0) (hl:α≠β) (e:ℕ) :
    Nat.card (Tangent V α β e)≤(4^e)^Fintype.card J:=by
  letI:=finite_vectors hα hm hl e
  have hk:Nat.card (byTwo (Geom α β)).ker=4:=by
    let f:(byTwo (Geom α β)).ker ≃ {P:Geom α β // P+P=0}:=
      {toFun:=fun x=>⟨x.val,(two_smul ℕ x.val).symm.trans x.property⟩
       invFun:=fun x=>⟨x.val,(two_smul ℕ x.val).trans x.property⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl}
    exact (Nat.card_congr f).trans (Triad.torsion_card (emb_zero hα) (emb_zero hm) ((ι k).injective.ne hl))
  letI:Finite (byTwo (Geom α β)).ker:=Nat.finite_of_card_ne_zero (hk.trans_ne (by decide))
  have hu:Nat.card (Vect α β e)≤4^e:=by rw [←hk];exact (layer_growth (Geom α β) e).2
  refine (Nat.card_le_card_of_injective (fun f:Tangent V α β e=>fun j=>f (b j))
    (fun f g h=>unique b (congrFun h))).trans ?_
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=J)]
  gcongr

variable {a:I→V} {s:G→I}

def spin (a:I→V) (s:G→I) (α β:k) (e:ℕ) (g:G) : Tangent V α β e→+Tangent V α β e:=
  AddMonoidHom.mk' (fun f:Tangent V α β e=>(vectors α β e g).comp
    (f.comp (AddMonoidHom.mulLeft (a (s g)))))
    (fun f h=>AddMonoidHom.ext fun _=>map_add (vectors α β e g) _ _)

theorem spin_at (f:Tangent V α β e) (g:G) (x:V) :
    spin a s α β e g f x=vectors α β e g (f (a (s g)*x)):=rfl

theorem spin_one (ha:Wave e a) (hs:Hand s) (f:Tangent V α β e) : spin a s α β e 1 f=f:=by
  apply AddMonoidHom.ext
  intro x
  rw [spin_at,hs.origin,ha.origin,one_mul,map_one]
  rfl

theorem spin_mul (ha:Wave e a) (hs:Hand s) (g u:G) (f:Tangent V α β e) :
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

theorem square_vector (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:G) (x:Vect α β e) (j:ℕ)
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

def rotor (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s):Mode (Tangent V α β e) e:=
  Mode.of_family e (spin a s α β e) (spin_near hα hm hl hs)
    (spin_one ha hs) (spin_mul ha hs) (fun f=>by
      apply AddMonoidHom.ext
      intro v
      rw [AddMonoidHom.nsmul_apply,stop];rfl) (by
    let f:=spin a s α β e
    let U:Subgroup G:={
      carrier:={g|∀z,f g z=z}
      one_mem':=spin_one ha hs
      mul_mem':=fun {g u} hg hu x=>by
        exact (spin_mul ha hs g u x).trans ((congrArg (f g) (hu x)).trans (hg x))
      inv_mem':=by
        intro g hg y
        have h:=spin_mul ha hs g⁻¹ g y
        rw [inv_mul_cancel,spin_one ha hs,show spin a s α β e g y=y from hg y] at h
        exact h.symm }
    have ho:IsOpen (U:Set G):=by
      apply U.isOpen_of_mem_nhds (g:=1)
      filter_upwards [spin_near (a:=a) (e:=e) hα hm hl hs 1] with g hg
      intro y
      exact (congrArg (fun A:AddMonoid.End _=>A y) hg).trans (spin_one ha hs y)
    obtain ⟨r,hr⟩:=hs.high
    have pow (z:G) (n:ℕ):s (z^n)=n • s z:=by
      induction n with
      | zero=>rw [pow_zero,hs.origin,zero_smul]
      | succ n ih=>rw [pow_succ,hs.add,ih,succ_nsmul]
    have ht (z:G) (_:z∈(⊤:Subgroup G)):z^(2^(r+e):ℕ)∈U:=by
      intro y
      apply AddMonoidHom.ext;intro x
      have hz:s (z^(2^(r+e):ℕ))=0:=by
        rw [pow,pow_add,mul_comm,mul_smul,hr,smul_zero]
      change spin a s α β e _ y x=_
      rw [spin_at,hz,ha.origin,one_mul,pow_add,pow_mul]
      exact square_vector hα hm hl _ _ _ (stop _)
    exact ⟨U.normalCore,Deep.total.core ho _ ht,fun g hg=>Subgroup.normalCore_le U hg⟩)


end ReciprocalSums.CrossPrime.Triad.Duo
end
