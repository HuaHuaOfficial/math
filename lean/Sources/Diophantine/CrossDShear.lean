import DotsCrossDWeight

/-! A cyclic functional in the multiplicative and potentially
multiplicative cases, with the original inertia depth retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open DotsWeil.FixedOdd (shearM small_off)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

theorem stage_zero (e:ℕ) : stage U e 0 0=0:=by
  have h:=stage_add U e 0 0 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem stage_mul (e n:ℕ) (a b:O) :
    stage U e (n*a) (n*b)=n • stage U e a b:=by
  induction n with
  | zero=>simp [stage_zero]
  | succ n ih=>rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,stage_add,ih,succ_nsmul]

theorem probe_exists (e:ℕ) (r s:O) :
    ∃L:Vect α β e→+ZMod (2^e),∀a b:O,L (stage U e a b)=digits e (r*a+s*b):=by
  choose x y he using stage_onto U e
  let f (v:Vect α β e):=digits e (r*x v+s*y v)
  have hf (a b:O):f (stage U e a b)=digits e (r*a+s*b):=by
    obtain ⟨hx,hy⟩:=(stage_iff U e).mp (he (stage U e a b))
    simp only [f,map_add,map_mul,hx,hy]
  refine ⟨AddMonoidHom.mk' f ?_,hf⟩
  intro u v
  obtain ⟨a,b,rfl⟩:=stage_onto U e u
  obtain ⟨c,d,rfl⟩:=stage_onto U e v
  rw [←stage_add,hf,hf,hf,←map_add]
  congr 1
  ring

def probe (e:ℕ) (r s:O) : Vect α β e→+ZMod (2^e):=(probe_exists U e r s).choose

theorem probe_stage (e:ℕ) (r s a b:O) :
    probe U e r s (stage U e a b)=digits e (r*a+s*b):=(probe_exists U e r s).choose_spec a b

theorem probe_ker (e:ℕ) (x:Vect α β e)
    (h₁:probe U e 1 0 x=0) (h₂:probe U e 0 1 x=0) : x=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  simp only [probe_stage,one_mul,zero_mul,zero_add,add_zero] at h₁ h₂
  rw [←stage_zero U e,stage_iff]
  exact ⟨h₁.trans (map_zero _).symm,h₂.trans (map_zero _).symm⟩

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.stage_mul
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.probe_stage
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.probe_ker
end


noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open DotsWeil.FixedOdd (shearM small_off)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

theorem shear_constant {t:Γ K} {d:O} (ht:rho U t=shearM d)
    (e:ℕ) (x:Vect α β e) :
    probe U e 0 1 (vectors α β e t x-x)=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  rw [map_sub,stage_act,ht,probe_stage,probe_stage]
  simp [shearM]

theorem shear_section {t:Γ K} {d:O} (ht:rho U t=shearM d)
    {c:ℕ} (hd:digits c d≠0) (e:ℕ) :
    ∃J:Vect α β e→+Vect α β e,∀x,probe U e 0 1 x=0 →
      vectors α β e t (J x)-J x=(2:ℕ)^c • x:=by
  obtain ⟨u,hu⟩:=small_off hd
  obtain ⟨J,hJ⟩:=stage_endo U e !![0,0;u,0]
  refine ⟨J,fun x hx=>?_⟩
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  simp only [probe_stage,zero_mul,one_mul,zero_add] at hx
  have he:stage U e a b=stage U e a 0:=
    (stage_iff U e).mpr ⟨rfl,hx.trans (map_zero (digits e)).symm⟩
  rw [he,hJ,stage_act,ht,sub_eq_iff_eq_add,←stage_mul,←stage_add,
    Nat.cast_pow,Nat.cast_ofNat,hu]
  simp [shearM,mul_assoc]

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.shear_constant
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.shear_section
end


noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open DotsCurve G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open AstraSelmer (Γ Ω ι)
open DotsCurve.Tower OddBound DotsCurve.Center.Receiver.CM.Dyadic DotsCurve.Inert DotsCurve.TateImage
open G5.AstraOnePlace Filter MulAction
open DotsWeil.FixedOdd (Chosen skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise
variable {p e:ℕ} [hp:Fact p.Prime] {α β:ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]

structure Reader (R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect α β e))
    (f t:Γ ℚ_[p]) (c:ℕ) (A:B) where
  read:Vect α β e→+ZMod (2^e)
  vanish:∀v,R f v-p • v∈skewImage R t → ∀x, read (v (A*x))=0
  price:∀v,R f v-p • v∈skewImage R t → (∀x,read (v x)=0) →
    (2:ℕ)^c • v∈skewImage R t

variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect α β e)}
open scoped Pointwise
include hQ hC in
theorem nodal_reader (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ho:p≠2) (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    (hp':∀n,G5.CTSk.act (stable α β) t (U.P.point n)=U.P.point n) {c:ℕ}
    (hc':G5.CTSk.act (stable α β) t (U.Q.point c)≠U.Q.point c)
    {s a:ℤ} (htop:G5.CTSk.act (stable α β) f (U.P.point 2)=s • U.P.point 2)
    (ha:a=1 ∨ a= -1) (he:(s:ZMod (2^2))=(p:ZMod (2^2))*a)
    (w:B) (hF:∀v y,R f v y=vectors _ _ e f (v (w*y)))
    (hi:∀v y,R t v y=vectors _ _ e t (v y)) :
    Nonempty (Reader R f t (c+c) ((p:B)-(a:B)*w)):=by
  have hchar:=positive_action U hα hm hl ho hs hf ht hp' hc' htop ha he e
  have hT:=positive_column U t (both_det U hα hm hl ho hf ht).2 hp'
  have hd:=measured_off U hT hc'
  obtain ⟨J,hJ⟩:=shear_section U hT hd e
  refine ⟨⟨(2:ℕ)^c • probe U e 0 1,?_,?_⟩⟩
  · intro v hv x
    have hx:=multiplicative_factor hF hi hchar hv
    obtain ⟨y,hy⟩:=(skewImage_mem R t).mp hx
    have hz:=DFunLike.congr_fun hy x
    rw [AddMonoidHom.sub_apply,hi,AddMonoidHom.nsmul_apply,pre_apply] at hz
    rw [AddMonoidHom.nsmul_apply,←map_nsmul,←hz]
    exact shear_constant U hT e _
  intro v _ hv
  refine (skewImage_mem R t).mpr ⟨J.comp ((2:ℕ)^c • v),?_⟩
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.sub_apply,hi,AddMonoidHom.comp_apply,AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply,pow_add,mul_smul]
  apply hJ
  rw [map_nsmul]
  exact hv x

include hQ hC in
theorem zero_reader (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ho:p≠2) (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    (hp':∀n,G5.CTSk.act (stable α β) t (U.P.point n)= -U.P.point n) (c:ℕ) (d:B)
    (hi:∀v y,R t v y=vectors _ _ e t (v y)) :
    Nonempty (Reader R f t (c+2) d):=by
  have hchar:=factor_negative U t (both_det U hα hm hl ho hf ht).2 hp' e
  refine ⟨⟨0,fun _ _ _=>rfl,fun v _ _=>?_⟩⟩
  rw [pow_add,mul_smul]
  exact (skewImage R t).nsmul_mem (additive_factor (x:=v) hi hchar) _

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.nodal_reader
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.zero_reader
end
