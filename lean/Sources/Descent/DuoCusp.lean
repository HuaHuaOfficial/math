import ReceiverNormQ
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Clearing a meromorphic q-expansion by a genuine convergent one.
The denominator never has to be evaluated on the formal side. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

def Over (f:ℍ→ℂ) (a:CP) : Prop:=
  ∃(g:ℍ→ℂ) (b:CP),b≠0 ∧ QAt g b ∧ QAt (f*g) (a*b)

def x (z:ℍ):ℂ:=𝕢 1 z
def shift (i:ZMod r) (z:ℍ):ℍ:=tile r (some i) (tile r none z)
def ξ (r:ℕ):ℂ:=Complex.exp (2 * Real.pi * Complex.I / r)
def stretch (r:ℕ) [Fact r.Prime]:IP→+*IP:=
  (PowerSeries.expand r (Fact.out:r.Prime).ne_zero).toRingHom

theorem primitive : IsPrimitiveRoot (ξ r) r:=Complex.isPrimitiveRoot_exp _ hr.out.ne_zero

theorem x_ne (z:ℍ):x z≠0:=Complex.exp_ne_zero _

theorem x_south (z:ℍ):x (tile r none z)=x z^r:=by
  unfold x Periodic.qParam
  rw [south,←Complex.exp_nat_mul]
  congr 1
  ring

theorem x_shift (i:ZMod r) (z:ℍ) : x (shift i z)=ξ r^i.val*x z:=by
  unfold x Periodic.qParam ξ shift
  rw [north,south,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one]
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.out.ne_zero]
  ring

variable {f g:ℍ→ℂ} {a b:CP}

theorem shifted (hf:QAt f a) (i:ZMod r) :
    QAt (f ∘ shift i) (PowerSeries.rescale (ξ r^i.val) a):=by
  intro z
  refine (hf (shift i z)).congr_fun fun n=>?_
  rw [PowerSeries.coeff_rescale]
  change (ξ r^i.val)^n * a.coeff n * x z^n=a.coeff n * x (shift i z)^n
  rw [x_shift,mul_pow]
  ring

namespace Over

theorem of (he:QAt f a) : Over f a:=by
  refine ⟨1,1,one_ne_zero,?_,by simpa only [mul_one] using he⟩
  have h:=QAt.const 1
  rw [map_one] at h
  exact h

theorem const (c:ℂ) : Over (fun _=>c) (PowerSeries.C c):=of (QAt.const _)

theorem zero : Over 0 0:=by
  have h:=const 0
  rw [map_zero] at h
  exact h

theorem one : Over 1 1:=by
  have h:=const 1
  rw [map_one] at h
  exact h

theorem power_x : Over x PowerSeries.X:=by
  apply of
  intro z
  refine (hasSum_ite_eq (1:ℕ) (𝕢 1 z)).congr_fun fun n=>?_
  rw [PowerSeries.coeff_X]
  split <;> simp_all

theorem add (hf:Over f a) (hg:Over g b):Over (f+g) (a+b):=by
  obtain ⟨u,p,hp,hu,h⟩:=hf
  obtain ⟨v,q,hq,hv,k⟩:=hg
  refine ⟨u*v,p*q,mul_ne_zero hp hq,hu.mul hv,?_⟩
  rw [show (f+g)*(u*v)=f*u*v+g*v*u by ring,show (a+b)*(p*q)=a*p*q+b*q*p by ring]
  exact (h.mul hv).add (k.mul hu)

theorem mul (hf:Over f a) (hg:Over g b):Over (f*g) (a*b):=by
  obtain ⟨u,p,hp,hu,h⟩:=hf
  obtain ⟨v,q,hq,hv,k⟩:=hg
  refine ⟨u*v,p*q,mul_ne_zero hp hq,hu.mul hv,?_⟩
  rw [mul_mul_mul_comm,mul_mul_mul_comm a b p q]
  exact h.mul k

theorem sub (hf:Over f a) (hg:Over g b):Over (f-g) (a-b):=by
  have h:=hf.add ((const (-1)).mul hg)
  rw [show (fun _:ℍ=>(-1:ℂ))=(-1:ℍ→ℂ) from rfl,neg_one_mul,map_neg,map_one,neg_one_mul] at h
  simpa only [sub_eq_add_neg] using h

theorem pow (hf:Over f a) (n:ℕ):Over (f^n) (a^n):=by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι:Type} (s:Finset ι) (u:ι→ℍ→ℂ) (v:ι→CP)
    (h:∀i,Over (u i) (v i)) : Over (∑i∈s,u i) (∑i∈s,v i):=by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).add ih

theorem product {ι:Type} (s:Finset ι) (u:ι→ℍ→ℂ) (v:ι→CP)
    (h:∀i,Over (u i) (v i)) : Over (∏i∈s,u i) (∏i∈s,v i):=by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih => simp only [prod_insert hi];exact (h i).mul ih

theorem unique (hf:Over f a) (hg:Over f b) : a=b:=by
  obtain ⟨u,p,hp,_,h⟩:Over (f-f) (a-b):=hf.sub hg
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.zero_of_eventually
    (Eventually.of_forall fun z=>by rw [sub_self,zero_mul];rfl))).resolve_right hp)

theorem south (hf:Over f a) :
    Over (f ∘ tile r none) (PowerSeries.expand r hr.out.ne_zero a):=by
  obtain ⟨u,p,hp,hu,h⟩:=hf
  have hh:PowerSeries.expand r hr.out.ne_zero p≠0:=by
    intro h0
    apply hp
    ext n
    have he:=congrArg (PowerSeries.coeff (r*n)) h0
    rw [PowerSeries.coeff_expand_mul,map_zero] at he
    rw [map_zero]
    exact he
  refine ⟨u ∘ tile r none,_,hh,hu.expand,?_⟩
  rw [←map_mul]
  exact h.expand

theorem spin (hf:Over f a) (i:ZMod r):
    Over (f ∘ shift i) (PowerSeries.rescale (ξ r^i.val) a):=by
  obtain ⟨u,p,hp,hu,h⟩:=hf
  have hh:PowerSeries.rescale (ξ r^i.val) p≠0:=by
    intro h0
    apply hp
    ext n
    have he:=congrArg (PowerSeries.coeff n) h0
    rw [PowerSeries.coeff_rescale,map_zero] at he
    rw [map_zero]
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _)))
  refine ⟨u ∘ shift i,_,hh,shifted hu i,?_⟩
  rw [←map_mul]
  exact shifted h i

theorem raise {c:IP} (hf:Over f (cx c)) :
    Over (f ∘ tile r none) (cx (stretch r c)):=by
  rw [show cx (stretch r c)=PowerSeries.expand r hr.out.ne_zero (cx c) by
    exact PowerSeries.map_expand _ _ _ _]
  exact hf.south

end Over

def dSeries:IP:=PowerSeries.mk fun i=>delta.coeff (i+1)
def eSeries:IP:=PowerSeries.invOfUnit dSeries 1
def jSeries:IP:=four^3*eSeries

theorem qDelta : QAt Δ (cx delta):=by
  rw [delta_q]
  exact QAt.full (CuspForm.discriminant:ModularForm 𝒮ℒ 12)

theorem delta_eq : dSeries * PowerSeries.X=delta:=by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_mul_X]
    have h:(cx delta).coeff 0=0:=by
      rw [delta_q]
      change (qExpansion 1 Δ).coeff 0=0
      exact PowerSeries.coeff_of_lt_order 0 (by rw [discriminant_qExpansion_order];simp)
    simp [cx] at h
    simpa using h.symm
  | succ n => rw [PowerSeries.coeff_succ_mul_X,dSeries,PowerSeries.coeff_mk]

theorem dSeries_one : PowerSeries.constantCoeff dSeries=1:=by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,dSeries,PowerSeries.coeff_mk]
  have h:(cx delta).coeff 1=1:=by
    rw [delta_q]
    exact discriminant_qExpansion_coeff_one
  simpa [cx] using h

theorem de : eSeries*dSeries=1:=PowerSeries.invOfUnit_mul _ _ dSeries_one

theorem eSeries_one : PowerSeries.constantCoeff eSeries=1:=by
  simpa [dSeries_one] using congrArg PowerSeries.constantCoeff de

theorem jSeries_one : PowerSeries.constantCoeff jSeries=1:=by
  simp [jSeries,four,sums,eSeries_one]

def J (z:ℍ):ℂ:=E₄ z^3/Δ z
def rawD (z:ℍ):ℂ:=Δ z/x z
def rawE (z:ℍ):ℂ:=x z/Δ z

theorem dOver : Over rawD (cx dSeries):=by
  have hx:QAt x PowerSeries.X:=by
    intro z
    refine (hasSum_ite_eq (1:ℕ) (𝕢 1 z)).congr_fun fun n=>?_
    rw [PowerSeries.coeff_X]
    split <;> simp_all
  refine ⟨x,PowerSeries.X,PowerSeries.X_ne_zero,hx,?_⟩
  rw [show rawD*x=Δ by funext z; simp only [Pi.mul_apply,rawD]; exact div_mul_cancel₀ (Δ z) (x_ne z),
    show cx dSeries*PowerSeries.X=cx delta by rw [←delta_eq,map_mul];simp [cx]]
  exact qDelta

theorem eOver : Over rawE (cx eSeries):=by
  have hx:QAt x PowerSeries.X:=by
    intro z
    refine (hasSum_ite_eq (1:ℕ) (𝕢 1 z)).congr_fun fun n=>?_
    rw [PowerSeries.coeff_X]
    split <;> simp_all
  have he:cx eSeries*cx delta=PowerSeries.X:=by
    rw [←map_mul,←delta_eq,←mul_assoc,de,one_mul]
    exact PowerSeries.map_X _
  refine ⟨Δ,cx delta,(fun h0=>PowerSeries.X_ne_zero (he.symm.trans (by rw [h0,mul_zero]))),qDelta,?_⟩
  rw [show rawE*Δ=x by funext z; simp only [Pi.mul_apply,rawE]; exact div_mul_cancel₀ (x z) (discriminant_ne_zero z),he]
  exact hx

theorem jOver : Over (x*J) (cx jSeries):=by
  have h:Over (E₄:ℍ→ℂ) (cx four):=by
    rw [four_q]
    exact Over.of (QAt.full E₄)
  rw [jSeries,map_mul,map_pow,show x*J=(E₄:ℍ→ℂ)^3*rawE by
    funext z; simp only [Pi.mul_apply,J,Pi.pow_apply,rawE];ring]
  exact (h.pow 3).mul eOver

#print axioms Over.unique
#print axioms Over.spin
#print axioms Over.raise
#print axioms dOver
#print axioms eOver
#print axioms jOver
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end
