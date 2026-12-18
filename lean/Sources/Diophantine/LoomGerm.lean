import DotsLoomJacobi
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# A Jacobi germ, arbitrary parameter, and the actual counted Frobenius relation

All operations below are on full power series. Germ addition is an
explicit recursive formula; we do not need an axiom or an instance for
an abstract formal group. The true Legendre group detects the origin.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsCurve.Loom.Jacobi
open PowerSeries
open scoped Classical

variable {R:Type} [CommRing R] [IsDomain R] {m:R}

structure Germ (m:R) where
  u : R⟦X⟧
  v : R⟦X⟧
  base : constantCoeff u=0
  sign : constantCoeff v=1
  good : v^2=quartic (C m) u

namespace Germ

theorem branch (g:Germ m) (h:g.u=0) : g.v=1 := by
  have hs:g.v^2=(1:R⟦X⟧)^2:=by simpa [quartic,h] using g.good
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hr|hr
  · exact hr
  have hx:(-1:R)=1:=by simpa only [hr,map_neg,map_one] using g.sign
  rw [hr]
  exact (by simpa using congrArg (C : R →+* R⟦X⟧) hx)

omit [IsDomain R] in
lemma sqrt_of_four {v:R⟦X⟧} (hv:constantCoeff v=0) :
    ∃w:R⟦X⟧,constantCoeff w=1 ∧ w^2=1-4*v := by
  let a:=PowerSeries.map (Nat.castRingHom R) catalanSeries
  have ha:a^2*X+1=a:=by
    simpa only [a,map_add,map_mul,map_one,map_pow,map_X] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  let σ : R⟦X⟧→ₐ[R]R⟦X⟧:=substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' hv)
  have hσ:σ X=v:=substAlgHom_X _
  have hb:(σ a)^2*v+1=σ a:=by
    simpa only [map_add,map_mul,map_pow,map_one,hσ] using congrArg σ ha
  refine ⟨1-2*v*σ a,by simp [hv],?_⟩
  linear_combination 4*v*hb

omit [IsDomain R] in
/-- Every parameter through zero gives a true local germ when 2 is a unit. -/
theorem through (m:R) (h:IsUnit (2:R)) {u:R⟦X⟧} (hu:constantCoeff u=0) :
    ∃g:Germ m, g.u=u := by
  obtain ⟨b,hb⟩:=(isUnit_iff_exists_inv.mp h)
  let t:=(1-quartic (C m) u) * (C b)^2
  have ht:constantCoeff t=0:=by simp [t,quartic,hu]
  obtain ⟨v,hv,hs⟩:=sqrt_of_four ht
  have h4:4*(C b)^2=(1:R⟦X⟧):=by
    have h₂:2*C b=(1:R⟦X⟧):=by simpa only [map_mul,map_ofNat,map_one] using congrArg (C : R →+* R⟦X⟧) hb
    linear_combination (2*C b+1)*h₂
  have he:v^2=quartic (C m) u:=by
    unfold t at hs
    linear_combination hs - (1-quartic (C m) u)*h4
  exact ⟨⟨u,v,hu,hv,he⟩,rfl⟩

def zero (m:R) : Germ m := ⟨0,1,by simp,by simp,by simp [quartic]⟩

def opp (g:Germ m) : Germ m :=
  ⟨-g.u,g.v,by simp [g.base],g.sign,by simpa [quartic] using g.good⟩

def δ (g h:Germ m) : R⟦X⟧ := 1-C m*g.u^2*h.u^2

omit [IsDomain R] in
theorem δ_base (g h:Germ m) : constantCoeff (δ g h)=1:=by simp [δ,g.base]
omit [IsDomain R] in
theorem δ_unit (g h:Germ m) : IsUnit (δ g h):=
  isUnit_iff_constantCoeff.mpr (by rw [δ_base];exact isUnit_one)

def invδ (g h:Germ m) := invOfUnit (δ g h) 1
omit [IsDomain R] in
theorem δ_inv (g h:Germ m) : δ g h * invδ g h=1 :=
  mul_invOfUnit _ _ (δ_base g h)

def first (g h:Germ m) := (g.u*h.v+h.u*g.v)*invδ g h
def second (g h:Germ m) :=
  (g.v*h.v-(1+C m)*g.u*h.u+C m*g.u*h.u*(g.u^2+h.u^2))*invδ g h+
    C m*g.u*h.u*first g h^2

lemma addition (g h:Germ m) : Join (C m) g.u g.v h.u h.v (first g h) (second g h) := by
  refine ⟨(δ_unit g h).ne_zero,?_,?_⟩
  · unfold first
    rw [mul_left_comm,show (1-C m*g.u^2*h.u^2)*invδ g h=1 from δ_inv g h,mul_one]
  unfold second
  rw [add_sub_cancel_right,mul_left_comm,
    show (1-C m*g.u^2*h.u^2)*invδ g h=1 from δ_inv g h,mul_one]

def plus (g h:Germ m) : Germ m where
  u:=first g h
  v:=second g h
  base:=by simp [first,g.base,h.base]
  sign:=by
    have hi:constantCoeff (invδ g h)=1:=by
      simpa only [map_mul,δ_base,one_mul,map_one] using congrArg constantCoeff (δ_inv g h)
    simp [second,g.sign,h.sign,g.base,h.base,hi]
  good:=(addition g h).valid g.good h.good g.branch h.branch

lemma joined (g h:Germ m) : Join (C m) g.u g.v h.u h.v (g.plus h).u (g.plus h).v :=
  addition g h

def times (g:Germ m) : ℕ→Germ m
  | 0 => zero m
  | n+1 => (g.times n).plus g

def mult (g:Germ m) : ℤ→Germ m
  | .ofNat n=>g.times n
  | .negSucc n=>(g.times (n+1)).opp

def shift (g:Germ m) (p:ℕ) (hp:p≠0) : Germ m where
  u:=expand p hp g.u
  v:=expand p hp g.v
  base:=by rw [constantCoeff_expand,g.base]
  sign:=by rw [constantCoeff_expand,g.sign]
  good:=by simpa only [map_pow,quartic,map_mul,map_sub,map_one,expand_C] using
    congrArg (expand p hp) g.good

def defect (g:Germ m) (p:ℕ) (hp:p≠0) (a:ℤ) :=
  (((g.shift p hp).shift p hp).plus (g.times p)).plus ((g.shift p hp).mult a).opp

end Germ
end DotsCurve.Loom.Jacobi
end

noncomputable section
namespace DotsCurve.Loom.Jacobi.Germ
open PowerSeries WeierstrassCurve Inert FrobProof TateImage
open scoped Classical

variable {R S K:Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K]
    {m:R} (ρ:R→+*S) (ι:S⟦X⟧→+*K) (hi:Function.Injective ι)
    {e:K} (he:ι (C (ρ m))=e) (hd:(E e).Δ≠0)

def red (g:Germ m) : Germ (ρ m) where
  u:=PowerSeries.map ρ g.u
  v:=PowerSeries.map ρ g.v
  base:=by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,g.base,map_zero]
  sign:=by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,g.sign,map_one]
  good:=by simpa only [quartic,map_pow,map_mul,map_sub,map_one,map_C] using
    congrArg (PowerSeries.map ρ) g.good

lemma red_join (g h:Germ m) :
    Join (C (ρ m)) (g.red ρ).u (g.red ρ).v (h.red ρ).u (h.red ρ).v
      ((g.plus h).red ρ).u ((g.plus h).red ρ).v := by
  refine ⟨(δ_unit (g.red ρ) (h.red ρ)).ne_zero,?_,?_⟩
  · simpa only [red,map_C,map_pow,map_mul,map_sub,map_one,map_add] using
      congrArg (PowerSeries.map ρ) (joined g h).fst
  simpa only [red,map_C,map_pow,map_mul,map_sub,map_one,map_add] using
      congrArg (PowerSeries.map ρ) (joined g h).snd

omit [IsDomain R] [IsDomain S] in
include he in
lemma actual (g:Germ m) : (ι (g.red ρ).v)^2=quartic e (ι (g.red ρ).u) := by
  simpa only [quartic,map_pow,map_mul,map_sub,map_one,he] using congrArg ι (g.red ρ).good

def readAt {m:R} {e:K} (he:ι (C (ρ m))=e) (hd:(E e).Δ≠0) (g:Germ m) : Points e :=
  point hd (ι (g.red ρ).u) (ι (g.red ρ).v) (actual ρ ι he g)

include hi in
theorem read_zero (g:Germ m) : readAt ρ ι he hd g=0 ↔ PowerSeries.map ρ g.u=0 := by
  rw [readAt,point_zero,map_eq_zero_iff _ hi]
  rfl

include hi in
theorem read_plus (g h:Germ m) : readAt ρ ι he hd (g.plus h)=
    readAt ρ ι he hd g+readAt ρ ι he hd h := by
  have hJ:=red_join ρ g h
  symm
  refine point_join hd ?_ (actual ρ ι he g) (actual ρ ι he h) (actual ρ ι he (g.plus h)) ?_ ?_
  · refine ⟨?_,?_,?_⟩
    · have ne:ι (1-C (ρ m)*(g.red ρ).u^2*(h.red ρ).u^2)≠0:=
        (map_ne_zero_iff _ hi).mpr hJ.denom
      simpa only [map_sub,map_one,map_mul,map_pow,he] using ne
    · simpa only [map_pow,map_mul,map_add,map_sub,map_one,he] using congrArg ι hJ.fst
    simpa only [map_pow,map_mul,map_add,map_sub,map_one,he] using congrArg ι hJ.snd
  · intro hz
    rw [(g.red ρ).branch ((map_eq_zero_iff _ hi).mp hz),map_one]
  intro hz
  rw [(h.red ρ).branch ((map_eq_zero_iff _ hi).mp hz),map_one]

private lemma agree {u v a b:K} (h:a^2=quartic e u) (h':b^2=quartic e v)
    (hu:u=v) (ha:a=b) : point hd u a h=point hd v b h':=by subst v;subst b;rfl

theorem read_opp (g:Germ m) : readAt ρ ι he hd g.opp= - readAt ρ ι he hd g := by
  have hu:ι (g.opp.red ρ).u = -ι (g.red ρ).u:=by simp [red,opp]
  have hv:ι (g.opp.red ρ).v = ι (g.red ρ).v:=rfl
  have hn : (ι (g.red ρ).v)^2=quartic e (-ι (g.red ρ).u):=by
    rw [←hu,←hv]
    exact actual ρ ι he _
  unfold readAt
  exact (agree hd (actual ρ ι he g.opp) hn hu hv).trans (point_neg hd (actual ρ ι he g) hn)

include hi in
theorem read_times (g:Germ m) (n:ℕ) : readAt ρ ι he hd (g.times n)=n • readAt ρ ι he hd g := by
  induction n with
  | zero =>
    rw [zero_smul,read_zero ρ ι hi]
    exact map_zero _
  | succ n ih =>
    rw [times,read_plus ρ ι hi,ih,succ_nsmul]

include hi in
theorem read_mult (g:Germ m) (n:ℤ) : readAt ρ ι he hd (g.mult n)=n • readAt ρ ι he hd g := by
  cases n with
  | ofNat n=>simpa only [mult,Int.ofNat_eq_natCast,natCast_zsmul] using read_times ρ ι hi he hd g n
  | negSucc n=>rw [mult,read_opp,read_times ρ ι hi,negSucc_zsmul]

section
variable {p:ℕ} [fp:Fact p.Prime] [CharP K p]
    (π:R→+*ZMod p) (j:(ZMod p)⟦X⟧→+*K) (hj:Function.Injective j)
    {A:ℚ} (hm:j (C (π m))=subfield K (muBar A p))
    (hΔ:(E (subfield K (muBar A p))).Δ≠0)

omit [IsDomain R] [CharP K p] in
theorem raise (f:R⟦X⟧) :
    j (PowerSeries.map π (expand p fp.out.ne_zero f))=(j (PowerSeries.map π f))^p := by
  have hf:frobenius (ZMod p) p=RingHom.id _:=Subsingleton.elim _ _
  rw [←map_pow,←PowerSeries.map_frobenius_expand p fp.out.ne_zero,map_expand,hf]
  rfl

theorem read_frob (g:Germ m) :
    readAt π j hm hΔ (g.shift p fp.out.ne_zero)=
      frob K (muBar A p) (readAt π j hm hΔ g) := by
  have eu:j ((g.shift p fp.out.ne_zero).red π).u=(j (g.red π).u)^p:=raise π j g.u
  have ev:j ((g.shift p fp.out.ne_zero).red π).v=(j (g.red π).v)^p:=raise π j g.v
  unfold readAt
  by_cases ht:j (g.red π).u=0
  · rw [(point_zero _ _).mpr ht,map_zero,point_zero,eu,ht,zero_pow fp.out.ne_zero]
  have ht':j ((g.shift p fp.out.ne_zero).red π).u≠0:=by rw [eu];exact pow_ne_zero p ht
  rw [point,dite_eq_right ht',point,dite_eq_right ht]
  apply (Affine.Point.some.injEq ..).mpr
  change _=(1/(j (g.red π).u)^2)^p ∧ _=(j (g.red π).v/(j (g.red π).u)^3)^p
  rw [eu,ev,div_pow,div_pow,one_pow,pow_right_comm _ 2 p,pow_right_comm _ 3 p]
  exact ⟨rfl,rfl⟩

include hj hm hΔ in
theorem counted_zero (hp:2<p) (g:Germ m) :
    PowerSeries.map π (g.defect p fp.out.ne_zero (pointTrace A p)).u = 0 := by
  rw [←read_zero π j hj hm hΔ]
  unfold defect
  rw [read_plus π j hj,read_plus π j hj,read_opp,read_mult π j hj,read_times π j hj,
    read_frob,read_frob,FrobProof.counted A hp hΔ,add_neg_cancel]


theorem actual_zero (hp:2<p) (hμ:π m=muBar A p) (hgood:(E (muBar A p)).Δ≠0)
    (g:Germ m) :
    PowerSeries.map π (g.defect p fp.out.ne_zero (pointTrace A p)).u=0:=by
  let L:=FractionRing (PowerSeries (ZMod p))
  let i:=algebraMap (PowerSeries (ZMod p)) L
  let _ : CharP L p:=CharP.of_ringHom_of_ne_zero (i.comp C) p fp.out.ne_zero
  have hj:Function.Injective i:=IsFractionRing.injective _ _
  have he:i (C (π m))=subfield L (muBar A p):=by
    rw [hμ]
    exact DFunLike.congr_fun (Subsingleton.elim (i.comp C) (subfield L (ℓ:=p))) _
  have hd:(E (subfield L (muBar A p))).Δ≠0:=by
    have hy:subfield L ((E (muBar A p)).Δ)≠0:=
      (map_ne_zero_iff _ (subfield L (ℓ:=p)).injective).mpr hgood
    simpa only [discriminant,map_mul,map_sub,map_pow,map_one,map_ofNat] using hy
  exact counted_zero π i hj he hd hp g

end
#print axioms through
#print axioms joined
#print axioms read_plus
#print axioms read_mult
#print axioms read_frob
#print axioms counted_zero
#print axioms actual_zero
end DotsCurve.Loom.Jacobi.Germ
end