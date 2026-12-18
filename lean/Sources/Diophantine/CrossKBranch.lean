import DotsCrossKJacobi
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Derivative

/-! A genuine two-parameter Jacobi germ and specialization map at odd primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Jacobi
open PowerSeries
open scoped Classical

variable {R:Type} [CommRing R] [IsDomain R] {l m:R}

structure Germ (l m:R) where
  u : R⟦X⟧
  v : R⟦X⟧
  base : constantCoeff u=0
  sign : constantCoeff v=1
  good : v^2=quartic (C l) (C m) u

namespace Germ

theorem branch (g:Germ l m) (h:g.u=0) : g.v=1 := by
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
theorem through (l m:R) (h:IsUnit (2:R)) {u:R⟦X⟧} (hu:constantCoeff u=0) :
    ∃g:Germ l m, g.u=u := by
  obtain ⟨b,hb⟩:=(isUnit_iff_exists_inv.mp h)
  let t:=(1-quartic (C l) (C m) u) * (C b)^2
  have ht:constantCoeff t=0:=by simp [t,quartic,hu]
  obtain ⟨v,hv,hs⟩:=sqrt_of_four ht
  have h4:4*(C b)^2=(1:R⟦X⟧):=by
    have h₂:2*C b=(1:R⟦X⟧):=by simpa only [map_mul,map_ofNat,map_one] using congrArg (C : R →+* R⟦X⟧) hb
    linear_combination (2*C b+1)*h₂
  have he:v^2=quartic (C l) (C m) u:=by
    unfold t at hs
    linear_combination hs - (1-quartic (C l) (C m) u)*h4
  exact ⟨⟨u,v,hu,hv,he⟩,rfl⟩

def zero (l m:R) : Germ l m := ⟨0,1,by simp,by simp,by simp [quartic]⟩

def opp (g:Germ l m) : Germ l m :=
  ⟨-g.u,g.v,by simp [g.base],g.sign,by simpa [quartic] using g.good⟩

def δ (g h:Germ l m) : R⟦X⟧ := 1-C l*C m*g.u^2*h.u^2

omit [IsDomain R] in
theorem δ_base (g h:Germ l m) : constantCoeff (δ g h)=1:=by simp [δ,g.base]
omit [IsDomain R] in
theorem δ_unit (g h:Germ l m) : IsUnit (δ g h):=
  isUnit_iff_constantCoeff.mpr (by rw [δ_base];exact isUnit_one)

def invδ (g h:Germ l m) := invOfUnit (δ g h) 1
omit [IsDomain R] in
theorem δ_inv (g h:Germ l m) : δ g h * invδ g h=1 :=
  mul_invOfUnit _ _ (δ_base g h)

def first (g h:Germ l m) := (g.u*h.v+h.u*g.v)*invδ g h
def second (g h:Germ l m) :=
  (g.v*h.v-(C l+C m)*g.u*h.u+C l*C m*g.u*h.u*(g.u^2+h.u^2))*invδ g h+
    C l*C m*g.u*h.u*first g h^2

lemma addition (g h:Germ l m) : Join (C l) (C m) g.u g.v h.u h.v (first g h) (second g h) := by
  refine ⟨(δ_unit g h).ne_zero,?_,?_⟩
  · unfold first
    rw [mul_left_comm,show (1-C l*C m*g.u^2*h.u^2)*invδ g h=1 from δ_inv g h,mul_one]
  unfold second
  rw [add_sub_cancel_right,mul_left_comm,
    show (1-C l*C m*g.u^2*h.u^2)*invδ g h=1 from δ_inv g h,mul_one]

def plus (g h:Germ l m) : Germ l m where
  u:=first g h
  v:=second g h
  base:=by simp [first,g.base,h.base]
  sign:=by
    have hi:constantCoeff (invδ g h)=1:=by
      simpa only [map_mul,δ_base,one_mul,map_one] using congrArg constantCoeff (δ_inv g h)
    simp [second,g.sign,h.sign,g.base,h.base,hi]
  good:=(addition g h).valid g.good h.good g.branch h.branch

lemma joined (g h:Germ l m) : Join (C l) (C m) g.u g.v h.u h.v (g.plus h).u (g.plus h).v :=
  addition g h

def times (g:Germ l m) : ℕ→Germ l m
  | 0 => zero l m
  | n+1 => (g.times n).plus g

def mult (g:Germ l m) : ℤ→Germ l m
  | .ofNat n=>g.times n
  | .negSucc n=>(g.times (n+1)).opp

def shift (g:Germ l m) (p:ℕ) (hp:p≠0) : Germ l m where
  u:=expand p hp g.u
  v:=expand p hp g.v
  base:=by rw [constantCoeff_expand,g.base]
  sign:=by rw [constantCoeff_expand,g.sign]
  good:=by simpa only [map_pow,quartic,map_mul,map_sub,map_one,expand_C] using
    congrArg (expand p hp) g.good

def defect (g:Germ l m) (p:ℕ) (hp:p≠0) (a:ℤ) :=
  (((g.shift p hp).shift p hp).plus (g.times p)).plus ((g.shift p hp).mult a).opp

end Germ
end DotsLift.CrossPrime.Triad.Jacobi
end

noncomputable section
namespace DotsLift.CrossPrime.Triad.Jacobi.Germ
open PowerSeries WeierstrassCurve
open scoped Classical

variable {R S K:Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K]
    {l m:R} (ρ:R→+*S) (ι:S⟦X⟧→+*K) (hi:Function.Injective ι)
    {d e:K} (hd₀:ι (C (ρ l))=d) (he:ι (C (ρ m))=e) (hd:(E d e).Δ≠0)

def red (g:Germ l m) : Germ (ρ l) (ρ m) where
  u:=PowerSeries.map ρ g.u
  v:=PowerSeries.map ρ g.v
  base:=by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,g.base,map_zero]
  sign:=by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,g.sign,map_one]
  good:=by simpa only [quartic,map_pow,map_mul,map_sub,map_one,map_C] using
    congrArg (PowerSeries.map ρ) g.good

lemma red_join (g h:Germ l m) :
    Join (C (ρ l)) (C (ρ m)) (g.red ρ).u (g.red ρ).v (h.red ρ).u (h.red ρ).v
      ((g.plus h).red ρ).u ((g.plus h).red ρ).v := by
  refine ⟨(δ_unit (g.red ρ) (h.red ρ)).ne_zero,?_,?_⟩
  · simpa only [red,map_C,map_pow,map_mul,map_sub,map_one,map_add] using
      congrArg (PowerSeries.map ρ) (joined g h).fst
  simpa only [red,map_C,map_pow,map_mul,map_sub,map_one,map_add] using
      congrArg (PowerSeries.map ρ) (joined g h).snd

omit [IsDomain R] [IsDomain S] in
include hd₀ he in
lemma actual (g:Germ l m) : (ι (g.red ρ).v)^2=quartic d e (ι (g.red ρ).u) := by
  simpa only [quartic,map_pow,map_mul,map_sub,map_one,hd₀,he] using congrArg ι (g.red ρ).good

def readAt {l m:R} {d e:K} (hd₀:ι (C (ρ l))=d) (he:ι (C (ρ m))=e) (hd:(E d e).Δ≠0) (g:Germ l m) : Points d e :=
  point hd (ι (g.red ρ).u) (ι (g.red ρ).v) (actual ρ ι hd₀ he g)

include hi in
theorem read_zero (g:Germ l m) : readAt ρ ι hd₀ he hd g=0 ↔ PowerSeries.map ρ g.u=0 := by
  rw [readAt,point_zero,map_eq_zero_iff _ hi]
  rfl

include hi in
theorem read_plus (g h:Germ l m) : readAt ρ ι hd₀ he hd (g.plus h)=
    readAt ρ ι hd₀ he hd g+readAt ρ ι hd₀ he hd h := by
  have hJ:=red_join ρ g h
  symm
  refine point_join hd ?_ (actual ρ ι hd₀ he g) (actual ρ ι hd₀ he h) (actual ρ ι hd₀ he (g.plus h)) ?_ ?_
  · refine ⟨?_,?_,?_⟩
    · have ne:ι (1-C (ρ l)*C (ρ m)*(g.red ρ).u^2*(h.red ρ).u^2)≠0:=
        (map_ne_zero_iff _ hi).mpr hJ.denom
      simpa only [map_sub,map_one,map_mul,map_pow,hd₀,he] using ne
    · simpa only [map_pow,map_mul,map_add,map_sub,map_one,hd₀,he] using congrArg ι hJ.fst
    simpa only [map_pow,map_mul,map_add,map_sub,map_one,hd₀,he] using congrArg ι hJ.snd
  · intro hz
    rw [(g.red ρ).branch ((map_eq_zero_iff _ hi).mp hz),map_one]
  intro hz
  rw [(h.red ρ).branch ((map_eq_zero_iff _ hi).mp hz),map_one]

private lemma agree {u v a b:K} (h:a^2=quartic d e u) (h':b^2=quartic d e v)
    (hu:u=v) (ha:a=b) : point hd u a h=point hd v b h':=by subst v;subst b;rfl

theorem read_opp (g:Germ l m) : readAt ρ ι hd₀ he hd g.opp= - readAt ρ ι hd₀ he hd g := by
  have hu:ι (g.opp.red ρ).u = -ι (g.red ρ).u:=by simp [red,opp]
  have hv:ι (g.opp.red ρ).v = ι (g.red ρ).v:=rfl
  have hn : (ι (g.red ρ).v)^2=quartic d e (-ι (g.red ρ).u):=by
    rw [←hu,←hv]
    exact actual ρ ι hd₀ he _
  unfold readAt
  exact (agree hd (actual ρ ι hd₀ he g.opp) hn hu hv).trans (point_neg hd (actual ρ ι hd₀ he g) hn)

include hi in
theorem read_times (g:Germ l m) (n:ℕ) : readAt ρ ι hd₀ he hd (g.times n)=n • readAt ρ ι hd₀ he hd g := by
  induction n with
  | zero =>
    rw [zero_smul,read_zero ρ ι hi]
    exact map_zero _
  | succ n ih =>
    rw [times,read_plus ρ ι hi,ih,succ_nsmul]

include hi in
theorem read_mult (g:Germ l m) (n:ℤ) : readAt ρ ι hd₀ he hd (g.mult n)=n • readAt ρ ι hd₀ he hd g := by
  cases n with
  | ofNat n=>simpa only [mult,Int.ofNat_eq_natCast,natCast_zsmul] using read_times ρ ι hi hd₀ he hd g n
  | negSucc n=>rw [mult,read_opp,read_times ρ ι hi,negSucc_zsmul]


#print axioms through
#print axioms joined
#print axioms read_plus
#print axioms read_mult
end DotsLift.CrossPrime.Triad.Jacobi.Germ
end
