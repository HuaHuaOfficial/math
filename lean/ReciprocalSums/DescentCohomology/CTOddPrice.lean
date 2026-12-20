import ReciprocalSums.Arithmetic.Coboundary
import ReciprocalSums.DescentCohomology.CTOddBound
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReciprocalSums.WeilPairing.Actual
import ReciprocalSums.LocalOperators.Generator
import ReciprocalSums.DescentCohomology.CTCornet

/-!
# The dual of the tame relation is the fixed submodule

Use the actual Weil character and the same tame motion on both
coordinates. There is no diagonalization or semisimplicity assertion.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.OddBound
open Finset
open scoped Classical
variable {G V k:Type} [Group G] [AddCommGroup V] [Field k]
variable (R:G→*AddMonoid.End V) (f t:G) (d:ℕ)

theorem mul_run (g h:G) (x:V) : R (g*h) x=R g (R h x) := by rw [map_mul];rfl

theorem onto (g:G) : Function.Surjective (R g) :=
  fun x=>⟨R g⁻¹ x,by rw [←mul_run,mul_inv_cancel,map_one];rfl⟩

theorem faithful_action (g:G) : Function.Injective (R g) := by
  intro x y h
  have hh:=congrArg (R g⁻¹) h
  rwa [←mul_run,←mul_run,inv_mul_cancel,map_one] at hh

theorem fixed_iter {x:V} (hx:R t x=x) (n:ℕ) : R (t^n) x=x := by
  induction n with
  | zero => rw [pow_zero,map_one];rfl
  | succ n ih => rw [pow_succ,mul_run,hx,ih]

theorem fixed_transport [Finite V] (hr:∀x:V,R f (R t x)=R (t^d) (R f x))
    {x:V} (hx:R (t^d) x=x) : R t x=x := by
  let L := {y:V // R (t^d) y=y}
  have land (y:L) : R t (R f⁻¹ y.val)=R f⁻¹ y.val := by
    apply faithful_action R f
    rw [hr,←mul_run R f f⁻¹,mul_inv_cancel,map_one]
    exact y.property
  let j:L→L:=fun y=>⟨_,fixed_iter R t (land y) d⟩
  have hi:Function.Injective j:=fun _ _ h=>Subtype.ext (faithful_action R f⁻¹ (congrArg Subtype.val h))
  obtain ⟨u,hu⟩:=(Finite.surjective_of_injective hi) (⟨x,hx⟩:L)
  have he:R f⁻¹ u.val=x:=congrArg Subtype.val hu
  exact (congrArg (R t) he.symm).trans ((land u).trans he)

def tube (x:V) := ∑j∈range d,R (t^j) x

def relation : V×V→+V where
  toFun p:=p.1+R f p.2-(tube R t d p.2 + R (t^d) p.1)
  map_zero':=by simp [tube]
  map_add' a b:=by
    simp only [tube,Prod.fst_add,Prod.snd_add,map_add,sum_add_distrib]
    abel

def pair_edge : V →+ V×V where
  toFun x:=(R f x-x,R t x-x)
  map_zero':=by simp
  map_add' x y:=by simp only [map_add,Prod.mk_add_mk];congr 1 <;> abel

theorem tube_step (x:V) : tube R t d (R t x-x)=R (t^d) x-x := by
  unfold tube
  simp only [map_sub,←mul_run,←pow_succ]
  rw [Finset.sum_range_sub (fun i=>R (t^i) x),pow_zero,map_one]
  rfl

theorem pair_inside (hr:∀x:V,R f (R t x)=R (t^d) (R f x)) (x:V) :
    relation R f t d (pair_edge R f t x)=0 := by
  change (R f x-x)+R f (R t x-x)-(tube R t d (R t x-x)+R (t^d) (R f x-x))=0
  rw [tube_step,map_sub,map_sub,hr]
  abel

variable (P:V→+(V→+Additive kˣ))

def sensor : V→+((relation R f t d).range→+Additive kˣ) where
  toFun x:=(P x).comp (relation R f t d).range.subtype
  map_zero':=by apply AddMonoidHom.ext; intro z;change P 0 z.val=0;rw [map_zero];rfl
  map_add' x y:=by
    apply AddMonoidHom.ext
    intro z
    change P (x+y) z.val=P x z.val+P y z.val
    rw [map_add];rfl

theorem sensor_fixes [Finite V] (hr:∀x:V,R f (R t x)=R (t^d) (R f x))
    (hi:Function.Injective P) (hf:∀x y,P (R f x) (R f y)=d • P x y)
    (ht:∀x y,P (R t x) (R t y)=P x y) :
    (sensor R f t d P).ker≤(pair_edge R f t).ker := by
  intro x hx
  have vanish (a b:V) : P x a+P x (R f b)=P x (tube R t d b)+P x (R (t^d) a) := by
    have hu : P x (relation R f t d (a,b))=0 :=
      DFunLike.congr_fun (show sensor R f t d P x=0 from hx) ⟨_,(a,b),rfl⟩
    change P x (a+R f b-(tube R t d b + R (t^d) a))=0 at hu
    rwa [map_sub,map_add,map_add,sub_eq_zero] at hu
  have ht' (i:ℕ) (u v:V) : P (R (t^i) u) (R (t^i) v)=P u v := by
    induction i with
    | zero => rw [pow_zero,map_one];rfl
    | succ i ih => rw [pow_succ',mul_run,mul_run,ht,ih]
  have inv:R t x=x := by
    apply fixed_transport R f t d hr
    apply hi
    apply AddMonoidHom.ext
    intro y
    obtain ⟨u,rfl⟩:=onto R (t^d) y
    rw [ht']
    simpa [tube] using (vanish u 0)
  have mov:R f x=x := by
    apply hi
    apply AddMonoidHom.ext
    intro y
    obtain ⟨u,rfl⟩:=onto R f y
    rw [hf]
    have hv:P x (R f u)=P x (tube R t d u):=by simpa using vanish 0 u
    have hh:∀i:ℕ,P x (R (t^i) u)=P x u:=by
      intro i
      simpa only [fixed_iter R t inv i] using ht' i x u
    rw [hv,tube,map_sum]
    simp only [hh,sum_const,card_range]
  change (R f x-x,R t x-x)=(0,0)
  rw [mov,inv,sub_self]

end ReciprocalSums.DescentCohomology.OddBound
end

/-!
# A finite source for the tame relation

A given continuous 2^e-torsion cochain and its coefficient action
factor through one finite group, the affine action on the same points.
Only this finite quotient is fed to the tame generator lemma.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open scoped Classical Topology
variable {G V k:Type} [Group G] [AddCommGroup V] [Field k]
variable {R:G→*AddMonoid.End V} {z:G→V} {e:ℕ}

def Law (R:G→*AddMonoid.End V) (z:G→V) : Prop :=
  ∀g h:G,z (g*h)=z g+R g (z h)

theorem Law.one (hz:Law R z) : z 1=0 := by
  have h:=hz 1 1
  rw [mul_one,map_one] at h
  change z 1=z 1+z 1 at h
  exact add_left_cancel (h.symm.trans (add_zero (z 1)).symm)

theorem Law.iterate (hz:Law R z) (g:G) (n:ℕ) :
    z (g^n)=tube R g n (z g) := by
  unfold tube
  induction n with
  | zero=>rw [pow_zero,hz.one,range_zero,sum_empty]
  | succ n ih=>rw [pow_succ,hz,ih,sum_range_succ]

def shift (hz:Law R z) (g:G) : Equiv.Perm V where
  toFun x:=z g+R g x
  invFun x:=z g⁻¹+R g⁻¹ x
  left_inv x:=by
    change z g⁻¹+R g⁻¹ (z g+R g x)=x
    rw [map_add,←add_assoc,←hz,←mul_run,inv_mul_cancel,hz.one,map_one,zero_add];rfl
  right_inv x:=by
    change z g+R g (z g⁻¹+R g⁻¹ x)=x
    rw [map_add,←add_assoc,←hz,←mul_run,mul_inv_cancel,hz.one,map_one,zero_add];rfl

def affine (hz:Law R z) : G→*Equiv.Perm V where
  toFun:=shift hz
  map_one':=by ext x;change z 1+R 1 x=x;rw [hz.one,zero_add,map_one];rfl
  map_mul' g h:=by
    ext x
    change z (g*h)+R (g*h) x=z g+R g (z h+R h x)
    rw [hz,mul_run,map_add,add_assoc]

theorem affine_cut (hz:Law R z) {g h:G}
    (he:(affine hz).rangeRestrict g=(affine hz).rangeRestrict h) :
    z g=z h ∧ R g=R h := by
  have hu (x:V):z g+R g x=z h+R h x:=
    DFunLike.congr_fun (show affine hz g=affine hz h from congrArg Subtype.val he) x
  have h₀:z g=z h:=by simpa using hu 0
  refine ⟨h₀,?_⟩
  apply AddMonoidHom.ext
  intro x
  have heq:=hu x
  rw [h₀] at heq
  exact add_left_cancel heq

theorem affine_near [TopologicalSpace G] [Finite V] (hz:Law R z) (hc:Loc z)
    (ht:∀x:V,Loc (fun g=>R g x)) : Loc (affine hz).rangeRestrict := by
  intro g
  filter_upwards [hc g,eventually_all.mpr (fun x:V=>ht x g)] with h hh he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change z h+R h x=z g+R g x
  rw [hh,he x]

theorem plain_pow (hr:∀g:G,∀x:V,(2:ℕ) • x=0→R g x=x) (g:G)
    {x:V} (h:(2:ℕ)^e • x=0) : R (g^(2^e:ℕ)) x=x := by
  induction e generalizing x with
  | zero=>rw [pow_zero,one_smul] at h;rw [h,map_zero]
  | succ e ih=>
    rw [pow_succ,mul_smul] at h
    let t:=g^(2^e:ℕ)
    have ha:(2:ℕ) • (R t x-x)=0:=by rw [smul_sub,←map_nsmul,ih h,sub_self]
    have he:=hr t _ ha
    rw [map_sub] at he
    rw [two_smul] at ha
    rw [pow_succ,pow_mul,sq,mul_run]
    change R t (R t x)=_
    rw [←sub_eq_zero,show R t (R t x)-x=(R t (R t x)-R t x)+(R t x-x) by abel,he,ha]

theorem affine_two (hz:Law R z) (hr:∀g:G,∀x:V,(2:ℕ) • x=0→R g x=x)
    (ha:∀x:V,(2:ℕ)^e • x=0) : IsPGroup 2 (affine hz).range := by
  rintro ⟨u,g,rfl⟩
  let t:=g^(2^e:ℕ)
  have rt (i:ℕ) (x:V):R (t^i) x=x:=fixed_iter R t (plain_pow hr g (ha x)) i
  have ht:z (t^(2^e:ℕ))=0:=by
    rw [hz.iterate,tube]
    simp only [rt,sum_const,card_range,ha]
  refine ⟨e+e,Subtype.ext ?_⟩
  change affine hz g ^ (2^(e+e):ℕ)=1
  rw [←map_pow,pow_add,pow_mul]
  apply Equiv.ext
  intro x
  change z (t^(2^e:ℕ))+R (t^(2^e:ℕ)) x=x
  rw [ht,zero_add,rt]

theorem fixed_pair {f t:G} (hx:∀g,∃i j:ℕ,R g=R (t^i*f^j)) (x:(pair_edge R f t).ker) :
    ∀g:G,R g x.val=x.val := by
  intro g
  have e:(R f x.val-x.val,R t x.val-x.val)=(0,0):=x.property
  have hf:R f x.val=x.val:=sub_eq_zero.mp (congrArg Prod.fst e)
  have ht:R t x.val=x.val:=sub_eq_zero.mp (congrArg Prod.snd e)
  obtain ⟨i,j,h⟩:=hx g
  rw [h,mul_run,fixed_iter R f hf,fixed_iter R t ht]

theorem Law.path {x:V} (hz:Law R z) {g:G} {n:ℕ} (hx:R g x-x=n • z g) (j:ℕ) :
    R (g^j) x-x=n • z (g^j) := by
  induction j with
  | zero => rw [pow_zero,hz.one,smul_zero,map_one];exact sub_self _
  | succ j ih =>
    rw [pow_succ,hz,mul_run,smul_add,←map_nsmul,←ih,←hx,map_sub]
    abel

theorem by_generators [Finite V] (hz:Law R z)
    (he:∀x:V,(2:ℕ)^e • x=0) {c:ℕ}
    (hc:Nat.card {x:V // ∀g:G,R g x=x}≤c)
    (f t:G) (d:ℕ)
    (hw:∀g:G,∃i j:ℕ,(affine hz).rangeRestrict g=
      (affine hz).rangeRestrict t^i*(affine hz).rangeRestrict f^j)
    (hb:(affine hz).rangeRestrict f*(affine hz).rangeRestrict t=
      (affine hz).rangeRestrict t^d*(affine hz).rangeRestrict f)
    (P:V→+(V→+Additive kˣ)) (hi:Function.Injective P)
    (hf:∀x y,P (R f x) (R f y)=d • P x y) (ht:∀x y,P (R t x) (R t y)=P x y) :
    ∃x:V,∀g:G,R g x-x=(2:ℕ)^(c^2) • z g := by
  rw [←map_mul,←map_pow,←map_mul] at hb
  obtain ⟨hm,hl⟩:=affine_cut hz hb
  have hw' (g:G):∃i j:ℕ,z g=z (t^i*f^j) ∧ R g=R (t^i*f^j):=by
    obtain ⟨i,j,h⟩:=hw g
    rw [←map_pow,←map_pow,←map_mul] at h
    exact ⟨i,j,affine_cut hz h⟩
  have hr (x:V):R f (R t x)=R (t^d) (R f x):=by rw [←mul_run,hl,mul_run]
  have inv:Nat.card (pair_edge R f t).ker≤c:=by
    have h0 (g:G):∃i j:ℕ,R g=R (t^i*f^j):=by
      obtain ⟨i,j,_,h⟩:=hw' g
      exact ⟨i,j,h⟩
    exact le_trans (Nat.card_le_card_of_injective
      (fun x:(pair_edge R f t).ker=>(⟨x.val,fixed_pair h0 x⟩:{x:V // ∀g:G,R g x=x}))
      (fun _ _ he=>Subtype.ext (congrArg (fun y:{x:V // ∀g:G,R g x=x}=>y.val) he))) hc
  have rel:relation R f t d (z f,z t)=0:=by
    change z f+R f (z t)-(tube R t d (z t)+R (t^d) (z f))=0
    rwa [sub_eq_zero,←hz.iterate,←hz,←hz]
  obtain ⟨x,hx⟩:=principal _ _ (pair_inside R f t d hr) _ (sensor_fixes R f t d P hr hi hf ht)
    he inv _ rel
  have h₁:R f x-x=(2:ℕ)^(c^2) • z f:=congrArg Prod.fst hx
  have h₂:R t x-x=(2:ℕ)^(c^2) • z t:=congrArg Prod.snd hx
  refine ⟨x,fun g=>?_⟩
  obtain ⟨i,j,hzg,hrg⟩:=hw' g
  rw [hrg,hzg,hz,mul_run,smul_add,←map_nsmul,←hz.path h₁,←hz.path h₂,map_sub]
  abel

end ReciprocalSums.DescentCohomology.OddBound
end

/-!
# The finite odd local price for the actual two-division points

The finite group is the image of the *joint* affine action of the
given cocycle and of the curve. Both local generators are those of
this very quotient. The Weil pairing supplies the adjoint bound;
there is no assumption of local duality or good reduction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer ReciprocalSums.WeilPairing Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} (hm:m≠0) (hl:m≠1) {e c:ℕ}

abbrev Vect (m:K) (e:ℕ) := Bank.Cap (Geom m) e

include hm hl in
theorem finite_vectors (e:ℕ) : Finite (Vect m e) := by
  have h₀:ι K m≠0:=fun h=>hm ((ι K).injective (h.trans (map_zero _).symm))
  have h₁:ι K m≠1:=fun h=>hl ((ι K).injective (h.trans (map_one _).symm))
  have hk:Nat.card (byTwo (Geom m)).ker=4:=by
    let f:(byTwo (Geom m)).ker ≃ {P:Geom m // P+P=0}:=
      {toFun:=fun x=>⟨x.val,(two_smul ℕ x.val).symm.trans x.property⟩
       invFun:=fun x=>⟨x.val,(two_smul ℕ x.val).trans x.property⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl}
    exact (Nat.card_congr f).trans (ReciprocalSums.Selmer.torsion_card h₀ h₁)
  let _ : Finite (byTwo (Geom m)).ker:=Nat.finite_of_card_ne_zero (hk.trans_ne (by decide))
  exact (layer_growth (Geom m) e).1


include hm hl in
theorem max_fixed (p:ℕ) [hp:Fact p.Prime] (ho:p≠2)
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃c:ℕ,∀e:ℕ,Nat.card {x:Vect m e // ∀g:Γ K,act m g x.val=x.val}≤c := by
  letI:=spectralNorm.normedField ℚ_[p] K
  letI:=spectralNorm.normedAlgebra ℚ_[p] K
  letI:IsUltrametricDist K:=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K:=ℚ_[p]) (L:=K))
  letI:ProperSpace K:=FiniteDimensional.proper ℚ_[p] K
  have h₂:‖(2:K)‖=1:=by
    have hc:¬p∣2:=fun hd=>ho ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
    have ha:‖((2:ℕ):ℚ_[p])‖=1:=Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr hc)
    have hd:=spectralNorm_extends (K:=ℚ_[p]) (L:=K) ((2:ℕ):ℚ_[p])
    rw [map_natCast,ha,Nat.cast_ofNat] at hd
    exact hd
  obtain ⟨a,ha⟩:=bounded hm hl h₂
  letI:=finite_vectors hm hl a
  refine ⟨Nat.card (Vect m a),fun e=>?_⟩
  have one (x:Vect m e) (hx:∀g:Γ K,act m g x.val=x.val) :
      (2:ℕ)^a • x.val=0:=by
    obtain ⟨Q,hQ⟩:=(act_fixed x.val).mp hx
    let j:Points m→+Geom m:=pointHom (ι K) rfl
    have hi:Function.Injective j:=onPoints_injective (ι K) rfl
    have hu:j Q=x.val:=hQ
    have hz:Q∈AddCommGroup.primaryComponent (Points m) 2:=by
      refine ⟨e,hi ?_⟩
      rw [map_nsmul,map_zero,hu]
      exact x.property
    rw [←hu,←map_nsmul,ha Q hz,map_zero]
  apply Nat.card_le_card_of_injective
    (fun x:{x:Vect m e // ∀g:Γ K,act m g x.val=x.val}=> (⟨x.val.val,one x.val x.property⟩:Vect m a))
  intro x y he
  exact Subtype.ext (Subtype.ext (congrArg (fun t:Vect m a=>t.val) he))

def vectors (m:K) (e:ℕ) : Γ K →* AddMonoid.End (Vect m e) where
  toFun g:=AddMonoidHom.mk' (fun x:Vect m e=>⟨actHom m g x.val,by
    change (2:ℕ)^e • actHom m g x.val=0
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]⟩)
    (fun x y=>Subtype.ext (map_add (actHom m g) x.val y.val))
  map_one':=by apply AddMonoidHom.ext;intro x;exact Subtype.ext (act_one x.val)
  map_mul' g h:=by apply AddMonoidHom.ext;intro x;exact Subtype.ext (act_mul g h x.val)

theorem vectors_near (x:Vect m e) : Loc (fun g=>vectors m e g x) := by
  intro σ
  have hc:Tendsto (fun τ:Γ K=>σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h:Continuous (fun τ:Γ K=>σ⁻¹ * τ):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (act_stabilizer x.val)] with τ ht
  apply Subtype.ext
  change act m τ x.val=act m σ x.val
  have he:=act_mul σ (σ⁻¹*τ) x.val
  rwa [mul_inv_cancel_left,ht] at he

include hm hl in
theorem vectors_mod_two (g:Γ K) (x:Vect m e) (hx:(2:ℕ) • x=0) :
    vectors m e g x=x :=
  Subtype.ext (geom_fixed_of_two hm hl x.val
    ((two_smul ℕ x.val).symm.trans (congrArg Subtype.val hx)) g)

def weil (e:ℕ) : Vect m e →+ (Vect m e →+ Additive (Ω K)ˣ) :=
  AddMonoidHom.mk' (fun x:Vect m e=>AddMonoidHom.mk'
    (fun y:Vect m e=>Additive.ofMul (pairing hm hl e x.val y.val))
    (fun y z=>congrArg Additive.ofMul
      (bi_right hm hl (a:=e) (P:=x.val) (Q:=y.val) (R:=z.val)
        x.property y.property z.property)))
    (fun x y=>AddMonoidHom.ext (fun z=>congrArg Additive.ofMul
      (bi_left hm hl (a:=e) (P:=x.val) (Q:=y.val) (R:=z.val)
        x.property y.property z.property)))

theorem weil_injective (e:ℕ) : Function.Injective (weil hm hl e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  change x.val=0
  by_contra h
  obtain ⟨Q,hQ,hn⟩:=separate hm hl (a:=e) (P:=x.val) x.property h
  exact hn (congrArg Additive.toMul (DFunLike.congr_fun hx (⟨Q,hQ⟩:Vect m e)))

theorem weil_step (f:Γ K) (d:ℕ) (hf:∀z:Ω K,z^(2^e:ℕ)=1→f z=z^d)
    (x y:Vect m e) : weil hm hl e (vectors m e f x) (vectors m e f y)=d • weil hm hl e x y := by
  apply Additive.toMul.injective
  change pairing hm hl e (act m f x.val) (act m f y.val)=pairing hm hl e x.val y.val^d
  rw [←equivariant]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply hf
  rw [←Units.val_pow_eq_pow_val,root hm hl (P:=x.val) (Q:=y.val) x.property y.property]
  rfl

include hm hl in
theorem local_price (p:ℕ) [Fact p.Prime] (ho:p≠2)
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hc:Nat.card {x:Vect m e // ∀g:Γ K,act m g x.val=x.val}≤c)
    (z:Γ K→Geom m) (hz:∀g h,z (g*h)=z g+act m g (z h))
    (he:∀g,(2:ℕ)^e • z g=0) (hloc:Loc z) :
    ∃x:Geom m,(2:ℕ)^e • x=0 ∧ ∀g,act m g x-x=(2:ℕ)^(c^2) • z g := by
  letI:=finite_vectors hm hl e
  let w:Γ K→Vect m e:=fun g=>⟨z g,he g⟩
  have hw:Law (vectors m e) w:=fun g h=>Subtype.ext (hz g h)
  have hloc':Loc w:=by
    intro g
    filter_upwards [hloc g] with h hh
    exact Subtype.ext hh
  have hc':Nat.card {x:Vect m e // ∀g:Γ K,vectors m e g x=x}≤c:=by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x:{x:Vect m e // ∀g:Γ K,vectors m e g x=x}=>
        (⟨x.val,fun g=>congrArg Subtype.val (x.property g)⟩:
          {x:Vect m e // ∀g:Γ K,act m g x.val=x.val})) ?_) hc
    exact fun _ _ h=>Subtype.ext (congrArg (fun z:{x:Vect m e // ∀g:Γ K,act m g x.val=x.val}=>z.val) h)
  obtain ⟨f,t,d,_,hgen,hrel,hroot⟩:=Tame.local_generators p ho (affine hw).rangeRestrict
    (affine_near hw hloc' vectors_near) (affine_two hw (vectors_mod_two hm hl) (stop (e:=e))) e
  obtain ⟨x,hx⟩:=by_generators hw (stop (e:=e)) hc' f t d hgen hrel
    (weil hm hl e) (weil_injective hm hl e)
    (weil_step hm hl f d (fun z h=>(hroot z h).1)) (fun x y=>by
      simpa only [one_smul] using weil_step hm hl t 1 (fun z h=>by rw [(hroot z h).2,pow_one]) x y)
  exact ⟨x.val,x.property,fun g=>congrArg Subtype.val (hx g)⟩

end ReciprocalSums.DescentCohomology.OddBound
end
