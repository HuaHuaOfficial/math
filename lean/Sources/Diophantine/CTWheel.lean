import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div
import DotsCTQuay
import DotsCTBaseChange

/-! # Common rational ambient space for a fixed-width central test

A rational zero is paid for once and for all.  In particular equality
in this space does not mean that two different centres were identified
by an arbitrary isomorphism of abstract modules. The clock is the very
same varying integer function at i.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCT.Bank
open DotsCurve AstraSelmer Filter
open scoped Classical TensorProduct
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] {m:K} {N n b:ℕ} {V:Filter ℕ} {v:ℕ→Γ K→ℕ}

def charges (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) : Submodule O (Raw m) :=
  every m V (fun e i=>Walls m (v i) N e)

abbrev Model (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) :=
  Raw m ⧸ charges m V v N

abbrev Arena (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) := Space (Model m V v N)

def tag (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) :
    Raw m→ₗ[O]Arena m V v N :=
  (send _).comp (charges m V v N).mkQ

def chamber (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) (P:Submodule O (Raw m)) :
    Submodule k (Arena m V v N) := wide (tag m V v N) P

theorem covered (x:Arena m V v N) :
    ∃a:ℕ,∃y:Raw m,(2:ℕ)^a • x=tag m V v N y := by
  obtain ⟨a,u,h⟩:=fill_space x
  obtain ⟨y,rfl⟩:=(charges m V v N).mkQ_surjective u
  exact ⟨a,y,h⟩

theorem tag_zero (x:Raw m) :
    tag m V v N x=0 ↔
      ∃a:ℕ,∀e:ℕ,∀ᶠ i in V,(2:ℕ)^a • (x e).val i∈Walls m (v i) N e := by
  rw [tag,LinearMap.comp_apply,send_zero]
  apply exists_congr
  intro a
  rw [←map_nsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem tag_congr {x y:Raw m}
    (h:∀e:ℕ,∀ᶠ i in V,(x e).val i=(y e).val i) :
    tag m V v N x=tag m V v N y := by
  rw [←sub_eq_zero,←map_sub,tag_zero]
  refine ⟨0,fun e=>?_⟩
  filter_upwards [h e] with i hi
  change (2:ℕ)^0 • ((x e).val i-(y e).val i)∈_
  rw [hi,sub_self,smul_zero]
  exact (Walls _ _ _ _).zero_mem

theorem flat_tag (x:Raw m) : (∀e:ℕ,∀ᶠ i in V,(x e).val i=0) →
    tag m V v N x=0 := by
  intro h
  exact (tag_congr (v:=v) (N:=N) (x:=x) (y:=0) h).trans (map_zero _)

def motion (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N b:ℕ) : Module.End O (Model m V v N) :=
  (charges m V v N).mapQ (charges m V v N) (step m b) (by
    intro x hx e
    filter_upwards [hx e] with i hi
    exact Walls_step hi b)

def turn (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N b:ℕ) : Module.End k (Arena m V v N) :=
  (motion m V v N b).baseChange k

theorem turn_tag (x:Raw m) :
    turn m V v N b (tag m V v N x)=tag m V v N (step m b x) := by
  unfold turn tag send
  rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.mk_apply,TensorProduct.mk_apply,
    LinearMap.baseChange_tmul]
  rfl

theorem pay_cancel {D:Type} [AddCommGroup D] [Module k D] (a:ℕ)
    {x y:D} (h:(2:ℕ)^a • x=(2:ℕ)^a • y) : x=y := by
  have hn : (↑((2:ℕ)^a):k) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a (by decide))
  apply smul_right_injective D hn
  simpa only [Nat.cast_smul_eq_nsmul] using h

theorem turn_law (x:Arena m V v N) :
    turn m V v N n (turn m V v N b x)=turn m V v N (n+b) x := by
  obtain ⟨a,y,hy⟩:=covered x
  suffices h:(2:ℕ)^a • (turn m V v N n (turn m V v N b x))=(2:ℕ)^a • turn m V v N (n+b) x by
    exact pay_cancel a h
  rw [←map_nsmul,←map_nsmul,←map_nsmul,hy,turn_tag,turn_tag,turn_tag]
  apply congrArg
  funext e
  apply Subtype.ext
  funext i σ j
  rw [step_val,step_val,step_val,Nat.add_assoc]

theorem turn_mem {P:Submodule O (Raw m)} {x:Arena m V v N}
    (h:∀y∈P, step m b y∈P) (hx:x∈chamber m V v N P) :
    turn m V v N b x∈chamber m V v N P := by
  obtain ⟨a,y,hy,he⟩:=wide_clear hx
  exact ⟨a,_,h y hy,by rw [←map_nsmul,he,turn_tag]⟩

theorem turn_end {x:Arena m V v N} (hx:x∈chamber m V v N (short m V n)) :
    turn m V v N n x=0 := by
  obtain ⟨a,y,hy,he⟩:=wide_clear hx
  have hz:=short_shift (n:=0) (b:=n) (x:=y) (V:=V) (by simpa using hy)
  have heq:(2:ℕ)^a • turn m V v N n x=0:=by
    rw [←map_nsmul,he,turn_tag]
    exact flat_tag _ (short_zero.mp hz)
  exact pay_cancel a (heq.trans (smul_zero _).symm)

variable {p:ℕ} {ε d:ℚ}

theorem strict_cost (sm:Sample p ε d) (F:K→+*k) (x:Raw (d:K))
    (h:∀e:ℕ,∀ᶠ i in V,∀σ:Γ k,(x e).val i (resGal F σ)=0)
    (hx:tag (d:K) V v N x=0) :
    ∃c:ℕ,∀e:ℕ,∀ᶠ i in V,(2:ℕ)^c • (x e).val i=0 := by
  obtain ⟨a,ha⟩:=(tag_zero x).mp hx
  refine ⟨2*N+a,fun e=>?_⟩
  filter_upwards [ha e,h e] with i hi hf
  rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_smul]
  apply strict_vanish sm F hi
  intro σ
  change (2:ℕ)^a • (x e).val i (resGal F σ)=0
  rw [hf,smul_zero]

#print axioms covered
#print axioms tag_zero
#print axioms tag_congr
#print axioms turn_tag
#print axioms turn_law
#print axioms turn_mem
#print axioms turn_end
#print axioms strict_cost
end DotsCT.Bank
end


/-! # A nilpotent power-series action, on a literal window

The rational ambient space is restricted to classes with at least one
representative supported in [0,N). All lower windows are subspaces of
this same space. No second limit, rescaling or change of probe is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsCT.Bank
open DotsCurve AstraSelmer Filter Finset PowerSeries Module
open scoped Classical TensorProduct
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] {m:K} {N n b:ℕ} {V:Filter ℕ} {v:ℕ→Γ K→ℕ}

abbrev Deck (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) :=
  ↥(chamber m V v N (short m V N))

theorem turn_zero (x:Arena m V v N) : turn m V v N 0 x=x := by
  obtain ⟨a,y,hy⟩:=covered x
  have h:(2:ℕ)^a • turn m V v N 0 x=(2:ℕ)^a • x:=by
    rw [←map_nsmul,hy,turn_tag];rfl
  exact pay_cancel a h

theorem short_stays {x:Raw m} (hx:x∈short m V N) (b:ℕ) : step m b x∈short m V N := by
  intro e
  filter_upwards [hx e] with i hi
  intro σ j hj
  exact hi σ _ (show N≤j+b by omega)

def swivel (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) : Module.End k (Deck m V v N) :=
  (turn m V v N 1).restrict (fun _ hx=>turn_mem (fun _ h=>short_stays h 1) hx)

theorem swivel_pow (x:Deck m V v N) (b:ℕ) :
    (((swivel m V v N)^b) x).val=turn m V v N b x.val := by
  induction b with
  | zero => rw [pow_zero,one_apply_eq_self,turn_zero]
  | succ b ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change turn m V v N 1 (((swivel m V v N)^b) x).val=_
    rw [ih,turn_law,Nat.add_comm 1]

theorem stops_at (m:K) (V:Filter ℕ) (v:ℕ→Γ K→ℕ) (N:ℕ) :
    (swivel m V v N)^(N+1)=0 := by
  have hz:(swivel m V v N)^N=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [swivel_pow,turn_end x.property]
    rfl
  rw [pow_succ,hz,zero_mul]

section Nil
variable {W:Type} [AddCommGroup W] [Module k W] {u:Module.End k W}

theorem trunc_dvd (N:ℕ) (f g:PowerSeries k) :
    Polynomial.X^N ∣ trunc N (f*g)-trunc N f * trunc N g := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [Polynomial.coeff_sub,coeff_trunc,if_pos hi,sub_eq_zero]
  rw [coeff_mul_eq_coeff_trunc_mul_trunc f g hi,←Polynomial.coe_mul,Polynomial.coeff_coe]

def nil_map (hu:u^(N+1)=0) : PowerSeries k →ₐ[k] Module.End k W where
  toFun f:=Polynomial.aeval u (trunc (N+1) f)
  map_one':=by rw [trunc_one,map_one]
  map_zero':=by rw [map_zero,map_zero]
  map_add' _ _:=by rw [map_add,map_add]
  commutes' r:=by
    change Polynomial.aeval u (trunc (N+1) (C r))=_
    rw [trunc_C,Polynomial.aeval_C]
  map_mul' f g:=by
    obtain ⟨q,hq⟩:=trunc_dvd (N+1) f g
    rw [←map_mul,←sub_eq_zero,←map_sub,hq,map_mul,map_pow,Polynomial.aeval_X,hu,zero_mul]

def series_module (hu:u^(N+1)=0) : Module (PowerSeries k) W :=
  Module.compHom W (nil_map hu).toRingHom

theorem series_apply (hu:u^(N+1)=0) (f:PowerSeries k) (x:W) :
    letI:=series_module hu
    f • x=∑i∈range (N+1),coeff i f • ((u^i) x) := by
  letI:=series_module hu
  change ((trunc (N+1) f).eval₂ (algebraMap k (Module.End k W)) u) x=_
  rw [eval₂_trunc_eq_sum_range,LinearMap.sum_apply]
  rfl

theorem series_tower (hu:u^(N+1)=0) :
    letI:=series_module hu
    IsScalarTower k (PowerSeries k) W := by
  letI:=series_module hu
  refine ⟨fun r f x=>?_⟩
  change (nil_map hu (r • f)) x = r • (nil_map hu f) x
  rw [map_smul,LinearMap.smul_apply]

theorem series_closed (hu:u^(N+1)=0) (P:Submodule k W) (hp:∀x∈P, u x∈P) :
    letI:=series_module hu
    ∀x∈P,∀v:PowerSeries k,v • x∈P := by
  letI:=series_module hu
  intro x hx f
  rw [series_apply hu]
  refine P.sum_mem fun i hi=>P.smul_mem _ ?_
  clear hi
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact hp _ ih
end Nil

#print axioms swivel_pow
#print axioms stops_at
#print axioms trunc_dvd
#print axioms series_apply
#print axioms series_tower
#print axioms series_closed
end DotsCT.Bank
end
