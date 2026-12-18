import DotsCTGenerator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Resolvent isometry, without dividing by the order

At dyadic levels the n-by-n matrix of translates of a trace-one
element acts by a sup-norm isometry, also on the extended field C₂.
Adding opposite rows and then subtracting the lifted lower solution
handles the collision of the two signs modulo two. No determinant or
discriminant of a provisional order is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le sub_norm_le two_norm)
open AstraSelmer Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {g:G} {x:L} {h:ℕ}

def form (g:G) (x:L) (h:ℕ) (c:ℕ→C) (j:ℕ) :=
  ∑ i∈range h,toC (atStep g (j+i) x)*c i

theorem step_back (hx:atStep g h x=x) (i:ℕ) : atStep g (i+h) x=atStep g i x := by
  rw [←through,hx]

theorem add_sheet (hx:atStep g (h+h) x=x) (c:ℕ→C) (j:ℕ) :
    form g x (h+h) c j+form g x (h+h) c (j+h) =
      form g (x+atStep g h x) h (fun i=>c i+c (h+i)) j := by
  unfold form
  rw [sum_range_add,sum_range_add (fun i=>toC (atStep g (j+h+i) x)*c i)]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun i _=>?_
  rw [map_add,map_add,through,show j+h+(h+i)=j+i+(h+h) by omega,
    step_back hx,show j+(h+i)=j+i+h by omega,show j+h+i=j+i+h by omega]
  ring

theorem back_subst (g:G) (x:L) (h:ℕ) (c:ℕ→C) (j:ℕ) :
    form g x (h+h) c j =
      form g x h (fun i=>c i-c (h+i)) j +
      form g (x+atStep g h x) h (fun i=>c (h+i)) j := by
  unfold form
  rw [sum_range_add,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _=>?_
  rw [map_add,map_add,through,show j+(h+i)=j+i+h by omega]
  ring

theorem bound_form (hx:‖toC x‖≤1) (g:G) (c:ℕ→C) {r:ℝ} (hr:0≤r)
    (hc:∀i<h,‖c i‖≤r) (j:ℕ) : ‖form g x h c j‖≤r := by
  suffices ∀s:Finset ℕ,s⊆range h → ‖∑i∈s,toC (atStep g (j+i) x)*c i‖≤r from
    this (range h) (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    intro hs
    rw [sum_insert hi]
    refine add_norm_le ?_ (ih fun k hk=>hs (mem_insert_of_mem hk))
    rw [norm_mul,preserve]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hc i (mem_range.mp (hs (mem_insert_self ..))))

theorem Normal.lower (hx:Normal g (h+h) x) : Normal g h (x+atStep g h x) := by
  have ht:total g h (x+atStep g h x)=1:=(total_double g h x).symm.trans hx.trace
  refine ⟨by rw [map_add,through,hx.fixed,add_comm],le_antisymm ?_ ?_,ht⟩
  · rw [map_add]
    exact add_norm_le hx.unit.le (by rw [preserve,hx.unit])
  have hh:=total_le g h (x+atStep g h x)
  rwa [ht,map_one,norm_one] at hh

theorem improve (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (c:ℕ→C) {r:ℝ} (hr:0≤r) (hc:∀i<2^n,‖c i‖≤2*r)
    (he:∀j<2^n,‖form g x (2^n) c j‖≤r) :
    ∀i<2^n,‖c i‖≤r := by
  induction n generalizing c x with
  | zero =>
    intro i hi
    rw [pow_zero] at hi
    have hz:i=0:=by omega
    subst i
    have ho:=he 0 (by norm_num)
    simpa [form,zero_step,norm_mul,hx.unit] using ho
  | succ n ih =>
    rw [pow_succ,mul_two] at hc hx he ⊢
    let h:=2^n
    have hsum (i:ℕ) (hi:i<h) : ‖c i+c (h+i)‖≤r := by
      refine ih hx.lower (fun k=>c k+c (h+k)) ?_ ?_ i hi
      · intro k hk
        exact add_norm_le (hc k (by omega)) (hc (h+k) (by omega))
      intro j hj
      rw [←add_sheet hx.fixed]
      exact add_norm_le (he j (by omega)) (he (j+h) (by omega))
    have hdiff (i:ℕ) (hi:i<h) : ‖c i-c (h+i)‖≤r := by
      rw [show c i-c (h+i)=c i+c (h+i)-2*c (h+i) by ring]
      apply sub_norm_le (hsum i hi)
      rw [norm_mul,two_norm]
      have ht:=hc (h+i) (by omega)
      linarith
    have hhi (i:ℕ) (hi:i<h) : ‖c (h+i)‖≤r := by
      refine ih hx.lower (fun k=>c (h+k)) (fun k hk=>hc _ (by omega)) ?_ i hi
      intro j hj
      have H:=he j (by omega)
      rw [back_subst] at H
      let f:=fun k=>c k-c (h+k)
      have bh:=bound_form hx.unit.le g f hr hdiff j
      have hh:=sub_norm_le H bh
      rw [add_sub_cancel_left] at hh
      exact hh
    intro i hi
    by_cases hi':i<h
    · have hh:=sub_norm_le (hsum i hi') (hhi i hi')
      rwa [add_sub_cancel_right] at hh
    have hh:=hhi (i-h) (by omega)
    have ei:h+(i-h)=i:=by omega
    rwa [ei] at hh

theorem isometry (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (c:ℕ→C) {r:ℝ} (hr:0≤r)
    (he:∀j<2^n,‖form g x (2^n) c j‖≤r) :
    ∀i<2^n,‖c i‖≤r := by
  obtain ⟨j,hj,hmax⟩:=exists_max_image (range (2^n)) (fun i=>‖c i‖)
    ⟨0,mem_range.mpr (by positivity)⟩
  by_cases hh : ‖c j‖≤r
  · exact fun i hi=>(hmax i (mem_range.mpr hi)).trans hh
  have hh':r<‖c j‖:=lt_of_not_ge hh
  have h:=improve n hx c (r:=max r (‖c j‖/2)) (hr.trans (le_max_left ..))
    (fun i hi=>(hmax i (mem_range.mpr hi)).trans
      (by linarith [le_max_right r (‖c j‖/2)]))
    (fun k hk=>(he k hk).trans (le_max_left ..)) j (mem_range.mp hj)
  have h':max r (‖c j‖/2)<‖c j‖:=max_lt hh' (by linarith)
  exact (h'.not_ge h).elim

def matrix (g:G) (x:L) (h:ℕ) : (Fin h→C)→ₗ[C](Fin h→C) where
  toFun a j:=∑i:Fin h,toC (atStep g (j.val+i.val) x)*a i
  map_add' a b:=by funext j; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' d a:=by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _=>by ring

theorem matrix_invertible (n:ℕ) (hx:Normal g (2^n) x) :
    Function.Bijective (matrix g x (2^n)) := by
  suffices hin:Function.Injective (matrix g x (2^n)) from
    ⟨hin,LinearMap.surjective_of_injective hin⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let c:ℕ→C:=fun i=>if hi:i<2^n then v ⟨i,hi⟩ else 0
  have h (j:ℕ) (hj:j<2^n) : ‖form g x (2^n) c j‖≤0 := by
    have he:=congrFun hv ⟨j,hj⟩
    have h':form g x (2^n) c j=0 := by
      unfold form
      rw [←Fin.sum_univ_eq_sum_range]
      simp only [c,dite_eq_left (Fin.isLt _)]
      exact he
    rw [h',norm_zero]
  ext i
  have hh:=isometry n hx c le_rfl h i.val i.isLt
  simpa [c,i.isLt] using hh

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.add_sheet
#print axioms DotsCT.LocalTwo.Unram.Generator.Normal.lower
#print axioms DotsCT.LocalTwo.Unram.Generator.improve
#print axioms DotsCT.LocalTwo.Unram.Generator.isometry
#print axioms DotsCT.LocalTwo.Unram.Generator.matrix_invertible
end

/-!
# Solving a Frobenius row over the same ground field

Use the actual absolute Galois action at two. The only elements of the
odd-root field fixed by this single chosen lift are rational dyadics:
subtract a fixed bit and divide by 2, bounding each conjugate difference
to arbitrary precision.  Descend the solution of the finite circulant
matrix by uniqueness. No division by the orbit length.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le sub_norm_le two_norm)
open AstraSelmer Finset Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "K₂" => ℚ_[2]
variable {g:G} {x:L} {h:ℕ}

theorem one_bit (hg:cyclo 2 g) (hf:run g x=x) (hx:‖toC x‖≤1) :
    ∃a:L,(∀τ:G,run τ a=a) ∧ ‖toC ((x-a)/2)‖≤1 := by
  suffices ‖toC x‖≤1/2 ∨ ‖toC (x-1)‖≤1/2 by
    rcases this with h|h
    · refine ⟨0,fun τ=>map_zero _,?_⟩
      rw [sub_zero,map_div₀,map_ofNat,norm_div,two_norm,div_le_iff₀ (by norm_num),one_mul]
      exact h
    refine ⟨1,fun τ=>map_one _,?_⟩
    rw [map_div₀,map_ofNat,norm_div,two_norm,div_le_iff₀ (by norm_num),one_mul]
    exact h
  rcases hx.eq_or_lt with h|h
  · right
    have hs := (real_lift hg).square x hx
    rw [hf,show toC x-toC x^2= -(toC x*toC (x-1)) by rw [map_sub,map_one];ring,
      norm_neg,norm_mul,h,one_mul] at hs
    exact hs
  exact Or.inl ((real_lift hg).small x h)

theorem rigidity (hg:cyclo 2 g) (σ:G) (n:ℕ) {y:L}
    (hf:run g y=y) (hy:‖toC y‖≤1) :
    ‖toC (run σ y-y)‖≤(1/2:ℝ)^n := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero,map_sub]
    exact sub_norm_le ((gal_norm σ y.val).le.trans hy) hy
  | succ n ih =>
    obtain ⟨a,ha,he⟩:=one_bit hg hf hy
    have h:=ih (y:=(y-a)/2) (by rw [map_div₀,map_sub,map_ofNat,hf,ha]) he
    have e:run σ ((y-a)/2)-(y-a)/2=(run σ y-y)/2:=by
      rw [map_div₀,map_sub,map_ofNat,ha,←sub_div,sub_sub_sub_cancel_right]
    rw [e,map_div₀,map_ofNat,norm_div,two_norm,div_le_iff₀ (by norm_num)] at h
    rwa [pow_succ]

theorem rigid (hg:cyclo 2 g) {y:L} (hf:run g y=y) (σ:G) : run σ y=y := by
  have H {t:L} (ht:run g t=t) (hu:‖toC t‖≤1) : run σ t=t := by
    have h : ‖toC (run σ t-t)‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
      (Eventually.of_forall fun n=>rigidity hg σ n ht hu)
    exact sub_eq_zero.mp (toC.injective ((norm_eq_zero.mp (le_antisymm h (norm_nonneg _))).trans (map_zero _).symm))
  by_cases hy:‖toC y‖≤1
  · exact H hf hy
  have hi:=H (t:=y⁻¹) (by rw [map_inv₀,hf]) (by
    rw [map_inv₀,norm_inv]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hy)).le)
  rwa [map_inv₀,inv_inj] at hi

theorem descend (hg:cyclo 2 g) (hx:run g x=x) :
    ∃a:K₂,algebraMap K₂ L a=x := by
  have ht (σ:G) : σ x.val=x.val:=congrArg (fun u:L=>u.val) (rigid hg hx σ)
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K₂) x.val).mpr ht
  exact ⟨a,Subtype.ext ha⟩

theorem input_norm (a:K₂) : ‖toC (algebraMap K₂ L a)‖=‖a‖ :=
  (evaluate2_norm _).trans (PadicAlgCl.norm_extends 2 a)

def inner (g:G) (x:L) (h:ℕ) : (Fin h→L)→ₗ[L](Fin h→L) where
  toFun a j:=∑i:Fin h,atStep g (j.val+i.val) x*a i
  map_add' a b:=by funext j; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' d a:=by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _=>by ring

theorem inner_view (g:G) (x:L) (h:ℕ) (v:Fin h→L) :
    toC ∘ inner g x h v=matrix g x h (toC ∘ v) := by
  funext j
  change toC (∑i:Fin h,atStep g (j.val+i.val) x*v i)=
    ∑i:Fin h,toC (atStep g (j.val+i.val) x)*toC (v i)
  simp only [map_sum,map_mul]

theorem inner_invertible (n:ℕ) (hx:Normal g (2^n) x) :
    Function.Bijective (inner g x (2^n)) := by
  suffices hin:Function.Injective (inner g x (2^n)) from
    ⟨hin,LinearMap.surjective_of_injective hin⟩
  intro a b hab
  have ha : matrix g x (2^n) (toC ∘ a)=matrix g x (2^n) (toC ∘ b):=by
    rw [←inner_view,←inner_view,hab]
  exact funext fun j=>toC.injective (congrFun ((matrix_invertible n hx).1 ha) j)

theorem sheet_unique (n:ℕ) (hx:Normal g (2^n) x)
    (a b:Fin (2^n)→L) (ha:∀i,run g (a i)=a i) (hb:∀i,run g (b i)=b i)
    (he:(∑i:Fin (2^n),atStep g i.val x*a i)=∑i:Fin (2^n),atStep g i.val x*b i) :
    a=b := by
  have same (v:Fin (2^n)→L) (hv:∀i,run g (v i)=v i) (j:ℕ) :
      atStep g j (∑i,atStep g i.val x*v i)=∑i,atStep g (j+i.val) x*v i := by
    have h (i:Fin (2^n)) (q:ℕ) : atStep g q (v i)=v i := by
      induction q with
      | zero => rw [zero_step]
      | succ q ih =>
        have he:atStep g 1=run g:=by rw [atStep,pow_one]
        rw [←through g q 1,he,hv,ih]
    simp only [map_sum,map_mul,through,h]
  refine (inner_invertible n hx).1 ?_
  funext j
  exact (same a ha j.val).symm.trans ((congrArg (atStep g j.val) he).trans (same b hb j.val))

theorem solve (hg:cyclo 2 g) (n:ℕ) (hx:Normal g (2^n) x) {y:L} (hy:atStep g (2^n) y=y) :
    ∃!a:Fin (2^n)→K₂,y=∑i,atStep g i.val x*algebraMap K₂ L (a i) := by
  obtain ⟨v,hv⟩:=(inner_invertible n hx).2 (fun j=>atStep g j.val y)
  have full (j:ℕ) (hj:j≤2^n) :
      (∑i:Fin (2^n),atStep g (j+i.val) x*v i)=atStep g j y := by
    rcases hj.eq_or_lt with rfl|hj
    · have h0:=congrFun hv ⟨0,by positivity⟩
      change (∑i:Fin (2^n),atStep g (0+i.val) x*v i)=atStep g 0 y at h0
      simp only [zero_add,zero_step] at h0
      rw [hy]
      refine Eq.trans ?_ h0
      refine sum_congr rfl fun i _=>?_
      rw [add_comm,step_back hx.fixed]
    exact congrFun hv ⟨j,hj⟩
  have hfixed (i:Fin (2^n)) : run g (v i)=v i := by
    suffices inner g x (2^n) (run g ∘ v)=inner g x (2^n) v from
      congrFun ((inner_invertible n hx).1 this) i
    funext j
    change (∑i:Fin (2^n),atStep g (j.val+i.val) x*run g (v i))=_
    -- invert the shift by one step
    let b:=if j.val=0 then 2^n-1 else j.val-1
    have hb:b≤2^n:=by unfold b;split <;> omega
    have hb':1+b=j.val ∨ (1+b=2^n ∧ j.val=0) := by
      have hp:0<(2:ℕ)^n:=by positivity
      unfold b
      split <;> omega
    have he:=congrArg (atStep g 1) (full b hb)
    simp only [map_sum,map_mul,through,←add_assoc] at he
    have hk : atStep g 1=run g:=by rw [atStep,pow_one]
    rw [hv]
    change _=atStep g j.val y
    rcases hb' with h|⟨h,hj⟩
    · rw [h] at he
      simpa only [hk] using he
    rw [h,hy] at he
    rw [hj,zero_step]
    refine Eq.trans ?_ he
    refine sum_congr rfl fun i _=>?_
    rw [zero_add,add_comm,step_back hx.fixed,hk]
  choose a ha using fun i=>descend hg (hfixed i)
  have h0:=full 0 (Nat.zero_le _)
  simp only [zero_add,zero_step] at h0
  refine ⟨a,by simpa only [ha] using h0.symm,?_⟩
  intro b hb
  have eq:=sheet_unique n hx (fun i=>algebraMap K₂ L (b i)) v
    (fun i=>Subtype.ext (g.commutes (b i))) hfixed (hb.symm.trans h0.symm)
  exact funext fun i=>(algebraMap K₂ L).injective ((congrFun eq i).trans (ha i).symm)

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.rigidity
#print axioms DotsCT.LocalTwo.Unram.Generator.rigid
#print axioms DotsCT.LocalTwo.Unram.Generator.descend
#print axioms DotsCT.LocalTwo.Unram.Generator.inner_invertible
#print axioms DotsCT.LocalTwo.Unram.Generator.sheet_unique
#print axioms DotsCT.LocalTwo.Unram.Generator.solve
end

/-!
# Arithmetic unramified rows: the whole Galois law from a single lift

For an arbitrary finite unramified address map, not necessarily onto,
testing the one arithmetic Frobenius is sufficient. The proof uses
the actual fixing field of the closed stabilizer of the address row.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le sub_norm_le two_norm)
open AstraSelmer Finset Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "K₂" => ℚ_[2]
variable {g:G} {x:L} {h:ℕ}
variable {B:Type*} [AddCommGroup B]

theorem generate (hg:cyclo 2 g) (H:Subgroup G) (hc:IsClosed (H:Set G))
    (hf:g∈H) (hi:inertia≤H) (σ:G) : σ∈H := by
  have HH : (IntermediateField.fixedField H).fixingSubgroup=H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,hc⟩
  rw [←HH,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hH:∀τ∈H,τ x=x := (IntermediateField.mem_fixedField_iff _ _).mp hx
  let y:L := ⟨x,in_L.mpr fun τ hτ=>hH τ (hi hτ)⟩
  have he:run g y=y := Subtype.ext (hH g hf)
  exact congrArg (fun u:L=>u.val) (rigid hg he σ)

def guardGrp (t:G→*Multiplicative B) (X:B→L) : Subgroup G where
  carrier := { σ | ∀i:B,σ (X i).val=(X (i+(t σ).toAdd)).val }
  one_mem' i := by simp
  mul_mem' {σ τ} hσ hτ i := by
    rw [AlgEquiv.mul_apply,hτ,hσ,map_mul,toAdd_mul]
    rw [show i+(t τ).toAdd+(t σ).toAdd=i+((t σ).toAdd+(t τ).toAdd) by abel]
  inv_mem' {σ} hσ i := by
    apply σ.injective
    rw [←AlgEquiv.mul_apply,mul_inv_cancel,hσ,map_inv,toAdd_inv]
    simp

theorem guard_closed (t:G→*Multiplicative B) (ht:IsLocallyConstant t) (X:B→L) :
    IsClosed (guardGrp t X:Set G) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro σ hσ
  change ¬ ∀i:B,σ (X i).val=(X (i+(t σ).toAdd)).val at hσ
  obtain ⟨i,hi⟩:=not_forall.mp hσ
  have eq:∀ᶠ τ in 𝓝 σ,t τ=t σ := (ht.isOpen_fiber (t σ)).mem_nhds rfl
  filter_upwards [eq,const_germ σ (X i).val] with τ he he'
  change ¬ ∀i:B,τ (X i).val=(X (i+(t τ).toAdd)).val
  intro hτ
  exact hi (by rw [←he',he.symm];exact hτ i)

theorem propagate (hg:cyclo 2 g) (t:G→*Multiplicative B) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (X:B→L)
    (hf:∀i,run g (X i)=X (i+(t g).toAdd)) :
    ∀σ:G,∀i,run σ (X i)=X (i+(t σ).toAdd) := by
  have hf':g∈guardGrp t X := fun i=>congrArg (fun u:L=>u.val) (hf i)
  have hi':inertia≤guardGrp t X := by
    intro σ hσ i
    rw [hi σ hσ]
    simpa using in_L.mp (X i).property σ hσ
  intro σ i
  exact Subtype.ext ((generate hg _ (guard_closed t ht X) hf' hi' σ) i)

theorem orbit_step {d:B} {X:B→L} (hf:∀i,run g (X i)=X (i+d)) (i:B) (j:ℕ) :
    atStep g j (X i)=X (i+j•d) := by
  induction j with
  | zero => simp [zero_step]
  | succ j ih =>
    rw [add_comm j 1,←through g 1 j,ih]
    have hk:atStep g 1=run g:=by rw [atStep,pow_one]
    rw [hk,hf,add_smul,one_smul]
    rw [show i+j•d+d=i+(d+j•d) by abel]

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.generate
#print axioms DotsCT.LocalTwo.Unram.Generator.propagate
#print axioms DotsCT.LocalTwo.Unram.Generator.orbit_step
end