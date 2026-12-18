import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! CP2561–2599. At a principal prime, identify the actual cokernel
length, by a Smith basis over the localization. Neither a finiteness
hypothesis nor a valuation postulate on the cokernel is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Watch
open Module Submodule Matrix IsLocalRing IsDiscreteValuationRing
open scoped Classical Matrix ENat

variable {R:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M:Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
  {π:R}

theorem one_column (hp:Prime π) {x:R} (hx:x≠0) :
    Module.length R (R ⧸ Ideal.span {x})=emultiplicity π x := by
  obtain ⟨m,hm⟩:=associated_pow_irreducible hx hp.irreducible
  rw [Ideal.span_singleton_eq_span_singleton.mpr hm,
    emultiplicity_eq_of_associated_right hm,emultiplicity_pow_self_of_prime hp,
    ←Ideal.span_singleton_pow,←hp.irreducible.maximalIdeal_eq]
  exact length_quotient_pow_maximalIdeal R m

omit [Module.Finite R M] [Module.Free R M] in
theorem change_basis (f:M→ₗ[R]M) (hf:Function.Injective f)
    {ι:Type} [Fintype ι] (b:Basis ι R M)
    (h:Module.finrank R (LinearMap.range f)=Module.finrank R M) :
    Associated (LinearMap.det f) (∏ i,smithNormalFormCoeffs b h i) := by
  let N:=LinearMap.range f
  let u:M≃ₗ[R]N:=LinearEquiv.ofInjective f hf
  let a:=smithNormalFormCoeffs b h
  let P:=smithNormalFormTopBasis b h
  let Q:=smithNormalFormBotBasis b h
  let v:M≃ₗ[R]N:=P.equiv Q (Equiv.refl ι)
  let F:=N.subtype.comp v.toLinearMap
  have hF (i:ι): F (P i)=a i • P i:=by
    change (P.equiv Q (Equiv.refl ι) (P i):N).val=_
    rw [P.equiv_apply,Equiv.refl_apply]
    exact smithNormalFormBotBasis_def b h i
  have hm: LinearMap.toMatrix P P F=diagonal a:=by
    ext i j
    rw [LinearMap.toMatrix_apply,hF,map_smul,Basis.repr_self,Finsupp.smul_single,
      smul_eq_mul,mul_one]
    by_cases he:i=j
    · rw [he,diagonal_apply_eq,Finsupp.single_eq_same]
    rw [diagonal_apply_ne _ he,Finsupp.single_eq_of_ne he]
  have hd:LinearMap.det F=∏ i,a i:=by
    rw [←LinearMap.det_toMatrix P F,hm,det_diagonal]
  have hv:Associated (LinearMap.det f) (LinearMap.det F):=
    LinearMap.associated_det_comp_equiv N.subtype u v
  exact hd ▸ hv

theorem exact_length (hp:Prime π) (f:M→ₗ[R]M) (hf:Function.Injective f) :
    Module.length R (M ⧸ LinearMap.range f)=emultiplicity π (LinearMap.det f) := by
  let b:=Module.Free.chooseBasis R M
  let N:=LinearMap.range f
  have h:Module.finrank R N=Module.finrank R M:=(LinearEquiv.ofInjective f hf).symm.finrank_eq
  rw [emultiplicity_eq_of_associated_right (change_basis f hf b h),
    Finset.emultiplicity_prod hp,(N.quotientEquivPiSpan b h).length_eq,
    Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl fun i _=>one_column hp (smithNormalFormCoeffs_ne_zero b h i)

variable {J:Type} [Fintype J] [DecidableEq J]

abbrev RowCokernel {A:Type} [CommRing A] (B:Matrix J J A) :=
  (J→A) ⧸ LinearMap.range (Matrix.toLin' Bᵀ)

theorem row_length (hp:Prime π) (B:Matrix J J R) (hb:B.det≠0) :
    Module.length R (RowCokernel B)=emultiplicity π B.det := by
  have hi:Function.Injective (Matrix.toLin' Bᵀ):=
    Matrix.mulVec_injective_of_det_ne_zero (M:=Bᵀ) (by rwa [det_transpose])
  simpa only [LinearMap.det_toLin',det_transpose] using exact_length hp _ hi

variable {A:Type} [CommRing A] [IsDomain A] {p:A}

def account (hp:Prime p) (B:Matrix J J A) : ℕ∞ :=
  let I:=Ideal.span ({p}:Set A)
  let _ : I.IsPrime :=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let T:=Localization.AtPrime I
  Module.length T (RowCokernel ((algebraMap A T).mapMatrix B))

theorem local_val (hp:Prime p) (x:A) :
    let I:=Ideal.span ({p}:Set A)
    let _ : I.IsPrime :=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
    let f:=algebraMap A (Localization.AtPrime I)
    emultiplicity (f p) (f x)=emultiplicity p x := by
  intro I _ f
  apply emultiplicity_eq_emultiplicity_iff.mpr
  intro n
  rw [←map_pow]
  refine ⟨fun hd=>?_,map_dvd f⟩
  obtain ⟨s,hs,he⟩ := (IsLocalization.toLocalizationMap I.primeCompl
    (Localization.AtPrime I)).map_dvd_map.mp hd
  have hn : ¬p ∣ s := fun h₁ => (Ideal.mem_primeCompl_iff.mp hs) (Ideal.mem_span_singleton.mpr h₁)
  have hle:=pow_dvd_iff_le_emultiplicity.mp he
  rw [emultiplicity_mul hp,emultiplicity_eq_zero.mpr hn,zero_add] at hle
  exact pow_dvd_iff_le_emultiplicity.mpr hle

theorem locality [IsNoetherianRing A] (hp:Prime p) (B:Matrix J J A) (hb:B.det≠0) :
    account hp B = emultiplicity p B.det := by
  let I:=Ideal.span ({p}:Set A)
  let : I.IsPrime :=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let T:=Localization.AtPrime I
  let f:=algebraMap A T
  have hinj:Function.Injective f:=IsLocalization.injective T I.primeCompl_le_nonZeroDivisors
  have hp':f p≠0:=fun h=>hp.ne_zero (hinj (h.trans (map_zero _).symm))
  have hm:maximalIdeal T=Ideal.span {f p}:=by
    calc
      _ = I.map f := (Localization.AtPrime.map_eq_maximalIdeal (I:=I)).symm
      _ = _ := by
        change Ideal.map f (Ideal.span ({p}:Set A))=_
        rw [Ideal.map_span,Set.image_singleton]
  have hn:¬IsField T:=isField_iff_maximalIdeal_eq.not.mpr
    (by rw [hm];exact mt Ideal.span_singleton_eq_bot.mp hp')
  let :IsDiscreteValuationRing T:=((IsDiscreteValuationRing.TFAE T hn).out 5 1).mp
    (by rw [hm];infer_instance)
  have hu:Prime (f p):=(irreducible_of_span_eq_maximalIdeal _ hp' hm).prime
  have hd:(f.mapMatrix B).det=f B.det:= (f.map_det B).symm
  have hb':(f.mapMatrix B).det≠0:=fun h=>hb
    (hinj (hd.symm.trans (h.trans (map_zero _).symm)))
  change Module.length T (RowCokernel (f.mapMatrix B))=_
  rw [row_length hu _ hb',hd]
  exact local_val hp B.det

#print axioms local_val
#print axioms locality

#print axioms one_column
#print axioms change_basis
#print axioms exact_length
#print axioms row_length
end DotsCT.Watch
end

/-! CP2639–2700. A linear U-pencil over any complete local ring.  The
whole cokernel, not just its length, is the coefficient module, with U
acting by the specified endomorphism.  No regulator is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Movement
open PowerSeries Matrix IsLocalRing
open scoped Classical Matrix PowerSeries

variable {R J:Type} [CommRing R] [Fintype J] [DecidableEq J]
    {A:Matrix J J R}

def panel (A:Matrix J J R) : Matrix J J R⟦X⟧ :=
  (X:R⟦X⟧) • 1 - C.mapMatrix A

def straight (v:J→R) : J→R⟦X⟧ := fun j=>C (v j)

theorem row_step (v:J→R) :
    (X:R⟦X⟧) • straight v=straight v ᵥ* panel A + straight (v ᵥ* A):=by
  have h:straight (v ᵥ* A)=straight v ᵥ* C.mapMatrix A:=by
    ext j : 1
    simp only [straight,vecMul,dotProduct,map_sum,map_mul,RingHom.mapMatrix_apply,
      Matrix.map_apply]
  rw [h,panel,vecMul_sub,vecMul_smul,vecMul_one,sub_add_cancel]

def Reduces (A:Matrix J J R) (x:J→R⟦X⟧):Prop:=
  ∃(w:J→R⟦X⟧)(v:J→R),x=w ᵥ* panel A + straight v

theorem plain (v:J→R): Reduces A (straight v) := ⟨0,v,by rw [zero_vecMul,zero_add]⟩

theorem Reduces.plus {x y:J→R⟦X⟧} (hx:Reduces A x) (hy:Reduces A y) :
    Reduces A (x+y) := by
  obtain ⟨w,v,rfl⟩:=hx
  obtain ⟨z,u,rfl⟩:=hy
  have h:straight (v+u)=straight v+straight u:=funext fun j=>map_add _ _ _
  exact ⟨w+z,v+u,by rw [add_vecMul,h,add_add_add_comm]⟩

theorem Reduces.step {x:J→R⟦X⟧} (hx:Reduces A x) :
    Reduces A ((X:R⟦X⟧) • x) := by
  obtain ⟨w,v,rfl⟩:=hx
  refine ⟨(X:R⟦X⟧) • w+straight v,v ᵥ* A,?_⟩
  rw [smul_add,row_step (A:=A),add_vecMul,smul_vecMul,add_assoc]

theorem Reduces.shift {x:J→R⟦X⟧} (hx:Reduces A x) (n:ℕ) :
    Reduces A ((X:R⟦X⟧)^n • x) := by
  induction n with
  | zero=>rwa [pow_zero,one_smul]
  | succ n ih=>rw [pow_succ',mul_smul]; exact ih.step

theorem one_poly (j:J) (p:Polynomial R) :
    Reduces A (fun i=>if i=j then (p:R⟦X⟧) else 0) := by
  induction p using Polynomial.induction_on' with
  | add f g ih h =>
    convert ih.plus h using 1
    funext i
    by_cases e:i=j <;> simp [e]
  | monomial n a =>
    convert (plain (A:=A) (fun i=>if i=j then a else 0)).shift n using 1
    funext i
    rw [←Polynomial.C_mul_X_pow_eq_monomial]
    by_cases e:i=j
    · simp only [ite_eq_left e,Pi.smul_apply,straight,smul_eq_mul,Polynomial.coe_mul,
        Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
      exact mul_comm _ _
    · simp [straight,e]

theorem all_polys (p:J→Polynomial R) : Reduces A (fun i=>(p i:R⟦X⟧)):=by
  let h (j i:J):R⟦X⟧:=if i=j then (p j:R⟦X⟧) else 0
  have he:(fun i=>(p i:R⟦X⟧))=∑ j,h j:=by
    funext i; simp [h,Finset.sum_apply]
  rw [he]
  induction (Finset.univ:Finset J) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,0,by rw [zero_vecMul,zero_add];funext i;exact (map_zero (C:R→+*R⟦X⟧)).symm⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (one_poly j (p j)).plus ih

variable [IsLocalRing R]

theorem reduces [IsAdicComplete (maximalIdeal R) R]
    (hd:PowerSeries.map (residue R) (panel A).det≠0)
    (x:J→R⟦X⟧) : Reduces A x := by
  choose f p he using fun j=>exists_isWeierstrassDivision (x j) hd
  obtain ⟨w,v,h⟩:=all_polys (A:=A) p
  refine ⟨f ᵥ* (panel A).adjugate+w,v,?_⟩
  rw [add_vecMul,vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one,add_assoc,←h]
  exact funext fun j=>(he j).eq_mul_add

def stair (w:J→R⟦X⟧) (n:ℕ) (j:J) := coeff n (w j)

omit [IsLocalRing R] in
theorem relation {w:J→R⟦X⟧} {v:J→R} (h:w ᵥ* panel A=straight v) (n:ℕ) :
    stair w n=stair w (n+1) ᵥ* A:=by
  rw [panel,vecMul_sub,vecMul_smul,vecMul_one] at h
  funext j
  have e:=congrArg (fun z:J→R⟦X⟧=>coeff (n+1) (z j)) h
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,coeff_succ_X_mul,vecMul,
    dotProduct,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,coeff_mul_C,straight,
    coeff_succ_C,sub_eq_zero] at e
  exact e

open Submodule in
theorem no_stair [IsHausdorff (maximalIdeal R) R] {d:ℕ}
    (hd:((residue R).mapMatrix A)^d=0) (x:ℕ→J→R)
    (h:∀n,x n=x (n+1) ᵥ* A) (n:ℕ): x n=0:=by
  have hs (a b:ℕ):x a=x (a+b) ᵥ* A^b:=by
    induction b with
    | zero=>rw [add_zero,pow_zero,vecMul_one]
    | succ b ih =>
      exact ih.trans (by rw [h (a+b),vecMul_vecMul,pow_succ',Nat.add_assoc])
  have coeffs (i j:J): (A^d) i j∈maximalIdeal R:=by
    rw [←residue_eq_zero_iff]
    rw [←map_pow] at hd
    exact congrArg (fun M=>M i j) hd
  have hn (e a:ℕ) (j:J):x a j∈(maximalIdeal R)^e:=by
    induction e generalizing a j with
    | zero=>simp
    | succ e ih =>
      rw [hs a d,pow_succ]
      change (∑i,x (a+d) i*(A^d) i j) ∈ _
      exact Ideal.sum_mem _ fun i _=>Ideal.mul_mem_mul (ih (a+d) i) (coeffs i j)
  funext j
  apply (inferInstance:IsHausdorff (maximalIdeal R) R).haus
  intro e
  apply SModEq.zero.mpr
  simpa only [smul_eq_mul,mul_one] using Submodule.smul_mem_smul (hn e n j)
    (Submodule.mem_top : (1:R)∈(⊤:Submodule R R))

theorem no_constant [IsHausdorff (maximalIdeal R) R] {d:ℕ}
    (hd:((residue R).mapMatrix A)^d=0) {w:J→R⟦X⟧} {v:J→R}
    (h:w ᵥ* panel A=straight v):v=0:=by
  have hw:w=0:=by
    funext j
    apply PowerSeries.ext
    intro n
    rw [Pi.zero_apply,map_zero]
    exact congrFun (no_stair hd (stair w) (relation h) n) j
  rw [hw,zero_vecMul] at h
  funext j
  have he:=congrArg (coeff 0) (congrFun h.symm j)
  simpa only [straight,coeff_zero_C,Pi.zero_apply,map_zero] using he

abbrev rows (A:Matrix J J R) :=
  LinearMap.range (Matrix.toLin' (panel A)ᵀ)

abbrev fibre (A:Matrix J J R):Type:= (J→R⟦X⟧) ⧸ rows A

def landing (A:Matrix J J R) : (J→R) →ₗ[R] fibre A :=
  ((rows A).mkQ.restrictScalars R).comp
  ({ toFun := straight
     map_add' := fun u v=>funext fun i=>map_add _ _ _
     map_smul' := fun r u=>by
      funext i
      change C (r*u i)=r • C (u i)
      rw [map_mul,PowerSeries.smul_eq_C_mul] } : (J→R) →ₗ[R] (J→R⟦X⟧))

theorem onto [IsAdicComplete (maximalIdeal R) R]
    (hd:PowerSeries.map (residue R) (panel A).det≠0):
    Function.Surjective (landing A) := by
  intro x
  obtain ⟨w,rfl⟩:=(rows A).mkQ_surjective x
  obtain ⟨t,v,rfl⟩:=reduces hd w
  have h:(rows A).mkQ (t ᵥ* panel A)=0:=
    by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact ⟨t,by rw [Matrix.toLin'_apply,mulVec_transpose]⟩
  exact ⟨v,by rw [map_add,h,zero_add]; rfl⟩

theorem faithful [IsHausdorff (maximalIdeal R) R] {d:ℕ}
    (hd:((residue R).mapMatrix A)^d=0):
    Function.Injective (landing A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (rows A).mkQ (straight v)=0 at hv
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨t,ht⟩:=hv
  rw [Matrix.toLin'_apply,mulVec_transpose] at ht
  exact no_constant hd ht

omit [IsLocalRing R] in
theorem motion (x:J→R):
    (X:R⟦X⟧) • landing A x=landing A (x ᵥ* A):=by
  change (X:R⟦X⟧) • (rows A).mkQ (straight x)=(rows A).mkQ (straight (x ᵥ* A))
  have h:(rows A).mkQ (straight x ᵥ* panel A)=0:=
    by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact ⟨straight x,by rw [Matrix.toLin'_apply,mulVec_transpose]⟩
  rw [←map_smul,row_step (A:=A),map_add,h,zero_add]

#print axioms row_step
#print axioms reduces
#print axioms relation
#print axioms no_stair
#print axioms no_constant
#print axioms onto
#print axioms faithful
#print axioms motion
end DotsCT.Movement
end
