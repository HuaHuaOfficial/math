import DotsPulseRibbon

/-! CP3278–3350. Detecting a monic polynomial factor of a determinant on
an arbitrary non-field base: adjoining the actual root suffices, with no
separability assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCT.Pass
open Module Polynomial Matrix
open scoped Polynomial Classical
variable {R S J:Type} [CommRing R] [CommRing S] [DecidableEq J] [Fintype J]

theorem map_evaluation (A:Matrix J J R) (f:R→+*S) (q:Polynomial R):
    f.mapMatrix (aeval A q)=aeval (f.mapMatrix A) (q.map f):=by
  induction q using Polynomial.induction_on' with
  | add u v hu hv=>rw [map_add,map_add,hu,hv,Polynomial.map_add,map_add]
  | monomial i x=>
    rw [map_monomial,←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
    simp only [map_mul,aeval_C,map_pow,aeval_X]
    congr 1
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply,Algebra.algebraMap_self,Algebra.algebraMap_self]
    split <;> simp

theorem vanish (A:Matrix J J R) {q:Polynomial R} (hm:q.Monic) (hp:0<q.natDegree)
    (hd:q∣A.charpoly) : (aeval A q).det=0:=by
  let f:=AdjoinRoot.of q
  let z:=AdjoinRoot.root q
  let B:=f.mapMatrix A
  have ha:Function.Injective f:=AdjoinRoot.of.injective_of_monic_of_degree_pos hm
    (Polynomial.natDegree_pos_iff_degree_pos.mp hp)
  have hr:IsRoot (q.map f) z:=AdjoinRoot.isRoot_root q
  have hq:IsRoot B.charpoly z:=by
    change IsRoot (A.map f).charpoly z
    rw [Matrix.charpoly_map]
    obtain ⟨g,hg⟩:=hd
    rw [hg,Polynomial.map_mul]
    rw [IsRoot,eval_mul,show (q.map f).eval z=0 from hr,zero_mul]
  have he:(Matrix.scalar J z-B).det=0:=by rw [←Matrix.eval_charpoly];exact hq
  have h₁:C z-X∣q.map f:=by rw [←neg_sub,neg_dvd];exact dvd_iff_isRoot.mpr hr
  obtain ⟨t,ht⟩:=h₁
  apply ha
  rw [map_zero,RingHom.map_det,map_evaluation,ht,map_mul,map_sub,aeval_C,aeval_X,Matrix.det_mul]
  change (Matrix.scalar J z-B).det*_ = 0
  rw [he,zero_mul]

variable {M:Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]

theorem no_factor [IsDomain R] (A:Module.End R M) {q:Polynomial R}
    (hm:q.Monic) (hp:0<q.natDegree) (hi:Function.Injective (aeval A q)):
    ¬q∣A.charpoly:=by
  intro hd
  let b:=Module.Free.chooseBasis R M
  have hf:q∣(LinearMap.toMatrix b b A).charpoly:=by rw [LinearMap.charpoly_toMatrix];exact hd
  have hh:=vanish (LinearMap.toMatrix b b A) hm hp hf
  change (aeval (LinearMap.toMatrixAlgEquiv b A) q).det=0 at hh
  rw [aeval_algHom_apply] at hh
  change (LinearMap.toMatrix b b (aeval A q)).det=0 at hh
  rw [LinearMap.det_toMatrix,LinearMap.det_eq_zero_iff_ker_ne_bot] at hh
  exact hh (LinearMap.ker_eq_bot.mpr hi)

open LinearMap
variable {W:Type} [AddCommGroup W] [Module R W]

omit [Module.Finite R M] [Module.Free R M] in
theorem splits_map (F:M→ₗ[R]W) (hf:Function.Surjective F) [Free R W]:
    ∃t:(LinearMap.ker F × W)≃ₗ[R]M, ∀x,F (t x)=x.2:=by
  obtain ⟨s,hs⟩:=F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let t:=LinearMap.coprod (LinearMap.ker F).subtype s
  have he (x:LinearMap.ker F × W):F (t x)=x.2:=by
    change F (x.1.val+s x.2)=x.2
    rw [map_add,show F x.1.val=0 from x.1.property,zero_add]
    exact LinearMap.congr_fun hs x.2
  refine ⟨LinearEquiv.ofBijective t ⟨?_,?_⟩,he⟩
  · intro x y h
    have hy:x.2=y.2:=(he x).symm.trans ((congrArg F h).trans (he y))
    refine Prod.ext ?_ hy
    apply Subtype.ext
    change x.1.val+s x.2=y.1.val+s y.2 at h
    rw [hy] at h
    exact add_right_cancel h
  · intro z
    let w:LinearMap.ker F:=⟨z-s (F z),by
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs (F z)).symm⟩
    exact ⟨(w,F z),sub_add_cancel _ _⟩


theorem split_charpoly [Nontrivial R] (F:M→ₗ[R]W) (hf:Function.Surjective F)
    [Free R W] [Module.Finite R W] [Free R (LinearMap.ker F)] [Module.Finite R (LinearMap.ker F)]
    (A:Module.End R M) (B:Module.End R W) (he:∀x,F (A x)=B (F x)):
    ∃u:R[X], u.Monic ∧ u.natDegree=finrank R (LinearMap.ker F) ∧ A.charpoly=u*B.charpoly:=by
  obtain ⟨t,ht⟩:=splits_map F hf
  let b:=Free.chooseBasis R (LinearMap.ker F)
  let c:=Free.chooseBasis R W
  let e:=(b.prod c).map t
  let H:=LinearMap.toMatrix e e A
  have hr (x:M):(t.symm x).2=F x:=by rw [←ht,t.apply_symm_apply]
  have hv i j:H (Sum.inr i) j=c.repr (B ((b.prod c j).2)) i:=by
    change LinearMap.toMatrix e e A _ _=_
    rw [LinearMap.toMatrix_apply]
    change c.repr ((t.symm (A (e j))).2) i=_
    rw [hr,he,show e j=t (b.prod c j) from Basis.map_apply _ _ _,ht]
  have h₁:H.toBlocks₂₁=0:=by
    apply Matrix.ext
    intro i j
    change H (Sum.inr i) (Sum.inl j)=0
    rw [hv,Basis.prod_apply_inl_snd,map_zero,map_zero]
    rfl
  have h₂:H.toBlocks₂₂=LinearMap.toMatrix c c B:=by
    apply Matrix.ext
    intro i j
    change H (Sum.inr i) (Sum.inr j)=_
    rw [hv,Basis.prod_apply_inr_snd,LinearMap.toMatrix_apply]
  refine ⟨H.toBlocks₁₁.charpoly,H.toBlocks₁₁.charpoly_monic,?_,?_⟩
  · rw [charpoly_natDegree_eq_dim,finrank_eq_card_chooseBasisIndex]
  · have hH:H.charpoly=A.charpoly:=LinearMap.charpoly_toMatrix _ _
    have hh:=Matrix.fromBlocks_toBlocks H
    rw [h₁,h₂] at hh
    rw [←hH]
    conv_lhs => rw [←hh]
    rw [charpoly_fromBlocks_zero₂₁,LinearMap.charpoly_toMatrix]


omit [Module.Finite R M] [Module.Free R M] in
theorem exchange (F:M→ₗ[R]W) (A:Module.End R M) (B:Module.End R W)
    (he:∀x,F (A x)=B (F x)) (q:R[X]) (x:M):
    F (aeval A q x)=aeval B q (F x):=by
  have hp (j:ℕ) (x:M):F ((A^j) x)=(B^j) (F x):=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',pow_succ' B,mul_apply_eq_comp,mul_apply_eq_comp,he,ih]
  induction q using Polynomial.induction_on' with
  | add f g hf hg=>rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hf,hg]
  | monomial j a=>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,aeval_X,aeval_X]
    change F (a • (A^j) x)=a • (B^j) (F x)
    rw [map_smul,hp]


section Stable
open Filter
variable [IsDomain R] [IsPrincipalIdealRing R]

theorem cut_factor (A:Module.End R M) {q:R[X]} (hm:q.Monic) (hp:0<q.natDegree):
    ∀ᶠ j:ℕ in atTop,
      ∃u v:R[X], u.Monic ∧ u.natDegree=finrank R (LinearMap.ker (aeval A (q^j))) ∧
        A.charpoly=u*v ∧ ¬q∣v:=by
  let G:Module.End R M:=aeval A q
  filter_upwards [LinearMap.eventually_iSup_ker_pow_eq G] with j hj
  let E:=LinearMap.range (G^j)
  let F:M→ₗ[R]E:=(G^j).rangeRestrict
  have hf:Function.Surjective F:=LinearMap.range_eq_top.mp ((G^j).range_rangeRestrict)
  have hv (x:M):A ((G^j) x)=(G^j) (A x):=by
    have hh:=exchange A A A (fun _=>rfl) (q^j) x
    rw [map_pow] at hh
    exact hh
  have hA:∀x∈E,A x∈E:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨A x,(hv x).symm⟩
  let B:Module.End R E:=A.restrict hA
  have he (x:M):F (A x)=B (F x):=Subtype.ext (hv x).symm
  have key:Function.Injective (aeval B q):=by
    rw [←LinearMap.ker_eq_bot,eq_bot_iff]
    intro z hz
    obtain ⟨x,rfl⟩:=hf z
    change aeval B q (F x)=0 at hz
    rw [←exchange F A B he] at hz
    have h1:x∈LinearMap.ker (G^(j+1)):=by
      rw [LinearMap.mem_ker,pow_succ,mul_apply_eq_comp]
      exact congrArg Subtype.val hz
    change F x=0
    apply Subtype.ext
    change x∈LinearMap.ker (G^j)
    rw [←hj]
    exact le_iSup (fun l:ℕ=>LinearMap.ker (G^l)) (j+1) h1
  obtain ⟨u,hu,hl,hh⟩:=split_charpoly F hf A B he
  refine ⟨u,B.charpoly,hu,?_,hh,no_factor B hm hp key⟩
  rw [map_pow]
  have hk:LinearMap.ker F = LinearMap.ker (G^j):=by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact ⟨fun hx=>congrArg Subtype.val hx,fun hx=>Subtype.ext hx⟩
  rw [hk] at hl
  exact hl

end Stable

#print axioms splits_map
#print axioms split_charpoly
#print axioms exchange
#print axioms cut_factor
#print axioms map_evaluation
#print axioms vanish
#print axioms no_factor
end DotsCT.Pass
end
