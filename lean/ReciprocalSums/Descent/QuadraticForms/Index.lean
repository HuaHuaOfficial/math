import ReciprocalSums.Descent.QuadraticForms.Push

/-! Index two for local binary norms from the exact squareclass count.
This is a two-step exact sequence of actual squareclass groups. No
norm-index theorem, period map, Brauer duality or reciprocity is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Arithmetic.Scalar Algebra
open scoped Classical

variable {K L:Type} [Field K] [Field L]

theorem cls_one (u:Kˣ) : classMap K u=1 ↔ IsSquare (u:K) := by
  rw [classMap,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(x:K),by rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq]⟩
  · rintro ⟨x,hx⟩
    have h0:x≠0:=by intro h;apply u.ne_zero;rw [hx,h,zero_mul]
    refine ⟨Units.mk0 x h0,Units.ext ?_⟩
    rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq]
    exact hx.symm

theorem cls_eq (u v:Kˣ) : classMap K u=classMap K v ↔ IsSquare ((u:K)*(v:K)) := by
  change _ ↔ IsSquare ((↑(u*v):K))
  rw [←cls_one,map_mul]
  have hv:classMap K v*classMap K v=1:=by
    rw [←map_mul,cls_one]
    exact ⟨(v:K),rfl⟩
  constructor
  · intro h; rw [h,hv]
  intro he
  exact (inv_eq_of_mul_eq_one_left he).symm.trans (inv_eq_of_mul_eq_one_right hv)

variable [Algebra K L] [Algebra.IsQuadraticExtension K L]

def descend (K L:Type) [Field K] [Field L] [Algebra K L] : Classes L →* Classes K :=
  QuotientGroup.map (Squares L) (Squares K) (Units.map (Algebra.norm K)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map (Algebra.norm K) x,(map_pow _ _ (2:ℕ)).symm⟩)

omit [Algebra.IsQuadraticExtension K L] in
theorem descend_mk (u:Lˣ) :
    descend K L (classMap L u)=classMap K (Units.map (Algebra.norm K) u) :=rfl

theorem exact_middle :
    (descend K L).ker=(classPush (algebraMap K L)).range := by
  ext a
  obtain ⟨w,rfl⟩:=QuotientGroup.mk'_surjective (Squares L) a
  change (classMap L w∈(descend K L).ker) ↔ _
  rw [MonoidHom.mem_ker,descend_mk,cls_one]
  change IsSquare (Algebra.norm K (w:L)) ↔ _
  rw [square_norm_iff]
  constructor
  · rintro ⟨c,y,hc⟩
    have h0:c≠0:=by intro h;apply w.ne_zero;rw [hc,h,map_zero,zero_mul]
    refine ⟨classMap K (Units.mk0 c h0),?_⟩
    rw [classPush_mk]
    apply (cls_eq _ w).mpr
    change IsSquare (algebraMap K L c*(w:L))
    exact ⟨algebraMap K L c*y,by rw [hc];ring⟩
  rintro ⟨t,ht⟩
  obtain ⟨v,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) t
  have he:classMap L w=classMap L (Units.map (algebraMap K L).toMonoidHom v):=ht.symm
  obtain ⟨y,hy⟩:=(isSquare_iff_exists_sq _).mp ((cls_eq _ _).mp he)
  change (w:L)*algebraMap K L (v:K)=y^2 at hy
  have hv:algebraMap K L (v:K)≠0:=(map_ne_zero_iff _ (algebraMap K L).injective).mpr v.ne_zero
  exact ⟨(v:K)⁻¹,y,by rw [map_inv₀,←hy,←mul_assoc,mul_comm _ (w:L),mul_assoc,inv_mul_cancel₀ hv,mul_one]⟩

variable [CharZero K] {δ:K} {x:L}

theorem res_kernel (hd:¬IsSquare δ) (hx:x^2=algebraMap K L δ) :
    Nat.card (classPush (algebraMap K L)).ker=2 := by
  let d:=Units.mk0 δ (show δ≠0 by intro h;apply hd;exact ⟨0,by rw [h,zero_mul]⟩)
  let g:=classPush (algebraMap K L)
  have hg (v:Kˣ) : classMap K v ∈ g.ker ↔ classMap K v=1 ∨ classMap K v=classMap K d := by
    rw [MonoidHom.mem_ker,cls_one,cls_eq,classPush_mk,cls_one]
    exact square_image_iff hd hx (v:K)
  have h0:classMap K d≠1:=fun h=>hd ((cls_one d).mp h)
  apply (Nat.card_eq_two_iff' (1:g.ker)).mpr
  refine ⟨⟨classMap K d,(hg d).mpr (Or.inr rfl)⟩,fun h=>h0 (congrArg Subtype.val h),?_⟩
  rintro ⟨z,hz⟩ h1
  obtain ⟨v,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) z
  exact Subtype.ext (((hg v).mp hz).resolve_left (fun he=>h1 (Subtype.ext he)))

theorem two_index (hd:¬IsSquare δ) (hx:x^2=algebraMap K L δ)
    (hc:Nat.card (Classes K)^2=4*Nat.card (Classes L))
    (hp:0<Nat.card (Classes K)) : (descend K L).range.index=2 := by
  have hs:=Subgroup.card_ker_mul_card_range (classPush (algebraMap K L))
  rw [res_kernel hd hx,←exact_middle] at hs
  have hn:=Subgroup.card_ker_mul_card_range (descend K L)
  have hr:=(descend K L).range.card_mul_index
  rw [←hs] at hc hp hr
  rw [←hn] at hc
  let a:=Nat.card (descend K L).ker
  let b:=Nat.card (descend K L).range
  change (2*a)^2=4*(a*b) at hc
  change 0<2*a at hp
  change b*_=2*a at hr
  have h0:a≠0:=by omega
  have hab:a=b:=by
    apply mul_left_cancel₀ (show 4*a≠0 from mul_ne_zero (by decide) h0)
    nlinarith
  change _=2
  rw [←hab] at hr
  exact mul_left_cancel₀ h0 (hr.trans (mul_comm 2 a))

omit [CharZero K] in
theorem in_range (hd:¬IsSquare δ) (hx:x^2=algebraMap K L δ)
    (u:Kˣ) : classMap K u∈(descend K L).range ↔ BinaryNorm δ (u:K) := by
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨w,rfl⟩:=QuotientGroup.mk'_surjective (Squares L) t
    have he:classMap K (Units.map (Algebra.norm K) w)=classMap K u:=ht
    have ds:IsSquare (Algebra.norm K (w:L)*(u:K)):=(cls_eq _ _).mp he
    exact (unscale ((binary_iff hd hx _).mpr ⟨(w:L),rfl⟩)
      (Algebra.norm_ne_zero_iff.mpr w.ne_zero)).mp (sq_right δ ds)
  · intro h
    obtain ⟨w,hw⟩:=(binary_iff hd hx _).mp h
    have h0:w≠0:=Algebra.norm_ne_zero_iff.mp (by rw [hw];exact u.ne_zero)
    exact ⟨classMap L (Units.mk0 w h0),congrArg (classMap K)
      (show Units.map (Algebra.norm K) (Units.mk0 w h0)=u from Units.ext hw)⟩

theorem index_of_counts (hd:¬IsSquare δ) (hx:x^2=algebraMap K L δ)
    (hc:Nat.card (Classes K)^2=4*Nat.card (Classes L))
    (hp:0<Nat.card (Classes K)) :
    (∃b:K,b≠0 ∧ ¬BinaryNorm δ b) ∧
    ∀b c:K,b≠0 → c≠0 → ¬BinaryNorm δ b → ¬BinaryNorm δ c → BinaryNorm δ (b*c) := by
  have h:=two_index hd hx hc hp
  constructor
  · obtain ⟨t,ht,_⟩:=Subgroup.index_eq_two_iff_exists_notMem_and.mp h
    obtain ⟨u,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) t
    exact ⟨u,u.ne_zero,fun hn=>ht ((in_range hd hx u).mpr hn)⟩
  intro b c hb hc hn hm
  let u:=Units.mk0 b hb
  let v:=Units.mk0 c hc
  apply (in_range hd hx (u*v)).mp
  rw [map_mul,Subgroup.mul_mem_iff_of_index_two h,in_range hd hx,in_range hd hx]
  exact ⟨fun w=>(hn w).elim,fun w=>(hm w).elim⟩

end ReciprocalSums.EllipticCurves.Tower.Binary
