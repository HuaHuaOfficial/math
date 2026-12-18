import ReceiverQuadraticLaw

/-! The quadratic projection identity is a consequence of the local index
calculation on the two fields. In particular no norm-residue identification,
local reciprocity map or functoriality of local invariants is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace DotsCurve.Tower.Binary
open scoped Classical
open Algebra
variable {K L:Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] {a δ:K} {x z:L}

local notation "ι" => algebraMap K L
local notation "N" => Algebra.norm K
local notation "T" => Algebra.trace K L

theorem charlaw (K:Type) [Field K] {L:Type} [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] (x:L) :
    x^2-algebraMap K L (Algebra.trace K L x)*x+algebraMap K L (Algebra.norm K x)=0 := by
  rw [←Algebra.smul_def]
  exact Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero (R:=K) (A:=L) x

theorem mix (x:L) (a b:K) :
    N (ι a+b • x) = a^2+a*b*T x+b^2*N x := by
  have e:=charlaw K (ι a+b • x)
  rw [map_add,Algebra.trace_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two K L,
    two_smul,map_smul,smul_eq_mul,Algebra.smul_def,map_add,map_add,map_mul] at e
  apply (algebraMap K L).injective
  simp only [map_add (algebraMap K L),map_mul (algebraMap K L),map_pow (algebraMap K L),
    Algebra.smul_def]
  linear_combination e - (ι b)^2 * charlaw K x

theorem norm_quad (x:L) (a:K) :
    N (x^2-ι a) = (N x+a)^2-a*(T x)^2 := by
  rw [show x^2-ι a=ι (-(N x+a))+(T x) • x by
    rw [Algebra.smul_def,map_neg,map_add];linear_combination charlaw K x,mix]
  ring

theorem norm_transfer (h:BinaryNorm (ι a) z) : BinaryNorm a (N z) := by
  obtain ⟨x,y,rfl⟩:=h
  by_cases hy:y=0
  · rw [hy,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero,map_pow]
    exact trivial_square _ _
  rw [show x^2-ι a*y^2=((x/y)^2-ι a)*y^2 by field_simp,map_mul,map_pow]
  exact prod ⟨N (x/y)+a,T (x/y),(norm_quad (x/y) a).symm⟩ (trivial_square _ _)

/-- Hilbert 90 in square classes without a cohomology package. -/
theorem square_norm_iff {x:L} :
    IsSquare (N x) ↔ ∃c:K,∃y:L,x=ι c*y^2 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩:=(isSquare_iff_exists_sq _).mp h
    let y:=x+ι t
    by_cases hy:y=0
    · exact ⟨-t,1,by rw [map_neg,one_pow,mul_one];exact eq_neg_of_add_eq_zero_left hy⟩
    have e:y^2=ι (T x+2*t)*x:=by
      have hx:=charlaw K x
      rw [ht,map_pow] at hx
      dsimp [y]
      rw [map_add,map_mul,map_ofNat]
      linear_combination hx
    have hc:ι (T x+2*t)≠0:=by
      intro h0
      rw [h0,zero_mul] at e
      exact pow_ne_zero 2 hy e
    exact ⟨(T x+2*t)⁻¹,y,by rw [e,map_inv₀,inv_mul_cancel_left₀ hc]⟩
  · rintro ⟨t,y,rfl⟩
    rw [map_mul,map_pow,Algebra.norm_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two K L,←mul_pow]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

omit [Algebra.IsQuadraticExtension K L] in
theorem nontrivial_root (hd:¬IsSquare δ) (hx:x^2=ι δ) (c:K) : ι c≠x := by
  intro h
  apply hd
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨c,(algebraMap K L).injective (by rw [map_pow,h,hx])⟩

theorem root_form (hd:¬IsSquare δ) (hx:x^2=ι δ) :
    T x=0 ∧ N x= -δ := by
  have e:=charlaw K x
  rw [hx] at e
  have ht:T x=0:=by
    by_contra h
    have h0:ι (T x)≠0:=by simpa only [ne_eq,map_eq_zero] using h
    apply nontrivial_root hd hx ((δ+N x)/(T x))
    rw [map_div₀,map_add,div_eq_iff h0]
    linear_combination e
  rw [ht,map_zero,zero_mul,sub_zero] at e
  exact ⟨ht,(algebraMap K L).injective (by rw [map_neg];exact eq_neg_of_add_eq_zero_right e)⟩

theorem coordinates (hd:¬IsSquare δ) (hx:x^2=ι δ) (z:L) :
    ∃a b:K,z=ι a+b • x := by
  obtain ⟨b,a,he⟩:=span x 1 one_ne_zero
    (fun c=>by rw [mul_one]; exact nontrivial_root hd hx c) z
  exact ⟨a,b,by rw [Algebra.smul_def,add_comm];simpa using he.symm⟩

theorem binary_iff (hd:¬IsSquare δ) (hx:x^2=ι δ) (a:K) :
    BinaryNorm δ a ↔ ∃z:L,N z=a := by
  have h (b c:K) : N (ι b+c • x)=b^2-δ*c^2:=by
    rw [mix,(root_form hd hx).1,(root_form hd hx).2]
    ring
  constructor
  · rintro ⟨b,c,rfl⟩; exact ⟨_,h b c⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨b,c,rfl⟩:=coordinates hd hx z
    exact ⟨b,c,(h b c).symm⟩

variable [CharZero K]
theorem square_image_iff (hd:¬IsSquare δ) (hx:x^2=ι δ) (a:K) :
    IsSquare (ι a) ↔ IsSquare a ∨ IsSquare (a*δ) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩:=(isSquare_iff_exists_sq _).mp h
    by_cases ha:IsSquare a
    · exact Or.inl ha
    obtain ⟨b,c,rfl⟩:=coordinates hd hx z
    have hh:(2:ℕ) • b=0:=by
      have hh:=(root_form ha hz.symm).1
      rw [map_add,Algebra.trace_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two K L,
        map_smul,(root_form hd hx).1,smul_zero,add_zero] at hh
      exact hh
    right
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨c*δ,(algebraMap K L).injective ?_⟩
    rw [two_smul] at hh
    have h0:b=0:=by
      by_contra h
      exact mul_ne_zero two_ne_zero h (by rw [two_mul,hh])
    rw [h0,map_zero,zero_add,Algebra.smul_def,mul_pow,hx] at hz
    rw [map_mul,map_pow,map_mul,hz]
    ring
  · rintro (h|h)
    · exact h.map ι
    obtain ⟨b,hb⟩:=(isSquare_iff_exists_sq _).mp h
    have hd':δ≠0:=by rintro rfl;exact hd ⟨0,by simp⟩
    have hx':x≠0:=by
      intro h0;rw [h0,zero_pow (by decide : (2:ℕ)≠0)] at hx
      exact hd' ((algebraMap K L).injective (by rw [map_zero];exact hx.symm))
    refine (isSquare_iff_exists_sq _).mpr ⟨ι b/x,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hx'),hx,←map_mul,hb,map_pow]

variable [CharZero L]

theorem norm_radical (i:IndexTwo K) (ha:a≠0) (hd:δ≠0)
    (h:∀b:K,b≠0→BinaryNorm δ b→BinaryNorm a b) :
    IsSquare a ∨ IsSquare (a*δ) := by
  by_cases hs:IsSquare a
  · exact Or.inl hs
  right
  by_contra hns
  obtain ⟨b,hb,hn⟩:=(i a ha hs).1
  have hd':¬IsSquare δ:=fun t=>hn (h _ hb (sq_left hd t _))
  have same (c:K) (hc:c≠0) : symbol a c=symbol δ c:=by
    by_cases hu:BinaryNorm δ c
    · rw [zero_iff.mpr hu,zero_iff.mpr (h _ hc hu)]
    rw [one_iff.mpr hu,one_iff.mpr]
    intro h'
    have H:=(i δ hd hd').2 c b hc hb hu (fun w=>hn (h _ hb w))
    exact hn ((unscale h' hc).mp (h _ (mul_ne_zero hc hb) H))
  obtain ⟨c,hc,ho⟩:=(i _ (mul_ne_zero ha hd) hns).1
  have S:=norm_rules i
  apply ho
  rw [←zero_iff,S.flip _ _ (mul_ne_zero ha hd) hc,S.expand _ _ _ hc ha hd,
    S.flip _ _ hc ha,S.flip _ _ hc hd,same c hc]
  exact (show ∀v:ZMod 2,v+v=0 by decide) _

theorem projection (i:IndexTwo K) (j:IndexTwo L) (hd:¬IsSquare δ) (hx:x^2=ι δ)
    (ha:a≠0) (hz:z≠0) : symbol (ι a) z=symbol a (N z) := by
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  have ha':ι a≠0:=by simpa only [ne_eq,map_eq_zero] using ha
  unfold symbol
  suffices h:BinaryNorm (ι a) z ↔ BinaryNorm a (N z) by rw [h]
  refine ⟨norm_transfer,fun hn=>?_⟩
  by_contra h
  have hn':¬IsSquare (ι a):=fun t=>h (sq_left ha' t z)
  apply hn'
  apply (square_image_iff hd hx a).mpr
  apply norm_radical i ha (fun h0=>hd ⟨0,by rw [h0];simp⟩)
  intro b hb hv
  obtain ⟨w,rfl⟩:=(binary_iff hd hx _).mp hv
  by_cases hw:BinaryNorm (ι a) w
  · exact norm_transfer hw
  have hh:=norm_transfer ((j _ ha' hn').2 z w hz (Algebra.norm_ne_zero_iff.mp hb) h hw)
  rw [map_mul] at hh
  exact (unscale hn (Algebra.norm_ne_zero_iff.mpr hz)).mp hh

#print axioms square_image_iff
#print axioms square_norm_iff
#print axioms binary_iff
#print axioms projection
end DotsCurve.Tower.Binary
