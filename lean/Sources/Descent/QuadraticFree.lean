import AstraScalarSlots

/-! Finiteness, completeness, and uniqueness of the maximal ideal in a
finite free integral domain over the p-adic integers.  We use additive
coordinates and one idempotent lift, avoiding any choice of valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace DotsCurve.Tower.Binary.Branch
open Polynomial Module IsLocalRing Ideal
open scoped Classical

variable {R S:Type} [CommRing R] [CommRing S] [Algebra R S] {d:ℕ}
local notation "ι" => algebraMap R S

theorem scalar_divides (b:Basis (Fin d) R S) (p:R) (x:S) :
    ι p∣x ↔ ∀i,p∣b.equivFun x i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨b.equivFun y i,by rw [←Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul]⟩
  · intro h
    choose y hy using h
    refine ⟨b.equivFun.symm y,b.equivFun.injective ?_⟩
    rw [←Algebra.smul_def,map_smul,LinearEquiv.apply_symm_apply]
    exact funext hy

theorem quotient_size (b:Basis (Fin d) R S) (p:R) :
    Nat.card (S ⧸ Ideal.span {ι p})=Nat.card (R ⧸ Ideal.span {p})^d := by
  let f:=Ideal.Quotient.mk (Ideal.span {ι p})
  let g:=Ideal.Quotient.mk (Ideal.span {p})
  let G:S→(Fin d→R ⧸ Ideal.span {p}):=fun x i=>g (b.equivFun x i)
  have h1 (x y:S) : f x=f y ↔ G x=G y:=by
    rw [show f x=f y ↔ x-y∈Ideal.span {ι p} from Ideal.Quotient.eq,
      Ideal.mem_span_singleton,scalar_divides b,map_sub,funext_iff]
    exact forall_congr' (fun _=>(Ideal.Quotient.eq.trans Ideal.mem_span_singleton).symm)
  have hf:Function.Surjective f:=Ideal.Quotient.mk_surjective
  have hg:Function.Surjective g:=Ideal.Quotient.mk_surjective
  let F:(S ⧸ Ideal.span {ι p})→(Fin d→R ⧸ Ideal.span {p}):=fun z=>G (hf z).choose
  have hf' (x:S) : F (f x)=G x:=(h1 _ x).mp (hf _).choose_spec
  have h2:Function.Bijective F:=by
    constructor
    · intro x y h
      exact (hf x).choose_spec.symm.trans (((h1 _ _).mpr h).trans (hf y).choose_spec)
    intro z
    choose x hx using fun i=>hg (z i)
    refine ⟨f (b.equivFun.symm x),?_⟩
    rw [hf']
    funext i
    dsimp only [G]
    rw [LinearEquiv.apply_symm_apply,hx]
  rw [Nat.card_congr (Equiv.ofBijective F h2),Nat.card_fun,Nat.card_fin]

theorem free_complete (b:Basis (Fin d) R S) (p:R)
    [IsAdicComplete (Ideal.span {p}) R] :
    IsAdicComplete (Ideal.span {ι p}) S where
  haus' x hx:=by
    simp only [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,←map_pow,scalar_divides b] at hx
    apply b.equivFun.injective
    funext i
    rw [map_zero,Pi.zero_apply]
    apply IsHausdorff.haus' (I:=Ideal.span {p})
    intro n
    simpa only [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hx n i
  prec' f hf:=by
    simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,←map_pow,scalar_divides b,map_sub,Pi.sub_apply] at hf ⊢
    have entry (i:Fin d) : ∃a:R,∀n:ℕ,p^n∣b.equivFun (f n) i-a:=by
      have hh:=IsPrecomplete.prec' (I:=Ideal.span {p}) (fun k=>b.equivFun (f k) i)
      simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hh
      exact hh (fun h=>hf h i)
    choose a ha using entry
    refine ⟨b.equivFun.symm a,fun n i=>?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact ha i n

theorem finite_power (A:Type) [CommRing A] [Finite A] (x:A) :
    ∃n:ℕ,0<n ∧ x^n*x^n=x^n := by
  have he:∃m k:ℕ,0<k ∧ x^m=x^(m+k):=by
    obtain ⟨a,b,hne,h⟩:=Finite.exists_ne_map_eq_of_infinite (fun n:ℕ=>x^n)
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact ⟨a,b-a,by omega,by rw [Nat.add_sub_of_le hh.le];exact h⟩
    · exact ⟨b,a-b,by omega,by rw [Nat.add_sub_of_le hh.le];exact h.symm⟩
  obtain ⟨m,k,hk,h⟩:=he
  let n:=k*(m+1)
  have hm:m≤n:=le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hk)
  have h1:x^n*x^k=x^n:=by
    rw [show n=n-m+m by omega,pow_add,mul_assoc,←pow_add,←h]
  have h2 (j:ℕ): x^n*(x^k)^j=x^n:=by
    induction j with
    | zero=>simp
    | succ i ih=>rw [pow_succ,←mul_assoc,ih,h1]
  exact ⟨n,mul_pos hk (Nat.succ_pos _),by simpa only [←pow_mul] using h2 (m+1)⟩

variable [IsDomain S]

theorem local_domain (I:Ideal S) [HenselianRing S I] [Finite (S ⧸ I)] :
    IsLocalRing S := by
  let f:=Ideal.Quotient.mk I
  have hu:IsLocalHom (Ideal.Quotient.mk I):=isLocalHom_of_le_jacobson HenselianRing.jac
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨n,hn,he⟩:=finite_power _ (f a)
  let x:=a^n
  have h:f x*f x=f x:=by simpa [x] using he
  let P:S[X]:=X^2-X
  have hm:P.Monic:=by
    apply monic_X_pow_sub
    rw [degree_X]
    norm_num
  have h0:P.eval x∈I:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    simpa [P,sq,f,sub_eq_zero] using h
  have h1:IsUnit (f (P.derivative.eval x)):=by
    have hx:(2*f x-1)*(2*f x-1)=1:=by linear_combination 4*h
    have hh:IsUnit (2*f x-1):=isUnit_of_dvd_one ⟨_,hx.symm⟩
    simpa [P,derivative_pow,map_ofNat] using hh
  obtain ⟨z,hz,hxz⟩:=HenselianRing.is_henselian (I:=I) P hm x h0 h1
  have h3:f z=f x:=Ideal.Quotient.eq.mpr hxz
  have h2:z*(z-1)=0:=by
    rw [mul_sub,mul_one,←sq]
    simpa [Polynomial.IsRoot,P] using hz
  rcases mul_eq_zero.mp h2 with h0|h1
  · right
    apply isUnit_of_dvd_unit (one_sub_dvd_one_sub_pow a n)
    apply hu.map_nonunit
    rw [map_sub,map_one,←h3,h0,map_zero,sub_zero]
    exact isUnit_one
  · left
    apply isUnit_of_dvd_unit (dvd_pow_self a hn.ne')
    apply hu.map_nonunit
    rw [←h3,sub_eq_zero.mp h1,map_one]
    exact isUnit_one

#print axioms quotient_size
#print axioms free_complete
#print axioms finite_power
#print axioms local_domain
end DotsCurve.Tower.Binary.Branch
