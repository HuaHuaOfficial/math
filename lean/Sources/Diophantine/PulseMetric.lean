import DotsPulsePrime
import DotsPulseFoundry

/-! CP3231–3277. Dual integral bases and polynomial divisibility in the
actual localized root clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Pass
open Module DotsCT.Movement DotsCurve.Horizontal
open scoped Classical PowerSeries

theorem dual_basis {R S I:Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype I] [DecidableEq I] (m:S→ₗ[R]R) (hm:Function.Bijective (Pair m))
    (b:Basis I R S) :
    ∃t:Basis I R S,∀i j,m (b i*t j)=if i=j then 1 else 0:=by
  let E:=LinearEquiv.ofBijective (Pair m) hm
  refine ⟨b.dualBasis.map E.symm,fun i j=>?_⟩
  rw [Basis.map_apply]
  exact (LinearMap.congr_fun (E.apply_symm_apply (b.dualBasis j)) (b i)).trans
    (b.dualBasis_apply_self j i)



namespace Lens
open DotsCT.Movement DotsCurve.Horizontal
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p)

theorem mirror {k:ℕ} (hk:0<k) :
    ∃m:L.space k→ₗ[ℤ_[2]]ℤ_[2], Function.Bijective (Pair m):=by
  let b:PowerBasis ℤ_[2] (Store n):=AdjoinRoot.powerBasis' (shift_monic ℤ_[2] n)
  let c:PowerBasis (Store n) (L.space k):=AdjoinRoot.powerBasis' (L.monic k)
  have hb:0<b.dim:=by
    change 0<(shift ℤ_[2] n).natDegree
    rw [shift_degree]
    positivity
  have hc:0<c.dim:=by
    change 0<(L.raised k).natDegree
    rw [L.degree]
    exact Nat.mul_pos L.pos hk
  exact ⟨_,double_perfect _ _ (perfect b hb) (perfect c hc)⟩

#print axioms mirror


abbrev Index (k:ℕ):Type:=Fin (2^n) × Fin (L.test.natDegree*k)

theorem frame {k:ℕ} (hk:0<k):
    ∃(m:L.space k→ₗ[ℤ_[2]]ℤ_[2]) (b t:Basis (L.Index k) ℤ_[2] (L.space k)),
      ∀i j,m (b i*t j)=if i=j then 1 else 0:=by
  obtain ⟨m,hm⟩:=L.mirror hk
  obtain ⟨b⟩:=L.register k
  exact ⟨m,b,dual_basis m hm b⟩

theorem loyal {k:ℕ} {x:L.space k} {j:ℕ} (h:(2:L.space k)^j*x=0):x=0:=by
  obtain ⟨b⟩:=L.register k
  have hs:(2:ℤ_[2])^j • x=0:=by
    rw [Algebra.smul_def,map_pow,map_ofNat]
    exact h
  apply b.equivFun.injective
  rw [map_zero]
  funext i
  have hh:=congrFun (congrArg b.equivFun hs) i
  rw [map_smul,map_zero,Pi.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem reflect (q:Polynomial (Store n)) (k:ℕ):
    p^k ∣ algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (q:PowerSeries (Store n)) ↔ L.raised k∣q:=by
  let T:=PowerSeries (Store n)
  let f:T→+*ArithmeticFiber n:=algebraMap _ _
  have ha:Associated (f ((L.raised k):PowerSeries (Store n))) (p^k):=by
    rw [raised,Polynomial.coe_pow,map_pow]
    obtain ⟨u,hu⟩:=L.identifies
    refine ⟨u^k,?_⟩
    rw [Units.val_pow_eq_pow_val,←mul_pow]
    exact congrArg (·^k) hu
  constructor
  · intro he
    by_cases h:k=0
    · simp [h,raised]
    obtain ⟨φ,_,hφ,_,_⟩:=L.bounded (Nat.pos_of_ne_zero h)
    obtain ⟨x,hx⟩:=ha.dvd.trans he
    obtain ⟨j,y,hy⟩:=IsLocalization.Away.surj (2:PowerSeries (Store n)) x
    have hi:Function.Injective f:=by
      obtain ⟨hd,hl,hm⟩:=value_ring two_adic_irreducible n
      have h2:(2:PowerSeries (Store n))≠0:=by
        intro hz
        apply root_ne_two_zero two_adic_irreducible n
        simpa only [map_ofNat,map_zero] using congrArg PowerSeries.constantCoeff hz
      exact IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h2)
    have hq:(q:PowerSeries (Store n))*2^j=(L.raised k:PowerSeries (Store n))*y:=by
      apply hi
      change f _=f _
      change f (q:PowerSeries (Store n))=f (L.raised k:PowerSeries (Store n))*x at hx
      change x*f 2^j=f y at hy
      rw [map_mul,map_mul,map_pow,hx,mul_assoc,hy]
    apply AdjoinRoot.mk_eq_zero.mp
    apply L.loyal (j:=j)
    have hh:=congrArg φ hq
    rw [map_mul,map_mul,map_pow,map_ofNat,hφ,hφ,AdjoinRoot.mk_self,zero_mul,mul_comm] at hh
    exact hh
  · intro he
    apply ha.symm.dvd.trans
    apply map_dvd f
    exact map_dvd Polynomial.coeToPowerSeries.ringHom he

theorem width {k:ℕ} {q:Polynomial (Store n)} (hq:q≠0)
    (hd:p^k ∣ algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (q:PowerSeries (Store n))): L.test.natDegree*k ≤ q.natDegree:=by
  obtain ⟨hd',_,_⟩:=value_ring two_adic_irreducible n
  rw [← L.degree k]
  exact Polynomial.natDegree_le_of_dvd ((L.reflect q k).mp hd) hq

open Polynomial Filter

theorem weak_root {B:Type} [CommRing B] {π:B} {g:Polynomial B}
    (hg:g.IsDistinguishedAt (Ideal.span {π})):
    AdjoinRoot.of g π ∣ AdjoinRoot.root g^g.natDegree :=by
  have hr:C π ∣ X^g.natDegree-g:=by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with hi|hi|hi
    · simp only [hi.ne,ite_false,zero_sub,dvd_neg]
      exact Ideal.mem_span_singleton.mp (hg.mem hi)
    · subst i
      simp [hg.monic.coeff_natDegree]
    · simp [hi.ne',coeff_eq_zero_of_natDegree_lt hi]
  have h:=map_dvd (AdjoinRoot.mk g) hr
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_self,sub_zero] at h
  exact h

theorem power_two {B:Type} [CommRing B] (x:B) (j:ℕ):
    ∃y:B,(1+x)^(2^j:ℕ)=1+x^(2^j:ℕ)+2*y:=by
  induction j with
  | zero=>exact ⟨0,by ring⟩
  | succ j ih=>
    obtain ⟨y,hy⟩:=ih
    exact ⟨x^(2^j)+2*y*(1+x^(2^j)+y),by rw [pow_succ,pow_mul,pow_mul,hy];ring⟩

theorem near_one {B:Type} [CommRing B] (x:B) (e t:ℕ) (h:(2:B)∣x^t):
    ∀j:ℕ,t+e≤j → (2:B)^e∣(1+x)^(2^j:ℕ)-1:=by
  induction e with
  | zero=>intro j hj;simp
  | succ e ih=>
    intro j hj
    cases j with
    | zero=>omega
    | succ j=>
      have he:t+e≤j:=by omega
      let X:=(1+x)^(2^j:ℕ)
      have h₁:(2:B)∣X-1:=by
        have h₂:t≤2^j:=le_trans (by omega : t≤j) (show j<2^j from Nat.lt_two_pow_self).le
        obtain ⟨y,hy⟩:=power_two x j
        change (2:B)∣(1+x)^(2^j:ℕ)-1
        rw [hy,add_sub_right_comm,add_sub_cancel_left]
        exact dvd_add (h.trans (pow_dvd_pow x h₂)) (dvd_mul_right _ _)
      have h₃:(2:B)∣X+1:=by
        rw [show X+1=X-1+2 by ring]
        exact dvd_add h₁ (dvd_refl _)
      rw [pow_succ,pow_succ (2:ℕ) j,pow_mul]
      change _∣X^2-1
      rw [show X^2-1=(X-1)*(X+1) by ring]
      exact mul_dvd_mul (ih j he) h₃

theorem turns {k:ℕ} (hk:0<k) (e:ℕ):
    ∀ᶠ h:ℕ in atTop,
      (2:L.space k)^e ∣ (1+AdjoinRoot.root (L.raised k))^(2^h:ℕ)-1:=by
  let g:=L.raised k
  let π:=character ℤ_[2] n-1
  have hπ:(2:Store n)∣π^(2^n):=by
    obtain ⟨y,hy⟩:=power_two π n
    rw [show 1+π=character ℤ_[2] n by unfold π;ring,half_period] at hy
    exact ⟨-(1+y),by linear_combination -hy⟩
  have hr:(2:L.space k)∣AdjoinRoot.root g^(g.natDegree*2^n):=by
    have hh:=map_dvd (AdjoinRoot.of g) hπ
    rw [map_ofNat,map_pow] at hh
    rw [pow_mul]
    exact hh.trans (pow_dvd_pow_of_dvd (weak_root (L.marked hk)) _)
  exact (eventually_ge_atTop (g.natDegree*2^n+e)).mono (fun i hi=>near_one (AdjoinRoot.root g) e _ hr i hi)

#print axioms weak_root
#print axioms power_two
#print axioms near_one
#print axioms turns

#print axioms frame
#print axioms loyal
#print axioms reflect
#print axioms width
end Lens
#print axioms dual_basis
end DotsCT.Pass
end

/-! CP3351–3383. Literal group-ring addresses on the same integral
test fibre.  The U exponent is reduced modulo 2^h only after passing
to precision 2^e; the antipodal identity already holds over the ring. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCT.Pass.Lens
open DotsCT.Movement DotsCurve.Horizontal DotsCT.Wire Filter
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p)

abbrev Address (n h:ℕ):Type:=ZMod (2^(n+1)) × ZMod (2^h)

def phaseI (k h:ℕ) (i:Address n h):L.space k:=
  (1+AdjoinRoot.root (L.raised k))^i.2.val * AdjoinRoot.of (L.raised k) (ray i.1)

theorem phaseI_zero (k h:ℕ):L.phaseI k h (0,0)=1:=by
  simp [phaseI,ray_zero]

theorem phaseI_mid (k h:ℕ):L.phaseI k h (2^n,0)= -1:=by
  simp [phaseI,ray_mid]

theorem phaseI_flip (k h:ℕ) (i:Address n h):
    L.phaseI k h (i+(2^n,0))= -L.phaseI k h i:=by
  simp only [phaseI,Prod.fst_add,Prod.snd_add,add_zero,ray_add,ray_mid,mul_neg,
    mul_one,map_neg]

theorem modular_power {B:Type} [CommRing B] (x:B) {h:ℕ}
    (hx:x^(2^h:ℕ)=1) (j:ℕ):
    x^((j:ZMod (2^h)).val)=x^j:=by
  rw [ZMod.val_natCast]
  conv_rhs => rw [←Nat.mod_add_div j (2^h)]
  rw [pow_add x,pow_mul x (2^h),hx,one_pow,mul_one]

theorem phaseI_at {k h e:ℕ}
    (ht:(2:L.space k)^e∣(1+AdjoinRoot.root (L.raised k))^(2^h:ℕ)-1)
    (a b:ℕ):
    (2:L.space k)^e∣L.phaseI k h ((a:ZMod (2^(n+1))),(b:ZMod (2^h)))-
      (1+AdjoinRoot.root (L.raised k))^b*AdjoinRoot.of (L.raised k) (character ℤ_[2] n ^ a):=by
  let I:=Ideal.span {(2:L.space k)^e}
  let f:=Ideal.Quotient.mk I
  have ht':f (1+AdjoinRoot.root (L.raised k))^(2^h:ℕ)=1:=by
    rw [←map_pow,←map_one f,←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ht)
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  have ht'' := modular_power _ ht' b
  have hc:=modular_power _ (character_primitive ℤ_[2] n).pow_eq_one a
  simp only [phaseI,ray,hc]
  rw [map_mul,map_mul]
  congr 1

theorem phaseI_add {k h e:ℕ}
    (ht:(2:L.space k)^e∣(1+AdjoinRoot.root (L.raised k))^(2^h:ℕ)-1)
    (i j:Address n h):
    (2:L.space k)^e∣L.phaseI k h (i+j)-L.phaseI k h i*L.phaseI k h j:=by
  have hh:=L.phaseI_at ht (i.1.val+j.1.val) (i.2.val+j.2.val)
  rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add _ i.2.val j.2.val,
    pow_add (character ℤ_[2] n) i.1.val j.1.val,map_mul] at hh
  have hd:(i.1+j.1,i.2+j.2)=i+j:=rfl
  rw [hd,mul_mul_mul_comm] at hh
  exact hh

theorem addresses {k:ℕ} (hk:0<k) (e:ℕ):
    ∀ᶠ h:ℕ in atTop,L.phaseI k h (0,0)=1 ∧ L.phaseI k h (2^n,0)= -1 ∧
      ∀i j,(2:L.space k)^e∣L.phaseI k h (i+j)-L.phaseI k h i*L.phaseI k h j:=
  (L.turns hk e).mono fun _ ht=>⟨L.phaseI_zero ..,L.phaseI_mid ..,L.phaseI_add ht⟩

#print axioms phaseI_zero
#print axioms phaseI_mid
#print axioms phaseI_flip
#print axioms modular_power
#print axioms phaseI_at
#print axioms phaseI_add
#print axioms addresses
end DotsCT.Pass.Lens
end
