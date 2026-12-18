import DotsLoomGhost
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# An integral shooting lemma for two-parameter scaled Jacobi curves

Work over the integers, not in a completion. A single first-discrepancy
divisibility criterion is sufficient for the full integral q-expansion.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace DotsCurve.Loom.Jacobi
open PowerSeries DotsCurve.Loom.Jacobi.Germ
open scoped Classical

structure Lens (a b:ℤ) where
  u : ℤ⟦X⟧
  v : ℤ⟦X⟧
  base : constantCoeff u=0
  sign : constantCoeff v=1
  good : v^2=(1-4*C a*u^2)*(1-4*C b*u^2)

namespace Lens
variable {a b:ℤ}

theorem through (a b:ℤ) {u:ℤ⟦X⟧} (hu:constantCoeff u=0) :
    ∃g:Lens a b,g.u=u:=by
  obtain ⟨v,hv,Hv⟩:=Germ.sqrt_of_four (v:=C a*u^2) (by simp [hu])
  obtain ⟨w,hw,Hw⟩:=Germ.sqrt_of_four (v:=C b*u^2) (by simp [hu])
  refine ⟨⟨u,v*w,hu,by simp [hv,hw],?_⟩,rfl⟩
  rw [mul_pow,Hv,Hw];ring

def ghost (g:Lens a b) := D g.u*invOfUnit g.v 1
lemma ghost_eq (g:Lens a b) : g.v*ghost g=D g.u:=by
  rw [ghost,mul_left_comm,mul_invOfUnit _ _ g.sign,mul_one]
lemma ghost_base (g:Lens a b) : constantCoeff (ghost g)=0:=by simp [ghost,D]
lemma D_small {f:ℤ⟦X⟧} {n:ℕ} (h:X^n∣f) : X^n∣D f:=by
  rw [X_pow_dvd_iff] at *
  exact fun k hk=>by rw [D_coeff,h k hk,mul_zero]
lemma v_small (g h:Lens a b) {n:ℕ} (hu:X^n∣g.u-h.u) : X^n∣g.v-h.v:=by
  have ht:X^n∣g.v^2-h.v^2:=by
    rw [g.good,h.good]
    apply dvd_trans hu
    refine ⟨(g.u+h.u)*(-4*(C a+C b)+16*C a*C b*(g.u^2+h.u^2)),by ring⟩
  rw [show g.v^2-h.v^2=(g.v+h.v)*(g.v-h.v) by ring] at ht
  -- v+v' has constant 2 over ℤ; injectivity of this scalar, not a unit, suffices.
  have hv:(g.v+h.v).order=0:=by
    by_contra hn
    have he:=order_ne_zero_iff_constCoeff_eq_zero.mp hn
    norm_num [g.sign,h.sign] at he
  rw [X_pow_dvd_iff,←nat_le_order_iff,order_mul,hv,zero_add] at ht
  exact X_pow_dvd_iff.mpr (nat_le_order_iff.mp ht)

lemma linearize (g h:Lens a b) {n:ℕ} (hu:X^n∣g.u-h.u) :
    X^(n+1)∣ghost g-ghost h-D (g.u-h.u):=by
  have hv:IsUnit g.v:=isUnit_iff_constantCoeff.mpr (by rw [g.sign];exact isUnit_one)
  have he:g.v*(ghost g-ghost h-D (g.u-h.u))=
      -((g.v-h.v)*ghost h+D (g.u-h.u)*(g.v-1)):=by
    rw [D_sub]
    linear_combination g.ghost_eq - h.ghost_eq
  have h1:X ∣ g.v-1:=X_dvd_iff.mpr (by simp [g.sign])
  have h2:X ∣ ghost h:=X_dvd_iff.mpr h.ghost_base
  apply (IsUnit.dvd_mul_left hv).mp
  rw [he,pow_succ]
  exact dvd_neg.mpr (dvd_add (mul_dvd_mul (v_small _ _ hu) h2) (mul_dvd_mul (D_small hu) h1))

lemma tangent (g h:Lens a b) {n i:ℕ} (hu:X^n∣g.u-h.u) (hi:i≤n) :
    coeff i (ghost g)-coeff i (ghost h)=i*(coeff i g.u-coeff i h.u):=by
  have he:=X_pow_dvd_iff.mp (linearize _ _ hu) i (by omega)
  rw [map_sub,map_sub,D_coeff,map_sub,sub_eq_zero] at he
  exact he

lemma agrees (g h:Lens a b) (n:ℕ) (hh:∀i<n,coeff i (ghost g)=coeff i (ghost h)) :
    X^n∣g.u-h.u:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    have hk:=ih (fun i hi=>hh i (by omega))
    have hn:coeff n g.u=coeff n h.u:=by
      by_cases he:n=0
      · rw [he,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,g.base,h.base]
      have hu:=tangent _ _ hk (le_refl _)
      rw [hh n (by omega),sub_self,eq_comm,mul_eq_zero] at hu
      exact sub_eq_zero.mp (hu.resolve_left (Nat.cast_ne_zero.mpr he))
    rw [X_pow_dvd_iff]
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact X_pow_dvd_iff.mp hk i h'
    rw [h',map_sub,hn,sub_self]

def Criterion (a b:ℤ) (f:ℤ⟦X⟧) :=
  ∀(g:Lens a b) (n:ℕ), 0<n → (∀i<n, coeff i (ghost g)=coeff i f) →
    (n:ℤ)∣coeff n f-coeff n (ghost g)

theorem shoot {f:ℤ⟦X⟧} (hf:constantCoeff f=0) (Crt:Criterion a b f) :
    ∃g:Lens a b,ghost g=f:=by
  have h (n:ℕ):∃g:Lens a b,∀i<n,coeff i (ghost g)=coeff i f:=by
    induction n with
    | zero=>
      obtain ⟨g,_⟩:=through a b (u:=0) (map_zero _)
      exact ⟨g,by intro i hi;omega⟩
    | succ n ih=>
      obtain ⟨g,hg⟩:=ih
      by_cases hn:n=0
      · refine ⟨g,?_⟩
        intro i hi
        rw [show i=0 by omega,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
          g.ghost_base,hf]
      obtain ⟨c,hc⟩:=Crt g n (by omega) hg
      obtain ⟨r,hr⟩:=through a b (u:=g.u+C c*X^n) (by simp [g.base,zero_pow hn])
      have hd:X^n ∣ r.u-g.u := by rw [hr,add_sub_cancel_left];exact dvd_mul_left _ _
      refine ⟨r,?_⟩
      intro i hi
      have ht:=tangent _ _ hd (Nat.le_of_lt_succ hi)
      rw [hr,map_add,coeff_C_mul_X_pow] at ht
      by_cases he:i=n
      · subst i
        rw [ite_eq_left rfl] at ht
        linear_combination ht-hc
      rw [ite_eq_right he,hg i (by omega)] at ht
      linear_combination ht
  choose g hg using h
  let u:=PowerSeries.mk (fun n=>coeff n (g (n+1)).u)
  have hu:constantCoeff u=0:=by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp only [u,coeff_mk,coeff_zero_eq_constantCoeff_apply,base]
  obtain ⟨r,hr⟩:=through a b hu
  refine ⟨r,?_⟩
  ext n
  have hd:X^(n+1)∣r.u-(g (n+1)).u:=by
    rw [hr,X_pow_dvd_iff]
    intro i hi
    have ha:=agrees (g (i+1)) (g (n+1)) (i+1) (fun j hj=>
      (hg (i+1) j hj).trans (hg (n+1) j (by omega)).symm)
    have hb:=X_pow_dvd_iff.mp ha i (by omega)
    rw [map_sub] at hb
    rw [map_sub]
    simpa only [u,coeff_mk] using hb
  have ht:=tangent _ _ hd (i:=n) (by omega)
  have he:=X_pow_dvd_iff.mp hd n (by omega)
  rw [map_sub] at he
  rw [he,mul_zero,sub_eq_zero] at ht
  exact ht.trans (hg _ n (by omega))


variable {p:ℕ} [fp:Fact p.Prime]

lemma principal {r:ℤ_[p]} (h:PadicInt.toZMod r=0) : (p:ℤ_[p])∣r:=by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h
  exact h

lemma unit_local {n:ℕ} (h:¬p∣n) : IsUnit (n:ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (fp.out.coprime_iff_not_dvd.mpr h))

lemma denominator (j:ℕ) : (j+1:ℤ_[p])∣(p:ℤ_[p])^j:=by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [←Nat.cast_succ,Nat.succ_eq_add_one]
    by_cases he:p∣j+1
    · obtain ⟨k,hk⟩:=he
      have hk0:0<k:=Nat.pos_of_ne_zero (fun h=>by rw [h,mul_zero] at hk;omega)
      have hk1:k<j+1:=by rw [hk];simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right fp.out.one_lt hk0
      have hk2:k-1<j:=by omega
      have e:=ih (k-1) hk2
      rw [←Nat.cast_succ,show (k-1).succ=k by omega] at e
      rw [hk,Nat.cast_mul]
      apply dvd_trans _ (pow_dvd_pow (p:ℤ_[p]) (Nat.le_of_lt_succ hk1))
      rw [show (p:ℤ_[p])^k=(p:ℤ_[p])*(p:ℤ_[p])^(k-1) by rw [←pow_succ',show k-1+1=k by omega]]
      exact mul_dvd_mul (dvd_refl _) e
    exact (unit_local he).dvd

lemma of_all_p {n:ℕ} (hp:0<n) {z:ℤ}
    (h:∀p:ℕ,∀[Fact p.Prime],(n:ℤ_[p])∣(z:ℤ_[p])) : (n:ℤ)∣z:=by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hn:n=1
    · simp [hn]
    obtain ⟨p,hp',k,hk⟩:=Nat.exists_prime_and_dvd hn
    let _ : Fact p.Prime:=⟨hp'⟩
    have hk0:0<k:=Nat.pos_of_ne_zero (fun he=>by rw [he,mul_zero] at hk;omega)
    have hk1:k<n:=by rw [hk];simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp'.one_lt hk0
    have hz:(p:ℤ_[p])∣(z:ℤ_[p]):=by
      apply dvd_trans _ (h p)
      rw [hk,Nat.cast_mul]
      exact dvd_mul_right _ _
    have hz':(p:ℤ)∣z:=by simpa only [pow_one] using
      (PadicInt.pow_p_dvd_int_iff (p:=p) 1 z).mp (by simpa only [pow_one] using hz)
    obtain ⟨w,rfl⟩:=hz'
    rw [hk,Nat.cast_mul]
    refine mul_dvd_mul (dvd_refl _) (ih k hk1 hk0 ?_)
    intro q fq
    have hh:=h q
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast] at hh
    obtain ⟨x,hx⟩:=hh
    rw [mul_assoc] at hx
    exact ⟨x,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp'.ne_zero) hx⟩

#print axioms denominator
#print axioms of_all_p
#print axioms linearize
#print axioms agrees
#print axioms shoot
end Lens
end DotsCurve.Loom.Jacobi
end
