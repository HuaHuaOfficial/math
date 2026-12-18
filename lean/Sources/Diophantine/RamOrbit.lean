import ReceiverTateFinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Red94. Compute the full different of one antisymmetric cyclic orbit from
the first half of its finite differences. No ramification filtration, trace
bound or integrality after Fourier inversion is taken as an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.Tate.Orbit
open scoped Classical
open IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {n : ℕ} {r : ℝ} {π : M (n+1) → K₂}

private theorem small_radius (he : r^(2^(n+1):ℕ)=1/2) : r<1 := by
  by_contra! h
  have hk : 1≤r^(2^(n+1):ℕ) := one_le_pow₀ h
  linarith

private theorem jump_two (hr : 0<r) (he : r^(2^(n+1):ℕ)=1/2)
    (hf : ∀ i:ℕ, i<2^n → ∀ t, ‖iterGap i π t‖=r^(1+2*i))
    (ha : ReverseSign π) (k:ℕ) (hk:k≤n) (t:M (n+1)) :
    ‖π (t+2^k)-π t‖=r^(1+2*2^k:ℕ) := by
  have h0 (s) : ‖π s‖=r := by
    simpa only [diff_zero,mul_zero,add_zero,pow_one] using hf 0 (by positivity) s
  rcases hk.eq_or_lt with h|h
  · subst k
    rw [ha t,show -π t-π t= -(2*π t) by ring,norm_neg,norm_mul,two_norm,h0,
      show (1+2*2^n:ℕ)=2^(n+1)+1 by ring,pow_succ r,he]
  have hlt := small_radius he
  have hb : Bdd π := fun s=>(h0 s).trans_le hlt.le
  have hd := hf _ (Nat.pow_lt_pow_right (by decide : 1 < 2) h) t
  have hs : (1:ℝ)/2<‖iterGap (2^k) π t‖ := by
    rw [hd,←he]
    apply pow_lt_pow_right_of_lt_one₀ hr hlt
    rw [pow_succ' (2:ℕ) n]
    have := Nat.pow_lt_pow_right (by decide : 1<2) h
    omega
  exact (norm_stays (((NearPow hb k).symm t).trans_lt hs)).trans hd

private theorem repeated {s : M (n+1)} {c:ℝ} (hc:0<c)
    (h : ∀ t, ‖π (t+s)-π t‖<c) (a:ℕ) (t:M (n+1)) :
    ‖π (t+a*s)-π t‖<c := by
  induction a with
  | zero => simpa using hc
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,
      ←sub_add_sub_cancel (π (t+a*s+s)) (π (t+a*s)) (π t)]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h _) ih)

theorem jumps (hr : 0<r) (he : r^(2^(n+1):ℕ)=1/2)
    (hf : ∀ i:ℕ, i<2^n → ∀ t, ‖iterGap i π t‖=r^(1+2*i))
    (ha : ReverseSign π) (j:M (n+1)) (hj:j≠0) (t:M (n+1)) :
    ‖π (t+j)-π t‖=r^(1+2*2^(multiplicity 2 j.val):ℕ) := by
  obtain ⟨k,b,⟨a,rfl⟩,hb⟩ := Nat.exists_eq_two_pow_mul_odd (mt (ZMod.val_eq_zero j).mp hj)
  have hk : k≤n := by
    have h := j.val_lt
    rw [hb] at h
    by_contra! h'
    have hs := Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤k by omega)
    exact h.not_ge (hs.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hv : multiplicity 2 j.val=k := by
    rw [hb,Nat.multiplicity_mul (p:=2) (a:=2^k) (b:=2*a+1) (by positivity) (by omega),
      Nat.multiplicity_prime_pow (p:=2),
      multiplicity_eq_zero_of_not_dvd (Nat.not_two_dvd_bit1 _),add_zero]
  have hs (x:M (n+1)) : ‖π (x+2^(k+1))-π x‖<r^(1+2*2^k:ℕ) := by
    rcases hk.eq_or_lt with hh|hh
    · rw [hh]
      have hz : (2:M (n+1))^(n+1)=0 := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^(n+1)))
      rw [hz,add_zero,sub_self,norm_zero]
      positivity
    rw [jump_two hr he hf ha (k+1) hh x]
    apply pow_lt_pow_right_of_lt_one₀ hr (small_radius he)
    rw [pow_succ (2:ℕ) k]
    have : 0 < 2^k := by positivity
    omega
  have hu : j=2^k+a*2^(k+1) := by
    calc
      j = (j.val:M (n+1)) := (ZMod.natCast_zmod_val j).symm
      _ = _ := by rw [hb]; push_cast; ring
  have hd := jump_two hr he hf ha k hk t
  rw [hv,←hd,hu,←add_assoc]
  apply norm_stays
  rw [sub_sub_sub_cancel_right]
  rw [hd]
  exact repeated (by positivity) hs a _

private def weight (j:ℕ) := if j=0 then (0:ℕ) else 2*2^(multiplicity 2 j)

private theorem double (j:ℕ) : weight (2*j)=2*weight j := by
  by_cases h:j=0
  · simp [weight,h]
  simp only [weight,ite_eq_right h,ite_eq_right (mul_ne_zero (by decide : (2:ℕ)≠0) h),
    Nat.multiplicity_mul (p:=2) (by decide : (2:ℕ)≠0) h,
    Nat.multiplicity_self (by decide : 1 < 2),pow_add,pow_one]

private theorem pair (N:ℕ) :
    ∑ j ∈ Finset.range (2*N),weight j = 2*(∑ j ∈ Finset.range N,weight j)+2*N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ho : weight (2*N+1)=2 := by
      simp [weight,multiplicity_eq_zero_of_not_dvd (Nat.not_two_dvd_bit1 N)]
    rw [show 2*(N+1)=2*N+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,double,ho,
      Finset.sum_range_succ]
    ring

private theorem sum_weight (N:ℕ) : ∑ j ∈ Finset.range (2^N),weight j = N*2^N := by
  induction N with
  | zero => simp [weight]
  | succ N ih => rw [pow_succ',pair,ih];ring

theorem total (N:ℕ) :
    (∑ j ∈ (Finset.univ : Finset (ZMod (2^N))).erase 0,
      (1+2*2^(multiplicity 2 j.val):ℕ)) + 1 = 2^N*(N+1) := by
  have hh : (∑ j : ZMod (2^N), weight j.val) = N*2^N := by
    rw [← sum_weight]
    refine Finset.sum_bij (fun j _=>j.val) (fun j _=>Finset.mem_range.mpr j.val_lt)
      (fun _ _ _ _ h=>ZMod.val_injective _ h) ?_ (fun _ _=>rfl)
    exact fun j hj=>⟨(j:ZMod (2^N)),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  let s := (Finset.univ : Finset (ZMod (2^N))).erase 0
  have hc : s.card+1=2^N := by
    unfold s
    rw [Finset.card_erase_add_one (Finset.mem_univ (0:ZMod (2^N))),Finset.card_univ,ZMod.card]
  have hw : ∑ j∈s, 2*2^(multiplicity 2 j.val) = N*2^N := by
    rw [←hh,←Finset.sum_erase Finset.univ (f:=fun j:ZMod (2^N)=>weight j.val)
      (a:=0) (by simp [weight])]
    exact Finset.sum_congr rfl fun j hj=>by
      rw [weight,ite_eq_right (mt (ZMod.val_eq_zero j).mp (Finset.mem_erase.mp hj).1)]
  rw [Finset.sum_add_distrib,hw,Finset.sum_const,smul_eq_mul,mul_one]
  change s.card+N*2^N+1=2^N*(N+1)
  rw [add_right_comm,hc]
  ring

theorem different (hr : 0<r) (he : r^(2^(n+1):ℕ)=1/2)
    (hf : ∀ i:ℕ, i<2^n → ∀ t, ‖iterGap i π t‖=r^(1+2*i))
    (ha : ReverseSign π) (t:M (n+1)) :
    ‖∏ j ∈ Finset.univ.erase t, (π t-π j)‖=(1/2:ℝ)^(n+2)/r := by
  let s := (Finset.univ : Finset (M (n+1))).erase 0
  rw [norm_prod]
  have h : (∏ j∈Finset.univ.erase t, ‖π t-π j‖) =
      ∏ j∈s,r^(1+2*2^(multiplicity 2 j.val):ℕ) := by
    symm
    refine Finset.prod_bij (fun j _=>t+j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨by simpa using (Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
    · exact fun _ _ _ _ h=>add_left_cancel h
    · intro j hj
      exact ⟨j-t,Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hj).1,
        Finset.mem_univ _⟩,add_sub_cancel _ _⟩
    · intro j hj
      exact (jumps hr he hf ha j (Finset.mem_erase.mp hj).1 t).symm.trans (norm_sub_rev _ _)
  rw [h,Finset.prod_pow_eq_pow_sum,eq_div_iff hr.ne',←pow_succ]
  unfold s
  rw [total,pow_mul,he]

#print axioms jumps
#print axioms total
#print axioms different
end DotsCurve.Center.Receiver.CM.Tate.Orbit
