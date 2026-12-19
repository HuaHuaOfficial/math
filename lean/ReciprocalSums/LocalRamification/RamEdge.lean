import ReciprocalSums.LocalRamification.RamOrbit
import ReciprocalSums.Diophantine.HorizontalUnit

/-! The true cutoff on a full antisymmetric cycle over the dyadic
integers is exactly the order of the translated half polynomial modulo two.
No divisibility after specialization, or primitivity of a character, enters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Orbit
open scoped Classical
open PowerSeries IsLocalRing ReciprocalSums.EllipticCurves.Horizontal

variable {n : ℕ}

private def tick {R : Type} [Ring R] (a : M n → R) (t : M n) := a (t+1)-a t

private theorem moved {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (b : M n → R) (i:ℕ) (t:M n) : (tick^[i] (f ∘ b)) t = f ((tick^[i] b) t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', tick, ih, map_sub]

section
variable {K : Type} [Field K]

private def sweep (a : M (n+1) → K) (t : M (n+1)) :=
  ∑ i ∈ Finset.range (2^n), C (a (t+(i:M (n+1)))) * (1+X)^i

private theorem dyadic (h₂ : (2:K)=0) (s:ℕ) :
    (1+X : PowerSeries K)^(2^s:ℕ)=1+X^(2^s:ℕ) := by
  have ht : (2:PowerSeries K)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=K)) h₂
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,pow_mul,pow_mul,ih,add_sq,ht]; ring

private theorem wrap (h₂ : (2:K)=0) (a : M (n+1) → K)
    (ha : ∀ t, a (t+2^n)=a t) (t : M (n+1)) :
    sweep (tick a) t + X*sweep a (t+1) = X^(2^n:ℕ)*C (a t) := by
  let f (i:ℕ) := C (a (t+(i:M (n+1)))) * (1+X)^i
  have h₁ : (1+X)*sweep a (t+1) = ∑ i ∈ Finset.range (2^n), f (i+1) := by
    rw [sweep,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    unfold f
    rw [Nat.cast_succ,←add_assoc,add_right_comm t (i:M (n+1)) 1,pow_succ (1+X:PowerSeries K) i]
    ring
  have h₂' : sweep (tick a) t = sweep a (t+1) - sweep a t := by
    have hut (s:M (n+1)) : t+s+1=t+1+s := add_right_comm _ _ _
    simp only [sweep,tick,hut,map_sub,
      sub_mul,Finset.sum_sub_distrib]
  have hz : f 0 = C (a t) := by simp [f]
  have he : f (2^n) = C (a t) * (1+X^(2^n:ℕ)) := by
    simp only [f,Nat.cast_pow,Nat.cast_ofNat,ha,dyadic h₂]
  have g := (Finset.sum_range_succ' f (2^n)).symm.trans (Finset.sum_range_succ f (2^n))
  rw [← h₁,hz,he] at g
  change (1+X)*sweep a (t+1)+C (a t) = sweep a t+C (a t)*(1+X^(2^n:ℕ)) at g
  rw [h₂']
  linear_combination g

private theorem from_X (f:PowerSeries K) (j:ℕ)
    (h : order (X*f)=↑(j+1:ℕ)) : order f=↑j := by
  obtain ⟨hu,hv⟩ := order_eq_nat.mp h
  exact order_eq_nat.mpr ⟨by rwa [coeff_succ_X_mul] at hu, fun i hi=>by
    simpa only [coeff_succ_X_mul] using hv (i+1) (by omega)⟩

private theorem profile (h₂ : (2:K)=0) (k:ℕ) (a : M (n+1) → K) (j:ℕ)
    (hk : k+j+1=2^n) (ha : ∀ t, a (t+2^n)=a t)
    (hc : ∀ i:ℕ, (∀ t, (tick^[i] a) t=0) ↔ 2^n ≤ i+j) (t:M (n+1)) :
    order (sweep a t)=↑j := by
  induction k generalizing a j t with
  | zero =>
    have h₁ : ∀ u, a (u+1)=a u := fun u=>sub_eq_zero.mp ((hc 1).mpr (by omega) u)
    have hne : a (t-1)≠0 := by
      intro he
      refine (show ¬ 2^n ≤ 0+j by omega) ((hc 0).mp ?_)
      intro s
      change a s = 0
      have hstep (i:ℕ) : a (t-1+(i:M (n+1)))=0 := by
        induction i with
        | zero => simpa using he
        | succ i ih => rw [Nat.cast_succ,←add_assoc,h₁,ih]
      simpa using hstep (s-(t-1)).val
    have hz : tick a = 0 := funext fun u => sub_eq_zero.mpr (h₁ u)
    have g := wrap h₂ a ha (t-1)
    have hm : sweep (0 : M (n+1) → K) (t-1) = 0 := by simp [sweep]
    rw [hz,hm,zero_add,sub_add_cancel] at g
    apply from_X
    rw [g,order_mul,order_X_pow,order_zero_of_isUnit
      ((isUnit_iff_ne_zero.mpr hne).map C),add_zero,show 2^n=j+1 by omega]
  | succ k ih =>
    have h₁ : ∀ u, tick a (u+2^n) = tick a u := by
      intro u
      rw [tick,tick,add_right_comm u _ 1,ha,ha]
    have h₂' (i:ℕ) : (∀ u, (tick^[i] (tick a)) u=0) ↔ 2^n ≤ i+(j+1) := by
      rw [← Function.iterate_succ_apply,hc]
      omega
    have hv := order_eq_nat.mp (ih (tick a) (j+1) (by omega) h₁ h₂' (t-1))
    have g := wrap h₂ a ha (t-1)
    rw [sub_add_cancel] at g
    have low (i:ℕ) (hi:i<2^n) :
        coeff i (sweep (tick a) (t-1)) + coeff i (X*sweep a t) = 0 := by
      rw [← map_add,g]
      exact X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi
    apply from_X
    apply order_eq_nat.mpr
    constructor
    · intro he
      have ht := low (j+1) (by omega)
      rw [he,add_zero] at ht
      exact hv.1 ht
    · intro i hi
      have ht := low i (by omega)
      rwa [hv.2 _ hi,zero_add] at ht
end

private theorem res_zero (x:ℤ_[2]) : residue ℤ_[2] x=0 ↔ ‖incl x‖≤1/2 := by
  rw [residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits,incl_norm]
  refine ⟨fun h=>?_, fun h=>lt_of_le_of_lt h (by norm_num)⟩
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp h
  rw [hy,norm_mul,PadicInt.norm_p]
  simpa only [Nat.cast_ofNat,one_div] using
    (mul_le_of_le_one_right (show 0 ≤ ((2:ℕ):ℝ)⁻¹ by positivity) (PadicInt.norm_le_one y))

theorem edge_cut (b : M (n+1) → ℤ_[2]) {j:ℕ}
    (ha : ReverseSign (fun t => incl (b t)))
    (hc : Cut (fun t => incl (b t)) j (2^n)) (hj:j<2^n) :
    edgeOrder (∑ i ∈ Finset.range (2^n), C (b (i:M (n+1))) * (1+X)^i) = ↑j := by
  have h2 : (2:ResidueField ℤ_[2])=0 := by
    simpa only [map_ofNat] using (res_zero 2).mpr (by rw [map_ofNat,two_norm])
  have hper (t:M (n+1)) : residue ℤ_[2] (b (t+2^n))=residue ℤ_[2] (b t) := by
    apply sub_eq_zero.mp
    rw [← map_sub,res_zero,map_sub,show incl (b (t+2^n))= -incl (b t) from ha t,
      show -incl (b t)-incl (b t)= -(2*incl (b t)) by ring,
      norm_neg,norm_mul,two_norm,incl_norm]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  have hcut (i:ℕ) : (∀ t, (tick^[i] (residue ℤ_[2] ∘ b)) t=0) ↔ 2^n ≤ i+j := by
    rw [← hc i]
    change (∀ t, (tick^[i] (residue ℤ_[2] ∘ b)) t=0) ↔
      ∀ t, ‖(tick^[i] (incl ∘ b)) t‖≤1/2
    simp only [moved,res_zero]
  have ho := profile h2 (2^n-1-j) (residue ℤ_[2] ∘ b) j (by omega) hper hcut 0
  simpa only [edgeOrder,sweep,zero_add,Function.comp_apply,map_sum,map_mul,
    PowerSeries.map_C,map_pow,map_add,map_one,PowerSeries.map_X] using ho

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Orbit
