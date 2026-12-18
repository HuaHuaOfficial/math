import DotsCTArtin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Period and binomial expansion of the two finite clocks

No splitting hypothesis on the Galois representation is needed. The
cutoff 2^h follows by repeatedly squaring a unipotent endomorphism on
the torsion subgroup, without dividing by any factorial or 2.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Artin

variable {M : Type} [AddCommGroup M] (V : Module.End ℤ M)

theorem fixed_pow {W : Module.End ℤ M} {x : M} (h : W x=x) (i : ℕ) :
    (W^i) x=x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ,mul_apply_eq_comp,h,ih]

theorem clock (h : ℕ) (x : M) {a c : ℕ}
    (hs : a+c ≤ h) (h₂ : (2:ℕ)^a • x=0) (hv : (V^c) x=0) :
    ((1+V)^((2:ℕ)^h)) x=x := by
  induction h generalizing x a c with
  | zero =>
    have he : x=0 := by simpa only [show a=0 by omega,pow_zero,one_smul] using h₂
    rw [he,map_zero]
  | succ h ih =>
    cases a with
    | zero =>
      have he : x=0 := by simpa only [pow_zero,one_smul] using h₂
      rw [he,map_zero]
    | succ a =>
      cases c with
      | zero =>
        have he : x=0 := hv
        rw [he,map_zero]
      | succ c =>
        let L := (1+V)^((2:ℕ)^h)
        have hL : L ((2:ℕ) • x)=(2:ℕ) • x :=
          ih _ (show a+(c+1)≤h by omega)
            (by rw [←mul_smul,←pow_succ];exact h₂) (by rw [map_nsmul,hv,smul_zero])
        have h₂' : (2:ℕ) • (L x-x)=0 := by rw [smul_sub,←map_nsmul,hL,sub_self]
        have hc : Commute (V^c) L :=
          (((Commute.one_right V).add_right (Commute.refl V)).pow_left c).pow_right _
        have hz : (1+V) ((V^c) x)=(V^c) x := by
          change (V^c) x+V ((V^c) x)=(V^c) x
          rw [←mul_apply_eq_comp V,←pow_succ',hv,add_zero]
        have hv' : (V^c) (L x-x)=0 := by
          rw [map_sub,←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp]
          exact sub_eq_zero.mpr (fixed_pow hz _)
        have hg : L (L x-x)=L x-x :=
          ih _ (show a.succ+c≤h by omega)
            (by rw [pow_succ,mul_smul,h₂',smul_zero]) hv'
        rw [map_sub] at hg
        rw [pow_succ (2:ℕ) h,pow_mul,pow_two,mul_apply_eq_comp]
        change L (L x)=x
        rw [two_smul] at h₂'
        exact sub_eq_zero.mp (by
          calc
            L (L x)-x=(L (L x)-L x)+(L x-x) := by abel
            _ = 0 := by rw [hg,h₂'])

theorem clock_mod {h p q a c : ℕ} (x : M)
    (hs : a+c≤h) (h₂ : (2:ℕ)^a • x=0) (hv : (V^c) x=0) (he : p ≡ q [MOD 2^h]) :
    ((1+V)^p) x=((1+V)^q) x := by
  have aux (r : ℕ) : ((1+V)^r) x=((1+V)^(r%(2^h))) x := by
    conv_lhs => rw [←Nat.mod_add_div r (2^h)]
    rw [pow_add,pow_mul,mul_apply_eq_comp,fixed_pow (clock V h x hs h₂ hv)]
  exact (aux p).trans ((congrArg (fun i : ℕ => ((1+V)^i) x) (show p%(2^h)=q%(2^h) from he)).trans (aux q).symm)

theorem clip {b : ℕ} (x : M) (hv : (V^(b+1)) x=0) (r : ℕ) :
    ((1+V)^r) x=∑ i ∈ Finset.range (b+1), r.choose i • (V^i) x := by
  have cutoff : ((1+V)^r) x=∑ i ∈ Finset.range (r+1),r.choose i • (V^i) x := by
    rw [add_comm 1, (Commute.one_right V).add_pow,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow,mul_one,←nsmul_eq_mul',LinearMap.smul_apply]
  rw [cutoff]
  have wide (w : ℕ) (hw : b ≤ w) :
      (∑ i ∈ Finset.range (b+1),r.choose i • (V^i) x) =
       ∑ i ∈ Finset.range (w+1),r.choose i • (V^i) x := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw))
    intro i _ hi
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))
    rw [hd,add_comm (b+1),pow_add,mul_apply_eq_comp,hv,map_zero,smul_zero]
  rw [wide (b+r) (by omega)]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)),zero_smul]

end DotsCT.Artin
#print axioms DotsCT.Artin.clock
#print axioms DotsCT.Artin.clock_mod
#print axioms DotsCT.Artin.clip