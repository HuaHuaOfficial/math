import Mathlib

/-!
# The nilpotence length of a norm-one action in characteristic two

An elementary abelian 2-group with a cyclic action of order dividing
m=2^k is written multiplicatively. If the norm is trivial, the operator
x ↦ x / σ(x) has (m−1)-st iterate zero. A single generator of the
coinvariants would give at most 2^(m−1) elements.
-/
noncomputable section
namespace AstraRay
open Function
open scoped Classical
variable {V : Type*} [CommGroup V] (F : V →* V)

def step : V →* V where
  toFun x := x/F x
  map_one' := by simp
  map_mul' x y := by rw [map_mul,mul_div_mul_comm]

theorem step_power (hs : ∀ x : V, x*x=1) (k : ℕ) (x : V) :
    (step F)^[2^k] x=x*F^[2^k] x := by
  have h (y : V) : y⁻¹=y := inv_eq_of_mul_eq_one_right (hs y)
  induction k generalizing x with
  | zero => simp [step,div_eq_mul_inv,h]
  | succ k ih =>
    rw [pow_succ,mul_two,iterate_add_apply,ih,ih]
    have hmul (n : ℕ) (u v : V) : F^[n] (u*v)=F^[n] u*F^[n] v := by
      induction n with
      | zero => rfl
      | succ n hn => rw [iterate_succ_apply',hn,map_mul,iterate_succ_apply',iterate_succ_apply']
    rw [hmul,iterate_add_apply]
    calc
      _ = x*((F^[2^k] x)*(F^[2^k] x))*(F^[2^k] (F^[2^k] x)) := by ac_rfl
      _ = _ := by rw [hs,mul_one]

theorem step_product (hs : ∀ x : V, x*x=1) (k : ℕ) (x : V) :
    (step F)^[2^k-1] x=∏ i ∈ Finset.range (2^k), F^[i] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 0 < 2^k := by positivity
    have he : 2^(k+1)-1=2^k+(2^k-1) := by rw [pow_succ];omega
    rw [he,iterate_add_apply,step_power F hs,ih,pow_succ,mul_two,Finset.prod_range_add]
    have h (j : ℕ) :
        F^[2^k] (∏ i ∈ Finset.range j, F^[i] x)=
          ∏ i ∈ Finset.range j, F^[2^k+i] x := by
      have hm (n : ℕ) : F^[n] (∏ i ∈ Finset.range j, F^[i] x)=
          ∏ i ∈ Finset.range j, F^[n+i] x := by
        induction n with
        | zero => simp
        | succ n h =>
          rw [iterate_succ_apply',h,map_prod]
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [Nat.succ_add,iterate_succ_apply']
      exact hm _
    rw [h]

theorem step_bound (hs : ∀ x : V, x*x=1) (k : ℕ)
    (hn : ∀ x, (∏ i ∈ Finset.range (2^k), F^[i] x)=1)
    (a : V) (ha : ∀ x : V, ∃ (e : Fin 2) (z : V), x=a^e.val*step F z) :
    ∃ g : (Fin (2^k-1) → Fin 2) → V, Function.Surjective g := by
  have aux (n : ℕ) : ∃ g : (Fin n → Fin 2) → V,
      ∀ x : V, ∃ (e : Fin n → Fin 2) (z : V), x=g e*(step F)^[n] z := by
    induction n with
    | zero => exact ⟨fun _ => 1,fun x => ⟨fun _ => 0,x,by simp⟩⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨fun e => a^(e 0).val*step F (g (fun i => e i.succ)),?_⟩
      intro x
      obtain ⟨i,y,hy⟩ := ha x
      obtain ⟨e,z,hz⟩ := hg y
      refine ⟨Fin.cons i e,z,?_⟩
      rw [hy,hz,map_mul,iterate_succ_apply',mul_assoc]
      simp
  obtain ⟨g,hg⟩ := aux (2^k-1)
  refine ⟨g,fun x => ?_⟩
  obtain ⟨e,z,hz⟩ := hg x
  rw [step_product F hs,hn,mul_one] at hz
  exact ⟨e,hz.symm⟩

end AstraRay
#print axioms AstraRay.step_power
#print axioms AstraRay.step_product
#print axioms AstraRay.step_bound
