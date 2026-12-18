import DotsModelLanding
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Red51. Actual parabolic transfer at a prime q = 1 mod N.  Normalize
the first column of a Hecke representative times a cusp matrix, retaining
its second row modulo N.  At least one branch has multiplier q^2. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace DotsMod.Cusp
open UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped MatrixGroups Topology Classical

variable {N q : ℕ} [Fact q.Prime]

def big (q : ℕ) (a c : ℤ) : ℕ :=
  if (q:ℤ) ∣ a ∧ (q:ℤ) ∣ c then q else 1

/-- The bounded representative is deliberately not reduced at infinity:
the right column is adjusted by a multiple of q-1 to preserve Gamma0(N). -/
theorem split_column (hq : (N:ℤ) ∣ (q:ℤ)-1)
    (a b c d : ℤ) (h : a*d-b*c=q) :
    ∃ u v w x r e : ℤ, u*x-v*w=1 ∧ 0<e ∧ (big q a c:ℤ)*e=q ∧
      u*(big q a c:ℤ)=a ∧ w*(big q a c:ℤ)=c ∧
      u*r+v*e=b ∧ w*r+x*e=d ∧ (N:ℤ) ∣ c-w ∧ (N:ℤ) ∣ d-x := by
  have hp := (Fact.out : q.Prime)
  have hp' : (0:ℤ) < q := by exact_mod_cast hp.pos
  by_cases hd : (q:ℤ) ∣ a ∧ (q:ℤ) ∣ c
  · obtain ⟨u,hu⟩ := hd.1
    obtain ⟨w,hw⟩ := hd.2
    have h₀ : u*d-b*w=1 := by
      apply mul_left_cancel₀ hp'.ne'
      rw [hu,hw] at h
      linear_combination h
    have h₁ : (N:ℤ) ∣ c-w := by
      rw [hw,← sub_one_mul]
      exact dvd_mul_of_dvd_left hq _
    have hq₁ : big q a c=q := ite_eq_left hd
    exact ⟨u,b,w,d,0,1,h₀,one_pos,by simp [hq₁],by rw [hq₁,hu,mul_comm],
      by rw [hq₁,hw,mul_comm],by ring,by ring,h₁,by simp⟩
  have hg : Int.gcd a c ∣ q := by
    rw [← Int.natCast_dvd_natCast, ← h]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hg1 : Int.gcd a c = 1 := by
    refine ((Nat.dvd_prime hp).mp hg).resolve_right fun he => hd ?_
    rw [← he]
    exact ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
  let U := Int.gcdA a c
  let V := Int.gcdB a c
  have hbez : a*U+c*V=1 := by
    rw [show a*U+c*V = (Int.gcd a c:ℤ) from (Int.gcd_eq_gcd_ab _ _).symm,hg1,Int.natCast_one]
  let x := d-((q:ℤ)-1)*U
  let v := b+((q:ℤ)-1)*V
  have h₀ : a*x-v*c=1 := by
    dsimp only [x,v]
    linear_combination h - ((q:ℤ)-1)*hbez
  let r := b*x-v*d
  refine ⟨a,v,c,x,r,q,h₀,hp',by simp [big,hd],by simp [big,hd],by simp [big,hd],?_,?_,
    by simp,?_⟩
  · dsimp only [r]
    linear_combination b*h₀ - v*h
  · dsimp only [r]
    linear_combination d*h₀ - x*h
  · dsimp only [x]
    rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_left hq _

def make (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩

theorem det (γ : SL(2,ℤ)) :
    γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  exact h

theorem row (κ γ : SL(2,ℤ)) :
    (κ*γ⁻¹) 1 0 = κ 1 0 * γ 1 1 - κ 1 1 * γ 1 0 := by
  rw [SL2_inv_expl,coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change κ 1 0 * γ 1 1 + κ 1 1 * (-γ 1 0) = _
  ring

theorem stays {γ : SL(2,ℤ)} {u v w x c d : ℤ} {h : u*x-v*w=1}
    (hcd : c*γ 1 1=d*γ 1 0) (hc : (N:ℤ) ∣ c-w) (hd : (N:ℤ) ∣ d-x) :
    (N:ℤ) ∣ (make u v w x h * γ⁻¹) 1 0 := by
  rw [row]
  change (N:ℤ) ∣ w*γ 1 1-x*γ 1 0
  rw [show w*γ 1 1-x*γ 1 0 = (d-x)*γ 1 0 - (c-w)*γ 1 1 by linear_combination hcd]
  exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hc _)

def mult (q : ℕ) (γ : SL(2,ℤ)) : Option (Fin q) → ℕ
  | none => big q (q*γ 0 0) (γ 1 0)
  | some i => big q (γ 0 0+i.val*γ 1 0) (q*γ 1 0)

theorem mult_pos (γ : SL(2,ℤ)) (i : Option (Fin q)) : 0 < mult q γ i := by
  have h := (Fact.out : q.Prime).pos
  cases i <;> dsimp only [mult,big] <;> split <;> omega

theorem full_branch (γ : SL(2,ℤ)) (q : ℕ) [Fact q.Prime] :
    ∃ i : Option (Fin q), mult q γ i = q := by
  by_cases hc : (q:ℤ) ∣ γ 1 0
  · refine ⟨none,?_⟩
    dsimp only [mult,big]
    exact ite_eq_left ⟨dvd_mul_right _ _,hc⟩
  have h : (γ 1 0 : ZMod q) ≠ 0 := by
    intro e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    exact hc e
  let t : ZMod q := -(γ 0 0:ZMod q) / γ 1 0
  let i : Fin q := ⟨t.val,t.val_lt⟩
  refine ⟨some i,?_⟩
  dsimp only [mult,big]
  refine ite_eq_left ⟨?_,dvd_mul_right _ _⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  change (γ 0 0:ZMod q)+(t.val:ZMod q)*γ 1 0=0
  rw [ZMod.natCast_zmod_val]
  dsimp only [t]
  rw [div_mul_cancel₀ _ h,add_neg_cancel]

theorem large_sum (q : ℕ) [Fact q.Prime] (γ : SL(2,ℤ)) :
    q*q+q ≤ ∑ i, (mult q γ i)^2 := by
  obtain ⟨j,hj⟩ := full_branch γ q
  let s := (Finset.univ : Finset (Option (Fin q))).erase j
  have hs : s.card = q := by
    simp [s,Finset.card_erase_of_mem,Fintype.card_option]
  have hq : q ≤ ∑ i ∈ s, (mult q γ i)^2 := by
    calc
      q = ∑ _i ∈ s, 1 := by simp [hs]
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ (mult_pos γ i).ne')
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),hj,pow_two]
  exact Nat.add_le_add_left hq _

end DotsMod.Cusp
#print axioms DotsMod.Cusp.split_column
#print axioms DotsMod.Cusp.large_sum
