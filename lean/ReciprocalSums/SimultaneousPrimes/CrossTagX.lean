import ReciprocalSums.SimultaneousPrimes.CrossSeedX
import ReciprocalSums.Diophantine.AnchorOrbit

/-! the simultaneous-prime construction. Dyadic anchor on the same point as the geometric restoration.
Only the parities and orders required by this implication enter the proof. -/
namespace ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 650000
open ReciprocalSums.Binary

def Anchored (K : ℚ) : Prop :=
  ∃ x : Fin 5 → ℚ, (∀ i, 0 < x i) ∧ (∑ i, x i) * (∑ i, (x i)⁻¹) = K ∧
    x 0 ≠ x 1 ∧ v (x 0) = -1 ∧ v (x 1) = -1 ∧ v (x 4) = 0 ∧
    0 < v (x 2) ∧ 0 < v (x 3) ∧ v (x 2) ≠ v (x 3)

private theorem divide {x y : ℚ} {a b : ℤ} (hx : Val x a) (hy : Val y b) :
    Val (x/y) (a-b) :=
  ⟨div_ne_zero hx.nz hy.nz,
   (padicValRat.div hx.nz hy.nz).trans (congrArg₂ (· - ·) hx.eq hy.eq)⟩

private theorem vu {p A B Z Y u : ℚ} (hit : Hit p A B Z Y u)
    (hp : Val p 0) (hA : Val A 4) (hodd : ∃ n : ℤ, v (Z-A) = n+n+1) : Val u 2 := by
  obtain ⟨hz,_,he,_⟩ := hit
  obtain ⟨n,hn⟩ := hodd
  have hu : u ≠ 0 := by
    intro hf
    rw [hf] at he
    norm_num at he
    exact hz.ne' he
  have hv : Val u (v u) := ⟨hu,rfl⟩
  have hZ : Val Z (0+(v u+v u)) := by
    rw [he]
    exact hp.times hv.sq
  refine ⟨hu, ?_⟩
  by_contra hn2
  rcases lt_or_gt_of_ne hn2 with h|h
  · have h' := (hZ.diff hA (by omega)).eq
    omega
  · have h' := (hA.below hZ (by omega)).eq
    omega

private theorem v1 : Val (1:ℚ) 0 := ⟨one_ne_zero,padicValRat.one⟩

private theorem v4 : Val 4 2 := by
  have h := Binary.two.sq
  norm_num at h
  exact h

/-- The two valuations in the second pair have odd sum. Thus the
    valuation of the sum is the smaller one; no square root choices
    or unit congruences are needed. -/
private theorem second_pair {x y : ℚ} {m j : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : Val (x+y) (2+(m+m+1))) (hi : Val (x⁻¹+y⁻¹) (0-(j+j)))
    (hm : 4 < m+m+1) :
    0 < v x ∧ 0 < v y ∧ v x ≠ v y := by
  have vx : Val x (v x) := ⟨hx,rfl⟩
  have vy : Val y (v y) := ⟨hy,rfl⟩
  have h := ((vx.times vy).times hi).eq
  rw [show x*y*(x⁻¹+y⁻¹) = x+y by
    rw [mul_add,mul_right_comm, mul_inv_cancel₀ hx, one_mul,
      mul_assoc,mul_inv_cancel₀ hy,mul_one,add_comm], hs.eq] at h
  have hne : v x ≠ v y := by omega
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have hm' := (vx.lower vy hxy).eq
    rw [hs.eq] at hm'
    omega
  · have hm' := (vy.lower vx hyx).eq
    rw [add_comm y x,hs.eq] at hm'
    omega

private theorem gap {p A Z u J c : ℚ} {m : ℤ}
    (hp : Val p 0) (hA : Val A 4) (hu : Val u 2) (hj : Val J 0)
    (hz : Z = p * u^2) (hza : Z < A)
    (ho : v (Z-A) = m+m+1)
    (ha : J*A = p*(J-(c+4))) :
    4 < m+m+1 ∧ Val (J*(1-u^2)-4-c) (m+m+1) := by
  have hv : Val Z 4 := by rw [hz]; exact hp.times hu.sq
  have hd : Val (Z-A) (m+m+1) := ⟨sub_ne_zero.mpr hza.ne,ho⟩
  constructor
  · by_contra he
    have hw := (hd.below hv (by omega)).eq
    rw [sub_sub_cancel, hA.eq] at hw
    omega
  · have hd' := divide (hj.times hd.minus) hp
    have heq : J * (-(Z-A)) / p = J*(1-u^2)-4-c := by
      apply (div_eq_iff hp.nz).mpr
      linear_combination ha - J*hz
    rw [heq] at hd'
    simpa only [zero_add,sub_zero] using hd'

theorem anchored {K J u p A E Z Y c : ℚ} {j : ℤ} (out : Ready K J u c p)
    (hit : Hit p A E Z Y u) (hp : Val p 0) (hA : Val A 4)
    (hodd : ∃ n : ℤ, v (Z-A) = n+n+1) (hj : Val J 0)
    (hc : Val c 0) (hpm : Val (1-p) (j+j)) (ha' : J*A = p*(J-(c+4))) :
    Anchored K := by
  obtain ⟨x,hx,hs,ha,hb,ht,hL,hM⟩ := out
  have hu := vu hit hp hA hodd
  have hD := hj.times (v1.diff hu.sq (by decide))
  have hK := hD.diff v4 (by decide)
  obtain ⟨m,hm⟩ := hodd
  obtain ⟨hm',hd⟩ := gap hp hA hu hj hit.2.2.1 hit.2.1 hm ha'
  refine ⟨x,hx,hs,?_,?_,?_,?_,?_⟩
  · intro he
    apply mul_ne_zero hj.nz hu.nz
    rw [ha,hb] at he
    linear_combination he
  · rw [ha]
    exact (divide (hj.times (v1.lower hu (by decide))) Binary.two).eq
  · rw [hb]
    exact (divide (hj.times (v1.diff hu (by decide))) Binary.two).eq
  · rw [ht]
    exact (v1.lower (divide v4 hK) (by decide)).eq
  · refine second_pair (j:=j) (hx 2).ne' (hx 3).ne' ?_ ?_ hm'
    · rw [hL]
      simpa only [zero_add,sub_zero] using divide (v4.times hd) (hc.times hK)
    · rw [hM]
      exact divide hc hpm

/-- An arbitrary even exponent j+j suffices here. -/
theorem crossing_anchor {K a b r s Z Y u w : ℚ} {j : ℤ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s) (ht : 0 < T K a b r s)
    (va : Val a 0) (vb : Val b 2) (vr : Val r 0) (vs : Val s 0)
    (vU : Val (s-r) (j+j)) (vt : Val (T K a b r s) 0) (vp : Val (P K a b r s) 4)
    (point : Reading K a b r s Z Y u w) : Anchored K := by
  have vB : Val (B a b) 0 := va.sq.below vb.sq (by decide)
  have vn : Val (N a b r s) 0 := (va.sq.times vr).below (vb.sq.times vs) (by decide)
  refine anchored (j:=j) (crossing ha hab hr hrs ht point)
    (point.hit ha hab hr hrs) ?_ ?_ ?_ ?_ ?_ ?_ (left_relation ha hab hr hrs ht)
  · exact divide vr vs
  · exact divide (vr.times vp) ((va.sq.times vs).times vt)
  · have vw : Val w (v w) := ⟨point.second_ne,rfl⟩
    have hd := (((((Binary.two.minus.times vr).times vs).times vU).times vn).times vw.sq).eq
    refine ⟨v w+j,?_⟩
    rw [point.second,hd]
    omega
  · exact divide vt (vB.times vn)
  · exact divide vB va.sq
  · rw [show 1-r/s = (s-r)/s by have hs := vs.nz; field_simp]
    simpa only [sub_zero] using divide vU vs

end ReciprocalSums.CrossX
