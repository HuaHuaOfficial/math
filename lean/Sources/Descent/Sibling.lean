import ReceiverPrimitive

/-! Coherent lifts and exact sibling coordinates in level 2^m. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])
variable {I : Ideal A} {u : ℤ_[2]} {c : ℤ} {Y : A}

theorem choose_j (hY : IsUnit (diff o e u Y)) (c : ℤ) (m : ℕ) :
    ∃ j : ℤ, (2:ℤ_[2])^m ∣ diff o e u (-(c:A)+j*Y) := by
  obtain ⟨t,ht⟩ := ((hY.map (red m)).dvd :
    red m (diff o e u Y) ∣ -red m (diff o e u (-(c:A))))
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective t
  refine ⟨j,?_⟩
  rw [← red_zero,show diff o e u (-(c:A)+j*Y) =
    diff o e u (-(c:A)) + j*diff o e u Y by
      simp only [diff,map_add,map_mul,map_intCast];ring,
    map_add,map_mul,map_intCast,hj,mul_comm t,← ht,add_neg_cancel]

theorem coe_Y (hd : 2∣N) (hi : Clean I 2)
    (h : Coordinates I c Y) (hu : IsUnit u)
    {j : ℤ} {m : ℕ} (hm : 1 ≤ m) (hj : (2:ℤ_[2])^m ∣ diff o e u (-(c:A)+j*Y)) :
    red 1 (e (o.twin (-(c:A)+j*Y))) = 1 := by
  have hj' := (red_zero 1 _).mpr (dvd_trans (pow_dvd_pow _ hm) hj)
  have hY := red_one (diff_Y o e hd hi h hu)
  obtain ⟨x,hx,hx',hr⟩ := split_one o e hd hi u hu 0 1
  obtain ⟨r,s,rfl⟩ := (h x).mp hx
  rw [diff_pair,map_add,map_mul,map_mul,diff_X o e c hu,mul_zero,zero_add,hY,mul_one] at hx'
  rw [show diff o e u (-(c:A)+j*Y) =
    diff o e u (-(c:A)) + j*diff o e u Y by
      simp only [diff,map_add,map_mul,map_intCast];ring,
    map_add,map_mul,diff_X o e c hu,hY,zero_add,mul_one] at hj'
  simp only [map_add,map_mul,map_intCast] at hr ⊢
  rw [map_intCast] at hj' hx'
  rw [hx',zero_mul,add_zero] at hr
  rw [hj',zero_mul,add_zero]
  exact (by decide : ∀ a b : ZMod 2, a*b=1 → b=1) _ _ hr

theorem shift_unit (hu : IsUnit u) (n : ℕ) : IsUnit (u+2^(n+1)) := by
  apply odd_unit
  rw [even_iff,map_sub,map_one,sub_eq_zero]
  change red 1 (u+_) = _
  have ha : red 1 ((2:ℤ_[2])^(n+1)) = 0 := (red_zero 1 _).mpr (pow_dvd_pow _ (by omega))
  rw [map_add,red_one hu,ha,add_zero]

theorem shift (hd : 2∣N) (hi : Clean I 2) (h : Coordinates I c Y)
    (hu : IsUnit u) {j : ℤ} (hj : (2:ℤ_[2])^(n+2) ∣ diff o e u (-(c:A)+j*Y)) :
    (2:ℤ_[2])^(n+2) ∣ diff o e (u+2^(n+1)) (-(c:A)+((j+2^(n+1):ℤ):A)*Y) := by
  have hu' := shift_unit hu n
  have hy := diff_Y o e hd hi h hu'
  have he := coe_Y o e hd hi h hu (by omega) hj
  have hc : (2:ℤ_[2]) ∣ diff o e (u+2^(n+1)) Y-e (o.twin (-(c:A)+j*Y)) := by
    rw [even_iff,map_sub,sub_eq_zero]
    exact (red_one hy).trans he.symm
  convert dvd_add hj (show (2:ℤ_[2])^(n+2) ∣
    (2:ℤ_[2])^(n+1)*(diff o e (u+2^(n+1)) Y-e (o.twin (-(c:A)+j*Y))) by
      rw [pow_succ 2 (n+1)];exact mul_dvd_mul_left _ hc) using 1
  simp only [diff,map_add,map_mul,map_intCast];push_cast;ring

theorem lattice_basis (h : Coordinates I c Y) (hY : IsUnit (diff o e u Y))
    {j : ℤ} {m : ℕ} (hj : (2:ℤ_[2])^m ∣ diff o e u (-(c:A)+j*Y)) (x : A) :
    x∈H o e I m u ↔ ∃ r s : ℤ, x=r*(-(c:A)+j*Y)+s*(2^m*Y) := by
  have ht (r s : ℤ) : diff o e u (r*(-(c:A))+s*Y) =
      r*diff o e u (-(c:A)+j*Y) + ((s-r*j:ℤ):ℤ_[2])*diff o e u Y := by
    simp only [diff,map_add,map_mul,map_intCast];push_cast;ring
  have hm (r s : ℤ) : (r*(-(c:A))+s*Y)∈H o e I m u ↔ (2:ℤ)^m ∣ s-r*j := by
    change (_ ∧ (2:ℤ_[2])^m ∣ _) ↔ _
    rw [and_iff_right ((h _).mpr ⟨r,s,rfl⟩),ht,dvd_add_right (dvd_mul_of_dvd_right hj _),
      unit_factor hY,← red_zero,map_intCast,CharP.intCast_eq_zero_iff]
    push_cast; rfl
  constructor
  · intro hx
    obtain ⟨r,s,rfl⟩ := (h x).mp hx.1
    obtain ⟨a,ha⟩ := (hm r s).mp hx
    refine ⟨r,a,?_⟩
    rw [show s=2^m*a+r*j by omega];push_cast;ring
  rintro ⟨r,s,rfl⟩
  convert (hm r (2^m*s+r*j)).mpr (by rw [add_sub_cancel_right];exact dvd_mul_right _ _) using 1
  push_cast;ring

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.shift
#print axioms DotsCurve.Center.Receiver.CM.Tate.lattice_basis