import DotsQuadAnchor

/- The user's ternary iteration, in homogeneous coordinates.
No positivity of the iterated points (which need not hold) is used. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace DotsLift.Binary
open DotsLift

def U (x y z : ℚ) : ℚ := x^2-y*z
def X (x y z : ℚ) : ℚ := x*(y-z)*U y z x*U z x y

variable (x y z : ℚ)
theorem sum_X :
    X x y z + X y z x + X z x y =
      -(x-y)*(y-z)*(z-x)*(x+y+z)*(x*y+y*z+z*x) := by
  unfold X U
  ring

theorem pair_X :
    X x y z * X y z x + X y z x * X z x y + X z x y * X x y z =
      -(U x y z * U y z x * U z x y)^2 := by
  have h : U z x y*x*y*(y-z)*(z-x)+z*(x-y)*(x*(y-z)*U y z x+y*(z-x)*U x y z)
      = -(U x y z*U y z x*U z x y) := by
    unfold U
    ring
  calc
    _ = U x y z*U y z x*U z x y *
        (U z x y*x*y*(y-z)*(z-x)+z*(x-y)*(x*(y-z)*U y z x+y*(z-x)*U x y z)) := by
          unfold X; ring
    _ = _ := by rw [h]; ring

theorem diff_X :
    X x y z - X y z x = U z x y *
      (2*x*y*(x-z)*(y-z)+(x-y)^2*(x*y+z^2)) := by
  unfold X U; ring

def Plane (h x y z : ℚ) : Prop :=
  (x+y+z)*(x*y+y*z+z*x)=h*(x*y*z)

variable {x y z : ℚ}

theorem Plane.next {h : ℚ} (hp : Plane h x y z) : Plane h (X x y z) (X y z x) (X z x y) := by
  unfold Plane at *
  rw [sum_X, pair_X]
  calc
    _ = (x-y)*(y-z)*(z-x)*((x+y+z)*(x*y+y*z+z*x))*(U x y z*U y z x*U z x y)^2 := by ring
    _ = _ := by rw [hp]; unfold X; ring

structure Val (x : ℚ) (a : ℤ) : Prop where
  nz : x ≠ 0
  eq : v x = a

variable {a b : ℤ}

theorem Val.times (hx : Val x a) (hy : Val y b) : Val (x*y) (a+b) :=
  ⟨mul_ne_zero hx.nz hy.nz, (padicValRat.mul hx.nz hy.nz).trans (congrArg₂ (· + ·) hx.eq hy.eq)⟩

theorem Val.minus (hx : Val x a) : Val (-x) a :=
  ⟨neg_ne_zero.mpr hx.nz, (show v (-x) = v x from padicValRat.neg _).trans hx.eq⟩

theorem Val.lower (hx : Val x a) (hy : Val y b) (lt : a < b) : Val (x+y) a := by
  have h : x+y ≠ 0 := by
    intro he
    exact lt.ne (hx.eq.symm.trans ((congrArg v (eq_neg_of_add_eq_zero_left he)).trans hy.minus.eq))
  exact ⟨h, (padicValRat.add_eq_of_lt h hx.nz hy.nz (show v x < v y by rw [hx.eq,hy.eq];exact lt)).trans hx.eq⟩

theorem Val.diff (hx : Val x a) (hy : Val y b) (lt : a < b) : Val (x-y) a := by
  rw [sub_eq_add_neg]
  exact hx.lower hy.minus lt

theorem Val.below (hx : Val x a) (hy : Val y b) (lt : a < b) : Val (y-x) a := by
  rw [← neg_sub x y]
  exact (hx.diff hy lt).minus

theorem Val.sq (hx : Val x a) : Val (x^2) (a+a) := by
  rw [pow_two]; exact hx.times hx

theorem two : Val 2 1 := by
  refine ⟨by norm_num, ?_⟩
  have h := padicValRat.self (p := 2) (by decide)
  exact_mod_cast h

structure State (x y z : ℚ) (d e : ℤ) : Prop where
  hx : Val x 0
  hy : Val y 0
  hz : Val z e
  dif : Val (x-y) d
  hd : 0 < d
  he : 0 < e

theorem State.step {d e : ℤ} (s : State x y z d e) :
    State (X x y z) (X y z x) (X z x y) 1 (e+d) := by
  have hd := s.hd
  have he := s.he
  have u : Val (U x y z) 0 := s.hx.sq.diff (s.hy.times s.hz) (by omega)
  have w : Val (U y z x) 0 := s.hy.sq.diff (s.hz.times s.hx) (by omega)
  have k : Val (U z x y) 0 := (s.hx.times s.hy).below s.hz.sq (by omega)
  have xz := s.hx.diff s.hz s.he
  have yz := s.hy.diff s.hz s.he
  have zx := s.hx.below s.hz s.he
  have lk : Val (x*y+z^2) 0 := (s.hx.times s.hy).lower s.hz.sq (by omega)
  have b : Val (2*x*y*(x-z)*(y-z)) 1 :=
    (((two.times s.hx).times s.hy).times xz).times yz
  have r := s.dif.sq.times lk
  refine ⟨((s.hx.times yz).times w).times k, ((s.hy.times zx).times k).times u,
    ?_, ?_, by decide, by omega⟩
  · simpa only [X, add_zero] using ((s.hz.times s.dif).times u).times w
  · rw [diff_X]
    exact k.times (b.lower r (by omega))

theorem unit_diff (r : ℚ) (hr : Val r 0) (h1 : r ≠ 1) : 0 < v (r-1) := by
  have h : padicValInt 2 r.num = (multiplicity 2 r.den : ℤ) :=
    sub_eq_zero.mp (hr.eq : (padicValInt 2 r.num : ℤ) - multiplicity 2 r.den = 0)
  have hd : multiplicity 2 r.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal r Nat.prime_two with hn | hn
    · omega
    · exact hn
  have hn : padicValInt 2 r.num = 0 := by omega
  have hm : padicValInt 2 (r.den : ℤ) = 0 := by rw [padicValInt.of_nat];exact hd
  have hD : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have hN := Rat.num_ne_zero.mpr hr.nz
  have hD' : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hs : r-1 = ((r.num - (r.den : ℤ) : ℤ) : ℚ)/r.den := by
    rw [Int.cast_sub, Int.cast_natCast, sub_div, Rat.num_div_den, div_self hD']
  have ht : (r.num - (r.den : ℤ) : ℤ) ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,zero_div] at hs
    exact h1 (sub_eq_zero.mp hs)
  have hv : 0 < padicValInt 2 (r.num - (r.den : ℤ)) := by
    have hu := padicValInt.eq_zero_iff.mp hn
    have hw := padicValInt.eq_zero_iff.mp hm
    have ht' : (2:ℤ) ∣ r.num - (r.den : ℤ) := by omega
    exact Nat.pos_of_ne_zero (fun h0 => by
      have hz := padicValInt.eq_zero_iff.mp h0
      omega)
  rw [hs]
  show 0 < padicValRat 2 _
  rw [padicValRat.div (by exact_mod_cast ht) hD',padicValRat.of_int,
      ← padicValRat_of_nat (p:=2) r.den, hd]
  simpa using hv

def High (h : ℚ) (k : ℕ) : Prop :=
  ∃ x y z : ℚ, Plane h x y z ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (k : ℤ) ≤ v (z/x)

theorem unbounded {h : ℚ} (hp : Plane h x y z) {d e : ℤ} (s : State x y z d e)
    (k : ℕ) : High h k := by
  have loop : ∀ n : ℕ, ∃ a b c : ℚ, ∃ D E : ℤ, Plane h a b c ∧ State a b c D E ∧ (n:ℤ) ≤ E := by
    intro n
    induction n with
    | zero => exact ⟨x,y,z,d,e,hp,s,by simpa using s.he.le⟩
    | succ n ih =>
      obtain ⟨a,b,c,D,E,ha,hs,he⟩ := ih
      have hd := hs.hd
      exact ⟨_,_,_,_,_,ha.next,hs.step,by omega⟩
  obtain ⟨a,b,c,D,E,ha,hs,he⟩ := loop k
  refine ⟨a,b,c,ha,hs.hx.nz,hs.hy.nz,hs.hz.nz,?_⟩
  have hv : v (c/a) = v c - v a := padicValRat.div hs.hz.nz hs.hx.nz
  rwa [hv,hs.hz.eq,hs.hx.eq,sub_zero]

theorem forward {h : ℚ} (hp : Plane h x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : x ≠ y) (hv : v x = v y) (hlt : v x < v z) (k : ℕ) : High h k := by
  have h₁ : Val (x/y) 0 :=
    ⟨div_ne_zero hx hy, (padicValRat.div hx hy).trans (sub_eq_zero.mpr hv)⟩
  have h₂ : Val (1:ℚ) 0 := ⟨one_ne_zero,padicValRat.one⟩
  have h₃ : Val (z/y) (v z - v y) := ⟨div_ne_zero hz hy,padicValRat.div hz hy⟩
  have h₄ : x/y ≠ 1 := fun e => he ((div_eq_one_iff_eq hy).mp e)
  have h₅ : Plane h (x/y) 1 (z/y) := by
    unfold Plane at *
    field_simp
    linarith
  exact unbounded h₅ ⟨h₁,h₂,h₃,⟨sub_ne_zero.mpr h₄,rfl⟩,unit_diff _ h₁ h₄,by omega⟩ k

theorem high_of_anchor {h : ℚ} (hp : Plane h x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : x ≠ y) (hv : v x = v y) (hne : v x ≠ v z) (k : ℕ) : High h k := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact forward hp hx hy hz he hv lt k
  · have hi : Plane h x⁻¹ y⁻¹ z⁻¹ := by
      unfold Plane at *
      field_simp
      linarith
    have ve (a : ℚ) : v a⁻¹ = -v a := padicValRat.inv a
    exact forward hi (inv_ne_zero hx) (inv_ne_zero hy) (inv_ne_zero hz)
      (fun e => he (inv_injective e)) (by rw [ve,ve,hv]) (by rw [ve,ve]; omega) k

#print axioms sum_X
#print axioms pair_X
#print axioms diff_X
#print axioms Plane.next
#print axioms State.step
#print axioms unit_diff
#print axioms unbounded
#print axioms high_of_anchor
end DotsLift.Binary