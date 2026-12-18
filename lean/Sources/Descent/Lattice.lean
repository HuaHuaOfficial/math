import ReceiverForm

/-! Actual complex CM lattices.  In the basis (1, ω) of the order, the
source is (N, ω); the map of tori is induced by the actual inclusion.
The multiplier-ring equality is in ℂ, not a formal orientation tag. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical

variable {p N : ℕ}
namespace Form
variable (f : Form p N)

def w : ℂ := ((Real.sqrt p : ℂ) * Complex.I - f.b)/2

theorem w_im [hp : Fact p.Prime] : 0 < f.w.im := by
  have : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  unfold w
  rw [div_eq_mul_inv,← Complex.ofReal_ofNat 2,← Complex.ofReal_inv]
  simpa using mul_pos (Real.sqrt_pos.2 this) (show 0 < (2:ℝ)⁻¹ by norm_num)

theorem quadratic : f.w^2 + f.b*f.w + N*f.c = 0 := by
  have hr : ((Real.sqrt p : ℂ))^2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)
  have he : (f.b:ℂ)^2 + p = 4*N*f.c := by exact_mod_cast f.discr
  unfold w
  linear_combination ((Real.sqrt p : ℂ)^2/4) * Complex.I_sq - hr/4 - he/4

def tau : ℂ := f.w / N

theorem tau_upper [Fact p.Prime] : 0 < f.tau.im := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast f.level
  rw [tau,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simpa using mul_pos f.w_im (inv_pos.mpr hn)

theorem primitive_root : (N:ℂ)*f.tau^2 + f.b*f.tau + f.c = 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast f.level.ne'
  unfold tau
  field_simp
  linear_combination f.quadratic

def lat (d : ℕ) : ℤ × ℤ →+ ℂ where
  toFun P := d * (P.1:ℂ) + P.2 * f.w
  map_zero' := by simp
  map_add' x y := by simp; ring

@[simp] theorem lat_apply (d : ℕ) (x y : ℤ) :
    f.lat d (x,y) = d*(x:ℂ) + y*f.w := rfl

theorem lat_injective [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    Function.Injective (f.lat d) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  rw [lat_apply,lat_apply] at h
  have h' := congrArg Complex.im h
  simp at h'
  have hv : b = v := h'.resolve_right f.w_im.ne'
  subst v
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hu : a = u := by exact_mod_cast mul_left_cancel₀ hd' (add_right_cancel h)
  rw [hu]

/-- Multiplication by ω on (d,ω), for N=d·k. -/
theorem action {d k : ℕ} (hk : N = d*k) (x y : ℤ) :
    f.w * f.lat d (x,y) = f.lat d (-k*(f.c:ℤ)*y,d*x-f.b*y) := by
  rw [lat_apply,lat_apply]
  push_cast
  have h := f.quadratic
  rw [show (N:ℂ) = d*(k:ℂ) by exact_mod_cast hk] at h
  linear_combination (y:ℂ)*h

def Mult (d : ℕ) (z : ℂ) : Prop :=
  ∀ P : ℤ × ℤ, z * f.lat d P ∈ (f.lat d).range

theorem full_action {d : ℕ} (hd : d ∣ N) {z : ℂ} (hz : z ∈ (f.lat 1).range) :
    f.Mult d z := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨⟨a,b⟩,rfl⟩ := hz
  rintro ⟨x,y⟩
  refine ⟨(a*x-b*k*f.c*y,a*y+b*(d*x-f.b*y)),?_⟩
  rw [lat_apply (d:=1),Nat.cast_one,one_mul,add_mul,mul_assoc (b:ℂ) f.w,action f hk]
  simp only [lat_apply]
  push_cast
  ring

/-- Every divisor lattice has exactly the same full order as multiplier ring. -/
theorem multiplier [Fact p.Prime] {d : ℕ} (hd : d ∣ N) (z : ℂ) :
    f.Mult d z ↔ z ∈ (f.lat 1).range := by
  refine ⟨?_,f.full_action hd⟩
  intro h
  have hd' := Nat.pos_of_dvd_of_pos hd f.level
  obtain ⟨k,hk⟩ := hd
  obtain ⟨⟨a,b⟩,h₁⟩ := h (1,0)
  obtain ⟨⟨u,v⟩,h₂⟩ := h (0,1)
  have h₃ : f.lat d (-k*(f.c:ℤ)*b,d*a-f.b*b) = f.lat d (d*u,d*v) := by
    rw [← action f hk,h₁]
    have h₄ : f.lat d (d*u,d*v) = (d:ℂ)*f.lat d (u,v) := by
      rw [lat_apply,lat_apply]; push_cast; ring
    rw [h₄,h₂]
    simp; ring
  have hb := congrArg Prod.snd (f.lat_injective hd' h₃)
  change (d:ℤ)*a - f.b*b = d*v at hb
  have hdiv : (d:ℤ) ∣ f.b*b := ⟨a-v,by linear_combination -hb⟩
  have cop : IsCoprime (d:ℤ) (f.b:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using f.primitive.symm.coprime_dvd_left (show d ∣ N from ⟨k,hk⟩)
  obtain ⟨t,rfl⟩ := cop.dvd_of_dvd_mul_left hdiv
  refine ⟨(a,t),?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd'.ne' : (d:ℂ) ≠ 0)
  simp only [lat_apply] at *
  push_cast at h₁ ⊢
  linear_combination h₁

end Form
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Form.tau_upper
#print axioms DotsCurve.Center.Receiver.CM.Form.primitive_root
#print axioms DotsCurve.Center.Receiver.CM.Form.lat_injective
#print axioms DotsCurve.Center.Receiver.CM.Form.action
#print axioms DotsCurve.Center.Receiver.CM.Form.multiplier