import ReceiverMultiplication

/-! Cyclic levels and all dyadic projections on the actual tower. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open Ideal NumberField _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n k : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : Ideal A}

namespace Fibre
variable (D : Fibre e o n)

theorem cover (π : A →+* ZMod N) (hd : 2 ∣ N) (hi : Clean I N)
    (u : (ZMod (2^(n+2)))ˣ) : covered π (D.orbit I u) := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := D.axis (hi.smaller hd) u
  obtain ⟨z,hz,hz'⟩ := D.onto ↑u⁻¹ 1
  have hl : D.l (z*x-1) = 0 := by
    rw [map_sub,map_mul,hx₁,hz,Units.inv_mul,map_one,sub_self]
  have hr : D.r (z*x-1) = 0 := by rw [map_sub,map_mul,hx₂,hz',one_mul,map_one,sub_self]
  obtain ⟨a,ha⟩ := D.ker _ hl hr
  obtain ⟨b,hb,hb'⟩ := hi.residue π
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (π z)
  have h₀ := D.conductor_mem (I.mul_mem_left a hb) u
  have hmem := (D.orbit I u).sub_mem ((D.orbit I u).zsmul_mem hx i) h₀
  have hv : π (i•x-(↑(2^(n+2):ℕ):A)*(a*b))=1 := by
    rw [zsmul_eq_mul,map_sub,map_mul,map_intCast,hi,← mul_assoc,map_mul _ _ b,hb',mul_one]
    have ht := congrArg π ha
    rw [map_sub,map_mul,map_one] at ht
    linear_combination ht
  intro y
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective y
  exact ⟨_,(D.orbit I u).zsmul_mem hmem j,by rw [zsmul_eq_mul,map_mul,map_intCast,hv,mul_one,hj]⟩

theorem project (D' : Fibre e o k) (h : k ≤ n) (I : Ideal A) (v : ℤ_[2]ˣ) :
    D.orbit I (redU (n+2) v) ≤ D'.orbit I (redU (k+2) v) := by
  intro x hx
  obtain ⟨hx,h₁⟩ := (D.mem_left _ _).mp hx
  refine (D'.mem_left _ _).mpr ⟨hx,?_⟩
  rw [D.left_eq,D.right_eq] at h₁
  rw [D'.left_eq,D'.right_eq]
  change red (k+2) (e x) = red (k+2) v * red (k+2) (e (o.twin x))
  change red (n+2) (e x) = red (n+2) v * red (n+2) (e (o.twin x)) at h₁
  have hd := Nat.add_le_add_right h 2
  simpa only [map_mul,red_compat hd] using
    congrArg (ZMod.castHom (pow_dvd_pow 2 hd) (ZMod (2^(k+2)))) h₁

theorem project_digit (h : k ≤ n) (v : ℤ_[2]ˣ) (a : ℤ_[2]) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^k))
      (red n a-Dyadic.digit n (redU (n+2) v)) =
      red k a-Dyadic.digit k (redU (k+2) v) := by
  rw [digit_red,digit_red,map_sub,red_compat h,red_compat h]

theorem conductor {K : Type} [Field K] [NumberField K]
    {o : Oriented (𝓞 K) f} {e : (𝓞 K) →+* ℤ_[2]} (D : Fibre e o n)
    {I : Ideal (𝓞 K)} (hi : Clean I 2) (u : (ZMod (2^(n+2)))ˣ) (z : ℂ) :
    Stable ((D.orbit I u).map o.i.toAddMonoidHom) z ↔
      ∃ a : ℤ, ∃ y ∈ (f.lat 1).range, z = (a : ℂ) + (↑(2^(n+2):ℕ):ℂ)*y := by
  obtain ⟨x,hx,_,hx'⟩ := D.axis hi u
  have hn : x ≠ 0 := fun h => (zero_ne_one : (0:ZMod (2^(n+2))) ≠ 1)
    (by rw [h,map_zero] at hx';exact hx')
  have hc : Clean I (2^(n+2)) := by
    unfold Clean;rw [Nat.cast_pow,← span_singleton_pow];exact hi.pow_right
  rw [multipliers o _ ⟨x,hx,hn⟩]
  simp_rw [orbit,all_vertical D.toSplit hc u]
  constructor
  · rintro ⟨w,rfl,a,b,rfl⟩
    exact ⟨a,o.i b,(o.image _).mp ⟨_,rfl⟩,by simp only [map_add,map_mul,map_intCast,map_natCast]⟩
  rintro ⟨a,y,hy,rfl⟩
  obtain ⟨b,rfl⟩ := (o.image _).mpr hy
  exact ⟨(a:𝓞 K)+(↑(2^(n+2):ℕ):𝓞 K)*b,by simp only [map_add,map_mul,map_intCast,map_natCast],a,b,rfl⟩

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.cover
#print axioms DotsCurve.Center.Receiver.CM.Fibre.project
#print axioms DotsCurve.Center.Receiver.CM.Fibre.project_digit
#print axioms DotsCurve.Center.Receiver.CM.Fibre.conductor