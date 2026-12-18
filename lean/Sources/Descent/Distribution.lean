import ReceiverSibling
import ReceiverTate

/-! Pull the Tate product to the actual conductor tower in ℂ,
including the factor 2^12 forced by the invariant differential. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open UpperHalfPlane
variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])
variable {I : Ideal A} {u : ℤ_[2]} {c : ℤ} {Y : A}

def Z (hc : 0<c) {ω : ℂ} (hw : 0<ω.im) (m : ℕ) (j : ℤ) : ℍ :=
  ⟨(-(c:ℂ)/ω+j)/2^m,by
    have hw' : ω ≠ 0 := fun h => by rw [h,Complex.zero_im] at hw;exact lt_irrefl _ hw
    have hi : 0 < (-(c:ℂ)/ω).im := by
      rw [Complex.div_im]
      simp only [Complex.neg_im, Complex.intCast_im,neg_zero,zero_mul,Complex.neg_re,
        Complex.intCast_re,zero_div,zero_sub,neg_mul,neg_div,neg_neg]
      have hr : 0<(c:ℝ) := by exact_mod_cast hc
      exact div_pos (mul_pos hr hw) (Complex.normSq_pos.mpr hw')
    rw [div_eq_mul_inv,← Complex.ofReal_ofNat 2,← Complex.ofReal_pow,← Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,
      zero_add,Complex.add_im,Complex.intCast_im,add_zero]
    exact mul_pos hi (show (0:ℝ)<(2^m)⁻¹ by positivity)⟩

def D (I : Ideal A) (m : ℕ) (u : ℤ_[2]) : ℂ :=
  Delta ((H o e I m u).map o.i.toAddMonoidHom)

def verticalChart (hc : 0<c) (hw : 0<(o.i Y).im)
    (h : Coordinates I c Y) (hY : IsUnit (diff o e u Y))
    {j : ℤ} {m : ℕ} (hj : (2:ℤ_[2])^m ∣ diff o e u (-(c:A)+j*Y)) :
    Chart ((H o e I m u).map o.i.toAddMonoidHom) := by
  have hy : o.i Y ≠ 0 := fun h => by rw [h,Complex.zero_im] at hw;exact lt_irrefl _ hw
  have he (r s : ℤ) :
      o.i (r*(-(c:A)+j*Y)+s*(2^m*Y)) =
        2^m*o.i Y*(r*(Z hc hw m j : ℂ)+s) := by
    simp only [map_add,map_mul,map_neg,map_pow,map_ofNat,map_intCast,Z]
    field_simp
  refine ⟨2^m * o.i Y,Z hc hw m j,mul_ne_zero (pow_ne_zero m (by norm_num)) hy,?_⟩
  intro x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨r,s,rfl⟩ := (lattice_basis o e h hY hj t).mp ht
    exact ⟨r,s,he r s⟩
  · rintro ⟨r,s,rfl⟩
    exact ⟨_,(lattice_basis o e h hY hj _).mpr ⟨r,s,rfl⟩,he r s⟩

theorem chart (hc : 0<c) (hw : 0<(o.i Y).im)
    (h : Coordinates I c Y) (hY : IsUnit (diff o e u Y))
    {j : ℤ} {m : ℕ} (hj : (2:ℤ_[2])^m ∣ diff o e u (-(c:A)+j*Y)) :
    D o e I m u = ModularForm.discriminant (Z hc hw m j) / (2^m*o.i Y)^12 :=
  Delta_chart (verticalChart o e hc hw h hY hj)

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem ne (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    (hu : IsUnit u) (m : ℕ) : D o e I.val m u ≠ 0 := by
  obtain ⟨c,Y,hc,hw,h⟩ := coordinates o I
  have hY := diff_Y o e hd hi h hu
  obtain ⟨j,hj⟩ := choose_j o e hY c m
  unfold D; rw [Delta_chart (verticalChart o e hc hw h hY hj)]; exact Chart.value_ne _

theorem prod (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2) (hu : IsUnit u) (n : ℕ) :
    2^12*D o e I.val (n+2) u*D o e I.val (n+2) (u+2^(n+1))*D o e I.val n u =
    -(D o e I.val (n+1) u)^3 := by
  obtain ⟨c,Y,hc,hw,h⟩ := coordinates o I
  have hY := diff_Y o e hd hi h hu
  obtain ⟨j,hj⟩ := choose_j o e hY c (n+2)
  have hv := shift o e hd hi h hu hj
  have hY' := diff_Y o e hd hi h (shift_unit hu n)
  have ht := disc (z:=Z hc hw (n+2) j) (w:=Z hc hw (n+2) (j+2^(n+1)))
    (u:=Z hc hw (n+1) j) (v:=Z hc hw n j)
    (by simp only [Z]; push_cast; rw [pow_succ 2 (n+1)];field_simp;ring)
    (by simp only [Z]; rw [pow_succ 2 (n+1)];field_simp)
    (by simp only [Z]; rw [pow_succ 2 n];field_simp)
  have hy : o.i Y ≠ 0 := fun h => by rw [h,Complex.zero_im] at hw;exact lt_irrefl _ hw
  rw [chart o e hc hw h hY hj,chart o e hc hw h hY' hv,
    chart o e hc hw h hY (dvd_trans (pow_dvd_pow _ (show n ≤ n+2 by omega)) hj),
    chart o e hc hw h hY (dvd_trans (pow_dvd_pow _ (show n+1 ≤ n+2 by omega)) hj)]
  simp only [pow_succ (2:ℂ) (n+1),pow_succ (2:ℂ) n]
  field_simp
  linear_combination ht

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.ne
#print axioms DotsCurve.Center.Receiver.CM.Tate.prod