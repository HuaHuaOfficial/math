import ReceiverTateEigenvalue
import ReceiverEisReindex

/-! Transport the Hecke trace identity to actual ideal and fiber
lattices using the same charts as for the multiplicative identity. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder UpperHalfPlane
local notation "Δ" => ModularForm.discriminant

theorem tri {z w u v : ℍ} (hw : (w:ℂ)=z+1/2)
    (hu : (u:ℂ)=2*z) (hv : (v:ℂ)=2*u) :
    Δ z + Δ w + 2^12*Δ v = -48*Δ u := by
  have ha : A₂ u = v := UpperHalfPlane.ext hv.symm
  have hb : B₂ u = z := by apply UpperHalfPlane.ext; simp only [B₂,hu];ring
  have hc : C₂ u = w := by apply UpperHalfPlane.ext; simp only [C₂,hu,hw];ring
  have h := trace₂_exact u
  rw [trace₂,ha,hb,hc] at h
  linear_combination h

section
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f)
variable {I : Ideal A} {c : ℤ} {Y : A}
variable [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]
    {π : A →+* ZMod N} (S : DyadicAt p π)

theorem center_trace (hd : 2∣N) (hm : p%8=7)
    (hi : Clean I 2) (h : normalized o S.e I c Y) :
    (2:ℂ)^12 * Delta (lattice o (I*dyadic S.ω)) +
      2^12 * Delta (lattice o (I*dyadic (1-S.ω))) + 2^12 * D o S.e I 1 1 =
    -48*Delta (lattice o I) := by
  obtain ⟨h',hc,hw,he,hl,hr⟩ := h
  have hb : 0 < 2*c := by omega
  have hw' : 0 < (o.i (Y+c)).im := by simpa using hw
  have hw'' : 0 < (o.i (2*Y)).im := by rw [map_mul,map_ofNat];simpa using hw
  have hv := tri (z:=firstZ hb hw) (w:=firstZ hb hw') (u:=firstZ hc hw)
    (v:=firstZ hc hw'') (by
      simp only [firstZ,map_add,map_intCast];push_cast
      have : (c:ℂ)≠0 := Int.cast_ne_zero.mpr hc.ne'
      field_simp)
    (by simp only [firstZ];push_cast;ring)
    (by simp only [firstZ,map_mul,map_ofNat];ring)
  have hk : dyadic S.ω=RingHom.ker ((red 1).comp S.e) := by
    simpa only [pow_one] using S.place 1
  rw [hk,opposite o S hd hm]
  have h₁ := axis_basis h' hi ((red 1).comp S.e) he hl
  have h₂ := axis_basis (tilt_basis h') hi ((red 1).comp (S.e.comp o.twin))
    (by simpa using he) (by
      simp only [RingHom.comp_apply,map_add,map_intCast] at hr he ⊢
      rw [hr,he];decide)
  have ha : ∀ x, x ∈ (I*RingHom.ker ((red 1).comp S.e)).toAddSubgroup ↔
      ∃ r s : ℤ, x = r*Y+s*↑(2*c:ℤ) := by intro x;push_cast;exact h₁ x
  have hz : ∀ x, x ∈ (I*RingHom.ker ((red 1).comp (S.e.comp o.twin))).toAddSubgroup ↔
      ∃ r s : ℤ, x = r*(Y+c)+s*↑(2*c:ℤ) := by intro x;push_cast;exact h₂ x
  unfold lattice D
  rw [at_basis o hb hw ha,at_basis o hb hw' hz,
    at_basis o hc hw'' (first_basis o S.e hd hi ⟨h',hc,hw,he,hl,hr⟩),
    at_basis o (H:=I.toAddSubgroup) hc hw (center_basis h')]
  have : (c:ℂ)≠0 := Int.cast_ne_zero.mpr hc.ne'
  push_cast
  field_simp
  linear_combination hv

end

section
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])
variable {u : ℤ_[2]} [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem deep_trace (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2) (hu : IsUnit u) (n : ℕ) :
    2^12*D o e I.val (n+2) u + 2^12*D o e I.val (n+2) (u+2^(n+1)) + D o e I.val n u =
    -48 * D o e I.val (n+1) u := by
  obtain ⟨c,Y,hc,hw,h⟩ := coordinates o I
  have hY := diff_Y o e hd hi h hu
  obtain ⟨j,hj⟩ := choose_j o e hY c (n+2)
  have hv := shift o e hd hi h hu hj
  have hY' := diff_Y o e hd hi h (shift_unit hu n)
  have ht := tri (z:=Z hc hw (n+2) j) (w:=Z hc hw (n+2) (j+2^(n+1)))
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

end

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.center_trace
#print axioms DotsCurve.Center.Receiver.CM.Tate.deep_trace