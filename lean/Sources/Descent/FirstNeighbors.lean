import ReceiverFirstBasis

/-! Exact analytic three-neighbour relation at the bottom of the
tower. This is an identity of actual complex discriminants and does
not postulate the norm relation of a measure. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder UpperHalfPlane

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f)
variable {I : Ideal A} {c : ℤ} {Y : A}

def firstZ (hc : 0<c) {ω : ℂ} (hw : 0<ω.im) : ℍ :=
  ⟨ω/c, by
    have hr : 0 < (c:ℝ) := by exact_mod_cast hc
    rw [div_eq_mul_inv,← Complex.ofReal_intCast,← Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_pos hw (inv_pos.mpr hr)⟩

theorem at_basis {H : AddSubgroup A} {Y : A} (hc : 0<c)
    (hw : 0<(o.i Y).im) (h : ∀ x, x∈H ↔ ∃ r s : ℤ, x=r*Y+s*c) :
    Delta (H.map o.i.toAddMonoidHom) =
    ModularForm.discriminant (firstZ hc hw) / (c:ℂ)^12 := by
  have h' : (c:ℂ)≠0 := Int.cast_ne_zero.mpr hc.ne'
  have he (r s : ℤ) : o.i (r*Y+s*c) = c*(r*(firstZ hc hw:ℂ)+s) := by
    simp only [map_mul,map_add,map_intCast,firstZ];field_simp
  refine Delta_chart ⟨c,firstZ hc hw,h',?_⟩
  intro x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨r,s,rfl⟩ := (h t).mp ht
    exact ⟨r,s,he r s⟩
  rintro ⟨r,s,rfl⟩
  exact ⟨_,(h _).mpr ⟨r,s,rfl⟩,he r s⟩

theorem center_basis (h : Coordinates I c Y) (x : A) :
    x∈I ↔ ∃ r s : ℤ, x=r*Y+s*c := by
  rw [h]; constructor
  · rintro ⟨r,s,rfl⟩;refine ⟨s,-r,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩;refine ⟨-s,r,?_⟩;push_cast;ring

theorem tilt_basis (h : Coordinates I c Y) : Coordinates I c (Y+c) := by
  intro x
  rw [h]
  constructor
  · rintro ⟨r,s,rfl⟩;refine ⟨r+s,s,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩;refine ⟨r-s,s,?_⟩;push_cast;ring

variable [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]
    {π : A →+* ZMod N} (S : DyadicAt p π)

theorem opposite (hd : 2∣N) (hm : p%8=7) :
    dyadic (1-S.ω) = RingHom.ker ((red 1).comp (S.e.comp o.twin)) := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd S.e 1
  have hh := P.horizontal_mul
  rw [hl,hr,← show dyadic S.ω=RingHom.ker ((red 1).comp S.e) from by
    simpa only [pow_one] using S.place 1] at hh
  apply mul_left_cancel₀ (show dyadic S.ω ≠ 0 from nonZeroDivisors.ne_zero
    (Dyadic.prime S.ω).property)
  rw [dyadic_mul (omega_even hm S.root S.half)]
  simpa using hh.symm

theorem neighbors (hd : 2∣N) (hm : p%8=7)
    (hi : Clean I 2) (h : normalized o S.e I c Y) :
    (2:ℂ)^24 * Delta (lattice o (I*dyadic S.ω)) *
      Delta (lattice o (I*dyadic (1-S.ω))) * D o S.e I 1 1 =
      -(Delta (lattice o I))^3 := by
  obtain ⟨h',hc,hw,he,hl,hr⟩ := h
  have hb : 0 < 2*c := by omega
  have hw' : 0 < (o.i (Y+c)).im := by simpa using hw
  have hw'' : 0 < (o.i (2*Y)).im := by rw [map_mul,map_ofNat];simpa using hw
  have hv := disc (z:=firstZ hb hw) (w:=firstZ hb hw') (u:=firstZ hc hw)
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

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.opposite
#print axioms DotsCurve.Center.Receiver.CM.Tate.neighbors