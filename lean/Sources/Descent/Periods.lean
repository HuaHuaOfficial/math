import ReceiverChart

/-! Every integral ideal has actual periods, and our discriminant has
weight 12 on the nose.  We use the two integral projections of the
ideal, not a table of reduced binary quadratic forms. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
open Submodule.IsPrincipal UpperHalfPlane

theorem principal_pos (I : Ideal ℤ) {n : ℤ} (hn : 0 < n) (hm : n ∈ I) :
    ∃ a : ℤ, 0 < a ∧ ∀ b : ℤ, b ∈ I ↔ a ∣ b := by
  have h : generator I ≠ 0 := by
    intro h
    have hd := (mem_iff_generator_dvd I).mp hm
    rw [h,zero_dvd_iff] at hd
    exact hn.ne' hd
  refine ⟨↑(generator I).natAbs,by omega,fun b => ?_⟩
  rw [mem_iff_generator_dvd,Int.natAbs_dvd]

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N} (o : Oriented A f)

def vertical (I : Ideal A) : Ideal ℤ where
  carrier := {n | ∃ a : ℤ, (a:A)+n*o.root ∈ I}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    convert I.add_mem ha hb using 1
    push_cast; ring
  smul_mem' := by
    rintro x y ⟨a,ha⟩
    refine ⟨x*a,?_⟩
    rw [smul_eq_mul,Int.cast_mul,Int.cast_mul,mul_assoc,← mul_add]
    exact I.mul_mem_left x ha

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] 

theorem periods (I : (Ideal A)⁰) :
    ∃ a b c : ℤ, 0 < b ∧ 0 < c ∧ ∀ y : A, y ∈ I.val ↔
        ∃ r s : ℤ, y = r*((a:A)+b*o.root)+s*c := by
  have hn : 0 < (Ideal.absNorm I.val:ℤ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  obtain ⟨c,hc,hc'⟩ := principal_pos (Ideal.comap (Int.castRingHom A) I.val) hn
    (show (((Ideal.absNorm I.val:ℤ):A)) ∈ I.val by
      rw [Int.cast_natCast];exact Ideal.absNorm_mem I.val)
  obtain ⟨b,hb,hb'⟩ := principal_pos (vertical o I.val) hn
    ⟨0,by rw [Int.cast_zero,zero_add,Int.cast_natCast];
          exact I.val.mul_mem_right _ (Ideal.absNorm_mem I.val)⟩
  obtain ⟨a,ha⟩ := (hb' b).mpr (dvd_refl _)
  have hc0 : (c:A) ∈ I.val := (hc' c).mpr (dvd_refl _)
  refine ⟨a,b,c,hb,hc,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨u,v,rfl⟩ := o.coords y
    obtain ⟨r,rfl⟩ := (hb' v).mp ⟨u,hy⟩
    have hx : ((u-r*a:ℤ):A) ∈ I.val := by
      convert I.val.sub_mem hy (I.val.mul_mem_left r ha) using 1
      push_cast;ring
    obtain ⟨s,hs⟩ := (hc' (u-r*a)).mp hx
    refine ⟨r,s,?_⟩
    rw [show u=c*s+r*a by omega]
    push_cast;ring
  · rintro ⟨r,s,rfl⟩
    exact I.val.add_mem (I.val.mul_mem_left _ ha) (I.val.mul_mem_left _ hc0)

variable [Fact p.Prime]

theorem ideal_chart (I : (Ideal A)⁰) : Nonempty (Chart (lattice o I.val)) := by
  obtain ⟨a,b,c,hb,hc,h⟩ := periods o I
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let z : ℍ := ⟨((a:ℂ)+b*f.w)/c,by
    rw [div_eq_mul_inv,← Complex.ofReal_intCast c,← Complex.ofReal_inv]
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have hc'' : 0 < (c:ℝ) := by exact_mod_cast hc
    simpa using mul_pos (mul_pos hb' f.w_im) (inv_pos.mpr hc'')⟩
  have he (r s : ℤ) : o.i (r*((a:A)+b*o.root)+s*c) = (c:ℂ)*(r*(z:ℂ)+s) := by
    simp only [map_add,map_mul,map_intCast,o.at_root,z]
    field_simp
  refine ⟨⟨c,z,hc',fun y => ⟨?_,?_⟩⟩⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨r,s,rfl⟩ := (h x).mp hx
    exact ⟨r,s,he r s⟩
  · rintro ⟨r,s,rfl⟩
    exact ⟨_,(h _).mpr ⟨r,s,rfl⟩,he r s⟩

def Chart.scaled {L : AddSubgroup ℂ} (C : Chart L) {z : ℂ} (hz : z ≠ 0) :
    Chart (scale z L) where
  w := z*C.w
  z := C.z
  nw := mul_ne_zero hz C.nw
  mem := by
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨r,s,rfl⟩ := (C.mem y).mp hy
      exact ⟨r,s,(mul_assoc _ _ _).symm⟩
    · rintro ⟨r,s,rfl⟩
      exact ⟨_,(C.mem _).mpr ⟨r,s,rfl⟩,(mul_assoc _ _ _).symm⟩

def Delta (L : AddSubgroup ℂ) : ℂ :=
  if h : Nonempty (Chart L) then h.some.value else 0

theorem Delta_chart {L : AddSubgroup ℂ} (C : Chart L) : Delta L = C.value := by
  rw [Delta,dite_eq_left (show Nonempty (Chart L) from ⟨C⟩)]
  exact C.value_eq _

theorem Delta_homogeneous (z : ℂ) (hz : z ≠ 0) (L : AddSubgroup ℂ) :
    Delta (scale z L)*z^12 = Delta L := by
  by_cases h : Nonempty (Chart L)
  · obtain ⟨C⟩ := h
    rw [Delta_chart C,Delta_chart (C.scaled hz)]
    simp only [Chart.value,Chart.scaled,mul_pow]
    field_simp
  have hn : ¬ Nonempty (Chart (scale z L)) := by
    rintro ⟨C⟩
    have hc := C.scaled (inv_ne_zero hz)
    rw [scale_mul,inv_mul_cancel₀ hz,scale_one] at hc
    exact h ⟨hc⟩
  rw [Delta,dite_eq_right hn,Delta,dite_eq_right h,zero_mul]

theorem Delta_ne (I : (Ideal A)⁰) : Delta (lattice o I.val) ≠ 0 := by
  obtain ⟨C⟩ := ideal_chart o I
  rw [Delta_chart C]
  exact C.value_ne

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.ideal_chart
#print axioms DotsCurve.Center.Receiver.CM.Delta_homogeneous
#print axioms DotsCurve.Center.Receiver.CM.Delta_ne