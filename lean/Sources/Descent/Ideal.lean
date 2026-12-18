import ReceiverResidual

/-! True ideal classes, chosen representatives and the split horizontal
permutations. The choice changes representatives only, not the class. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] {q N : ℕ} {I : Ideal A}

abbrev Clean (I : Ideal A) (q : ℕ) := IsCoprime I (Ideal.span {(q:A)})

theorem Clean.smaller {n : ℕ} (h : Clean I n) (hd : q ∣ n) : Clean I q := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  apply h.sup_eq.ge.trans
  exact sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
    (Nat.cast_dvd_cast hd)) _

theorem Clean.residue (h : Clean I q) (e : A →+* ZMod q) :
    ∃ x ∈ I, e x = 1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h.exists
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
  exact ⟨x,hx,by simpa using congrArg e hxy⟩

theorem Clean.ker_inf (h : Clean I q) (e : A →+* ZMod q) :
    I * RingHom.ker e = I ⊓ RingHom.ker e := by
  apply Ideal.mul_eq_inf_of_isCoprime
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  apply h.sup_eq.ge.trans
  refine sup_le_sup_left (Ideal.span_le.mpr ?_) _
  rw [Set.singleton_subset_iff]
  simp

theorem clean_class [IsDedekindDomain A] [CharZero A] (C : ClassGroup A)
    (hn : 0 < N) (hq : 0 < q) :
    ∃ I : (Ideal A)⁰, ClassGroup.mk0 I = C ∧ Clean I.val N ∧ Clean I.val q := by
  have hne : Ideal.span {((N*q:ℕ):A)} ≠ ⊥ := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (mul_pos hn hq).ne'
  obtain ⟨J,hJ,h⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C hne
  exact ⟨J,hJ,Clean.smaller h (dvd_mul_right _ _),Clean.smaller h (dvd_mul_left _ _)⟩

namespace Split
variable (e : Split A q)

theorem pair_onto (h : Clean I q) (x y : ZMod q) :
    ∃ a : I, e.l a = x ∧ e.r a = y := by
  obtain ⟨z,hz,hz'⟩ := e.onto x y
  obtain ⟨i,hi,v,hv,hiv⟩ := h.exists
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hl : e.l i = 1 := by simpa using congrArg e.l hiv
  have hr : e.r i = 1 := by simpa using congrArg e.r hiv
  exact ⟨⟨z*i,I.mul_mem_left z hi⟩,by simp [hl,hz],by simp [hr,hz']⟩

theorem pair_ker (h : Clean I q) (a : I) (hl : e.l a = 0) (hr : e.r a = 0) :
    ∃ b : I, q • b = a := by
  have he : (a:A) ∈ Ideal.span {(q:A)} * I := by
    rw [Ideal.mul_eq_inf_of_isCoprime h.symm]
    exact ⟨Ideal.mem_span_singleton.mpr (e.ker _ hl hr),a.property⟩
  obtain ⟨x,hx,hx'⟩ := Ideal.mem_span_singleton_mul.mp he
  exact ⟨⟨x,hx⟩,Subtype.ext (by simpa [nsmul_eq_mul] using hx')⟩

theorem horizontal_mul :
    RingHom.ker e.l * RingHom.ker e.r = Ideal.span {(q:A)} := by
  have hc : IsCoprime (RingHom.ker e.l) (RingHom.ker e.r) := by
    obtain ⟨w,hw,hw'⟩ := e.onto 0 1
    exact Ideal.isCoprime_iff_exists.mpr ⟨w,hw,1-w,by simp [hw'],by abel⟩
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  apply le_antisymm
  · intro a ha
    exact Ideal.mem_span_singleton.mpr (e.ker a ha.1 ha.2)
  exact Ideal.span_le.mpr (by rw [Set.singleton_subset_iff]; simp)

variable [IsDedekindDomain A] [CharZero A] [hq : Fact q.Prime]

def ideal (g : A →+* ZMod q) : (Ideal A)⁰ :=
  ⟨RingHom.ker g,mem_nonZeroDivisors_of_ne_zero (by
    intro h
    have hmem : (q:A) ∈ RingHom.ker g := by simp
    rw [h] at hmem
    exact (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:A) ≠ 0) hmem)⟩

def left : ClassGroup A ≃ ClassGroup A := Equiv.mulRight (ClassGroup.mk0 (ideal e.l))
def right : ClassGroup A ≃ ClassGroup A := Equiv.mulRight (ClassGroup.mk0 (ideal e.r))

theorem inverse (C : ClassGroup A) : e.right (e.left C) = C := by
  have hx : ClassGroup.mk0 (ideal e.l * ideal e.r) = 1 := by
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    change (RingHom.ker e.l * RingHom.ker e.r).IsPrincipal
    rw [e.horizontal_mul]
    exact (Submodule.isPrincipal_iff _).mpr ⟨(q:A),rfl⟩
  change C * ClassGroup.mk0 (ideal e.l) * ClassGroup.mk0 (ideal e.r) = _
  rw [mul_assoc,← map_mul,hx,mul_one]

end Split
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.clean_class
#print axioms DotsCurve.Center.Receiver.CM.Split.pair_onto
#print axioms DotsCurve.Center.Receiver.CM.Split.pair_ker
#print axioms DotsCurve.Center.Receiver.CM.Split.horizontal_mul
#print axioms DotsCurve.Center.Receiver.CM.Split.inverse