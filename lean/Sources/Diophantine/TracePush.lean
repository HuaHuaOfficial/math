import DotsTraceNormPair

/-! This module connects the order-free polynomial descent to the existing
characteristic-zero split covering receiver. The conclusion is about
the same two norm classes, not just existence of a point on some curve. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace DotsTrace
open Polynomial Module DotsCover
open scoped Classical
variable {F : Type*} [Field F] {m a b : F}
variable {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
lemma square_norm {c:E} (h : IsSquare c) : IsSquare (Algebra.norm F c) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,map_mul _ _ _⟩

lemma norm_rescale {r s x y:E} (hr : r≠0) (hs : s≠0) (hx : x≠0) (hy : y≠0)
    (h : Cover m (Algebra.norm F r) (Algebra.norm F s))
    (h₁ : IsSquare (r/x)) (h₂ : IsSquare (s/y)) :
    Cover m (Algebra.norm F x) (Algebra.norm F y) := by
  apply rescale (Algebra.norm_ne_zero_iff.mpr hr) (Algebra.norm_ne_zero_iff.mpr hs)
    (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy) _ _ h
  · have he : Algebra.norm F (r/x) = Algebra.norm F r/Algebra.norm F x := by
      apply (eq_div_iff (Algebra.norm_ne_zero_iff.mpr hx)).mpr
      rw [←map_mul,div_mul_cancel₀ _ hx]
    rw [←he]
    exact square_norm h₁
  have he : Algebra.norm F (s/y) = Algebra.norm F s/Algebra.norm F y := by
    apply (eq_div_iff (Algebra.norm_ne_zero_iff.mpr hy)).mpr
    rw [←map_mul,div_mul_cancel₀ _ hy]
  rw [←he]
  exact square_norm h₂

lemma scalar_cover (ha : a≠0) (hb : b≠0) (h : Cover m a b) :
    Cover m (Algebra.norm F (algebraMap F E a)) (Algebra.norm F (algebraMap F E b)) := by
  rw [Algebra.norm_algebraMap,Algebra.norm_algebraMap]
  exact Pair.power ha hb (fun _ => h)

theorem norm_cover [CharZero E] (hm : m≠0) (hl : m≠1)
    {x y:E} (hx : x≠0) (hy : y≠0)
    (h : Cover (algebraMap F E m) x y) :
    Cover m (Algebra.norm F x) (Algebra.norm F y) := by
  have h₀ : algebraMap F E m≠0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hm
  have h₁ : algebraMap F E m≠1 := by
    rw [←map_one (algebraMap F E)]
    exact (algebraMap F E).injective.ne hl
  rcases (cover_iff_kummer hx hy h₀ h₁).mp h with
    ⟨hs,ht⟩|⟨hs,ht⟩|⟨hs,ht⟩|⟨u,v,hu,hu',hv,hs,ht⟩
  · exact norm_rescale one_ne_zero one_ne_zero hx hy (by simp [unit])
      (by simpa using hs.inv) (by simpa using ht.inv)
  · have hn : Cover m m (-1) := by simpa using shift_zero one_ne_zero (unit (m:=m))
    have ht' := scalar_cover (E:=E) hm (_root_.neg_ne_zero.mpr one_ne_zero) hn
    rw [map_neg (algebraMap F E), map_one (algebraMap F E)] at ht'
    exact norm_rescale h₀ (_root_.neg_ne_zero.mpr one_ne_zero) hx hy ht' hs ht
  · have hn : Cover m 1 (1-m) := by simpa using shift_one one_ne_zero (unit (m:=m))
    have ht' := scalar_cover (E:=E) one_ne_zero (sub_ne_zero.mpr hl.symm) hn
    rw [map_sub (algebraMap F E),map_one (algebraMap F E)] at ht'
    exact norm_rescale one_ne_zero (sub_ne_zero.mpr h₁.symm) hx hy ht'
      (by simpa using hs.inv) ht
  exact norm_rescale hu (sub_ne_zero.mpr hu') hx hy (Pair.norm_x hm hl hu hu' hv) hs ht

omit [FiniteDimensional F E] in
theorem over_extension (h : Cover m a b) :
    Cover (algebraMap F E m) (algebraMap F E a) (algebraMap F E b) := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  let f := algebraMap F E
  refine ⟨f r,f s,f w,f t,?_,?_,?_⟩
  · simpa only [map_eq_zero_iff _ f.injective] using hn
  · simpa only [map_pow,map_sub,map_mul] using congrArg f h₁
  simpa only [map_pow,map_sub,map_mul] using congrArg f h₂

theorem odd_invariance [CharZero E] (hm : m≠0) (hl : m≠1) (ha : a≠0) (hb : b≠0)
    (ho : Odd (finrank F E)) :
    Cover (algebraMap F E m) (algebraMap F E a) (algebraMap F E b) ↔ Cover m a b := by
  refine ⟨fun h => ?_,over_extension⟩
  have hi := norm_cover hm hl ((map_ne_zero_iff _ (algebraMap F E).injective).mpr ha)
    ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hb) h
  rw [Algebra.norm_algebraMap,Algebra.norm_algebraMap] at hi
  exact Pair.powers_back ha hb ho hi

end DotsTrace
#check DotsTrace.norm_cover
#check DotsTrace.odd_invariance
#print axioms DotsTrace.norm_cover
#print axioms DotsTrace.odd_invariance
