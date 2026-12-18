import AstraQuadratic

/-!
# Kummer character of the rational radical via the quadratic Gauss sum
-/
noncomputable section
namespace AstraTame
open AstraSelmer AddChar MulChar
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {r : ℕ} [hr : Fact r.Prime]
    {ζ : Ω K}

def qchar (K : Type) [Field K] (r : ℕ) [Fact r.Prime] : MulChar (ZMod r) (Ω K) :=
  (quadraticChar (ZMod r)).ringHomComp (algebraMap ℤ (Ω K))

def resolvent (hζ : IsPrimitiveRoot ζ r) : Ω K :=
  gaussSum (qchar K r) (zmodChar r hζ.pow_eq_one)

theorem resolvent_sq (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r) :
    resolvent hζ^2=ι K (r:K) := by
  have hh : ringChar (ZMod r)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have hn : qchar K r≠1 :=
    (ringHomComp_ne_one_iff (Int.cast_injective (α:=Ω K))).mpr (quadraticChar_ne_one hh)
  have hq : IsQuadratic (qchar K r) := (quadraticChar_isQuadratic _).comp _
  have he : qchar K r (-1)=1 := by
    have h : IsSquare (-1:ZMod r) := FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card];omega)
    rw [qchar,ringHomComp_apply,(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr h,
      map_one]
  rw [resolvent,gaussSum_sq hn hq (zmodChar_primitive_of_primitive_root r hζ),
    he,one_mul,ZMod.card,map_natCast]

omit [CharZero K] in
theorem additive_action (hζ : IsPrimitiveRoot ζ r) (σ : Γ K) (a : ZMod r) :
    σ (zmodChar r hζ.pow_eq_one a)=
      (zmodChar r hζ.pow_eq_one).mulShift (hζ.autToPow K σ) a := by
  rw [mulShift_apply,zmodChar_apply,zmodChar_apply,map_pow,←hζ.autToPow_spec K σ,
    ←pow_mul,ZMod.val_mul]
  exact pow_eq_pow_mod _ hζ.pow_eq_one

omit [CharZero K] in
theorem resolvent_action (hζ : IsPrimitiveRoot ζ r) (σ : Γ K) :
    σ (resolvent hζ)=qchar K r (hζ.autToPow K σ) * resolvent hζ := by
  let a := hζ.autToPow K σ
  have hq : IsQuadratic (qchar K r) := (quadraticChar_isQuadratic _).comp _
  have h := gaussSum_mulShift_eq (qchar K r) (zmodChar r hζ.pow_eq_one) a
  rw [hq.inv] at h
  apply Eq.trans _ h
  rw [resolvent,gaussSum,gaussSum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,additive_action,qchar,ringHomComp_apply]
  simp only [eq_intCast,map_intCast]
  rfl

end AstraTame
#print axioms AstraTame.resolvent_sq
#print axioms AstraTame.resolvent_action
