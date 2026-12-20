import ReciprocalSums.TraceDivisibility.Anti

/-! No denominators in the receiver: dyadic congruence of *actual*
points is unchanged on passing to any selected companion. This concerns
Mordell-Weil quotients, not an assumed isomorphism of integral Selmer
groups. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

theorem dyadic_onto (s : Sample K ε m)
    (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) (hd : Cuts (-(p:ℚ)) χ)
    (n : ℕ) (P : Points (fieldParam χ m)) :
    ∃ (T : Points m) (V : Points (fieldParam χ m)), P=extend χ m T+(2:ℕ)^n • V := by
  let U : overQuadratic m χ :=
    ⟨overCut χ m P,(cut_points χ m _).mpr ⟨P,rfl⟩⟩
  obtain ⟨A,Q,hQ⟩ := trace_split U
  obtain ⟨V,r,hr⟩ := anti_div s (companion_tate s h hd) Q (n+1)
  let Z := P - (2:ℕ)^n • V
  have hZ : (2:ℕ) • overCut χ m Z =
      base m A + (Q.val - (2:ℕ)^(n+1) • overCut χ m V) := by
    change base m A + Q.val=(2:ℕ) • overCut χ m P at hQ
    unfold Z
    rw [map_sub,map_nsmul,smul_sub,←hQ,pow_succ',mul_smul,add_sub_assoc]
  have he : (2:ℕ)^(r+1) • Z ∈ (extend χ m).range := by
    refine ⟨(2:ℕ)^r • A,?_⟩
    apply over_inj
    rw [map_nsmul,map_nsmul,over_extend,map_nsmul,pow_succ,mul_smul,hZ,smul_add,hr,add_zero]
  obtain ⟨T,hT⟩ := rational_root s h hd Z _ he
  exact ⟨T,V,(sub_eq_iff_eq_add.mp hT.symm)⟩

theorem dyadic_reflect (s : Sample K ε m)
    (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) (hd : Cuts (-(p:ℚ)) χ)
    (n : ℕ) (U T : Points m) :
    (∃ V : Points (fieldParam χ m), extend χ m U=extend χ m T+(2:ℕ)^n • V) ↔
    ∃ V : Points m, U=T+(2:ℕ)^n • V := by
  constructor
  · rintro ⟨V,hV⟩
    have hv : (2:ℕ)^n • V ∈ (extend χ m).range :=
      ⟨U-T,by rw [map_sub,hV,add_sub_cancel_left]⟩
    obtain ⟨W,hW⟩ := rational_root s h hd V n hv
    exact ⟨W,extend_inj χ m (by rw [map_add,map_nsmul,hW,hV])⟩
  rintro ⟨V,rfl⟩
  exact ⟨extend χ m V,by rw [map_add,map_nsmul]⟩

end ReciprocalSums.TraceDivisibility
