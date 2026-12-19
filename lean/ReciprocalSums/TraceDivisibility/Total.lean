import ReciprocalSums.TraceDivisibility.Cover

/-! Absolute norms on the full imaginary tower cannot be a sign
certificate. Relative norms, in contrast, retain useful information. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

lemma companion_degree (hd : Cuts (-(p:ℚ)) χ) : Module.finrank ℚ (cutField χ)=2 := by
  have ht : χ≠1 := by
    intro ht
    have he := (hd.eq_iff cuts_one).mp ht
    rw [div_one] at he
    have hpos : (0:ℚ)<p := by exact_mod_cast hP.out.pos
    exact (neg_neg_of_pos hpos).not_ge he.nonneg
  obtain ⟨σ,hσ⟩ : ∃ σ, χ σ ≠ 1 := by
    by_contra! hh
    apply ht
    ext τ : 1
    exact hh τ
  exact degree_two χ hσ

lemma scalar_square_norm (hd : Cuts (-(p:ℚ)) χ) {x : cutField χ} {a : ℚ} (ha : a≠0)
    (he : IsSquare (fieldParam χ a / x)) : IsSquare (Algebra.norm ℚ x) := by
  have h₀ : fieldParam χ a≠0 :=
    (map_ne_zero_iff _ (algebraMap ℚ (cutField χ)).injective).mpr ha
  have hs : IsSquare (Algebra.norm ℚ (fieldParam χ a)) := by
    unfold fieldParam
    rw [Algebra.norm_algebraMap,companion_degree hd]
    exact IsSquare.sq _
  have hx := ReciprocalSums.Diophantine.Trace.square_norm (F:=ℚ) he.inv
  have ht := hs.mul hx
  rw [←map_mul,show fieldParam χ a * (fieldParam χ a/x)⁻¹=x by
    rw [inv_div,mul_div_cancel₀ _ h₀]] at ht
  exact ht

theorem absolute_square (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : cutField χ} (hx : x≠0) (hy : y≠0)
    (hc : Cover (fieldParam χ m) x y) :
    IsSquare (Algebra.norm ℚ x) ∧ IsSquare (Algebra.norm ℚ y) := by
  obtain ⟨a,b,ha,hb,-,hx',hy'⟩ := over_classes s h hd hx hy hc
  exact ⟨scalar_square_norm hd ha hx', scalar_square_norm hd hb hy'⟩

variable {L : Type*} [Field L] [Algebra ℚ L] [Algebra (cutField χ) L]
  [IsScalarTower ℚ (cutField χ) L] [FiniteDimensional (cutField χ) L]

theorem tower_square (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : L} (hx : x≠0) (hy : y≠0)
    (hc : Cover (algebraMap ℚ L m) x y) :
    IsSquare (Algebra.norm ℚ x) ∧ IsSquare (Algebra.norm ℚ y) := by
  let : FiniteDimensional ℚ (cutField χ) :=
    Module.finite_of_finrank_pos (by rw [companion_degree hd];decide)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain ⟨hm,hl,-⟩ := geom_values s hd hP.out
  rw [IsScalarTower.algebraMap_apply ℚ (cutField χ) L m] at hc
  have he := absolute_square s h hd (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr hy) (ReciprocalSums.Diophantine.Trace.norm_cover hm hl hx hy hc)
  rwa [Algebra.norm_norm, Algebra.norm_norm] at he

theorem no_absolute_point (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : L} (hx : x≠0) (hl : x≠1)
    (hy : y^2=x*(x-1)*(x-algebraMap ℚ L m)) (q : ℕ) (hq : q.Prime) :
    ¬(Algebra.norm ℚ (x-1)<0 ↔ Even (padicValRat q (Algebra.norm ℚ x))) := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hm : algebraMap ℚ L m ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr s.gates.1.ne'
  have hn : algebraMap ℚ L m ≠ 1 := by
    rw [←map_one (algebraMap ℚ L)]
    exact (algebraMap ℚ L).injective.ne s.gates.2.1.ne
  have hc : Cover (algebraMap ℚ L m) x (x-1) := by
    apply (cover_iff_kummer hx (sub_ne_zero.mpr hl) hm hn).mpr
    exact .inr (.inr (.inr ⟨x,y,hx,hl,hy,by rw [div_self hx];exact IsSquare.one,
      by rw [div_self (sub_ne_zero.mpr hl)];exact IsSquare.one⟩))
  obtain ⟨ha,hb⟩ := tower_square s h hd hx (sub_ne_zero.mpr hl) hc
  exact fun hh => (hh.mpr (ReciprocalSums.Diophantine.Parity.E.square hq ha)).not_ge hb.nonneg

end ReciprocalSums.TraceDivisibility
