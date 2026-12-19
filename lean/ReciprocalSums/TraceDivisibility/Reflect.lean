import ReciprocalSums.TraceDivisibility.Bit

/-! Detection after extending the ground field. The two Kummer tags
may be scaled by arbitrary squares in K, independently of each other. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation ReciprocalSums.Diophantine.Parity
open scoped Classical
variable {a b m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

omit hP in
lemma sq_congr {k : Type*} [Field k] {x a : k}
    (hx : x≠0) (ha : a≠0) (he : IsSquare (a/x)) (t : k) :
    IsSquare (t/x) ↔ IsSquare (t/a) := by
  have h₀ : IsSquare (x/a) := by simpa using he.inv
  constructor
  · intro h;simpa only [div_mul_div_cancel₀ hx] using h.mul h₀
  intro h;simpa only [div_mul_div_cancel₀ ha] using h.mul he

lemma even_reflect (hd : Cuts (-(p:ℚ)) χ)
    {x : cutField χ} (ha : a≠0) (hx : x≠0) (hae : E p a)
    (hx' : IsSquare (fieldParam χ a/x)) {u : ℚ} (hu : u≠0) (he : E p u) :
    IsSquare (fieldParam χ u/x) ↔ IsSquare (u/a) := by
  have hinj := (algebraMap ℚ (cutField χ)).injective
  rw [sq_congr hx ((map_ne_zero_iff _ hinj).mpr ha) hx']
  unfold fieldParam
  rw [←map_div₀]
  exact cut_square_even hd hP.out (div_ne_zero hu ha)
    ((E.div_iff hP.out hu ha).mpr (iff_of_true he hae))

theorem branch_exact (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (ha : a≠0) (hb : b≠0) (hc : Every m a b)
    {x y : cutField χ} (hx : x≠0) (hy : y≠0)
    (hx' : IsSquare (fieldParam χ a/x)) (hy' : IsSquare (fieldParam χ b/y)) :
    Branch (fieldParam χ m) x y ↔ Branch m a b := by
  obtain ⟨ea,eb⟩ := even_every s h ha hb hc
  have h₀ := s.gates.1.ne'
  have h₁ := s.gates.2.1.ne
  have em : E p m := Sq.even (a:=m) (p:=p) h.2.2.2.1
  have en : E p (1-m) := Sq.even (a:=1-m) (p:=p) h.2.2.2.2.1
  have eo : E p (m-1) := by simpa only [neg_sub] using (E.neg p (1-m)).mpr en
  have α := even_reflect hd ha hx ea hx' one_ne_zero (E.one p)
  have β := even_reflect hd hb hy eb hy' one_ne_zero (E.one p)
  have γ := even_reflect hd ha hx ea hx' h₀ em
  have δ := even_reflect hd hb hy eb hy' (neg_ne_zero.mpr one_ne_zero) ((E.neg p _).mpr (E.one p))
  have σ := even_reflect hd hb hy eb hy' (sub_ne_zero.mpr h₁.symm) en
  have τ := even_reflect hd hb hy eb hy' (sub_ne_zero.mpr h₁) eo
  simp only [fieldParam,map_one,map_sub,map_neg,one_div_square] at α β δ σ τ
  unfold fieldParam at γ
  unfold Branch fieldParam
  rw [α,β,γ,δ,σ,τ]

end ReciprocalSums.TraceDivisibility
