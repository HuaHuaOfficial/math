import ReciprocalSums.Descent.TateModules.TateCusp

/-! Evaluation of the scalar Hecke eigenvalue, using only the i
chart, the analytic product and the three-neighbor norm identity. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open UpperHalfPlane Function
open scoped Real
local notation "Δ" => ModularForm.discriminant
local notation "Q" => Periodic.qParam 1

theorem real_pos {z : ℍ} {t : ℝ} (h : (z:ℂ)=t*Complex.I) :
    ∃ y : ℝ, 0<y ∧ Δ z = y := by
  let r := Real.exp (-2*π*t)
  let v := ∏' n : ℕ, (1-r^(n+1))
  have hq : Q z = (r:ℂ) := by
    unfold Periodic.qParam r
    rw [h,Complex.ofReal_exp];congr 1
    push_cast
    rw [show 2*↑π*Complex.I*(↑t*Complex.I)/1=(-2:ℂ)*↑π*↑t by
      linear_combination 2*(π:ℂ)*t*Complex.I_sq]
  have hv : (v:ℂ) = P (Q z) := by
    have he : Topology.IsClosedEmbedding Complex.ofRealHom :=
      Complex.isUniformEmbedding_ofReal.isClosedEmbedding
    have hx := he.map_tprod (L:=SummationFilter.unconditional ℕ)
      (fun n : ℕ => 1-r^(n+1))
    change (v:ℂ) = ∏' n : ℕ, ((1-r^(n+1):ℝ):ℂ) at hx
    rw [hx,P,hq]
    simp
  have hh : Δ z = (↑(r*v^24):ℂ) := by
    rw [as_prod,← hv,hq,Complex.ofReal_mul,Complex.ofReal_pow]
  refine ⟨_,lt_of_le_of_ne ?_ ?_,hh⟩
  · exact mul_nonneg (Real.exp_pos _).le (by positivity)
  intro e
  exact ModularForm.discriminant_ne_zero z (by rw [hh,← e,Complex.ofReal_zero])

theorem i_pair :
    Δ (C₂ I) = -64 * Δ I ∧ (2:ℂ)^12 * Δ (A₂ I) = Δ (B₂ I) := by
  let z : ℍ := ⟨Complex.I-1,by simp⟩
  have hs : Δ I = Δ z := plus_one (by simp [z])
  have hz : (C₂ I:ℂ) = -(z:ℂ)⁻¹ := by
    change (Complex.I+1)/2= -(Complex.I-1)⁻¹
    have hn : Complex.I-1≠0 := by
      intro h;have := congrArg Complex.im h;norm_num at this
    field_simp
    linear_combination Complex.I_sq
  have hi : (B₂ I:ℂ)= -(A₂ I:ℂ)⁻¹ := by
    change Complex.I/2= -(2*Complex.I)⁻¹
    field_simp
    exact Complex.I_sq
  constructor
  · rw [inv₂ hz,hs]
    have he : (z:ℂ)^12 = -64 := by
      change (Complex.I-1)^12= -64
      rw [show (12:ℕ)=2*6 by decide,pow_mul,
        show (Complex.I-1)^2 = -2*Complex.I by linear_combination Complex.I_sq,
        mul_pow,show (6:ℕ)=2*3 by decide,pow_mul Complex.I,Complex.I_sq]
      norm_num
    rw [he]
  rw [inv₂ hi]
  change _ = (2*Complex.I)^12 * _
  rw [mul_pow,show (12:ℕ)=2*6 by decide,pow_mul Complex.I,Complex.I_sq]
  norm_num

theorem trace₂_exact (z : ℍ) : trace₂ z = -48*Δ z := by
  obtain ⟨c,hc⟩ := scalar
  have hd := disc (z:=B₂ I) (w:=C₂ I) (u:=I) (v:=A₂ I)
    (by simp only [B₂,C₂];ring) (by simp only [B₂];ring) rfl
  obtain ⟨x,hx,he⟩ := real_pos (z:=I) (t:=1) (by simp)
  obtain ⟨y,hy,hf⟩ := real_pos (z:=B₂ I) (t:=1/2) (by simp [B₂];ring)
  have ha : Δ (A₂ I) = Δ (B₂ I)/(2:ℂ)^12 :=
    (eq_div_iff (by norm_num)).mpr ((mul_comm _ _).trans i_pair.2)
  have hg : y^2 = (8*x)^2 := by
    rw [i_pair.1,ha,he,hf] at hd
    have heq : (y:ℂ)^2=(8*x)^2 := by
      apply mul_left_cancel₀ (show (x:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hx.ne')
      linear_combination -64*hd
    exact_mod_cast heq
  have hb : Δ (B₂ I) = 8*Δ I := by
    rw [he,hf]
    exact_mod_cast (show y=8*x from (sq_eq_sq₀ hy.le (by positivity)).mp hg)
  have hp := hc I
  rw [trace₂,i_pair.1,i_pair.2,hb] at hp
  have h : c= -48 := by
    apply mul_right_cancel₀ (ModularForm.discriminant_ne_zero I)
    linear_combination -hp
  rw [hc,h]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
