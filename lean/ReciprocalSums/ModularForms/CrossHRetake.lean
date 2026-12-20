import ReciprocalSums.ModularForms.CrossHErase
import ReciprocalSums.LevelStructures.CrossKStream
import ReciprocalSums.Modularity.RedeemFix

/-! Remove either type of Euler factor at an actual period primitive.
The change of additive level is q² even when the second term vanishes.
In the reverse direction the strict contraction acts on the same
period lattice, and only an integral multiple is introduced. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ReciprocalSums.CrossPrime.Triad.Series
open UpperHalfPlane ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector
  CongruenceSubgroup Matrix.SpecialLinearGroup
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow qt qt_small)
open scoped Classical MatrixGroups Real

variable {N M q : ℕ} {b : ℕ → ℤ} {m : WeierstrassCurve ℚ}
  {F : ℍ → ℂ} {G : AddSubgroup ℂ} {t : ℂ}

lemma stream_step (m : WeierstrassCurve ℚ) (hb : Allow N b) (q : ℕ) [Fact q.Prime]
    (z : ℍ) :
    (q:ℂ)*stream m (N*q) (mute b q) z =
      Redeem.erase q (front m N b q) (rear N q) (stream m N b) z := by
  have he (w : ℍ) : qt (node q none w) = (qt w)^q := by
    change Complex.exp (2 * π * Complex.I * ((q:ℂ)*(w:ℂ))) =
      Complex.exp (2 * π * Complex.I * (w:ℂ)) ^ q
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  change (q:ℂ)*eichlerDisk m (N*q) (mute b q) (qt z) =
    (q:ℂ)*eichlerDisk m N b (qt z) -
      (front m N b q:ℂ)*eichlerDisk m N b (qt (node q none z)) +
      (rear N q:ℂ)*eichlerDisk m N b (qt (node q none (node q none z)))
  simp only [he]
  exact mute_disk m hb q (qt_small z.im_pos)

lemma step_mild (q : ℕ) [Fact q.Prime] (a e : ℤ)
    (hf : F ∈ mild) : Redeem.erase q a e F ∈ mild := by
  have h₁ := mild_node (p:=q) hf none
  have h₂ := mild_node (p:=q) h₁ none
  exact mild.add_mem (mild.sub_mem (mild_scale hf (q:ℂ)) (mild_scale h₁ (a:ℂ)))
    (mild_scale h₂ (e:ℂ))

lemma step_law (q : ℕ) [Fact q.Prime] (a e : ℤ)
    (h : AdditiveLaw M F) : AdditiveLaw (M*q*q) (Redeem.erase q a e F) := by
  intro γ hγ
  rw [Nat.cast_mul,Nat.cast_mul] at hγ
  obtain ⟨κ,hκ,_,he⟩ := Redeem.dilate q ((M:ℤ)*q) γ hγ
  obtain ⟨ι,hι,_,hl⟩ := Redeem.dilate q (M:ℤ) κ hκ
  obtain ⟨u,hu⟩ := h γ ((dvd_mul_of_dvd_left (dvd_mul_right (M:ℤ) q) (q:ℤ)).trans hγ)
  obtain ⟨v,hv⟩ := h κ (dvd_trans (dvd_mul_right _ _) hκ)
  obtain ⟨w,hw⟩ := h ι hι
  refine ⟨(q:ℂ)*u - (a:ℂ)*v + (e:ℂ)*w, fun z => ?_⟩
  simp only [Redeem.erase,he,hl,hu,hv,hw]
  ring

lemma deleted (q : ℕ) [hq : Fact q.Prime] (hb : Allow N b)
    (hf : stream m N b ∈ mild) (h : AdditiveLaw M (stream m N b)) :
    stream m (N*q) (mute b q) ∈ mild ∧
      AdditiveLaw (M*q*q) (stream m (N*q) (mute b q)) := by
  have he : stream m (N*q) (mute b q) =
      fun z => (q:ℂ)⁻¹ * Redeem.erase q (front m N b q) (rear N q) (stream m N b) z := by
    funext z
    rw [←stream_step m hb q, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero)]
  rw [he]
  exact ⟨mild_scale (step_mild q _ _ hf) _,(step_law q _ _ h).scaled _⟩

def Restores (G : AddSubgroup ℂ) (t : ℂ) (F : ℍ → ℂ) : Prop :=
  ∃ M c : ℕ, 0<M ∧ 0<c ∧ ReciprocalSums.ModularForms.Projector.law M G (fun z => (c:ℂ)*(t*F z))

lemma retake (q : ℕ) [hq : Fact q.Prime] (hb : Allow N b)
    (hc : |front m N b q| + |rear N q| < (q:ℤ)) (hM : 0<M)
    (hf : stream m N b ∈ mild) (h : AdditiveLaw M (stream m N b))
    (hs : Restores G t (stream m (N*q) (mute b q))) :
    Restores G t (stream m N b) := by
  obtain ⟨R,c,hR,hc',hr⟩ := hs
  let J := M * R * q^2
  have hq' := hq.out.pos
  have hj : 0<J := by unfold J; positivity
  have hlf : (M:ℤ) ∣ (J:ℤ) := by
    exact_mod_cast (show M ∣ J from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hlr : (R:ℤ) ∣ (J:ℤ) := by
    exact_mod_cast (show R ∣ J from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  let U := fun z => (c:ℂ) * (t * stream m N b z)
  have hu : U ∈ mild := mild_scale (mild_scale hf t) c
  have ha : AdditiveLaw J U := by
    intro γ hγ
    exact ((h.scaled t).scaled c) γ (hlf.trans hγ)
  have he : Redeem.erase q (front m N b q) (rear N q) U = fun z =>
      (q:ℂ)*((c:ℂ)*(t*stream m (N*q) (mute b q) z)) := by
    funext z
    calc
      _ = (c:ℂ)*(t*Redeem.erase q (front m N b q) (rear N q) (stream m N b) z) := by
        simp only [Redeem.erase,U]
        ring
      _ = _ := by rw [←stream_step m hb q]; ring
  have hep : ReciprocalSums.ModularForms.Projector.law J G (Redeem.erase q (front m N b q) (rear N q) U) := by
    rw [he]
    intro γ hγ z
    rw [← mul_sub, ← nsmul_eq_mul]
    exact G.nsmul_mem (hr γ (hlr.trans hγ) z) q
  obtain ⟨k,hk,hl⟩ := Redeem.redeem hu ha hj (dvd_mul_left _ _) hep hc
  refine ⟨J,k*c,hj,mul_pos hk hc',?_⟩
  simpa only [U,Nat.cast_mul,mul_assoc] using hl

end ReciprocalSums.CrossPrime.Triad.Series
