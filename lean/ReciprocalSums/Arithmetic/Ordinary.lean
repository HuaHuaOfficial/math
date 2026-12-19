import ReciprocalSums.Diophantine.Sample

/-! An integral dyadic model of the selected Legendre curve. The change
of coordinates is an actual Mathlib VariableChange, over every field of
characteristic zero. No elliptic rank hypothesis enters the model. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ReciprocalSums.Ordinary
open WeierstrassCurve ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid
variable {d X Y T U V K D R : ℕ} {m ε : ℚ}

def model {A : Type*} [CommRing A] (D R : A) : WeierstrassCurve A :=
  ⟨D,4*D*R,0,D^3*R,0⟩

section General
variable {A : Type*} [CommRing A]

@[simp] theorem model_a₁ (D R : A) : (model D R).a₁ = D := rfl

theorem model_Δ (D R : A) :
    (model D R).Δ = D^8*(D-16*R)^2*R^2 := by
  simp only [model,Δ,b₂,b₄,b₆,b₈]
  ring

theorem model_c₄ (D R : A) :
    (model D R).c₄ = D^2*(D^2-16*D*R+256*R^2) := by
  simp only [model,c₄,b₂,b₄]
  ring

theorem map_model {B : Type*} [CommRing B] (f : A →+* B) (D R : A) :
    (model D R).map f = model (f D) (f R) := by
  ext <;> simp [model,map_ofNat]

end General

theorem model_change {F : Type*} [Field F] [CharZero F] {D R m : F}
    (hd : D≠0) (he : D*(1-m)=16*R) :
    ∃ C : VariableChange F, C • (E m : WeierstrassCurve F) = model D R := by
  have hm : m=1-16*R/D := by
    have e : 1-m=16*R/D := (eq_div_iff hd).mpr (by rw [mul_comm];exact he)
    rw [←e,sub_sub_cancel]
  let u : Fˣ := Units.mk0 (2/D) (div_ne_zero (by norm_num) hd)
  have hu : (↑(u⁻¹):F)=D/2 := by simp [u]
  refine ⟨⟨u,1,1,0⟩,?_⟩
  rw [variableChange_def,hm]
  ext <;> simp only [hu,model,ReciprocalSums.EllipticCurves.E] <;> field_simp <;> ring

theorem frame_eq (h : Frame d X Y T U V m) :
    U*V=T+16*(d^2*X*Y) := by
  have hn : ((U*V:ℕ):ℚ)≠0 := by exact_mod_cast h.zsq.ne_zero
  have hel := (eq_div_iff hn).mp h.lval
  have hem := (eq_div_iff hn).mp h.mval
  have he : ((U*V:ℕ):ℚ) = (T:ℚ) + ((16*d^2*X*Y:ℕ):ℚ) := by linarith
  rw [show 16*d^2*X*Y=16*(d^2*X*Y) by ring] at he
  exact_mod_cast he

theorem frame_odd (h : Frame d X Y T U V m) : ¬2∣d^2*X*Y := by
  have hs := h.sold
  simp only [Nat.prime_two.dvd_mul] at hs ⊢
  rintro ((he|he)|he)
  · exact hs (.inl (.inl (Nat.prime_two.dvd_of_dvd_pow he)))
  · exact hs (.inl (.inr he))
  · exact hs (.inr he)

theorem sample_frame (h : Sample K ε m) :
    ∃ d X Y T U V : ℕ, Frame d X Y T U V m := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,s,hy,hm,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,(s.input plan hy hm).f⟩

theorem sample_model (h : Sample K ε m) :
    ∃ D R T : ℕ, ¬2∣D ∧ ¬2∣R ∧ ¬2∣T ∧ D=T+16*R ∧ m=T/(D:ℚ) ∧
      (model (D:ℤ) R).a₁ = D ∧ (model (D:ℤ) R).Δ = (D:ℤ)^8*T^2*R^2 ∧
      (model (D:ℤ) R).c₄ = (D:ℤ)^2*((D:ℤ)^2-16*(D:ℤ)*R+256*(R:ℤ)^2) ∧
      ∃ C : VariableChange ℚ, C • (E m : WeierstrassCurve ℚ) = model (D:ℚ) R := by
  obtain ⟨d,X,Y,T,U,V,hf⟩ := sample_frame h
  refine ⟨U*V,d^2*X*Y,T,hf.zodd,frame_odd hf,hf.todd,frame_eq hf,hf.mval,rfl,?_,
    model_c₄ _ _,?_⟩
  · rw [model_Δ,frame_eq hf]
    push_cast
    ring
  · have hd : ((U*V:ℕ):ℚ)≠0 := by exact_mod_cast hf.zsq.ne_zero
    apply model_change hd
    rw [mul_comm, (eq_div_iff hd).mp hf.lval]
    push_cast
    ring

end ReciprocalSums.Ordinary
end
