import ReciprocalSums.TateRepresentations.TateDetection

/-! A geometric point of exact order 2^(n+1) fixed by the
chosen complex conjugation. It is chosen before any auxiliary prime. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.TateModule ReciprocalSums.Shear
open scoped Classical
variable {K : ℕ} {m ε : ℚ} {τ : Γ ℚ}

theorem tower_descend {M : Type*} [AddCommGroup M] (X : Tower M) (i n : ℕ) :
    (2^n:ℕ) • X.point (i+n)=X.point i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,pow_succ,←smul_smul,two_smul,X.step,ih]

theorem RealConj.primitive (hτ : RealConj τ) (s : Sample K ε m) (n : ℕ) :
    ∃ x : Geom m, act m τ x=x ∧ (2^n:ℕ) • x≠0 ∧ (2^(n+1):ℕ) • x=0 := by
  obtain ⟨P,Q,_,_,hP,hQ,-⟩ := sample_four s
  have hf := (hτ.four s hP hQ).2
  obtain ⟨X,_,hX⟩ := chosen_second (sample_frame s).swap hQ
  let v := X.point (2+n)
  have hv : (2^n:ℕ) • v=Q := (tower_descend X 2 n).trans hX
  have hc : (2^n:ℕ) • (v+rho m τ v)=axis1 s := by
    rw [smul_add,←map_nsmul,hv]
    change Q + act m τ Q=_
    rw [hf,hQ]
  refine ⟨v+rho m τ v,?_,?_,?_⟩
  · change rho m τ _=_
    rw [map_add]
    change act m τ v + act m τ (act m τ v)=_
    rw [←act_mul,←pow_two,hτ.order,act_one,add_comm]
    rfl
  · rw [hc]
    exact (sample_frame s).qn
  · rw [pow_succ',←smul_smul,hc,two_smul]
    exact (sample_frame s).q2

end ReciprocalSums.EllipticCurves.TateImage
