import ReciprocalSums.ModularForms.CrossHScalar

/-! Integral division before any residue-field reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Nine PowerSeries
open ReciprocalSums.DescentCohomology.Scarcity (Axis Pencil Grid Line put sheet_pencil compress Credit)
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n e t:ℕ} {J:Type} [Fintype J] [DecidableEq J]
theorem charged (A:Matrix J J (ZMod 2)) (g k:J→J × Fin (b+1)→ℕ)
    (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n))
    (hr:Resolves A g k l) (W:Grid J) (hw:∀i,IntegralRow l (W i)):
    ∃(Q:Grid J)(R:Axis J)(H:Grid J), W=Q*sheet A g k+put.mapMatrix R+(C X:Sheet)^(n+1) • H ∧
      ∀i,IntegralRow l (put ∘ R i):=by
  obtain ⟨A',ha'⟩:=sheet_pencil A g k
  have ha:sheet A g k=Pencil A':=ha'
  obtain ⟨Q,R,H,h⟩:=compress A' (n+1) W
  rw [←ha] at h
  refine ⟨Q,R,H,h,fun i=>?_⟩
  have hQ:=IntegralRow.combine (sheet A g k) (sheet_relation l hr) (Q i)
  apply (hw i).decompose (h:=H i) hQ
  intro j
  rw [h]
  rfl

/-- A finite-level comparison preserving every usable coefficient of the
original integral strict relation matrix before reducing to any field. -/
theorem local_comparison (A:Matrix J J (ZMod 2)) (g k:J→J × Fin (a+1)→ℕ)
    (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a a n)) (hr:Resolves A g k l)
    (W:Grid J) (hw:∀i,IntegralRow l (W i)) :
    ∃Q:Grid J,∀(i j:J)(t u e:ℕ), 2*e<a → t≤a → u≤n →
      Credit (Cell m D s v I F a a n) a (Fintype.card J) (4*(t+1)) →
      PadicInt.toZModPow e (coeff u (coeff t (W i j))) =
        PadicInt.toZModPow e (coeff u (coeff t ((Q*sheet A g k) i j))) := by
  obtain ⟨Q,R,H,h,hR⟩:=charged A g k l hr W hw
  refine ⟨Q,?_⟩
  intro i j t u e he ht hu hc
  have hc₀:=pure_vanish l hr.1 (R i) (hR i) he ht hc j
  have hx:coeff u (coeff t (((C X:Sheet)^(n+1) • H) i j))=0:=by
    rw [Matrix.smul_apply,smul_eq_mul,←map_pow,coeff_C_mul]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) u (by omega)
  have hy:PadicInt.toZModPow e (coeff u (coeff t (put.mapMatrix R i j)))=0:=by
    change PadicInt.toZModPow e (coeff u (coeff t (put (R i j))))=0
    rw [put,coeff_map,coeff_C]
    split
    · exact hc₀
    exact map_zero _
  rw [h,Matrix.add_apply,Matrix.add_apply]
  simp only [map_add,hx,map_zero,hy,add_zero]
end ReciprocalSums.CrossPrime.Triad.Scarcity

end
