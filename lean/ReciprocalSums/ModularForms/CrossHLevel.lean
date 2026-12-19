import ReciprocalSums.LevelStructures.CrossKAxes
import ReciprocalSums.PrincipalSeries.Level

/-! Reduce a period law to exactly the prime support of the true Euler
primitive. Uses the original integral shear lemma and the two-term Hecke
relation attached to the same Weierstrass equation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Series
open ReciprocalSums.ModularForms.Projector UpperHalfPlane
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.HomeLevel (same)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow)
open scoped Classical MatrixGroups

variable {q N M d:ℕ} {G:AddSubgroup ℂ} {m:WeierstrassCurve ℚ} {b:ℕ→ℤ}

def home_line (m:WeierstrassCurve ℚ) (d:ℕ) (b:ℕ→ℤ) (c:ℂ) (z:ℍ) := c*eichler m d b z

theorem intact [Fact q.Prime] (ho:Odd q) (hb:Allow d b)
    (hx:¬q∣d) (m:WeierstrassCurve ℚ) (c:ℂ) (z:ℍ) :
    home_line m d b c (multiple z q ho)=pointTrace m q • home_line m d b c z -
      U (Fact.out:q.Prime).pos (home_line m d b c) z:=by
  have hp:=hecke_image (AddMonoidHom.id ℂ) c m hb hx z
  rw [Fintype.sum_option] at hp
  apply eq_sub_of_add_eq
  unfold ReciprocalSums.ModularForms.Projector.U ReciprocalSums.ModularForms.Projector.packet home_line
  rw [show (∑i:Fin q,c*eichler m d b (shift i (shrink (Fact.out:q.Prime).pos z)))=
      ∑i:Fin q,c*eichler m d b (ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.branch q z (some i)) by
      refine Finset.sum_congr rfl (fun i _=>?_ )
      change c*eichler m d b ((z:ℂ)/q+(i.val:ℂ)/q) = c*eichler m d b (((z:ℂ)+i.val)/q)
      rw [add_div]]
  exact hp

theorem lower [Fact q.Prime] (ho:Odd q) (hb:Allow d b)
    (hx:¬q∣d) {c:ℂ} (h:ReciprocalSums.ModularForms.Projector.law (q*N) G (home_line m d b c)) :
    ReciprocalSums.ModularForms.Projector.law N G (home_line m d b c) := by
  apply ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.HomeLevel.undo ho h
  have hU:=ReciprocalSums.ModularForms.Projector.law.slice h (Fact.out:q.Prime).pos (dvd_mul_right q N) (dvd_refl _)
  intro γ hg z
  change home_line m d b c (multiple (γ•z) q ho)-home_line m d b c (multiple z q ho)∈G
  rw [intact ho hb hx,intact ho hb hx,sub_sub_sub_comm,←smul_sub]
  exact G.sub_mem (G.zsmul_mem (h γ hg z) _) (hU γ hg z)

theorem remove_good (hM:0<M) (hd₀:0<d) (hd:2∣d) (hb:Allow d b)
    {c:ℂ} (h:ReciprocalSums.ModularForms.Projector.law M G (home_line m d b c)) :
    ∃N:ℕ, d∣N ∧ 0<N ∧ same d N ∧ ReciprocalSums.ModularForms.Projector.law N G (home_line m d b c) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hp:∀q:ℕ,q.Prime→q∣M→q∣d
    · refine ⟨M*d,dvd_mul_left _ _,mul_pos hM hd₀,?_,?_⟩
      · intro q hq
        exact ⟨fun hx=>(hq.dvd_mul.mp hx).elim (hp q hq) id,fun hx=>dvd_mul_of_dvd_right hx _⟩
      · intro γ hg z
        apply h γ _ z
        rw [Nat.cast_mul] at hg
        exact (dvd_mul_right (M:ℤ) (d:ℤ)).trans hg
    push Not at hp
    obtain ⟨q,hq,hqm,hqd⟩:=hp
    have ho:=hq.odd_of_ne_two (by intro h';rw [h'] at hqd;exact hqd hd)
    let : Fact q.Prime:=⟨hq⟩
    obtain ⟨k,hk⟩:=hqm
    have hk':0<k:=Nat.pos_of_ne_zero (by intro h₀;rw [hk,h₀,mul_zero] at hM;omega)
    have hlt:k<M:=by rw [hk];exact lt_mul_of_one_lt_left hk' hq.one_lt
    rw [hk] at h
    exact ih k hlt hk' (lower ho hb hqd h)


/-- A larger level with the same prime radical has identical Euler
coefficients, including repeated prime powers. -/
theorem same_series (h:same d N) (m:WeierstrassCurve ℚ) (b:ℕ→ℤ) :
    eichlerDisk m N b=eichlerDisk m d b:=by
  funext t
  apply tsum_congr
  intro n
  have ha:a m N b n=a m d b n:=by
    by_cases hn:n=0
    · simp [hn,a_zero]
    simp only [a,ite_eq_right hn]
    refine Finset.prod_congr rfl fun p hp=>?_
    simp only [factor,h p (Nat.mem_primeFactors.mp hp).1]
  simp only [coeff,ha]

theorem same_support (h:same d N) (hs:Supports m d) : Supports m N := by
  refine ⟨(h 2 Nat.prime_two).mpr hs.1,?_⟩
  intro p hp ho
  exact (hs.2 p ho).trans (h p hp.out).symm

end ReciprocalSums.CrossPrime.Triad.Series
