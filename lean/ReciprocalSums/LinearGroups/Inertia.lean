import ReciprocalSums.Frobenius.InertiaRoots
import ReciprocalSums.LinearGroups.Geometric

/-! Odd inertia fixes the fourth roots of unity. On the two chosen
    halves in E[4] it therefore acts by off-diagonal additions only. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Shear
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.Frobenius NumberField
open scoped Classical
variable {K p : ℕ} {m ε : ℚ} {σ : GI}

theorem inertia_i (hp : ¬p∣2) (hg : AtInertia p σ)
    {i : Ω ℚ} (hi : i^2=ι ℚ (-1)) : σ i=i := by
  have h : i^(2^2:ℕ)=1 := by
    rw [show (2^2:ℕ)=2*2 by rfl,pow_mul,hi,map_neg,map_one,neg_sq,one_pow]
  let z : ZI := ⟨i,IsIntegral.of_pow (by decide : 0<(2^2:ℕ)) (by rw [h];exact isIntegral_one)⟩
  have hz : z^(2^2:ℕ)=1 := RingOfIntegers.ext h
  exact congrArg (fun x : ZI => (x:AA)) (hg.cyclotomic hp 2 hz)

theorem inertia_halves (h : Sample K ε m) (hp : ¬p∣2) (hg : AtInertia p σ)
    {P Q : Geom m} (hP : P+P=axis0 h) (hQ : Q+Q=axis1 h) :
    (act m σ P=P ∨ act m σ P=P+axis1 h) ∧
    (act m σ Q=Q ∨ act m σ Q=Q+axis0 h) := by
  have hm := h.gates.1.ne'
  have hl := h.gates.2.1.ne
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [hP] at hr hi
  rw [hQ] at hu hs
  have hr' : (roots P).1 ^ 2=ι ℚ m := by simpa [axis0,T₀,adjusted] using hr
  have hi' : (roots P).2 ^ 2=ι ℚ (-1) := by simpa [axis0,T₀,adjusted] using hi
  have hu' : (roots Q).1 ^ 2=1 := by simpa [axis1,T₁,adjusted] using hu
  have hs' : (roots Q).2 ^ 2=ι ℚ (1-m) := by simpa [axis1,T₁,adjusted] using hs
  have hPf := geom_fixed_of_two hm hl (P+P)
    (by rw [hP];exact t0_double _ _) σ
  have hQf := geom_fixed_of_two hm hl (Q+Q)
    (by rw [hQ];exact t1_double _ _) σ
  have hu0 : σ (roots Q).1=(roots Q).1 := by
    rcases sq_eq_one_iff.mp hu' with h'|h' <;> simp [h']
  have hi0 := inertia_i hp hg hi'
  constructor
  · rcases quadratic_sign hr' σ with hσ|hσ
    · left
      have h' := (roots_action_iff hm hl P σ hPf 1 1).mpr
        ⟨by simpa using hσ,by simpa using hi0⟩
      simpa [geomTor] using h'
    right
    have h' := (roots_action_iff hm hl P σ hPf (-1) 1).mpr
      ⟨by simpa using hσ,by simpa using hi0⟩
    simpa [geomTor,axis1] using h'
  rcases quadratic_sign hs' σ with hσ|hσ
  · left
    have h' := (roots_action_iff hm hl Q σ hQf 1 1).mpr
      ⟨by simpa using hu0,by simpa using hσ⟩
    simpa [geomTor] using h'
  right
  have h' := (roots_action_iff hm hl Q σ hQf 1 (-1)).mpr
    ⟨by simpa using hu0,by simpa using hσ⟩
  simpa [geomTor,axis0] using h'

end ReciprocalSums.Shear
