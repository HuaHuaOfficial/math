import ReciprocalSums.PrimeSelection.CrossPMixed
import ReciprocalSums.PrimeSelection.CrossPDefect

/-! The mixed fourth cup obeys an ordinary differential identity
with the single binary correction coming from the twist.  The same
identity applies to a binary difference of genuine lifts. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

variable {n:ℕ} {χ:Quad ℚ} {a c:Mark}

theorem empty_left {P:Geom α β} (hp:(2:ℕ)^n • P=0) :
    pairing ha hb hab n 0 P=1 := by
  have h₀ : (2:ℕ)^n • (0:Geom α β)=0 := smul_zero _
  have h := bi_left ha hb hab h₀ h₀ hp
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem empty_right {P:Geom α β} (hp:(2:ℕ)^n • P=0) :
    pairing ha hb hab n P 0=1 := by
  rw [pairing_flip,empty_left ha hb hab hp,inv_one]

theorem drift_ann (χ:Quad ℚ) (c:Mark) (g j:Γ ℚ) (hn:0<n) :
    (2:ℕ)^n • drift ha hb hab χ c g j=0 := by
  cases n with
  | zero => omega
  | succ n =>
    unfold drift
    split
    · exact smul_zero _
    rw [pow_succ,mul_smul,digit_two,smul_zero]

theorem drift_eval {P:Geom α β} {k:Γ ℚ} (g j:Γ ℚ)
    (hp:(2:ℕ)^n • P=0)
    (hl:pairing ha hb hab n (digit ha hb hab c j) P=ReciprocalSums.WeilPairing.Descent.encode ℚ (plane a c j k)) :
    pairing ha hb hab n (drift ha hb hab χ c g j) P=
      ReciprocalSums.WeilPairing.Descent.encode ℚ (bits χ g*plane a c j k) := by
  by_cases he:χ g=1
  · rw [drift,ite_eq_left he,empty_left ha hb hab hp,bits,ite_eq_left he,zero_mul]
    simp [ReciprocalSums.WeilPairing.Descent.encode]
  rw [drift,ite_eq_right he,hl,bits,ite_eq_right he,one_mul]

theorem mixed_law (hn:0<n) {F L:Γ ℚ→Geom α β}
    (hf:∀g,(2:ℕ)^n • F g=0) (hl:∀g,(2:ℕ)^n • L g=0)
    (ha₀:∀g j,L (g*j)=act (stable α β) g (L j)+L g)
    (hc₀:∀g j,F (g*j)=act (stable α β) g (F j)+F g+drift ha hb hab χ c g j)
    (hd:∀g j k, pairing ha hb hab n (digit ha hb hab c j) (act (stable α β) g (L k))=
      ReciprocalSums.WeilPairing.Descent.encode ℚ (plane a c j k)) (g j k:Γ ℚ) :
    mixed ha hb hab n F L g j * mixed ha hb hab n F L (g*j) k =
      actU g (mixed ha hb hab n F L j k) * mixed ha hb hab n F L g (j*k) *
        ReciprocalSums.WeilPairing.Descent.encode ℚ (bits χ g * plane a c j k) := by
  have hsum : (2:ℕ)^n • (act (stable α β) g (F j)+F g)=0 := by
    rw [nsmul_add,act_ann g (hf j),hf,zero_add]
  have u:=act_ann (g*j) (hl k)
  have w:=act_ann g (hl j)
  have e := equivariant ha hb hab g n (F j) (act (stable α β) j (L k))
  rw [←act_mul (h:=stable α β) g j] at e
  unfold mixed
  rw [hc₀,ha₀,act_add,←act_mul (h:=stable α β) g j,
    bi_left ha hb hab hsum (drift_ann ha hb hab χ c g j hn) u,
    bi_left ha hb hab (act_ann g (hf j)) (hf g) u,
    bi_right ha hb hab (hf g) u w,
    drift_eval ha hb hab (χ:=χ) g j u (hd (g*j) j k),←e]
  ac_rfl

theorem mixed_annihilates {F L:Γ ℚ→Geom α β}
    (hf:∀g,(2:ℕ)^n • F g=0) (hl:∀g,(2:ℕ)^n • L g=0)
    {g:Γ ℚ} (hF:F g=0) (hL:L g=0) (j:Γ ℚ) :
    mixed ha hb hab n F L g j=1 ∧ mixed ha hb hab n F L j g=1 := by
  have e:act (stable α β) j 0=0 := map_zero (actHom (stable α β) j)
  constructor
  · rw [mixed,hF,empty_left ha hb hab (act_ann g (hl j))]
  rw [mixed,hL,e,empty_right ha hb hab (hf j)]

end ReciprocalSums.CrossPrime.Triad
