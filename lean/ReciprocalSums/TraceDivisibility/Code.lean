import ReciprocalSums.TraceDivisibility.Parity
import Mathlib.Data.Rat.Sqrt
import Mathlib.RingTheory.Trace.Basic

/-! Explicit conjugation-fixed code. Only rational trace and norm are
needed. If the plus sign gives zero, switching the root is justified
algebraically rather than by a bound or a search. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation ReciprocalSums.Diophantine.Parity
open scoped Classical
variable {p : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

def code (t n : ℚ) : ℚ :=
  let u := Rat.sqrt n
  if t + 2*u=0 then t-2*u else t+2*u

omit hP in
lemma code_valid {t n : ℚ} (hn : n≠0) (hs : IsSquare n) :
    code t n ≠ 0 ∧ ∃ u : ℚ, u^2=n ∧ code t n=t+2*u := by
  have he : Rat.sqrt n ^ 2=n := by
    rw [sq]
    exact (Rat.exists_mul_self n).mp (by obtain ⟨x,hx⟩ := hs;exact ⟨x,hx.symm⟩)
  have hu : Rat.sqrt n ≠ 0 := fun h => hn (by rw [←he,h]; norm_num)
  unfold code
  dsimp only
  split
  · rename_i hz
    refine ⟨fun hh => hu (by linarith),-Rat.sqrt n,by rw [neg_sq,he],by ring⟩
  rename_i hz
  exact ⟨hz,Rat.sqrt n,he,rfl⟩

def tag (χ : Quad ℚ) (x : cutField χ) : ℚ :=
  code (Algebra.trace ℚ (cutField χ) x) (Algebra.norm ℚ x)

lemma tag_valid (hd : Cuts (-(p:ℚ)) χ) {x : cutField χ}
    (hx : x≠0) (hs : IsSquare (Algebra.norm ℚ x)) :
    tag χ x ≠ 0 ∧ IsSquare (fieldParam χ (tag χ x)/x) := by
  let : Algebra.IsQuadraticExtension ℚ (cutField χ) :=
    { finrank_eq_two' := companion_degree hd }
  let j := algebraMap ℚ (cutField χ)
  obtain ⟨hn,u,hu,he⟩ := code_valid (t:=Algebra.trace ℚ (cutField χ) x)
    (Algebra.norm_ne_zero_iff.mpr hx) hs
  refine ⟨hn, (isSquare_iff_exists_sq _).mpr ⟨(x+j u)/x,?_⟩⟩
  have ht := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ x
  rw [Algebra.smul_def,←hu,map_pow] at ht
  unfold fieldParam tag
  rw [he,map_add,map_mul,map_ofNat]
  unfold j
  field_simp
  linear_combination -ht

end ReciprocalSums.TraceDivisibility
