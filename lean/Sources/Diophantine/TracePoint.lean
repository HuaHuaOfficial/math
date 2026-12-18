import DotsTraceNorm
import DotsExactOpen
import Mathlib.Tactic.ComputeDegree

/-! Receiver on the exact rational family. Existence of points over
extension fields is used only when their actual norm has the right sign. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace DotsTrace
open Polynomial DotsExact Reciprocal

def phase (m : ℚ) : ℚ[X] := X^2-C (2*(1+m))*X+C ((1-m)^2)

lemma phase_lc (m : ℚ) : 0 < (phase m).leadingCoeff := by
  have hd : (phase m).natDegree=2 := by unfold phase;compute_degree!
  rw [leadingCoeff,hd]
  simp only [phase,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  norm_num

lemma phase_at {m : ℚ} (hm : m ≠ 1) : 0 < (phase m).eval 0 := by
  simpa [phase] using sq_pos_of_ne_zero (sub_ne_zero.mpr hm.symm)

lemma phase_deg (m : ℚ) : (phase m).natDegree ≤ 2 := by
  unfold phase
  compute_degree!

def Certificate (m : ℚ) : Prop :=
  ∃ f b : ℚ[X], orient f<0 ∧ f ∣ X*phase m+b^2

theorem certificate_point {m : ℚ} (hm : m≠1) :
    Certificate m ↔ ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) := by
  rw [Certificate,certificate_iff (phase_at hm) (phase_lc m) (phase_deg m)]
  constructor
  · rintro ⟨u,y,hu,h⟩
    refine ⟨-u,y,neg_neg_of_pos hu,?_⟩
    simp [phase] at h
    linarith
  rintro ⟨x,y,hx,h⟩
  refine ⟨-x,y,neg_pos.mpr hx,?_⟩
  simp [phase]
  linarith

theorem norm_certificate {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {m : ℚ} {x y : E} (hn : Algebra.norm ℚ x<0)
    (he : y^2=x*(x^2+2*(1+algebraMap ℚ E m)*x+(1-algebraMap ℚ E m)^2)) :
    Certificate m := by
  apply extension_certificate (y:=y) (u:=-x) (p:=phase m)
  · simpa using hn
  · simp [phase,he]

theorem norm_descent {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {m : ℚ} (hm : m≠1) {x y : E} (hn : Algebra.norm ℚ x<0)
    (he : y^2=x*(x^2+2*(1+algebraMap ℚ E m)*x+(1-algebraMap ℚ E m)^2)) :
    ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) :=
  (certificate_point hm).mp (norm_certificate hn he)

def Test (K : ℚ) : Prop :=
  ∃ t m : ℚ, 1<t ∧ t<K ∧ (1-m)*(t-1)*(K-t)=16*t ∧ Certificate m

theorem test_iff (K : ℚ) : Test K ↔ OpenPoint K := by
  have ne : ∀ t m : ℚ, 1<t → (1-m)*(t-1)*(K-t)=16*t → m≠1 := by
    intro t m ht hv he
    subst m
    linarith
  constructor
  · rintro ⟨t,m,ht,ht',he,hc⟩
    obtain ⟨x,y,hx,hy⟩ := (certificate_point (ne t m ht he)).mp hc
    exact ⟨t,m,x,y,ht,ht',he,hx,hy⟩
  rintro ⟨t,m,x,y,ht,ht',he,hx,hy⟩
  exact ⟨t,m,ht,ht',he,(certificate_point (ne t m ht he)).mpr ⟨x,y,hx,hy⟩⟩

theorem full_of_trace (h : ∀ N : ℕ, 3≤N → Test (4*((N:ℚ)+5))) : Full :=
  full_of_open (fun N hN => (test_iff _).mp (h N hN))

end DotsTrace
#check DotsTrace.norm_descent
#print axioms DotsTrace.norm_descent
#print axioms DotsTrace.test_iff
#print axioms DotsTrace.full_of_trace
