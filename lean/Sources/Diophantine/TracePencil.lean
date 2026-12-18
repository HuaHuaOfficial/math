import DotsTraceSigned
import DotsExactRouteGuard

/-! No field extension need be constructed to check a factor. For one
monic factor of the ordinary pencil, only its two evaluations enter the
stated parity check. Equal parameters are threaded through each step. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DotsTrace
open DotsCover DotsCurve DotsParity DotsExact Polynomial
variable {K p : ℕ} {ε m : ℚ}

def Pencil (p : ℕ) (m : ℚ) : Prop :=
  ∃ f b : ℚ[X], f.Monic ∧ f.eval 0≠0 ∧ f.eval (-1)≠0 ∧
    f ∣ X*((X+1)*(X+C m))+b^2 ∧ (f.eval (-1)<0 ↔ Even (padicValRat p (f.eval 0)))

theorem pencil_iff (s : Sample K ε m) (hp : p.Prime) (hm : ¬E p m) :
    Pencil p m ↔ RankHere m := by
  constructor
  · rintro ⟨f,b,hf,h₀,h₁,hh,h⟩
    have hL : Pair.L m f=f.eval 0 := by
      simp [Pair.L,Pair.atRoot,hf.leadingCoeff,h₀]
    have hR : Pair.R m f=f.eval (-1) := by
      simp [Pair.R,Pair.atRoot,hf.leadingCoeff,h₁]
    have hv := Pair.descend s.gates.1.ne' s.gates.2.1.ne
      (hL.trans_ne h₀) (hR.trans_ne h₁) (b:=b) hh
    rw [hL,hR] at hv
    exact signed_pair s hp hm h₀ h₁ hv h
  intro h
  obtain ⟨x,y,hx,hx',hy,hs⟩ := sample_rational s h
  have hE : Even (padicValRat p x) := E.square hp hs
  refine ⟨X-C (-x),C y,monic_X_sub_C _,by simpa using hx,?_,dvd_iff_isRoot.mpr ?_,?_⟩
  · rw [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun e => hx'.ne (neg_injective e.symm)
  · simp only [IsRoot,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one]
    linear_combination hy
  simp only [eval_sub,eval_X,eval_C,sub_neg_eq_add,zero_add,neg_add_eq_sub]
  exact iff_of_true (sub_neg.mpr hx') hE

def NormInput (m : ℚ) : Prop := ∃ p:ℕ,p.Prime ∧ ¬E p m ∧ PointsTest p m
def FactorInput (m : ℚ) : Prop := ∃ p:ℕ,p.Prime ∧ ¬E p m ∧ Pencil p m

theorem routes (s : Sample K ε m) (B : ℕ) :
    (NormInput m ↔ RankHere m) ∧ (FactorInput m ↔ RankHere m) ∧
      (NormInput m ↔ RealTestAt B m) ∧ (FactorInput m ↔ SignedCover m) := by
  obtain ⟨p,hp,hm⟩ := (sample_small s).2
  have hn : NormInput m ↔ RankHere m := by
    constructor
    · rintro ⟨r,hr,ht,h⟩
      exact (points_iff s hr ht).mp h
    exact fun h => ⟨p,hp,hm,(points_iff s hp hm).mpr h⟩
  have hf : FactorInput m ↔ RankHere m := by
    constructor
    · rintro ⟨r,hr,ht,h⟩
      exact (pencil_iff s hr ht).mp h
    exact fun h => ⟨p,hp,hm,(pencil_iff s hp hm).mpr h⟩
  exact ⟨hn,hf,hn.trans (real_test_iff s B).symm,hf.trans (sample_iff s).symm⟩

theorem full_of_factor (h : BroadJoint FactorInput) : Full := by
  apply full_of_broad
  intro N hN
  obtain ⟨z,hz,hf⟩ := h N hN
  exact ⟨z,hz,(routes ((chosen N hN).ribbon_sample hz) 0).2.1.mp hf⟩

theorem full_of_norm (h : BroadJoint NormInput) : Full := by
  apply full_of_broad
  intro N hN
  obtain ⟨z,hz,hf⟩ := h N hN
  exact ⟨z,hz,(routes ((chosen N hN).ribbon_sample hz) 0).1.mp hf⟩

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for claim in [``full_of_trace,``full_of_cover,``full_of_factor,``full_of_norm] do
    let ok ← try
      checkClosed claim ``Full
      pure true
    catch _ => pure false
    if ok then throwError "Conditional theorem {claim} passed the closed gate"
    logInfo m!"REJECTED {claim} : Full (extra hypothesis)"

end DotsTrace
#print DotsTrace.Pencil
#print DotsTrace.PointsTest
#check DotsTrace.routes
#check DotsTrace.full_of_factor
#check DotsTrace.full_of_norm
#print axioms DotsTrace.pencil_iff
#print axioms DotsTrace.routes
#print axioms DotsTrace.full_of_factor
#print axioms DotsTrace.full_of_norm
