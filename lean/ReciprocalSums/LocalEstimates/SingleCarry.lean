import ReciprocalSums.LocalEstimates.SingleRows
import ReciprocalSums.HigherOrderEstimates.End

/-! One-axis reassembly, preserving the original coordinates on W.
After every correction the same denominator works both in the original
factorization and at every dilation.  No product indexed by S is taken. -/

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization ReciprocalSums.Diophantine.High Filter
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.LocalEstimates.Single
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)

def State (S : Finset ℕ) (H M : ℕ) (X₀ X : Sym F) (Z : ℝ) (m : ℕ) : Prop :=
  (∃ E R : Sym F, E * X * R = X₀ ∧
    F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp Z) E ∧
    F.SymbolRationalGrid b w hf (fun _ => 1) m R) ∧
  ∀ a ∈ S, F.SymbolFactorizationIn b w hf (fun _ : Unit => (H:ℝ)/M) (dilHom F a X) Z m W

theorem start {m H M : ℕ} {B Z : ℝ} {S : Finset ℕ} {X : Sym F}
    (hH : 0 < H) (hM : 0 < M) (hB : B ≤ Z)
    (hx : ∀ a ∈ S, F.SymbolFactorizationIn b w hf (fun _ : Unit => (H:ℝ)/M)
      (dilHom F a X) B m W) :
    State F b w hf W S H M X X Z m := by
  refine ⟨⟨1,1,by simp,?_,?_⟩,?_⟩
  · exact F.symbolSlowBound_one b w hf (fun _ => 1) (fun _ : Unit => (H:ℝ))
      (fun _ => by positivity) (Real.exp_pos _).le
  · exact F.symbolRationalGrid_one b w hf (fun _ : Unit => 1) m
  intro a ha
  obtain ⟨E,P,R,he,hE,hR,hP⟩ := hx a ha
  exact ⟨E,P,R,he,F.symbolSlowBound_mono b w hf (fun _ => 1) _
    (fun _ => by positivity) (Real.exp_le_exp.mpr hB) _ hE,hR,hP⟩

theorem dilute {H M a : ℕ} {T : ℝ} {E : Sym F}
    (hH : 0 < H) (hM : 0 < M) (ha : 0 < a) (haM : a ≤ M)
    (he : F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp T) E) :
    F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => (H:ℝ)/M)
      (Real.exp T) (dilHom F a E) := by
  have hphys : ∀ _ : Unit, Real.exp (-(0:ℝ)) * (|((a:ℚ):ℝ)| * ((H:ℝ)/M)) ≤ H := by
    intro _
    simp only [neg_zero,Real.exp_zero,one_mul,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr haM) (by positivity)
  simpa only [mul_zero,add_zero] using F.symbolSlowBound_dilation_physical
    b w hf (fun _ : Unit => (H:ℝ)) (fun _ => (H:ℝ)/M)
    (fun _ => by positivity) (fun _ => by positivity) T 0 le_rfl (a:ℚ)
    (by positivity) hphys E he

theorem update {C m l H M : ℕ} {Z T J : ℝ} {S : Finset ℕ} {X₀ X E R : Sym F}
    (hC : MulRoom s C) (hH : 0 < H) (hM : 0 < M) (hS : S ⊆ Ioc 0 M)
    (hm : 0 < m) (hl : 0 < l) (hml : m ∣ l) (hlT : (l:ℝ) ≤ Real.exp T)
    (hT : 1 ≤ T) (hZ : Z ≤ T) (hd : (d:ℝ) ≤ T) (hc : logBound C T ≤ J)
    (hbr : ∀ i j k, rationalLogHeight (b.repr ⁅b i,b j⁆ k) ≤ T)
    (hOld : State F b w hf W S H M X₀ X Z m)
    (hE : F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => (H:ℝ)) (Real.exp T) E)
    (hR : F.SymbolRationalGrid b w hf (fun _ => 1) l R) :
    ∃ g : ℕ, 0 < g ∧ (g:ℝ) ≤ Real.exp J ∧ l ∣ g ∧
      State F b w hf W S H M X₀ (E⁻¹*X*R⁻¹) J g := by
  obtain ⟨g,hg,hgJ,hlg,hgrid,hslow⟩ := hC F b w hf T hT
    (by rw [Fintype.card_fin]; exact hd) hbr l hl hlT
  have hbase := Real.exp_le_exp.mpr hZ
  have hfin := Real.exp_le_exp.mpr hc
  refine ⟨g,hg,hgJ.trans hfin,hlg,?_,?_⟩
  · obtain ⟨A,B,hAB,hA,hB⟩ := hOld.1
    refine ⟨A*E,R*B,?_,?_,?_⟩
    · rw [← hAB]
      group
    · have ht : ∀ _ : Unit, (0:ℝ) < H := fun _ => by positivity
      exact F.symbolSlowBound_mono b w hf (fun _ => 1) _ ht hfin _
        (hslow _ ht A E (F.symbolSlowBound_mono b w hf (fun _ => 1) _ ht hbase _ hA) hE)
    · exact hgrid R B hR (F.symbolRationalGrid_mono b w hf (fun _ => 1) hm hml B hB)
  · intro a ha
    obtain ⟨ha0,haM⟩ := mem_Ioc.mp (hS ha)
    obtain ⟨A,P,B,hAB,hA,hB,hP⟩ := hOld.2 a ha
    refine ⟨(dilHom F a E)⁻¹*A,P,B*(dilHom F a R)⁻¹,?_,?_,?_,hP⟩
    · rw [map_mul,map_mul,map_inv,map_inv,←hAB]
      simp only [mul_assoc]
    · have ht : ∀ _ : Unit, (0:ℝ) < (H:ℝ)/M := fun _ => by positivity
      apply F.symbolSlowBound_mono b w hf (fun _ => 1) _ ht hfin
      apply hslow _ ht
      · rw [F.symbolSlowBound_inv_iff]
        exact dilute F b w hf hH hM ha0 haM hE
      exact F.symbolSlowBound_mono b w hf (fun _ => 1) _ ht hbase _ hA
    · apply hgrid B _ (F.symbolRationalGrid_mono b w hf (fun _ => 1) hm hml B hB)
      apply F.symbolRationalGrid_inv b w hf (fun _ => 1) l
      simpa using F.symbolRationalGrid_dilation_ratio b w hf (fun _ : Unit => 1)
        l 1 (a:ℤ) (by decide) R hR

theorem finish {m H M : ℕ} {B Z : ℝ} {S : Finset ℕ} {X₀ X : Sym F}
    {η : L →ₗ[ℚ] ℚ} {u : Fin d → F.AssociatedGraded}
    (hH : 0 < H) (hm : 0 < m) (hmp : (m:ℝ) ≤ Real.exp B) (hB : B ≤ Z)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b w hf) w W.toSubmodule)
    (hheight : ∀ i j, rationalLogHeight ((F.associatedGradedBasis b w hf).repr (u i) j) ≤ Z)
    (htop : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b w hf) w s x = x →
      F.gradedFrequency b w hf η x = 0)
    (h : State F b w hf W S H M X₀ X B m)
    (hx : Good F b w hf W (s+1) X) :
    F.ControlledSymbolFactorization b w hf η (fun _ : Unit => (H:ℝ)) X₀ Z := by
  obtain ⟨A,R,hAR,hA,hR⟩ := h.1
  have he := Real.exp_le_exp.mpr hB
  exact ⟨m,A,X,R,W,u,hm,hmp.trans he,hAR,
    F.symbolSlowBound_mono b w hf (fun _ => 1) _ (fun _ => by positivity) he _ hA,
    hR,hu,hW,hheight,htop,good_last F b w hf W hx⟩

end ReciprocalSums.LocalEstimates.Single
end
