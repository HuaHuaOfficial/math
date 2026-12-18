import DotsCrossKCurve
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Statement

/-! The form is attached to the *unscaled* equation y²=x(x−α)(x−β).
Here the actual CP22 statement is a parameter.  No comparison of two
different twists or arbitrary Euler table is used. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open WeierstrassCurve ModularForm CongruenceSubgroup UpperHalfPlane
open scoped Classical ModularForm MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 800000

def OddL (α β : ℚ) : Prop :=
  ∃ (M : ℕ) (g : CuspForm (Gamma1 M) 2), 0 < M ∧
    (∀ γ : SL(2,ℤ), γ ∈ Gamma0 M →
      (g:ℍ→ℂ) ∣[(2:ℤ)] γ = (1 : DirichletCharacter ℂ M) (γ 1 1) • (g:ℍ→ℂ)) ∧
    ∀ n : ℕ, Odd n → (qExpansion 1 (g:ℍ→ℂ)).coeff n = ((E α β).LFunction n : ℂ)

theorem oddL_of_modular
    (h : OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem)
    {α β : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) : OddL α β := by
  letI : (E α β).IsElliptic := elliptic ha hb hab
  obtain ⟨f,hε,hf⟩ := h (E α β)
  refine ⟨f.level,f.form,f.positive,?_,fun n _ => hf n⟩
  intro γ hγ
  have hd := f.diamond γ hγ
  rw [hε] at hd
  exact hd

theorem OddL.form {α β : ℚ} (h : OddL α β) :
    ∃ (M : ℕ) (g : CuspForm (Gamma1 M) 2), 0 < M ∧
      (∀ γ : SL(2,ℤ), γ ∈ Gamma0 M → (g:ℍ→ℂ) ∣[(2:ℤ)] γ = (g:ℍ→ℂ)) ∧
      ∀ n : ℕ, Odd n → (qExpansion 1 (g:ℍ→ℂ)).coeff n = ((E α β).LFunction n : ℂ) := by
  obtain ⟨M,g,hM,hg,ht⟩ := h
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨M,g,hM,?_,ht⟩
  intro γ hγ
  have hu : IsUnit (γ 1 1:ZMod M) :=
    (Group.isUnit (⟨γ,hγ⟩ : Gamma0 M)).map (Gamma0Map M)
  rw [hg γ hγ,MulChar.one_apply hu,one_smul]

#print axioms oddL_of_modular
#print axioms OddL.form
end DotsLift.CrossPrime.Triad
