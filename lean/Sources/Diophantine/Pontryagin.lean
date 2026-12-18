import DotsCharacters

/-! Compact-open Pontryagin dual and its ℤ₂-module rank.
For a fixed x killed by 2ⁿ its evaluations range over a *finite*
subspace of Circle. No discreteness of all roots of unity is claimed. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Topology
open scoped Topology Classical
variable {S : Type} [AddCommGroup S] [TopologicalSpace S] [DiscreteTopology S]
  [Module ℤ_[2] S]

def underlyingMap (f : S →L[ℤ_[2]] DyadicModule) : C(S,DyadicModule) :=
  ⟨f,f.continuous⟩

scoped instance compactOpenDual : TopologicalSpace (S →L[ℤ_[2]] DyadicModule) :=
  TopologicalSpace.induced underlyingMap inferInstance

scoped instance compactOpenDualT2 : T2Space (S →L[ℤ_[2]] DyadicModule) :=
  (Topology.IsEmbedding.induced
    (show Function.Injective (underlyingMap (S:=S)) from
      fun _ _ h => ContinuousLinearMap.ext fun x => congrArg
        (fun f : C(S,DyadicModule) => f x) h)).t2Space

theorem char_action_continuous (hp : TwoPrimary S) :
    ContinuousSMul ℤ_[2] (Characters S) := by
  let _ := continuous_primary hp
  constructor
  change Continuous (fun p : ℤ_[2] × Characters S =>
    ((p.1 • p.2).toMul : Multiplicative S →ₜ* Circle))
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  apply continuous_prod_of_discrete_right.mpr
  intro x
  have hc : Continuous (fun p : ℤ_[2] × Characters S =>
      (p.2.toMul : Multiplicative S →ₜ* Circle)) := continuous_snd
  have hs : Continuous (fun p : ℤ_[2] × Characters S => p.1 • x.toAdd) :=
    continuous_fst.smul continuous_const
  have he : Continuous (fun p : ℤ_[2] × Characters S =>
      Multiplicative.ofAdd (p.1 • x.toAdd)) := hs
  have hh := Continuous.eval (F:=Multiplicative S →ₜ* Circle) hc he
  exact hh

theorem char_eval_dyadic (hp : TwoPrimary S) (x : S) :
    Continuous (fun χ : Characters S => charactersToContinuous hp χ x) := by
  obtain ⟨n,hn⟩ := hp x
  let _ := roots_two.1
  let _ := (layer_growth TwoRoots n).1
  let f : Characters S → layer TwoRoots n := fun χ =>
    ⟨rootValued hp χ x,by change (2:ℕ)^n • rootValued hp χ x=0; rw [←map_nsmul,hn,map_zero]⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_eval_const (F:=Multiplicative S →ₜ* Circle) (Multiplicative.ofAdd x)
  exact (continuous_of_discreteTopology
    (f:=fun u : layer TwoRoots n => dyadicRoots.symm u.val)).comp hf

theorem chars_continuous (hp : TwoPrimary S) : Continuous (charactersToContinuous hp) := by
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_prod_of_discrete_right.mpr (char_eval_dyadic hp)

def pontryaginComparison (hp : TwoPrimary S) :
    Characters S ≃L[ℤ_[2]] (S →L[ℤ_[2]] DyadicModule) :=
  { toLinearEquiv := charactersToContinuous hp
    continuous_toFun := chars_continuous hp
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2
      (f:=(charactersToContinuous hp).toEquiv) (chars_continuous hp)).symm.continuous }

theorem sample_character_rank {m : ℚ} {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Module.Finite ℤ_[2] (Characters (SelInf m)) ∧
    Module.finrank ℤ_[2] (Characters (SelInf m))≤1 ∧
    (Finite (ShaPrimary m) ↔ Module.finrank ℤ (Points m)=
      Module.finrank ℤ_[2] (Characters (SelInf m))) := by
  obtain ⟨hfin,hle,hh⟩ := sample_pontryagin_rank s
  let e := (pontryaginComparison (selmer_primary m)).toLinearEquiv
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.le.trans hle,?_⟩
  rwa [e.finrank_eq]

end DotsCurve
#print axioms DotsCurve.char_action_continuous
#print axioms DotsCurve.char_eval_dyadic
#print axioms DotsCurve.pontryaginComparison
#print axioms DotsCurve.sample_character_rank
