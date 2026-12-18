import DotsSelmerTopology

/-! Agreement of the ordinary finite-cotype rank, the rank of the
algebraic ℤ₂ dual and that of the continuous ℤ₂-linear dual, on the
one and the same Selmer group. -/
noncomputable section
namespace DotsCurve
open AstraSelmer
open scoped Classical
variable {S : Type} [AddCommGroup S]

def continuousDualEquiv [TopologicalSpace S] [DiscreteTopology S] [Module ℤ_[2] S]
    (hp : TwoPrimary S) : (S →L[ℤ_[2]] DyadicModule) ≃ₗ[ℤ_[2]] DualTwo S where
  toFun f := f.toLinearMap.toAddMonoidHom
  invFun f :=
    { toLinearMap := { f with map_smul' := linear_on_primary hp f }
      cont := continuous_of_discreteTopology }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_rank_finite [Finite S] [Module.Finite ℤ_[2] (DualTwo S)] :
    Module.finrank ℤ_[2] (DualTwo S)=0 := by
  apply Module.finrank_eq_zero_iff_isTorsion.mpr
  intro f
  let d : ℤ_[2] := Nat.card S
  have hd : d≠0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨⟨d,mem_nonZeroDivisors_of_ne_zero hd⟩,?_⟩
  change (Nat.card S : ℤ_[2]) • f=0
  rw [Nat.cast_smul_eq_nsmul]
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.nsmul_apply,←map_nsmul,card_nsmul_eq_zero',map_zero]
  rfl

theorem dyadic_faithful (a : ℤ_[2]) (h : ∀ x : DyadicModule, a • x=0) : a=0 := by
  by_contra ha
  have hn : (a:ℚ_[2])≠0 := PadicInt.coe_ne_zero.mpr ha
  have hx := h (lattice.mkQ ((a:ℚ_[2])⁻¹/2))
  rw [dyadic_smul,show (a:ℚ_[2])*((a:ℚ_[2])⁻¹/2)=1/2 by field_simp] at hx
  exact halfClass_nonzero (dyadicModuleEquiv.injective
    (show dyadicModuleEquiv halfClass=dyadicModuleEquiv 0 from hx.trans (map_zero _).symm))

theorem dual_rank_infinite [Module.Finite ℤ_[2] (DualTwo S)] (e : S ≃+ Dyadic) :
    1 ≤ Module.finrank ℤ_[2] (DualTwo S) := by
  let g := e.trans dyadicModuleEquiv
  let f : ℤ_[2] →ₗ[ℤ_[2]] DualTwo S := LinearMap.toSpanSingleton _ _ g.toAddMonoidHom
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply dyadic_faithful
    intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    exact congrArg (fun φ : DualTwo S => φ x) ha
  exact (Module.finrank_self ℤ_[2]).symm.le.trans
    (LinearMap.finrank_le_finrank_of_injective hi)

variable {K : ℕ} {ε m : ℚ}

theorem corank_eq_dual (s : Sample K ε m) {r : ℕ} (hr : Corank (SelInf m) r) :
    Module.finrank ℤ_[2] (DualTwo (SelInf m))=r := by
  obtain ⟨hf,h1⟩ := sample_selmer_corank s
  obtain ⟨-,hc,-,hu⟩ := sample_actual_corank s
  by_cases hz : r=0
  · let _ := finite_iff_corank_zero.mpr (show Corank (SelInf m) 0 by rwa [←hz])
    exact dual_rank_finite.trans hz.symm
  have hi := corank_positive_infinite hr (Nat.pos_of_ne_zero hz)
  obtain ⟨e⟩ := hc.resolve_left hi.not_finite
  exact (le_antisymm h1 (dual_rank_infinite e)).trans
    (le_antisymm (hu r hr) (Nat.pos_of_ne_zero hz)).symm

theorem corank_eq_continuous (s : Sample K ε m) {r : ℕ} (hr : Corank (SelInf m) r) :
    Module.finrank ℤ_[2] (SelInf m →L[ℤ_[2]] DyadicModule)=r :=
  (continuousDualEquiv (selmer_primary m)).finrank_eq.trans (corank_eq_dual s hr)

theorem sample_pontryagin_rank (s : Sample K ε m) :
    Module.Finite ℤ_[2] (SelInf m →L[ℤ_[2]] DyadicModule) ∧
    Module.finrank ℤ_[2] (SelInf m →L[ℤ_[2]] DyadicModule)≤1 ∧
    (Finite (ShaPrimary m) ↔ Module.finrank ℤ (Points m)=
      Module.finrank ℤ_[2] (SelInf m →L[ℤ_[2]] DyadicModule)) := by
  obtain ⟨hf,h1⟩ := sample_selmer_corank s
  let e := continuousDualEquiv (selmer_primary m)
  obtain ⟨r,hr⟩ := (sample_actual_corank s).2.2.1
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.le.trans h1,?_⟩
  rw [corank_eq_continuous s hr]
  exact sample_finite_iff_rank s hr

end DotsCurve
#print axioms DotsCurve.continuousDualEquiv
#print axioms DotsCurve.dual_rank_finite
#print axioms DotsCurve.dual_rank_infinite
#print axioms DotsCurve.corank_eq_dual
#print axioms DotsCurve.corank_eq_continuous
#print axioms DotsCurve.sample_pontryagin_rank
