import DotsPontryagin

/-! CP105. The covariant Tate module of the actual two-primary Selmer
group. We use Hom(ℚ₂/ℤ₂, S), not its contravariant Pontryagin dual.
Both have the same rank here; no finiteness of Sha is assumed. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Module
open scoped Classical TensorProduct

abbrev Tate (S : Type) [AddCommGroup S] := DyadicModule →+ S
abbrev RationalTate (F : Type*) [Field F] [Algebra ℤ_[2] F]
    (S : Type) [AddCommGroup S] [Module ℤ_[2] S] := F ⊗[ℤ_[2]] Tate S

theorem dyadic_div {a : ℤ_[2]} (ha : a ≠ 0) (x : DyadicModule) :
    ∃ y : DyadicModule, a • y = x := by
  obtain ⟨u,rfl⟩ := dyadic_rep x
  exact ⟨lattice.mkQ (u/(a:ℚ_[2])),by rw [dyadic_smul,mul_div_cancel₀ _ (PadicInt.coe_ne_zero.mpr ha)]⟩

section
variable {S : Type} [AddCommGroup S] [Module ℤ_[2] S]

theorem tate_regular : Module.IsTorsionFree ℤ_[2] (Tate S) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a f h
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (AddMonoidHom.ext fun x => ?_)
  obtain ⟨y,rfl⟩ := dyadic_div ha x
  rw [linear_on_primary module_primary f a y]
  exact congrArg (fun g : Tate S => g y) h

omit [Module ℤ_[2] S] in
theorem tate_zero [Finite S] : Subsingleton (Tate S) := by
  have h (f : Tate S) : f = 0 := by
    ext x
    obtain ⟨y,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr (Nat.card_pos (α:=S)).ne') x
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,card_nsmul_eq_zero']
    rfl
  exact ⟨fun f g => (h f).trans (h g).symm⟩

def tateDual (e : S ≃+ DyadicModule) : Tate S ≃ₗ[ℤ_[2]] DualTwo S where
  toFun f := e.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  invFun f := e.symm.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)
  left_inv f := AddMonoidHom.ext fun x => by simp
  right_inv f := AddMonoidHom.ext fun x => by simp
  map_add' f g := AddMonoidHom.ext fun x => by simp
  map_smul' a f := by
    apply AddMonoidHom.ext
    intro x
    have hp : TwoPrimary S := by
      intro y
      obtain ⟨n,hn⟩ := module_primary (e y)
      exact ⟨n,e.injective (by rw [map_nsmul,hn,map_zero])⟩
    exact linear_on_primary hp e.toAddMonoidHom a (f (e x))

theorem tate_rank [Module.Finite ℤ_[2] (DualTwo S)]
    (hd : Finite S ∨ Nonempty (S ≃+ Dyadic)) :
    Module.Finite ℤ_[2] (Tate S) ∧ finrank ℤ_[2] (Tate S) = finrank ℤ_[2] (DualTwo S) := by
  rcases hd with hf | he
  · let _ := tate_zero (S:=S)
    refine ⟨inferInstance,?_⟩
    rw [finrank_zero_of_subsingleton,dual_rank_finite]
  obtain ⟨e⟩ := he
  let t := tateDual (e.trans dyadicModuleEquiv)
  exact ⟨Module.Finite.of_surjective t.symm.toLinearMap t.symm.surjective,t.finrank_eq⟩
end

variable {K : ℕ} {ε m : ℚ}

theorem sample_tate (s : Sample K ε m) :
    Module.Finite ℤ_[2] (Tate (SelInf m)) ∧
    finrank ℤ_[2] (Tate (SelInf m)) = finrank ℤ_[2] (Characters (SelInf m)) := by
  let _ := (sample_selmer_corank s).1
  obtain ⟨hf,hr⟩ := tate_rank (sample_actual_corank s).2.1
  refine ⟨hf,?_⟩
  rw [hr,(pontryaginComparison (selmer_primary m)).toLinearEquiv.finrank_eq,
    (continuousDualEquiv (selmer_primary m)).finrank_eq]

theorem sample_rational_tate (F : Type*) [Field F] [Algebra ℤ_[2] F] (s : Sample K ε m) :
    FiniteDimensional F (RationalTate F (SelInf m)) ∧
    finrank F (RationalTate F (SelInf m)) = finrank ℤ_[2] (Characters (SelInf m)) ∧
    finrank F (RationalTate F (SelInf m)) ≤ 1 := by
  obtain ⟨hf,hr⟩ := sample_tate s
  let _ := tate_regular (S:=SelInf m)
  have hr' : finrank F (RationalTate F (SelInf m)) =
      finrank ℤ_[2] (Characters (SelInf m)) := finrank_baseChange.trans hr
  exact ⟨inferInstance,hr',hr'.le.trans (sample_character_rank s).2.1⟩

end DotsCurve.Center
#print axioms DotsCurve.Center.tate_regular
#print axioms DotsCurve.Center.tate_rank
#print axioms DotsCurve.Center.sample_tate
#print axioms DotsCurve.Center.sample_rational_tate
