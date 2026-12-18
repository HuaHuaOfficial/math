import DotsCentralTrace

/-! CP117. Only the Tate module of the companion must vanish. This
does not assume the companion has a finite 2-Selmer group. In particular
a map to a finite system with bounded kernel is enough; the source itself
can be infinite. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Module
open scoped Classical DotsCurve.Center.System

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

theorem tate_zero_bounded {n : ℕ} (hn : n ≠ 0) (h : ∀ x : S, n • x = 0) :
    Subsingleton (Tate S) := by
  have hh (f : Tate S) : f = 0 := by
    ext x
    obtain ⟨y,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr hn) x
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,h]
    rfl
  exact ⟨fun f g => (hh f).trans (hh g).symm⟩

theorem tate_zero_of_transfer [Finite T] (f : S →+ T) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, f x = 0 → n • x = 0) : Subsingleton (Tate S) := by
  apply tate_zero_bounded (mul_ne_zero hn (Nat.card_pos (α:=T)).ne')
  intro x
  rw [mul_smul]
  exact h _ (by rw [map_nsmul,card_nsmul_eq_zero'])

theorem tate_zero_of_isogenies {D E : System} [Finite E.Sel]
    (f : System.Map D E) (g : System.Map E D) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ P, g.f (f.f P) = n • P) : Subsingleton (Tate D.Sel) := by
  apply tate_zero_of_transfer f.onSel hn
  intro x hx
  rw [←System.Map.multiple (f.comp g) h x,System.Map.onSel_comp,hx,map_zero]

variable {m : ℚ} {χ : Quad ℚ}

theorem trace_tate_injective (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    Function.Injective (tateMap (traceSel m χ)) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hzero : ((ordinary m).atr χ).onSel.comp g = 0 := ht.elim _ _
  ext x
  obtain ⟨y,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr (show (2:ℕ)≠0 by decide)) x
  have htr : ((ordinary m).tr χ).onSel (g y) = 0 := by
    apply (ordinaryIso m).injective
    exact (congrArg (fun f : Tate (SelInf m) => f y) hg).trans (map_zero _).symm
  have hat : ((ordinary m).atr χ).onSel (g y) = 0 :=
    congrArg (fun f : Tate (twistSystem m χ).Sel => f y) hzero
  rw [Nat.cast_smul_eq_nsmul,map_nsmul,←(ordinary m).projectors χ,htr,hat,
    map_zero,map_zero,zero_add]
  rfl

theorem trace_rational_injective (F : Type*) [Field F] [Algebra ℤ_[2] F] [Module.Flat ℤ_[2] F]
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    Function.Injective (rationalMap F (traceSel m χ)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M:=F) (tateMap (traceSel m χ))
    (trace_tate_injective ht)

end DotsCurve.Center
#print axioms DotsCurve.Center.tate_zero_bounded
#print axioms DotsCurve.Center.tate_zero_of_transfer
#print axioms DotsCurve.Center.tate_zero_of_isogenies
#print axioms DotsCurve.Center.trace_tate_injective
#print axioms DotsCurve.Center.trace_rational_injective
