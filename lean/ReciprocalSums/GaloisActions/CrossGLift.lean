import ReciprocalSums.DescentCohomology.CTDual
import ReciprocalSums.GaloisActions.CrossGLeaf
import ReciprocalSums.GaloisActions.CrossGMatrix

/-!
# A bounded square integer relation on the actual strict cochain dual

The character lifts need not split, and their t-translates generate the
whole dual. The row equations below are integral (no inversion of 2)
and use the same matrix as in the residual pencil. A square relation
need not generate the entire module of relations.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.Selmer (Γ resGal)
open Residual ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.CrossPrime.Triad.Wires ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Nine PowerSeries Matrix
open scoped Classical

variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
  {J : Type} [Fintype J] [DecidableEq J]

/-- The actual lift is required to encode *every* dual character, not
merely to reduce to the right pencil. Row i represents u on the i-th
character; column j represents its expression in the j-th generator. -/
def Resolves (A : Matrix J J (ZMod 2)) (g k : J → J × Fin (b+1) → ℕ)
    (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) : Prop :=
  Function.Injective (probes T l (b+1)) ∧
  (∀ f : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n),
    ∃ d : J × Fin (b+1) → ℕ, ∀ x, f x=ReciprocalSums.DescentCohomology.Dual.read T l (b+1) d x) ∧
  ∀ i x, l i (U x) = (∑ j, (A i j).val • l j x) +
    ((2:ℕ) • ReciprocalSums.DescentCohomology.Dual.read T l (b+1) (g i) x + ReciprocalSums.DescentCohomology.Dual.read T l (b+1) (k i) (T x))

section Lift
variable (hn : 8≤n) (h : Drops m D v I F n)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (μ : ZMod 2 →+ ReciprocalSums.DescentCohomology.Dual.Circle)
    (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n))

def Coordinates : Prop := ∀ j (x : Soc m D s v I F a b n),
    l j x.val=μ (e.symm (leaf hn h x) j)

omit [Fintype J] [DecidableEq J] in
theorem coordinate_exists :
    ∃ l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n), Coordinates hn h e μ l := by
  let f (i : J) : ReciprocalSums.DescentCohomology.Dual.Char (Soc m D s v I F a b n) := {
    toFun x := μ (e.symm (leaf hn h x) i)
    map_zero' := by rw [map_zero,e.symm.map_zero,Pi.zero_apply,map_zero]
    map_add' x y := by rw [map_add,e.symm.map_add,Pi.add_apply,map_add] }
  choose g hg using fun i => ReciprocalSums.DescentCohomology.Dual.extend (fixed m D s v I F a b n).subtype
    Subtype.val_injective (f i)
  exact ⟨g,hg⟩

omit [Fintype J] [DecidableEq J] in
theorem coordinates_see (hl : Coordinates hn h e μ l) (hμ : Function.Injective μ) :
    Sees T l := by
  intro x hx ht h0
  let y : Soc m D s v I F a b n := ⟨x,hx,ht⟩
  have hz : e.symm (leaf hn h y)=0 := by
    funext j
    exact hμ ((hl j y).symm.trans ((h0 j).trans μ.map_zero.symm))
  have hy : y=0 := leaf_injective hn h
    ((e.symm.injective (hz.trans e.symm.map_zero.symm)).trans (map_zero _).symm)
  exact congrArg Subtype.val hy

theorem coordinates_step (hl : Coordinates hn h e μ l) (i : J) (x : Soc m D s v I F a b n) :
    l i (U x.val) = ∑ j, (block e i j).val • l j x.val := by
  change l i (step x).val=_
  have hB := block_action e (e.symm (leaf hn h x))
  rw [e.apply_symm_apply] at hB
  rw [hl,leaf_step,←hB,e.symm_apply_apply,Matrix.mulVec_apply_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hl,←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

include hn h in
theorem resolves :
    ∃ (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (g k : J → J × Fin (b+1) → ℕ),
      Resolves (block e) g k l := by
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (one_ne_zero : (1:ZMod 2)≠0)
  let μ : ZMod 2 →+ ReciprocalSums.DescentCohomology.Dual.Circle := χ
  have hμ : Function.Injective μ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rcases (show ∀ y : ZMod 2, y=0 ∨ y=1 by decide) x with he|he
    · exact he
    subst x
    exact (hχ hx).elim
  obtain ⟨l,hl⟩ := coordinate_exists (s:=s) (a:=a) (b:=b) hn h e μ
  have hv := coordinates_see hn h e μ l hl hμ
  let f (i : J) : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n) :=
    (l i).comp U.toAddMonoidHom - ∑ j, (block e i j).val • l j
  have hf (i : J) (x : Cell m D s v I F a b n) :
      f i x=l i (U x) - (∑ j, (block e i j).val • l j x) := by
    change l i (U x) - (AddMonoidHom.eval x)
      (∑ j,(block e i j).val • l j)=_
    rw [map_sum]
    congr 1
  have hz (i : J) (x : Cell m D s v I F a b n) (hx : (2:ℕ) • x=0) (ht : T x=0) :
      f i x=0 := by
    rw [hf,sub_eq_zero]
    exact coordinates_step hn h e μ l hl i ⟨x,hx,ht⟩
  choose g k hg using fun i => ReciprocalSums.DescentCohomology.Dual.relation T l hv killed t_zero (f i) (hz i)
  refine ⟨l,g,k,probes_injective T l hv killed t_zero, ReciprocalSums.DescentCohomology.Dual.span T l hv killed t_zero,?_⟩
  intro i x
  rw [←hg,hf]
  abel

end Lift

/-- Each coefficient is actually a natural multiple of t to a known power. -/
def rowSeries (g : J × Fin (b+1) → ℕ) (j : J) : ReciprocalSums.DescentCohomology.Nine.Sheet :=
  ∑ p : Fin (b+1), (g (j,p) : ReciprocalSums.DescentCohomology.Nine.Sheet) * X^p.val

def sheet (A : Matrix J J (ZMod 2)) (g k : J → J × Fin (b+1) → ℕ) :
    Matrix J J ReciprocalSums.DescentCohomology.Nine.Sheet :=
  (C X : ReciprocalSums.DescentCohomology.Nine.Sheet) • 1 -
    Matrix.of (fun i j => ((A i j).val : ReciprocalSums.DescentCohomology.Nine.Sheet) +
      (2 * rowSeries (g i) j + X * rowSeries (k i) j))

omit [Fintype J] in
theorem reduce_sheet (A : Matrix J J (ZMod 2)) (g k : J → J × Fin (b+1) → ℕ) :
    (sheet A g k).map ReciprocalSums.DescentCohomology.Nine.residual=(X:PS) • (1 : Matrix J J PS) - A.map C := by
  have ht : ReciprocalSums.DescentCohomology.Nine.residual X=0 := by simp [ReciprocalSums.DescentCohomology.Nine.residual]
  have hu : ReciprocalSums.DescentCohomology.Nine.residual (C X)=X := by simp [ReciprocalSums.DescentCohomology.Nine.residual]
  have h₂ : ReciprocalSums.DescentCohomology.Nine.residual 2=0 := by
    rw [map_ofNat,←map_ofNat (C : ZMod 2 →+* PS),show (2 : ZMod 2)=0 by decide,map_zero]
  have hc (x : ZMod 2) : ReciprocalSums.DescentCohomology.Nine.residual x.val=C x := by
    rw [map_natCast,←map_natCast (C : ZMod 2 →+* PS),ZMod.natCast_zmod_val]
  apply Matrix.ext
  intro i j
  simp only [sheet,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply,map_sub,map_mul,map_add,hu,h₂,ht,zero_mul,add_zero,hc]
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem edge (hn : 8≤n) (h : Drops m D v I F n)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (he : Test (pencil e)) :
    ∃ (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (g k : J → J × Fin (b+1) → ℕ),
      Resolves (block e) g k l ∧
      (sheet (block e) g k).map ReciprocalSums.DescentCohomology.Nine.residual=pencil e ∧
      ∃ j ≤ 8*Fintype.card J, coeff j
        (PowerSeries.map (IsLocalRing.residue ℤ_[2])
          (constantCoeff (sheet (block e) g k).det)) ≠ 0 := by
  obtain ⟨l,g,k,hg⟩ := resolves (s:=s) (a:=a) (b:=b) hn h e
  have h₀ : (sheet (block e) g k).map ReciprocalSums.DescentCohomology.Nine.residual=pencil e := reduce_sheet _ _ _
  exact ⟨l,g,k,hg,h₀,det_edge _ (by rw [h₀];exact he)⟩

end ReciprocalSums.CrossPrime.Triad.Artin
