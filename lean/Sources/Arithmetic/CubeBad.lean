import AstraCubeCRT
import PrimeCramerActual

/-! Specialization of the CRT count to the actual zero-hyperplane events. -/
open Finset AstraMean.Cube DotsCubeDensity DotsCramerCutoff
open scoped Classical
noncomputable section
namespace AstraCramer

variable {r p : ℕ}

def hit (V : Finset (Vertex r)) (p : ℕ) (x : Point r (ZMod p)) : Prop :=
  ∃ v ∈ V, eval v x = 0

def bad (V : Finset (Vertex r)) (p : ℕ) (x : Point r ℤ) : Prop :=
  ∃ v ∈ V, (p:ℤ) ∣ eval v x

def localDensity (V : Finset (Vertex r)) (p : ℕ) := density p (hit V p)

theorem eval_reduce (p : ℕ) (v : Vertex r) (x : Point r ℤ) :
    eval v (reduce p x) = ((eval v x : ℤ) : ZMod p) := by
  simp only [eval,reduce,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_add,Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases v i <;> simp

theorem bad_iff (V : Finset (Vertex r)) (p : ℕ) (x : Point r ℤ) :
    bad V p x ↔ hit V p (reduce p x) := by
  simp only [bad,hit,eval_reduce,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem union_count {I X : Type*} [Fintype X] (V : Finset I) (E : I → X → Prop) :
    unionCount V E = Nat.card {x : X // ∃ v ∈ V, E v x} := by
  unfold unionCount
  have he := Fintype.subtype_card (p := fun x : X => ∃ v ∈ V, E v x)
    (univ.filter (fun x : X => ∃ v ∈ V, E v x))
    (fun _ => by simp only [mem_filter,mem_univ,true_and])
  rw [← he,← Nat.card_eq_fintype_card]

def unionDensity {I : Type*} [Fintype I] (V : Finset (I → Bool)) (p : ℕ) :=
  (Nat.card {x : ZMod p × (I → ZMod p) // ∃ v ∈ V, eval v x = 0} : ℝ) /
    (p:ℝ)^(Fintype.card I+1)

theorem union_density_le {I A : Type*} [Fintype I] [AddCommGroup A] [Fintype A]
    (V : Finset (I → Bool)) :
    (Nat.card {x : A × (I → A) // ∃ v ∈ V, eval v x = 0} : ℝ) /
      (Fintype.card A:ℝ)^(Fintype.card I+1) ≤ (V.card:ℝ) / Fintype.card A := by
  have hd := (cube_bad_density (A := A) V).1
  rw [union_count] at hd
  exact hd

theorem union_factor {I : Type*} [Fintype I] (V : Finset (I → Bool)) {p : ℕ} (hp : 0 < p) :
    cubeFactor V p = (1-unionDensity V p)/(1-1/(p:ℝ))^V.card := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [cubeFactor,dite_eq_left hp]
  dsimp only
  rw [union_count]
  rfl

theorem density_nonneg (V : Finset (Vertex r)) (p : ℕ) : 0 ≤ localDensity V p := by
  unfold localDensity density
  positivity

theorem density_le_one (V : Finset (Vertex r)) {p : ℕ} (hp : 0 < p) :
    localDensity V p ≤ 1 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hc : Nat.card (Subtype (hit V p)) ≤ p^(r+1) := by
    rw [←point_card r p,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  unfold localDensity density
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hc

theorem density_le (V : Finset (Vertex r)) {p : ℕ} (hp : 0 < p) :
    localDensity V p ≤ (V.card:ℝ)/p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  unfold localDensity density
  have hd := union_density_le (A := ZMod p) V
  simp only [Fintype.card_fin,ZMod.card] at hd
  exact hd

theorem factor_eq (V : Finset (Vertex r)) {p : ℕ} (hp : 0 < p) :
    cubeFactor V p = (1-localDensity V p)/(1-1/(p:ℝ))^V.card := by
  rw [union_factor V hp,unionDensity,Fintype.card_fin]
  rfl

end AstraCramer
#check AstraCramer.density_le
#print axioms AstraCramer.bad_iff
#print axioms AstraCramer.density_le_one
#print axioms AstraCramer.density_le
#print axioms AstraCramer.factor_eq
