import PrimeCubeMoments

noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsCubeDensity
variable {I A : Type*} [Fintype I] [AddCommGroup A] [Fintype A]
local notation "q" => ((Fintype.card A : ℕ):ℝ)
local notation "Z" => (q^(Fintype.card I+1))
local notation "V" => (I → Bool)
local notation "X" => (A × (I→A))

theorem count_ker_eq_filter {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    (f : G →+ H) :
    Nat.card f.ker = (univ.filter fun x => f x=0).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.subtype_card _ (fun _ => by simp [AddMonoidHom.mem_ker])

theorem single_density (v : V) :
    (((univ : Finset X).filter fun x => eval v x=0).card:ℝ)/Z = 1/q := by
  classical
  have h := single_division_count (A:=A) v
  rw [count_ker_eq_filter] at h
  apply (div_eq_div_iff (by positivity) (by exact_mod_cast (Fintype.card_pos (α:=A)).ne')).mpr
  rw [one_mul]
  exact_mod_cast h

theorem double_density (v w : V) (h : v≠w) :
    (((univ : Finset X).filter fun x => eval v x=0 ∧ eval w x=0).card:ℝ)/Z = 1/q^2 := by
  classical
  have hd := pair_division_count (A:=A) v w h
  have hcard : Nat.card (pairEval (A:=A) v w).ker =
      (univ.filter fun x : X => eval v x=0 ∧ eval w x=0).card := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.subtype_card
    intro x
    simp only [mem_filter,mem_univ,true_and,AddMonoidHom.mem_ker]
  have hd' : ((univ.filter fun x : X => eval v x=0 ∧ eval w x=0).card) *
      (Fintype.card A)^2 = Fintype.card A^(Fintype.card I+1) := by
    rw [← hcard]
    exact hd
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hd'

/-- The union density of the zero hyperplanes for any selected cube vertices
has error at most the squared first-order term. -/
theorem cube_bad_density (s : Finset V) :
    let g := (unionCount s (fun v (x:X) => eval v x=0):ℝ)/Z
    g ≤ (s.card:ℝ)/q ∧ |g-(s.card:ℝ)/q|≤(s.card:ℝ)^2/q^2 := by
  classical
  let E : V→X→Prop := fun v x => eval v x=0
  have hZ : 0<Z := by positivity
  have ⟨hlo,hhi⟩ := first_two_moments s E
  have ht : (totalHits s E:ℝ)/Z = (s.card:ℝ)/q := by
    unfold totalHits
    push_cast
    rw [sum_div]
    simp_rw [E,single_density]
    simp [div_eq_mul_inv,nsmul_eq_mul]
  have hp : (totalPairs s E:ℝ)/Z ≤ (s.card:ℝ)^2/q^2 := by
    unfold totalPairs
    push_cast
    rw [sum_div]
    calc
      _ = ∑ _i∈s.offDiag,(1:ℝ)/q^2 := by
        apply sum_congr rfl
        intro ij hij
        exact double_density ij.1 ij.2 (mem_offDiag.mp hij).2.2
      _ = (s.offDiag.card:ℝ)/q^2 := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [offDiag_card]
        exact_mod_cast (show s.card * s.card - s.card ≤ s.card ^ 2 by rw [pow_two]; exact Nat.sub_le _ _)
  have hl := div_le_div_of_nonneg_right (show (unionCount s E:ℝ) ≤ (totalHits s E:ℝ)
    by exact_mod_cast hlo) hZ.le
  have hu := div_le_div_of_nonneg_right
    (show (totalHits s E:ℝ) ≤ (unionCount s E:ℝ)+(totalPairs s E:ℝ) by exact_mod_cast hhi) hZ.le
  rw [ht] at hl
  rw [add_div,ht] at hu
  change (unionCount s E:ℝ)/Z ≤ (s.card:ℝ)/q ∧
    |(unionCount s E:ℝ)/Z-(s.card:ℝ)/q|≤(s.card:ℝ)^2/q^2
  refine ⟨hl,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

#print axioms single_density
#print axioms double_density
#print axioms cube_bad_density
end DotsCubeDensity
