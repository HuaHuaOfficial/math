import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeBoundary

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.IntervalCube
variable {I : Type*} [DecidableEq I] [Fintype I]

def scaleTranslate (d : ℤ) (r p : ℤ × (I→ℤ)) : ℤ × (I→ℤ) :=
  (r.1 + d*p.1, fun i => r.2 i + d*p.2 i)

omit [DecidableEq I] [Fintype I] in
theorem scaleTranslate_read (d : ℤ) (r p : ℤ × (I→ℤ)) (S : Finset I) :
    atVertex (scaleTranslate d r p) S = atVertex r S+d*atVertex p S := by
  simp only [scaleTranslate,atVertex,sum_add_distrib,mul_add,mul_sum]
  ring

def SmallRemainder (d : ℤ) (r : ℤ × (I→ℤ)) : Prop :=
  (0≤r.1 ∧ r.1<d) ∧ ∀ i, 0≤r.2 i ∧ r.2 i<d

omit [DecidableEq I] in
theorem remainder_vertex_range {d : ℤ} (hd : 0<d)
    (r : ℤ × (I→ℤ)) (hr : SmallRemainder d r) (S : Finset I) :
    0≤atVertex r S ∧ atVertex r S < ((Fintype.card I:ℤ)+1)*d := by
  unfold atVertex
  constructor
  · exact add_nonneg hr.1.1 (sum_nonneg fun i _ => (hr.2 i).1)
  · have hf (i : I) : r.2 i≤d-1 := by have h := (hr.2 i).2; omega
    have hs : ((S.card:ℕ):ℤ) ≤ (Fintype.card I:ℤ) := by exact_mod_cast card_le_univ S
    have hds : 0≤d-1 := by omega
    have hsum : (∑ i∈S,r.2 i) ≤ (Fintype.card I:ℤ)*(d-1) := by
      calc
        _ ≤ ∑ _i∈S,(d-1) := sum_le_sum fun i _ => hf i
        _ = ((S.card:ℕ):ℤ)*(d-1) := by simp [mul_sub]
        _ ≤ _ := mul_le_mul_of_nonneg_right hs hds
    have hp := hr.1.2
    linarith

/-- Every residue chart contains the same inner cube polytope and is
contained in the same outer cube polytope. Only O(r) vertex levels differ
at the boundary, independently of the residue and modulus. -/
theorem remainder_chart_sandwich {d H : ℤ} (hd : 0<d)
    (r p : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    let C : ℤ := (Fintype.card I:ℤ)+1
    (Between 1 (H/d-C) p → Between 1 H (scaleTranslate d r p)) ∧
      (Between 1 H (scaleTranslate d r p) → Between (-C) (H/d) p) := by
  intro C
  constructor
  · intro hp S
    have hres := remainder_vertex_range hd r hr S
    have hv := hp S
    have hlo : d*1≤d*atVertex p S := mul_le_mul_of_nonneg_left hv.1 hd.le
    have hhi : d*atVertex p S ≤ d*(H/d-C) := mul_le_mul_of_nonneg_left hv.2 hd.le
    have hdiv : H/d*d≤H := Int.ediv_mul_le H (ne_of_gt hd)
    rw [scaleTranslate_read]
    constructor
    · omega
    · have hres' : atVertex r S < C*d := hres.2
      nlinarith [hres']
  · intro hp S
    have hres := remainder_vertex_range hd r hr S
    have hv := hp S
    rw [scaleTranslate_read] at hv
    constructor
    · by_contra! hh
      have hmul := mul_lt_mul_of_pos_left hh hd
      have hres' : atVertex r S < C*d := hres.2
      nlinarith [hres',hv.1]
    · apply (Int.le_ediv_iff_mul_le hd).2
      nlinarith [hv.2,hres.1]

end ReciprocalSums.Diophantine.IntervalCube
