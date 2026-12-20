import ReciprocalSums.GowersNorms.Domain
import ReciprocalSums.Arithmetic.FibreBracket
import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeResidueBracket

/-! Canonical coordinate reductions turn each fibre of the actual integer
cube into exactly the residue slice counted by ReciprocalSums.Diophantine.IntervalCube. -/
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.IntervalCube
open scoped Classical
noncomputable section
namespace ReciprocalSums.CramerModel

variable {r d H : ℕ}

def reduce (d : ℕ) (x : Point r ℤ) : Point r (ZMod d) := (x.1,fun i => x.2 i)
def canon (v : Point r (ZMod d)) : Point r ℤ := (v.1.val,fun i => (v.2 i).val)

variable [NeZero d]

theorem canon_small (v : Point r (ZMod d)) : SmallRemainder d (canon v) := by
  simp only [SmallRemainder,canon]
  exact ⟨⟨Int.natCast_nonneg _,by exact_mod_cast v.1.val_lt⟩,
    fun i => ⟨Int.natCast_nonneg _,by exact_mod_cast (v.2 i).val_lt⟩⟩

theorem canon_reduce (x : Point r ℤ) : canon (reduce d x) = residue d x := by
  apply Prod.ext
  · exact ZMod.val_intCast _
  · funext i
    exact ZMod.val_intCast _

theorem reduce_canon (v : Point r (ZMod d)) : reduce d (canon v) = v := by
  ext <;> simp [canon,reduce]

theorem reduce_eq (x : Point r ℤ) (v : Point r (ZMod d)) :
    reduce d x = v ↔ residue d x = canon v := by
  rw [← canon_reduce]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (reduce d)
    (canon (r := r)) from reduce_canon)).eq_iff.symm

theorem cell_iff (x : Point r ℤ) (v : Point r (ZMod d)) :
    x ∈ cell (valid r H) (reduce d) v ↔
      Between 1 H x ∧ residue d x = canon v := by
  rw [cell,mem_filter,mem_valid,reduce_eq]

theorem cell_card (v : Point r (ZMod d)) :
    (cell (valid r H) (reduce d) v).card = Nat.card (ResidueSlice d H (canon v)) := by
  let E : ↥(cell (valid r H) (reduce d) v) ≃ ResidueSlice d H (canon v) :=
    { toFun := fun x => ⟨x.val,(cell_iff _ _).mp x.property⟩
      invFun := fun x => ⟨x.val,(cell_iff _ _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem common_bracket (h : (r+2)*d ≤ H) :
    ∃ L : ℕ, ∀ v : Point r (ZMod d), L ≤ (cell (valid r H) (reduce d) v).card ∧
      (cell (valid r H) (reduce d) v).card ≤ L + 2^r*((5*H)^r*(2*r+3)) := by
  have hd : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
  have hd' : ((Fintype.card (Fin r)):ℤ)+2 ≤ (H:ℤ)/d := by
    rw [Fintype.card_fin]
    exact (Int.le_ediv_iff_mul_le hd).mpr (by exact_mod_cast h)
  have hle : (H:ℤ)/d ≤ H := by exact_mod_cast Nat.div_le_self H d
  refine ⟨Nat.card (BoundedCube (Fin r) 1 ((H:ℤ)/d - ((Fintype.card (Fin r):ℤ)+1))),?_⟩
  intro v
  rw [cell_card]
  obtain ⟨h1,h2⟩ := residue_count_bracket hd hd' (canon v) (canon_small v)
  refine ⟨h1,h2.trans (Nat.add_le_add_left ?_ _)⟩
  rw [Fintype.card_fin] at hd' ⊢
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))

end ReciprocalSums.CramerModel
