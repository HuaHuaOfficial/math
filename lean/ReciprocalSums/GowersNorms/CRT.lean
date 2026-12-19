import ReciprocalSums.Arithmetic.ResidueCell
import ReciprocalSums.PrimeEstimates.PrimeCubeCRT

/-! The empirical joint count of arbitrary residue events on the original
cube, with an explicit error for every squarefree intersection. -/
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity
open scoped Classical
noncomputable section
namespace ReciprocalSums.CramerModel

variable {r d H : ℕ} {J : Type*} [Fintype J]

theorem point_card (r d : ℕ) [NeZero d] : Fintype.card (Point r (ZMod d)) = d^(r+1) := by
  simp [Point,ZMod.card,pow_succ']

def density (d : ℕ) (P : Point r (ZMod d) → Prop) :=
  (Nat.card (Subtype P):ℝ)/(d:ℝ)^(r+1)

theorem crt_density (p : J → ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (P : ∀ j, Point r (ZMod (p j)) → Prop) :
    density (∏ j, p j) (fun x => ∀ j, P j (cubeCRT p hp x j)) =
      ∏ j, density (p j) (P j) := by
  unfold density
  rw [crtFilteredCard,prod_div_distrib,prod_pow,Nat.cast_prod,Nat.cast_prod]

def residueError (r H d : ℕ) :=
  (d:ℝ)^(r+1) * (2^r * ((5*(H:ℝ))^r * (2*r+3)))

theorem event_count (p : J → ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (hp0 : ∀ j, 0 < p j) (P : ∀ j, Point r (ZMod (p j)) → Prop)
    (h : (r+2)*(∏ j, p j) ≤ H) (Q : Point r ℤ → Prop)
    (hQ : ∀ x, Q x ↔ ∀ j, P j (reduce (p j) x)) :
    |(∑ x ∈ valid r H, if Q x then (1:ℝ) else 0) -
      ((valid r H).card:ℝ) * ∏ j, density (p j) (P j)| ≤
      residueError r H (∏ j,p j) := by
  let d := ∏ j,p j
  have hd : 0 < d := prod_pos (fun j _ => hp0 j)
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨L,hL⟩ := common_bracket h
  let G := fun x : Point r (ZMod d) => ∀ j, P j (cubeCRT p hp x j)
  have hh (x : Point r ℤ) : Q x ↔ G (reduce d x) := by
    rw [hQ]
    exact forall_congr' (fun j => by
      change P j _ ↔ P j (cubeCRT p hp (x.1,fun i => (x.2 i : ZMod (∏ j,p j))) j)
      rw [crt_int_cast]
      rfl)
  have he := uniform_error (valid r H) (reduce d) G Q hh hL
  rw [point_card] at he
  rw [← crt_density p hp P]
  unfold density residueError
  push_cast at he
  exact he

end ReciprocalSums.CramerModel
