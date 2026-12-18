import AstraCubeBad
import AstraEmpiricalBound

/-! Empirical intersection errors for arbitrary sets of vertices. -/
open Finset AstraMean.Cube
open scoped Classical
noncomputable section
namespace AstraCramer

variable {r H Q L : ℕ} {P : Finset ℕ}

def rawEvent (V : ℕ → Finset (Vertex r)) (p : P) := bad (V p) p
def rawDensity (V : ℕ → Finset (Vertex r)) (p : P) := localDensity (V p) p

theorem subtype_prod {M ι : Type*} [CommMonoid M] (T : Finset ι) (f : ι → M) :
    ∏ t : T, f t.val = ∏ t ∈ T, f t := by
  simpa only [attach_eq_univ] using T.prod_attach f


theorem prime_intersection (V : ℕ → Finset (Vertex r)) (hp : ∀ p ∈ P, p.Prime)
    (T : Finset P) (h : (r+2)*(∏ p ∈ T, (p:ℕ)) ≤ H) :
    |intersection (valid r H) (rawEvent V) T - ((valid r H).card:ℝ) *
      ∏ p ∈ T, rawDensity V p| ≤ residueError r H (∏ p ∈ T, (p:ℕ)) := by
  let p := fun t : T => (t.val:ℕ)
  have hpr (t) : (p t).Prime := hp _ t.val.property
  have hco : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hpr i) (hpr j)).mpr (fun he => hij (Subtype.ext (Subtype.ext he)))
  have he : ∏ t,p t = ∏ t∈T,(t:ℕ) := subtype_prod T (fun t => (t:ℕ))
  have hg : ∏ t:T, density (p t) (hit (V (p t)) (p t)) = ∏ t∈T,rawDensity V t :=
    subtype_prod T (rawDensity V)
  have hh := event_count (H:=H) p hco (fun t => (hpr t).pos)
    (fun t => hit (V (p t)) (p t)) (by rw[he];exact h)
    (fun x => ∀t∈T,rawEvent V t x) (by
       intro x
       constructor
       · exact fun h t => (bad_iff ..).mp (h t.val t.property)
       · exact fun h t ht => (bad_iff ..).mpr (h ⟨t,ht⟩))
  rw [he,hg] at hh
  have hpred : intersection (valid r H) (rawEvent V) T =
      ∑ x ∈ valid r H, @ite ℝ (∀ t ∈ T, rawEvent V t x) (Classical.propDecidable _) 1 0 := by
    unfold intersection
    refine sum_congr rfl ?_
    intro x _
    split_ifs <;> rfl
  rw [hpred]
  exact hh

theorem trunc_modulus (hQ : 0 < Q) (hP : ∀ p ∈ P, p ≤ Q) (T : Finset P) (hT : T.card ≤ L) :
    ∏ p ∈ T, (p:ℕ) ≤ Q^L := by
  calc
    _ ≤ ∏ _p ∈ T, Q := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun p _ => hP _ p.property)
    _ ≤ Q^L := by rw [prod_const]; exact Nat.pow_le_pow_right hQ hT

theorem subtype_sum {M ι : Type*} [AddCommMonoid M] (T : Finset ι) (f : ι → M) :
    ∑ t : T, f t.val = ∑ t ∈ T, f t := by
  simpa only [attach_eq_univ] using T.sum_attach f

theorem actual_avoid (V : ℕ → Finset (Vertex r)) (m : ℕ) (hQ : 0 < Q)
    (hp : ∀ p ∈ P, p.Prime) (hP : ∀ p ∈ P, p ≤ Q) (hH : (r+2)*Q^(2*m+1) ≤ H) :
    |avoid (valid r H) (rawEvent (P:=P) V) - ((valid r H).card:ℝ) *
      ∏ p ∈ P, (1-localDensity (V p) p)| ≤ transferCost P.card m (valid r H).card
        (∑ p ∈ P, localDensity (V p) p) (residueError r H (Q^(2*m+1))) := by
  rw [← subtype_prod,← subtype_sum,← Fintype.card_coe P]
  refine bonferroni_error (valid r H) (rawEvent (P:=P) V) (rawDensity (P:=P) V) m
    (fun i => density_nonneg (V i) i)
    (fun i => density_le_one (V i) (hp _ i.property).pos)
    (by unfold residueError; positivity) ?_
  intro T hT
  have ht := trunc_modulus hQ hP T hT
  refine (prime_intersection V hp T ((Nat.mul_le_mul_left _ ht).trans hH)).trans ?_
  unfold residueError
  gcongr

end AstraCramer
#check AstraCramer.actual_avoid
#print axioms AstraCramer.prime_intersection
#print axioms AstraCramer.trunc_modulus
#print axioms AstraCramer.actual_avoid
