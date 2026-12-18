import DotsExactSamePoint
import ReceiverJOrbit

/-!
Same-point comparison with the rational receiver. The actual companion can
be required to have the real-conjugation data at any prescribed bound.
The sole comparison on that companion is *existence of a nonzero splitting
class*, not an upper bound on a Tate module.
-/
set_option autoImplicit false
noncomputable section
namespace DotsExact
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver DotsCurve.TateImage
open G5.AstraTate AstraSelmer
open scoped Classical

def RealTestAt (B : ℕ) (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ),
    RealCompanion m B p χ U τ ∧ Test m χ

theorem test_for_exact_companion {K p : ℕ} {m ε : ℚ} {χ : Quad ℚ}
    {B : ℕ} [Fact p.Prime] (s : Sample K ε m)
    (hc : CompanionData B m p χ) :
    Test m χ ↔ RankHere m := by
  obtain ⟨σ,hσ⟩ := hc.2.2.2.2.2.1
  rw [test_iff_rank s hσ hc.2.2.2.2.2.2.2.1]
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,hn,-⟩ := s.gates
  unfold RankHere
  omega

theorem real_test_iff {K : ℕ} {m ε : ℚ} (s : Sample K ε m) (B : ℕ) :
    RealTestAt B m ↔ RankHere m := by
  constructor
  · rintro ⟨p,hp,χ,U,τ,⟨hc,-⟩,ht⟩
    exact (test_for_exact_companion s hc).mp ht
  · intro h
    obtain ⟨p,hp,χ,U,τ,hc,hr⟩ := real_base_exists s B
    exact ⟨p,hp,χ,U,τ,⟨hc,hr⟩,(test_for_exact_companion s hc).mpr h⟩

theorem joint_congr {P Q : ℚ → Prop}
    (h : ∀ {K : ℕ} {m ε : ℚ}, Sample K ε m → (P m ↔ Q m)) :
    Joint P ↔ Joint Q := by
  have applyHit (U V : ℚ → Prop)
      (f : ∀ {K : ℕ} {m ε : ℚ}, Sample K ε m → U m → V m) :
      Joint U → Joint V := by
    intro g N hN
    obtain ⟨H,hH,z,hz,hp,hh⟩ := g N hN
    exact ⟨H,hH,z,hz,hp,f ((chosen N hN).sample_at hH z hz hp) hh⟩
  exact ⟨applyHit P Q (fun s => (h s).mp),applyHit Q P (fun s => (h s).mpr)⟩

theorem independent_bound (B : ℕ) :
    Joint (RealTestAt B) ↔ Joint RankHere :=
  joint_congr (fun s => real_test_iff s B)

theorem full_of_real_test {B : ℕ} (h : Joint (RealTestAt B)) : Full :=
  full_of_joint ((independent_bound B).mp h)

theorem full_of_one_companion (h : WithSample OneCompanion) : Full := by
  refine full_of_rank (h.change ?_)
  intro N m hN s hc
  unfold RankHere
  rw [hc.rank s]
  exact Nat.zero_lt_one

theorem full_of_one_orbit (h : WithSample OneJOrbit) : Full :=
  full_of_one_companion (h.change (fun _ _ _ s hm => hm.toTest s))

theorem full_of_one_tower (h : WithSample OneTower) : Full :=
  full_of_one_companion (h.change (fun _ _ _ _ hm => tower_to_test hm))

theorem of_cofinal {P : ℚ → Prop} (h : Cofinal P) : WithSample P := by
  intro N hN
  have hk : 0 < (K₀ N : ℚ) := by unfold K₀; positivity
  exact h N hN (ε₀ N) (by unfold ε₀ width; positivity)

end DotsExact
#print DotsExact.RealTestAt
#print DotsCurve.Center.Receiver.Test
#print axioms DotsExact.test_for_exact_companion
#print axioms DotsExact.real_test_iff
#print axioms DotsExact.independent_bound
#print axioms DotsExact.full_of_real_test
#print axioms DotsExact.full_of_one_companion
#print axioms DotsExact.full_of_one_orbit
#print axioms DotsExact.full_of_one_tower
#print axioms DotsExact.of_cofinal
