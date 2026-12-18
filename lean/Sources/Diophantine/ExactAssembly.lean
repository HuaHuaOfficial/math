import DotsExactGoal
import DotsQuadraticData
import AstraCount

/-!
Simultaneous one-witness interface. The rank/center assertion is only
asked for the selected curve; it is not asserted for every sample.
Neither that existence statement nor prime positivity is postulated.
-/
set_option autoImplicit false
namespace DotsExact
open Reciprocal DotsCurve DotsCurve.Center AstraSelmer

def K₀ (N : ℕ) : ℕ := 4*(N+5)
def ε₀ (N : ℕ) : ℚ := width (K₀ N)

lemma k_cast (N : ℕ) : (K₀ N : ℚ) = 4*((N:ℚ)+5) := by
  unfold K₀
  push_cast
  rfl

def WithSample (Q : ℚ → Prop) : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ m : ℚ, Sample (K₀ N) (ε₀ N) m ∧ Q m

def RankHere (m : ℚ) : Prop := 0 < Module.finrank ℤ (Points m)

def TraceHere (m : ℚ) : Prop :=
  ∃ χ : Quad ℚ, Subsingleton (Tate (twistSystem m χ).Sel) ∧ Diagram m χ

def GoodCompanion (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ),
    CompanionData 0 m p χ ∧ Diagram m χ

theorem WithSample.change {P Q : ℚ → Prop}
    (h : WithSample P)
    (hf : ∀ (N : ℕ) (m : ℚ), 3 ≤ N → Sample (K₀ N) (ε₀ N) m → P m → Q m) :
    WithSample Q := by
  intro N hN
  obtain ⟨m,hm,hp⟩ := h N hN
  exact ⟨m,hm,hf N m hN hm hp⟩

theorem one_point {N : ℕ} {m : ℚ} (s : Sample (K₀ N) (ε₀ N) m) (hr : RankHere m) :
    NegativePoint (4*((N:ℚ)+5)) (width (4*((N:ℚ)+5))) := by
  obtain ⟨t,x,y,ht,ht',hm,he,hF,hx,hxy⟩ := s.get_point hr
  rw [← k_cast N]
  exact ⟨t,m,x,y,ht,ht',hm,he,hF,hx,hxy⟩

theorem one_sample_family {N : ℕ} {m : ℚ}
    (s : Sample (K₀ N) (ε₀ N) m) (hr : RankHere m) :
    ∀ n : ℕ, 5 ≤ n → Solves n N :=
  all_for_target (one_point s hr)

theorem single_of_rank (h : WithSample RankHere) : SinglePointInput := by
  intro N hN
  obtain ⟨_,s,hr⟩ := h N hN
  exact one_point s hr

theorem full_of_rank (h : WithSample RankHere) : Full :=
  full_of_single (single_of_rank h)

theorem full_of_trace (h : WithSample TraceHere) : Full := by
  refine full_of_rank (h.change ?_)
  rintro N m - s ⟨χ,ht,d⟩
  unfold RankHere
  rw [(d.ranks s ht).1]
  exact Nat.zero_lt_one

theorem full_of_companion (h : WithSample GoodCompanion) : Full := by
  refine full_of_trace (h.change ?_)
  rintro N m - s ⟨p,hp,χ,hdata,hd⟩
  exact ⟨χ,hdata.2.2.2.2.2.2.2.1,hd⟩

/-- A sample at the fixed width, without requiring any rank result. -/
def OneSelection : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ m : ℚ, Sample (K₀ N) (ε₀ N) m

theorem one_selection (hp : DotsTerminal.AllPrimeSelections) : OneSelection := by
  intro N hN
  have hk : 32 ≤ K₀ N := by unfold K₀; omega
  have hd : 4 ∣ K₀ N := dvd_mul_right _ _
  have hk' : 0 < (K₀ N : ℚ) := by exact_mod_cast (show 0 < K₀ N by omega)
  exact sample_of_selection hk hd (hp _ hk hd) (by unfold ε₀ width; positivity)

theorem at_mass (hp : ∀ K : ℕ, 32≤K → 4∣K → G5.AstraCount.PositiveMass K) :
    OneSelection :=
  one_selection (fun K hk h4 =>
    DotsRectangle.narrow ((G5.AstraCount.positive_iff_original K).mp (hp K hk h4)))

/-- An analytic input localized to the chosen scales. -/
def LocalCenter : Prop :=
  ∀ (N : ℕ) (m : ℚ), 3 ≤ N → Sample (K₀ N) (ε₀ N) m →
    ∃ T : ℕ, ∀ (p : ℕ) [Fact p.Prime] (χ : Quad ℚ),
      CompanionData T m p χ → Diagram m χ

theorem use_companion (hp : OneSelection) (hc : LocalCenter) : WithSample TraceHere := by
  intro N hN
  obtain ⟨m,s⟩ := hp N hN
  obtain ⟨T,hT⟩ := hc N m hN s
  obtain ⟨p,hp',χ,hC⟩ := actual_quadratic_data s T
  exact ⟨m,s,χ,hC.2.2.2.2.2.2.2.1,hT p χ hC⟩

theorem full_of_mass_center
    (hp : ∀ K : ℕ, 32≤K → 4∣K → G5.AstraCount.PositiveMass K)
    (hc : QuadraticCenterInput) : Full :=
  full_of_trace (use_companion (at_mass hp) (fun _ m _ => hc _ _ m))

end DotsExact
#print DotsExact.WithSample
#print DotsExact.RankHere
#print DotsExact.TraceHere
#print DotsExact.GoodCompanion
#print DotsExact.OneSelection
#print DotsExact.LocalCenter
#print axioms DotsExact.one_sample_family
#print axioms DotsExact.single_of_rank
#print axioms DotsExact.full_of_rank
#print axioms DotsExact.full_of_trace
#print axioms DotsExact.full_of_companion
#print axioms DotsExact.one_selection
#print axioms DotsExact.at_mass
#print axioms DotsExact.use_companion
#print axioms DotsExact.full_of_mass_center
