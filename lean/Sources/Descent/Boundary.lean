import ReceiverTower

/-! A single-specialisation receiver at G5Boundary. This deliberately does
not require a rank assertion for every sample, nor a uniformity assertion
for every companion. The existence of witnesses remains arithmetic. -/
noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}

def OneCompanion (m : ℚ) : Prop :=
  ∃ (T p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData T m p χ ∧ Test m χ

/-- One suitable tower on one companion, not an existence hypothesis for a
global rational point or for a finite group. -/
def OneTower (m : ℚ) : Prop :=
  ∃ (T p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData T m p χ ∧
    ∃ g : Tate ((ordinary m).HSel χ), g ≠ 0 ∧ DefectTest g

theorem tower_to_test (h : OneTower m) : OneCompanion m := by
  obtain ⟨T,p,hp,χ,hc,g,hg,hd⟩ := h
  exact ⟨T,p,hp,χ,hc,defect_forces_splitting hd hg⟩

theorem OneCompanion.rank (h : OneCompanion m) (s : Sample K ε m) :
    finrank ℤ (Points m) = 1 := by
  obtain ⟨T,p,hp,χ,hc,ht⟩ := h
  obtain ⟨σ,hσ⟩ := hc.2.2.2.2.2.1
  exact (test_iff_rank s hσ hc.2.2.2.2.2.2.2.1).mp ht

theorem tower_of_rank (s : Sample K ε m) (hr : finrank ℤ (Points m) = 1) :
    OneTower m := by
  obtain ⟨p,hp,χ,hc⟩ := actual_quadratic_data s 0
  obtain ⟨σ,hσ⟩ := hc.2.2.2.2.2.1
  obtain ⟨hm,hl,-,-,-,-,-,-,h8,-,-,-,-,he,-⟩ := s.gates
  obtain ⟨T,hT⟩ := he.mp hr
  obtain ⟨g,hg,_⟩ := quadratic_of_rational s hσ hT
  exact ⟨0,p,hp,χ,hc,g,hg,(defect_iff_sha s hσ hc.2.2.2.2.2.2.2.1 hg).mpr
    ((sha_primary_iff_rank hm.ne' hl.ne h8).mpr hr)⟩

theorem one_companion_iff (s : Sample K ε m) :
    OneCompanion m ↔ HasNegativeX m := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,hn,-⟩ := s.gates
  exact ⟨fun h => hn.mpr (h.rank s),fun h => tower_to_test (tower_of_rank s (hn.mp h))⟩

/-- The usual universal SampleRank is equivalent to this formulation with a
single chosen companion and a single nonzero finite class per sample. -/
theorem universal_iff :
    (∀ K ε m, Sample K ε m → OneCompanion m) ↔ SampleRank := by
  constructor
  · intro h K ε m s
    rw [(h K ε m s).rank s]
    exact Nat.zero_lt_one
  intro h K ε m s
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,hr,-⟩ := s.gates
  exact tower_to_test (tower_of_rank s (le_antisymm hr (h K ε m s)))

/-- For each requested size there need only be one successful sample. -/
def Cofinal (P : ℚ → Prop) : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ ε : ℚ, 0 < ε →
    ∃ m, Sample (4*(N+5)) ε m ∧ P m

theorem receive (h : Cofinal OneCompanion) : Reciprocal.PointInput := by
  intro N hN ε hε
  obtain ⟨m,s,hm⟩ := h N hN ε hε
  obtain ⟨t,x,y,he⟩ := s.get_point (by rw [hm.rank s];exact Nat.zero_lt_one)
  rw [show 4*((N:ℚ)+5)=((4*(N+5):ℕ):ℚ) by push_cast;rfl]
  exact ⟨t,m,x,y,he⟩

theorem threshold_one (h : Cofinal OneCompanion) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  Reciprocal.threshold_five_of_points (receive h)

theorem threshold_tower (h : Cofinal OneTower) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 := by
  apply threshold_one
  intro N hN ε hε
  obtain ⟨m,s,hm⟩ := h N hN ε hε
  exact ⟨m,s,tower_to_test hm⟩

theorem threshold_with_selection (h : DotsTerminal.AllPrimeSelections)
    (hr : ∀ K ε m, Sample K ε m → OneCompanion m) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_sample_rank h (universal_iff.mp hr)

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.one_companion_iff
#print axioms DotsCurve.Center.Receiver.universal_iff
#print axioms DotsCurve.Center.Receiver.receive
#print axioms DotsCurve.Center.Receiver.threshold_one
#print axioms DotsCurve.Center.Receiver.threshold_tower
#print axioms DotsCurve.Center.Receiver.threshold_with_selection