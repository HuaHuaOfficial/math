import ReciprocalSums.Analysis.Nilmanifolds.Cover
import ReciprocalSums.Analysis.InverseTheorem.Final
open Module ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Source
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Lift (m : ℚ) : Prop :=
  ∃ (b : ℚ), b < 0 ∧ ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E),
    Odd (finrank ℚ E) ∧ Cover (algebraMap ℚ E m) 1 (algebraMap ℚ E b)

theorem lift_iff {m : ℚ} (hm : m ≠ 1) : Lift m ↔ HasNegativeX m := by
  constructor
  · rintro ⟨b,hb,E,i,j,k,hd,hc⟩
    exact negative_of_cover hb hm (odd_cover hm hb hd hc)
  · rintro ⟨x,y,hx,hy⟩
    refine ⟨x,hx,ℚ,inferInstance,inferInstance,inferInstance,by simp,?_⟩
    change Cover m 1 x
    exact B_to_cover_one hx.ne (Or.inr ⟨1,y,one_ne_zero,by simpa using hy⟩)

def bad (K : ℕ) : Set ℚ := {m | (∃ ε : ℚ, Sample K ε m) ∧ ¬ Lift m}

theorem bad_rank {K : ℕ} {m : ℚ} (h : m ∈ bad K) : finrank ℤ (Points m) = 0 := by
  obtain ⟨⟨ε,s⟩,hn⟩ := h
  obtain ⟨_,hl,_,_,_,_,_,_,_,_,_,hu,he,_⟩ := s.gates
  have hne : finrank ℤ (Points m) ≠ 1 := fun ht => hn ((lift_iff hl.ne).mpr (he.mpr ht))
  omega

theorem outside {K : ℕ} (h : (bad K).Finite) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ m, Sample K ε m → Lift m := by
  by_cases hs : (bad K).Nonempty
  · obtain ⟨a,ha,hmin⟩ := h.toFinset.exists_min_image id (by obtain ⟨x,hx⟩ := hs; exact ⟨x,h.mem_toFinset.mpr hx⟩)
    obtain ⟨δ,s⟩ := (show a ∈ bad K from h.mem_toFinset.mp ha).1
    refine ⟨a,s.gates.1,?_⟩
    intro m hm
    by_contra hn
    have hma : m < a := hm.gates.2.2.1
    exact (not_le_of_gt hma) (hmin m (h.mem_toFinset.mpr ⟨⟨a,hm⟩,hn⟩))
  · exact ⟨1,one_pos,fun m hm => by
      by_contra hn
      exact hs ⟨m,⟨1,hm⟩,hn⟩⟩

def FiniteFailures : Prop := ∀ K : ℕ, 32 ≤ K → 4 ∣ K → (bad K).Finite

theorem full_finite (geo : FiniteFailures) (an : ReciprocalSums.PrimesInNumberFields.HighTail) : ReciprocalSums.IntegerRepresentation.Full := by
  have selectP := ReciprocalSums.PrimesInNumberFields.sunSelections an
  apply finish
  intro N hN
  let K := 4*(N+5)
  have hk : 32 ≤ K := by unfold K; omega
  have h4 : 4 ∣ K := dvd_mul_right _ _
  obtain ⟨ε,he,hs⟩ := outside (geo K hk h4)
  obtain ⟨m,s⟩ := sample_of_selection hk h4 (selectP K hk h4) he
  exact at_sample (N:=N) s ((lift_iff s.gates.2.1.ne).mp (hs m s)) 5 le_rfl

theorem finite_of_ct (ct : G5.CTSk.Corollary13ii) : FiniteFailures := by
  intro K _ _
  refine Set.finite_empty.subset ?_
  rintro m ⟨⟨ε,s⟩,hn⟩
  exact (hn ((lift_iff s.gates.2.1.ne).mpr (G5.CTSk.sample_negative ct s))).elim

end ReciprocalSums.Analysis.Nilmanifolds
