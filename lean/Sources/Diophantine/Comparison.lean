import DotsSplit
import DotsShaPrimary

/-! How little of the deep arithmetic is actually needed. Under the
sample conditions, equality of the actual Selmer corank and Mordell–Weil
rank is equivalent to finiteness of the 2-primary Sha. An order-two
radical detection statement, rather than a full perfect pairing, then
suffices to rule out a finite obstruction. -/
noncomputable section
namespace DotsCurve
open AstraSelmer DotsCover
open scoped Classical
variable {m : ℚ} {K : ℕ} {ε : ℚ} {r : ℕ}

theorem sample_finite_iff_rank (s : Sample K ε m) (hr : Corank (SelInf m) r) :
    Finite (ShaPrimary m) ↔ Module.finrank ℤ (Points m)=r := by
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,-,hfg,hle,-⟩ := s.gates
  constructor
  · intro hf
    exact corank_unique_low (sample_actual_corank s).2.2.2
      (rank_corank_of_finite hp.ne' hq.ne hf) hr
  intro he
  by_cases h : Module.finrank ℤ (Points m)=0
  · have h0 : Corank (SelInf m) 0 := (he.symm.trans h) ▸ hr
    let _ : Finite (SelInf m) := finite_iff_corank_zero.mpr h0
    exact Finite.of_surjective _ (toShaPrimary_surjective hp.ne' hq.ne)
  let _ := (sha_primary_iff_rank hp.ne' hq.ne h8).mpr
    (le_antisymm hle (Nat.pos_of_ne_zero h))
  exact Finite.of_subsingleton

theorem sample_rank_le_corank (s : Sample K ε m) (hr : Corank (SelInf m) r) :
    Module.finrank ℤ (Points m)≤r := by
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,-,-,hle,-⟩ := s.gates
  by_cases h : Module.finrank ℤ (Points m)=0
  · rw [h];exact Nat.zero_le r
  let _ := (sha_primary_iff_rank hp.ne' hq.ne h8).mpr
    (le_antisymm hle (Nat.pos_of_ne_zero h))
  exact ((sample_finite_iff_rank s hr).mp Finite.of_subsingleton).le

theorem sample_rank_deficit (s : Sample K ε m) (hr : Corank (SelInf m) r) :
    (Module.finrank ℤ (Points m)<r) ↔
      (Module.finrank ℤ (Points m)=0 ∧ r=1 ∧ Nonempty (ShaPrimary m ≃+ Dyadic)) := by
  constructor
  · intro h
    have hr1 : r=1 := le_antisymm ((sample_actual_corank s).2.2.2 _ hr)
      ((Nat.zero_le _).trans_lt h)
    have hz : Module.finrank ℤ (Points m)=0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by rw [hr1] at h;exact h))
    exact ⟨hz,hr1,(actual_sha_dichotomy s).resolve_left
      (fun hf => h.ne ((sample_finite_iff_rank s hr).mp hf))⟩
  rintro ⟨he,hr,-⟩
  rw [he,hr]
  exact Nat.zero_lt_one

theorem sample_sha_two_bound (s : Sample K ε m) :
    Finite (byTwo (ShaPrimary m)).ker ∧ Nat.card (byTwo (ShaPrimary m)).ker≤2 := by
  obtain ⟨-,-,hf,h2,-⟩ := sample_power_control s
  let e := actualShaTwoEquiv m
  exact ⟨Finite.of_surjective e e.surjective,(Nat.card_congr e.symm.toEquiv).le.trans h2⟩

theorem sample_radical {B : Type*} [AddCommGroup B] (s : Sample K ε m)
    (e : ShaPrimary m →+ ShaPrimary m →+ B) (alt : ∀ x, e x x=0)
    {x : ShaPrimary m} (hx : (2:ℕ) • x=0) (y : ShaPrimary m) : e x y=0 := by
  obtain ⟨hf,h2⟩ := sample_sha_two_bound s
  obtain ⟨n,hn⟩ := sha_primary m y
  exact alternating_two_orthogonal h2 e alt hx
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2^n,by positivity,hn⟩)

/-- The proof only tests detection on the subgroup killed by two.
For finite 2-groups this already forces a zero radical. No
Cassels–Tate pairing or detection assertion is postulated as an axiom. -/
def FiniteTwoDetection : Prop :=
  ∀ (K : ℕ) (ε m : ℚ), Sample K ε m → Finite (ShaPrimary m) →
    ∃ e : ShaPrimary m →+ ShaPrimary m →+ Dyadic, (∀ x, e x x=0) ∧
      ∀ x, (2:ℕ) • x=0 → (∀ y, e x y=0) → x=0

/-- Only equality of the two ranks from the low-corank arithmetic
theorem is used; no BSD leading term and no full Sha finiteness. -/
def RankComparison : Prop :=
  ∀ (K : ℕ) (ε m : ℚ), Sample K ε m →
    ∀ r, Corank (SelInf m) r → r≤1 → Module.finrank ℤ (Points m)=r

theorem rank_from_comparison (hc : RankComparison) (hd : FiniteTwoDetection) : SampleRank := by
  intro K ε m s
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,-⟩ := s.gates
  obtain ⟨-,-,⟨r,hr⟩,hr1⟩ := sample_actual_corank s
  have hf := (sample_finite_iff_rank s hr).mpr (hc K ε m s r hr (hr1 _ hr))
  obtain ⟨e,ha,hn⟩ := hd K ε m s hf
  have hz (x : (byTwo (ShaPrimary m)).ker) : x.val=0 :=
    hn x.val x.property (sample_radical s e ha x.property)
  have hs : Subsingleton (byTwo (ShaPrimary m)).ker :=
    ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  rw [(sha_primary_iff_rank hp.ne' hq.ne h8).mp ((primary_trivial_iff (sha_primary m)).mpr hs)]
  exact Nat.zero_lt_one

end DotsCurve
#print axioms DotsCurve.sample_finite_iff_rank
#print axioms DotsCurve.sample_rank_le_corank
#print axioms DotsCurve.sample_rank_deficit
#print axioms DotsCurve.sample_radical
#print axioms DotsCurve.rank_from_comparison
