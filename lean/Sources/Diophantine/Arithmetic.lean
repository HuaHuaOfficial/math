import DotsCorank
import AstraControl

/-! Corank on the actual continuous, globally localized 2-primary
Selmer group, using AstraSelmer's comparison at two. No ambient
map or finiteness of Tate–Shafarevich is an input. -/
namespace DotsCurve
open DotsCover AstraSelmer
open scoped Classical
variable {K : ℕ} {ε m : ℚ}

theorem selmer_primary (m : ℚ) : TwoPrimary (SelInf m) := by
  intro x
  obtain ⟨n,h⟩ := primary_member x.val
  exact ⟨n,Subtype.ext h⟩

theorem actual_cotype (h2 : Nat.card (byTwo (SelInf m)).ker=2) :
    (Finite (SelInf m) ∨ Nonempty (SelInf m ≃+ Dyadic)) ∧
    (∃ r, Corank (SelInf m) r) ∧ ∀ r, Corank (SelInf m) r → r≤1 := by
  let _ := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  exact ⟨dyadic_dichotomy (selmer_primary m) h2.le,
    cotype_exists (selmer_primary m) h2.le,fun _ => corank_bound h2.le⟩

theorem sample_actual_corank (s : Sample K ε m) :
    Nat.card (byTwo (SelInf m)).ker=2 ∧
    (Finite (SelInf m) ∨ Nonempty (SelInf m ≃+ Dyadic)) ∧
    (∃ r, Corank (SelInf m) r) ∧ ∀ r, Corank (SelInf m) r → r≤1 := by
  have h2 := (sample_power_control s).1
  exact ⟨h2,actual_cotype h2⟩

theorem actual_low_corank (hm : m≠0) (hl : m≠1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) (h8 : Nat.card (Classes m)=8) :
    (∃ r, Corank (SelInf m) r) ∧ ∀ r, Corank (SelInf m) r → r≤1 :=
  (actual_cotype (powerTwoCount hm hl hms hls h8)).2

/-- This particular form of the low-corank *arithmetic* assertion
retains the cardinal-eight condition: low corank alone need not kill
a finite obstruction. It is not proved here. In contrast to a positive rank input this asks only for
vanishing of actual locally trivial cohomology classes of order two. -/
def LowCorankVanishing : Prop :=
  ∀ m : ℚ, 0 < m → m < 1 → ¬IsSquare m → ¬IsSquare (1-m) →
    Nat.card (Classes m)=8 → ∀ r, Corank (SelInf m) r → r≤1 → Subsingleton (ShaTwo m)

theorem sample_rank_from_vanishing (h : LowCorankVanishing) : SampleRank := by
  apply sample_rank_of_split
  intro K ε m s
  obtain ⟨hp,hq,-,hms,hls,-,-,-,h8,-⟩ := s.gates
  obtain ⟨-,-,⟨r,hr⟩,hle⟩ := sample_actual_corank s
  exact (shaTwo_iff_split hp.ne' hq.ne).mp (h m hp hq hms hls h8 r hr (hle r hr))

end DotsCurve
#print axioms DotsCurve.selmer_primary
#print axioms DotsCurve.sample_actual_corank
#print axioms DotsCurve.actual_low_corank
#print axioms DotsCurve.sample_rank_from_vanishing
