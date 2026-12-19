import ReciprocalSums.Arithmetic.Moments
import ReciprocalSums.Arithmetic.Euler
import ReciprocalSums.Sieve.RootSubsetMoment

/-! Actual unweighted moments on the original congruence rectangle,
with a polynomial modulus error obtained directly from CRT counting. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootBoxMoment
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Count ReciprocalSums.Transference ReciprocalSums.Lattice
open ReciprocalSums.ChineseRemainder ReciprocalSums.BoxError ReciprocalSums.Moments G5.RootSubsetMoment

variable {K N L A B C a b : ℕ} {t η : ℚ} {H : ℝ}

local instance primeFact (r : Nat.Primes) : Fact r.val.Prime := ⟨r.property⟩

def bad (K A B C : ℕ) (s : ℕ → Finset (Fin 4)) (p : ℕ) (z : ℕ × ℕ) : Prop :=
  p ∣ normQ K C z ∨ ∃ i ∈ s p, p ∣ linearQ K A B z i

def errConst (L : ℕ) (η : ℚ) : ℝ := max 1 (4*(η:ℝ)/L)

theorem errConst_pos (L : ℕ) (η : ℚ) : 0 < errConst L η :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)

theorem density_eq (p : ℕ) [hp : Fact p.Prime] (s : Finset (Fin 4)) :
    ReciprocalSums.Density.semiDensity K p s = ReciprocalSums.Arithmetic.Local.semiDensity K s p := by
  unfold ReciprocalSums.Density.semiDensity ReciprocalSums.Arithmetic.Local.semiDensity
  rw [dite_eq_left hp.out]
  simp only [Int.cast_natCast]

theorem fresh_good (h : RawLocal K N L A B C a b) {p : ℕ}
    (hp : p.Prime) (hl : 19 ≤ p) (hd : ¬p∣N) : ReciprocalSums.Arithmetic.Local.good K p :=
  ⟨hp,hl,unramified h hp hd⟩

theorem subset_moment (h : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hH : 0<H) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) (hd : ∀ p ∈ T, ¬p∣N)
    (s : ℕ → Finset (Fin 4)) :
    |subsetMoment (box L a b t η H) (fun _ ↦ 1) (bad K A B C s) T -
      (2*(η:ℝ)*H/L)^2 * (∏ p ∈ T, ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)| ≤
      errConst L η * (H*(∏ p ∈ T,p) + ((∏ p ∈ T,p):ℝ)^2) := by
  let r : T → Nat.Primes := fun p ↦ ⟨p.val,hp p.val p.property⟩
  have hi : Function.Injective r := by
    intro x y he
    exact Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) he)
  let d := modulus r
  have hd0 : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd0' : (0:ℝ)<d := by exact_mod_cast hd0
  have hl0 : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero h.l0
  have hη : (0:ℝ)<η := by exact_mod_cast ht.1
  have he := semi_moment r hi h ht hH (fun p ↦ hd p.val p.property) (fun p ↦ s p.val)
  have heq : (∏ p : T, ReciprocalSums.Density.semiDensity K (r p).val (s p.val)) =
      ∏ p ∈ T, ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p := by
    have ht' (p : T) : ReciprocalSums.Density.semiDensity K (r p).val (s p.val) =
        ReciprocalSums.Arithmetic.Local.semiDensity K (s p.val) p.val := density_eq _ _
    simp_rw [ht']
    exact Finset.prod_coe_sort T (fun p ↦ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)
  have hdeq : d = ∏ p ∈ T,p := by
    change (∏ p : T,p.val) = ∏ p ∈ T,p
    exact Finset.prod_coe_sort T id
  have hcard : ((semiSet r hi K (fun p ↦ s p.val)).card:ℝ) ≤ (d:ℝ)^2 := by
    have hc := Finset.card_le_univ (semiSet r hi K (fun p ↦ s p.val))
    have hc' : (semiSet r hi K (fun p ↦ s p.val)).card ≤ d^2 := by
      simpa only [Fintype.card_prod,ZMod.card,pow_two] using hc
    exact_mod_cast hc'
  have hw0 : 0 ≤ 2*width L d η H+1 := by unfold width; positivity
  have hbound : ((semiSet r hi K (fun p ↦ s p.val)).card:ℝ)*
        (2*width L d η H+1) ≤ errConst L η*(H*d+(d:ℝ)^2) := by
    calc
      _ ≤ (d:ℝ)^2*(2*width L d η H+1) := mul_le_mul_of_nonneg_right hcard hw0
      _ = (4*(η:ℝ)/L)*(H*d)+(d:ℝ)^2 := by
        unfold width
        push_cast
        field_simp
        ring
      _ ≤ errConst L η*(H*d)+(errConst L η)*(d:ℝ)^2 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (by simpa only [one_mul,errConst] using
            mul_le_mul_of_nonneg_right (le_max_left 1 (4*(η:ℝ)/L)) (sq_nonneg (d:ℝ)))
      _ = _ := by ring
  have hf : ((box L a b t η H).filter (fun z ↦ ∀ p : T,
      (r p).val∣normQ K C z ∨ ∃ i ∈ s p.val, (r p).val∣linearQ K A B z i)) =
      (box L a b t η H).filter (fun z ↦ ∀ p ∈ T, bad K A B C s p z) := by
    apply Finset.filter_congr
    intro z _
    simp only [r,bad,Subtype.forall]
  rw [heq,hf,mul_comm] at he
  unfold subsetMoment
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [hdeq,Nat.cast_prod] using he.trans hbound

end G5.RootBoxMoment
