import ReciprocalSums.AnalyticNumberTheory.Spectrum
import ReciprocalSums.AnalyticNumberTheory.ApplyInverse
open Finset Filter ReciprocalSums.CyclicTransfer ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem
set_option autoImplicit false
set_option maxHeartbeats 720000

def pullTest {M H : ℕ} (g : ZMod (6*H+1) → ℂ) (x : ZMod M) : ℂ := g x.val

def overlap (H q M : ℕ) [NeZero M] (g : ZMod (6*H+1) → ℂ) :=
  ∑ k : ZMod M with (q:ZMod M)*k ≠ 0,
    ZMod.dft (packet M H (center H q (ReciprocalSums.Analysis.InverseTheorem.F H))) k *
      star (ZMod.dft (pullTest (M:=M) g) k)

theorem overlap_eq {H q M : ℕ} [NeZero M] (hq : 0 < q) (hM : H < M)
    (g : ZMod (6*H+1) → ℂ) :
    overlap H q M g =
      (M:ℂ) * ∑ n ∈ Icc 1 (H:ℤ), (center H q (ReciprocalSums.Analysis.InverseTheorem.F H) n : ℂ) * star (g n) := by
  rw [overlap,outside hq H (ReciprocalSums.Analysis.InverseTheorem.F H)]
  congr 1
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    exact_mod_cast h
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact ⟨m.toNat,mem_Ioc.mpr ⟨by omega, by omega⟩,by omega⟩
  · intro n hn
    have hlt := (mem_Ioc.mp hn).2.trans_lt hM
    simp only [pullTest,ZMod.val_natCast,Nat.mod_eq_of_lt hlt,Int.cast_natCast]

def Spectral (r C : ℕ) (tests : Family) : Prop :=
  ∀ A : ℕ, ∀ᶠ H : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ (q:ℝ)^4 ≤ R H ∧
    ∃ (M : ℕ) (_ : NeZero M), H < M ∧ q ∣ M ∧ M ≤ H+q ∧
    ∀ g ∈ tests (6*H+1) (loss r A C H), ‖overlap H q M g‖ <
        (M:ℝ) * ((((6*H+1:ℕ):ℝ) * (Real.log H)^10) * Real.exp (-loss r A C H))

theorem spectral_iff (r C : ℕ) (tests : Family) :
    Spectral r C tests ↔ Remaining r C tests := by
  constructor
  · intro h A
    filter_upwards [h A] with H hH
    obtain ⟨q,hq,hq4,M,hm,hlt,_,_,he⟩ := hH
    refine ⟨q,hq,hq4,fun g hg => ?_⟩
    have hs := he g hg
    rw [overlap_eq hq hlt, norm_mul, Complex.norm_natCast] at hs
    exact lt_of_mul_lt_mul_left hs (Nat.cast_nonneg _)
  · intro h A
    filter_upwards [h A] with H hH
    obtain ⟨q,hq,hq4,he⟩ := hH
    let M := q*(H/q+1)
    have hp : 0 < M := by unfold M; positivity
    let hm : NeZero M := ⟨hp.ne'⟩
    have hm' : H < M ∧ M ≤ H+q := by
      have h1 := Nat.mod_lt H hq
      have h2 := Nat.mod_add_div H q
      unfold M
      rw [Nat.mul_add,mul_one]
      omega
    refine ⟨q,hq,hq4,M,hm,hm'.1,dvd_mul_right _ _,hm'.2,?_⟩
    intro g hg
    rw [overlap_eq hq hm'.1,norm_mul, Complex.norm_natCast]
    exact mul_lt_mul_of_pos_left (he g hg) (by positivity)

def SpectralRoute (r : ℕ) : Prop :=
  ∃ (C : ℕ) (tests : Family), Inverse r C tests ∧ Spectral r C tests

theorem toRoute {r : ℕ} (h : SpectralRoute r) : Route r := by
  obtain ⟨C,tests,h1,h2⟩ := h
  exact ⟨C,tests,h1,(spectral_iff r C tests).mp h2⟩

theorem high_spectral (h7 : SpectralRoute 6)
    (hrest : ∀ q : ℕ, 8 ≤ q → SpectralRoute (responseIndex 3 q + 1)) : ReciprocalSums.PrimesInNumberFields.HighTail :=
  ReciprocalSums.Analysis.InverseTheorem.high (toRoute h7) (fun q hq => toRoute (hrest q hq))

end ReciprocalSums.Analysis.InverseTheorem
end
