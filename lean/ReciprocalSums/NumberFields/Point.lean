import ReciprocalSums.Arithmetic.Comparison
import ReciprocalSums.Arithmetic.Degrees
import ReciprocalSums.Arithmetic.Transference
import ReciprocalSums.PrimeEstimates.PrimeDegreeOne
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false


/-! A nonzero true-prime coefficient anywhere in the common ideal target
    returns one lattice point. No extra Euler factor, generators discarded,
    upper bound for the multiplicity of principal generators, or
    independent rational-prime selection is required. -/

variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}

def entries (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (α : 𝓞 E) (i : Fin 4) :=
  dot (r i) (coord e α)

def block (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane)
    (f : Fin 4 → ℤ → ℝ) (α : 𝓞 E) : ℂ :=
  ↑(∏ i, f i (entries e r α i))

/-- A geometric chart: the rows are the four linear forms with their
    denominators cleared. No primality or independence of a matrix
    of evaluation points is assumed. -/
structure Chart (K L A B C a b : ℕ) (t η : ℚ) (H : ℝ)
    (e : ZBasis (𝓞 E)) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (r : Fin 4 → Plane) (d : Fin 4 → ℕ) : Prop where
  Hpos : 0 < H
  dpos : ∀ i, 0 < d i
  read : ∀ (α : 𝓞 E), α ∈ S → ∀ I : Ideal (𝓞 E), gen α = c*I →
    ∃ w ∈ ReciprocalSums.Count.box L a b t η H,
    normQ K C w = Ideal.absNorm I ∧
    ∀ i, entries e r α i = (↑(d i * linearQ K A B w i) : ℤ)

/-- The two real coordinates imply integral divisibility at an inert
    principal prime. No extension-field generator hypothesis. -/
theorem divides_at_scalar {α : 𝓞 E} {p u v : ℕ} (i : Fin 4)
    (he : gen α = c * Ideal.span ({(p : 𝓞 E)} : Set (𝓞 E)))
    (hr : entries e r α i = (↑(v*u) : ℤ)) : p ∣ v*u := by
  have hle : gen α ≤ Ideal.span ({(p : 𝓞 E)} : Set (𝓞 E)) :=
    he.le.trans Ideal.mul_le_right
  obtain ⟨β,hβ⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.span_singleton_le_iff_mem _).mp hle)
  rw [← Int.natCast_dvd_natCast,← hr,hβ,entries,coord_nat]
  refine ⟨dot (r i) (coord e β),?_⟩
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem drop_scalar_factor {p u v : ℕ} (hp : p.Prime) (hv : 0 < v)
    (h : v^2 < p^2) (hu : u.Prime) (hd : p ∣ v*u) : p = u := by
  have hlt : v < p := by nlinarith
  have hnp : ¬p ∣ v := fun he => (not_le.mpr hlt) (Nat.le_of_dvd hv he)
  exact ((Nat.dvd_prime hu).mp ((hp.dvd_mul.mp hd).resolve_left hnp)).resolve_left hp.ne_one

/-- It is enough that the common ideal target dominates the *true*
    semiprime tail. There is no Cramér semiprime subtraction here. -/
theorem extract_prime {B₀ : ℕ} {f : 𝓞 E → ℂ}
    (hs : semiMass B₀ z (targetWeight S f c) <
           (target B₀ z (targetWeight S f c)).re) :
    ∃ I ∈ ReciprocalSums.Buchstab.box (𝓞 E) B₀, Prime I ∧
    ∃ α ∈ S, gen α = c*I ∧ f α ≠ 0 := by
  classical
  by_contra h
  apply (not_le.mpr hs)
  unfold target semiMass
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro I hi
  by_cases hpr : Prime I
  · have he : targetWeight S f c I = 0 := by
      apply Finset.sum_eq_zero
      intro α hα
      obtain ⟨ha,hgen⟩ := Finset.mem_filter.mp hα
      by_contra hne
      exact h ⟨I,hi,hpr,α,ha,hgen,hne⟩
    simp [he]
  · by_cases hsemi : semi z I
    · simp only [ReciprocalSums.Buchstab.mainWeight,hsemi,or_true,ite_true,mul_one]
      exact Complex.re_le_norm _
    · simp [ReciprocalSums.Buchstab.mainWeight,hpr,hsemi]

/-- In degree two prove degree one at the extracted point, then reuse
    the original validated raw-count theorem (all contents and pairwise
    inequalities, including old primes). -/
theorem actual_mass {f : Fin 4 → ℤ → ℝ}
    (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (he : Chart K L A B C a b t η H e c S r d)
    (ha : ∀ x y : ℝ, Inside t η x y → x ≠ A*y)
    (hd : ∀ i, d i ^ 2 < X)
    (hlarge : ∀ α ∈ S, block e r f α ≠ 0 → ∀ I : Ideal (𝓞 E),
      gen α = c*I → X ≤ Ideal.absNorm I)
    (hprime : ∀ (i : Fin 4) (m : ℕ), f i (↑(d i * m) : ℤ) ≠ 0 → m.Prime)
    (hs : semiMass M z (targetWeight S (block e r f) c) <
      (target M z (targetWeight S (block e r f) c)).re) :
    0 < ReciprocalSums.Count.mass K L A B C a b t η H := by
  obtain ⟨I,-,hI,α,hα,heq,hf⟩ := extract_prime hs
  obtain ⟨⟨x,y⟩,hw,hn,hr⟩ := he.read _ hα _ heq
  obtain ⟨hx,hy,hin⟩ := (ReciprocalSums.Count.mem_box he.Hpos).mp hw
  have hp (i : Fin 4) : (linearQ K A B (x,y) i).Prime := by
    apply hprime
    rw [← hr i]
    intro h
    exact hf (by rw [block,Finset.prod_eq_zero (Finset.mem_univ i) h,Complex.ofReal_zero])
  have h0 : (x/A).Prime := hp 0
  have h1 : y.Prime := hp 1
  have hW : (Ideal.absNorm I).Prime := by
    rcases prime_norm_or_scalar hE I hI with hh|⟨p,hp',hi,hpp⟩
    · exact hh
    have hlt (i : Fin 4) : d i ^ 2 < p^2 := hpp ▸ (hd i).trans_le (hlarge _ hα hf _ heq)
    have heq' := heq.trans (congrArg (fun J => c * J) hi)
    have hc (i : Fin 4) : p = linearQ K A B (x,y) i :=
      drop_scalar_factor hp' (he.dpos i) (hlt i) (hp i) (divides_at_scalar i heq' (hr i))
    have hxy : x/A = y := (hc 0).symm.trans (hc 1)
    obtain ⟨q,hq,-⟩ := (hl.data x y hx hy).1
    have hax := Nat.mul_div_cancel' (show A∣x from Int.natCast_dvd_natCast.mp ⟨q,hq⟩)
    rw [hxy] at hax
    exfalso
    apply ha _ _ hin
    rw [← hax,Nat.cast_mul,mul_div_assoc]
  have hW' : (normQ K C (x,y)).Prime := hn.symm ▸ hW
  have hwt : 0 < wt K A B C (x,y) :=
    wt_pos.mpr ⟨⟨⟨h0,h1⟩,hp 2⟩,hp 3,hW'⟩
  exact Finset.sum_pos' (fun u _ => wt_nonneg _ _ _ _ u) ⟨_,hw,hwt⟩

end ReciprocalSums.PrimesInNumberFields
