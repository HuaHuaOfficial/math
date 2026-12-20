import ReciprocalSums.NumberFields.Assembly
import ReciprocalSums.NumberFields.Residue
import ReciprocalSums.Sieve.RootSemiPeak
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre
local instance thetaFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {Z n : ℕ}

/-! Build the true residue-coordinate permutation required by the root
    semiPeak bound and verify its nonvanishing at all four θ weights.
    Nothing about a semiprime sign or fibre cap is assumed. -/

def stretch := 8 * sieveExponent

theorem stretch_ge : 8 ≤ stretch :=
  Nat.le_mul_of_pos_right 8 exponent_pos

def oldSet (N A : ℕ) (r : Fin 4 → Plane) (d : Fin 4 → ℕ) :=
  Finset.range (N + A + d 0 + d 1 + (det (r 0) (r 1)).natAbs + 1)

def reduced (p : ℕ) (a : Plane) : ZMod p × ZMod p := (a.1,a.2)

def rawResidue (A : ℕ) (r : Fin 4 → Plane) (d : Fin 4 → ℕ)
    (p : Nat.Primes) (z : PrimePlane p) : PrimePlane p :=
  (↑A * (dot (reduced p.val (r 0)) z / ↑(d 0)), dot (reduced p.val (r 1)) z / ↑(d 1))

theorem dot_det_inv {k : Type*} [Field k] (a b x y : k × k) (h : det a b ≠ 0)
    (h0 : dot a x = dot a y) (h1 : dot b x = dot b y) : x = y := by
  unfold dot at h0 h1
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination b.2 * h0 - a.2 * h1
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination a.1 * h1 - b.1 * h0

theorem rawResidue_bij (p : Nat.Primes)
    (hA : ¬p.val ∣ A) (h0 : ¬p.val ∣ d 0) (h1 : ¬p.val ∣ d 1)
    (hr : ¬(p.val:ℤ) ∣ det (r 0) (r 1)) :
    Function.Bijective (rawResidue A r d p) := by
  have he : det (reduced p.val (r 0)) (reduced p.val (r 1)) ≠ 0 := by
    have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hr
    simpa only [det,reduced,Int.cast_sub,Int.cast_mul] using hn
  have hA' := (ZMod.natCast_eq_zero_iff _ _).not.mpr hA
  have h0' := (ZMod.natCast_eq_zero_iff _ _).not.mpr h0
  have h1' := (ZMod.natCast_eq_zero_iff _ _).not.mpr h1
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y hxy
  have hl := mul_left_cancel₀ hA' (congrArg Prod.fst hxy)
  have hk := congrArg Prod.snd hxy
  apply dot_det_inv _ _ _ _ he
  · simpa only [div_mul_cancel₀ _ h0'] using congrArg (· * (d 0:ZMod p.val)) hl
  · change dot (reduced p.val (r 1)) x / ↑(d 1) =
       dot (reduced p.val (r 1)) y / ↑(d 1) at hk
    simpa only [div_mul_cancel₀ _ h1'] using congrArg (· * (d 1:ZMod p.val)) hk

def thetaPerm (A : ℕ) (r : Fin 4 → Plane) (d : Fin 4 → ℕ) : LocalPerm :=
  fun p => if h : Function.Bijective (rawResidue A r d p)
    then Equiv.ofBijective _ h else Equiv.refl _

theorem perm_reads (p : Nat.Primes) (x : Ideal (𝓞 E) × 𝓞 E)
    (hchart : Chart K L A B C a b t η H e c S r d)
    (hl : RawLocal K N L A B C a b)
    (hx : x.2 ∈ S) (he : gen x.2 = c * x.1)
    (ho : p.val ∉ oldSet N A r d) (hr : det (r 0) (r 1) ≠ 0) :
    thetaPerm A r d p (G5.RootSignedBox.red p.val (coord e x.2)) =
      ReciprocalSums.Lattice.red p.val (pos e r d A x) := by
  have hb := Nat.le_of_not_gt (fun h => ho (Finset.mem_range.mpr h))
  have kill (z : ℕ) (hz : 0 < z) (h : z < p.val) : ¬p.val ∣ z :=
    fun hdiv => (not_le.mpr h) (Nat.le_of_dvd hz hdiv)
  have hA := kill A (Nat.pos_of_ne_zero hl.a0) (by omega)
  have h0 := kill _ (hchart.dpos 0) (by omega)
  have h1 := kill _ (hchart.dpos 1) (by omega)
  have hΔ := kill _ (Int.natAbs_pos.mpr hr) (by omega)
  have hbij := rawResidue_bij (r:=r) p hA h0 h1 (Int.natCast_dvd.not.mpr hΔ)
  have hlin (i : Fin 4) (hi : ¬p.val ∣ d i) :
      dot (reduced p.val (r i)) (G5.RootSignedBox.red p.val (coord e x.2)) /
        (d i : ZMod p.val) = (valAt e r d x.2 i : ZMod p.val) := by
    obtain ⟨u,-,-,hu⟩ := hchart.read x.2 hx _ he
    have hdot : dot (reduced p.val (r i)) (G5.RootSignedBox.red p.val (coord e x.2)) =
        ((entries e r x.2 i : ℤ) : ZMod p.val) := by
      simp only [entries,dot,reduced,G5.RootSignedBox.red,Int.cast_add,Int.cast_mul]
    rw [hdot,valAt,hu i,Int.toNat_natCast,Nat.mul_div_cancel_left _ (hchart.dpos i),
      Int.cast_natCast,Nat.cast_mul,mul_div_cancel_left₀ _ ((ZMod.natCast_eq_zero_iff _ _).not.mpr hi)]
  rw [thetaPerm,dite_eq_left hbij]
  change rawResidue _ _ _ _ _ = _
  rw [rawResidue,hlin 0 h0,hlin 1 h1]
  simp only [ReciprocalSums.Lattice.red,pos,Nat.cast_mul]

theorem linear_not_small {x y : ℕ} (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hh : 0 < H)
    (hi : (x,y) ∈ ReciprocalSums.Count.box L a b t η H)
    (i : Fin 4) :
    normQ K C (x,y) ≤ (K*(A+B+K+1) * linearQ K A B (x,y) i)^2 := by
  obtain ⟨hy,hu,hv,hF⟩ := ReciprocalSums.Lattice.box_positive ht hh hi
  obtain ⟨hx,hu',hv',hw⟩ := ReciprocalSums.Lattice.content_of_box hl ht hh hi
  have h1 : (0:ℤ) < y := by exact_mod_cast hy
  have h2 : (y:ℤ) < x := by exact_mod_cast hu
  have h3 : (x:ℤ) < K*(y:ℤ) := by exact_mod_cast hv
  have hL : y ≤ (A+B+K+1)*linearQ K A B (x,y) i := by
    have hyu : y ≤ K*linearQ K A B (x,y) 2 := by
      have he : (y:ℤ) * y ≤ ((K:ℤ) * (linearQ K A B (x,y) 2 : ℤ)) * y := by
        unfold F at hF
        rw [← hu']
        nlinarith [mul_pos (sub_pos.mpr h2) (h1.trans h2),mul_lt_mul_of_pos_right h2 h1]
      exact_mod_cast le_of_mul_le_mul_right he h1
    have hyv : y ≤ B*linearQ K A B (x,y) 3 := by
      have he : (x:ℤ) * y ≤ (x:ℤ) * (B*(linearQ K A B (x,y) 3 : ℤ)) := by
        unfold F at hF
        rw [← hv']
        nlinarith [mul_pos h1 (sub_pos.mpr h3),mul_pos (h1.trans h2) h1]
      exact_mod_cast le_of_mul_le_mul_left he (h1.trans h2)
    have hxy : x = A * linearQ K A B (x,y) 0 := by exact_mod_cast hx
    fin_cases i
    · exact hu.le.trans (hxy.le.trans (Nat.mul_le_mul_right _ (by omega)))
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · exact hyu.trans (Nat.mul_le_mul_right _ (by omega))
    · exact hyv.trans (Nat.mul_le_mul_right _ (by omega))
  have hFle : F K x y ≤ (K*(y:ℤ))^2 := by
    unfold F
    have hmul := mul_le_mul (show (x:ℤ)-y ≤ K*y by omega)
      (show (K:ℤ)*y-x ≤ K*y by omega) (sub_nonneg.mpr h3.le) (h1.trans (h2.trans h3)).le
    rw [pow_two]
    exact (sub_le_self _ (by positivity)).trans hmul
  have hcn : C * normQ K C (x,y) ≤ (K*y)^2 := by
    rw [hw] at hFle
    exact_mod_cast hFle
  have hc : normQ K C (x,y) ≤ C * normQ K C (x,y) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl.c0)
  rw [mul_assoc]
  exact (hc.trans hcn).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hL) _)

theorem gap_to_minor (hZ : 1 < Z) (hq : 8 ≤ q)
    (hp : (Z^stretch)^(q-2) < z^q) : Z^2 < z := by
  have h : 2*q ≤ stretch*(q-2) := by
    have h' := Nat.mul_le_mul_right (q-2) stretch_ge
    omega
  have hle : (Z^2)^q ≤ (Z^stretch)^(q-2) := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) h
  exact (Nat.pow_lt_pow_iff_left (by omega : q ≠ 0)).mp (hle.trans_lt hp)

theorem large_quotient {x y : ℕ} (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hh : 0 < H)
    (hi : (x,y) ∈ ReciprocalSums.Count.box L a b t η H)
    (hZ : 1 < Z) (hZL : K*(A+B+K+1) ≤ Z)
    (hw : Z^stretch ≤ normQ K C (x,y)) (i : Fin 4) :
    Z < linearQ K A B (x,y) i := by
  by_contra! hsmall
  have h := (linear_not_small hl ht hh hi i).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul hZL hsmall) 2)
  rw [← sq,← pow_mul] at h
  exact (Nat.pow_lt_pow_right hZ (by have := stretch_ge;omega : 2*2 < stretch)).not_ge
    (hw.trans h)

end ReciprocalSums.PrimesInNumberFields
