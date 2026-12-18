import KBase
import KRight
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option maxHeartbeats 1000000

-- AstraHeckeConvergence
section



/-! Absolute convergence of the ideal series on the half-plane Re s>1.
The summatory identity follows Mathlib's proof of its class number formula. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Filter Asymptotics
open scoped Topology Classical

abbrev Ids (K : Type*) [Field K] [NumberField K] := Ideal (𝓞 K)
abbrev PrimeIdeal (K : Type*) [Field K] [NumberField K] := {p : Ids K // Prime p}

variable (K : Type*) [Field K] [NumberField K]

def count (n : ℕ) : ℝ := Nat.card {I : Ids K // absNorm I=n}

theorem count_limit :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, count K k) / (n:ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [count,Function.comp_apply,Nat.cast_le,←Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ids K // absNorm I=0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem count_bigO :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, count K k) =O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
  let d := dedekindZeta_residue K
  have ht := (count_limit K).eventually (Iio_mem_nhds (show d<d+1 by linarith))
  refine isBigO_iff.mpr ⟨d+1, ?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hp
  have hu : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 n, count K k :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hs,Real.rpow_one,Real.norm_eq_abs,abs_of_pos hu]
  exact ((div_lt_iff₀ hu).mp hn).le

theorem count_converges {σ : ℝ} (hσ : 1<σ) :
    Summable (fun n : ℕ => count K n * (n : ℝ)^(-σ)) := by
  have hh : LSeriesSummable (fun n => count K n) (σ:ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (count_bigO K)
      (fun _ => Nat.cast_nonneg _) zero_le_one hσ
  have hu : Summable (LSeries.term (fun n => count K n) (σ:ℂ)) := hh
  apply hu.norm.congr
  intro n
  by_cases hn : n=0
  · have hne : -σ≠0 := by linarith
    simp [hn,LSeries.term_def,Real.zero_rpow hne]
  rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero hn),Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤count K n from Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg n),
    div_eq_mul_inv]

theorem ideal_converges {σ : ℝ} (hσ : 1<σ) :
    Summable (fun I : Ids K => (absNorm I:ℝ)^(-σ)) := by
  let S := fun n : ℕ => {I : Ids K | absNorm I = n}
  have hS (n : ℕ) : (S n).Finite := Ring.HasFiniteQuotients.finite_absNorm_eq n
  have hp (I : Ids K) : ∃! n, I ∈ S n := ⟨absNorm I,rfl,fun _ h => Eq.symm h⟩
  apply (summable_partition (f:=fun I : Ids K => (absNorm I:ℝ)^(-σ))
    (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _) hp).mpr
  constructor
  · intro n
    let _ := (hS n).fintype
    exact summable_of_ne_finset_zero (s:=Finset.univ) (by simp)
  apply (count_converges K hσ).congr
  intro n
  have he (x : S n) : absNorm x.val=n := x.property
  simp_rw [he]
  rw [tsum_const,nsmul_eq_mul]
  rfl

end G5.AstraHecke




end

end

-- AstraHeckeTerm
section



/-! The Dirichlet series of any bounded multiplicative function on integral
ideals. The contribution of the zero ideal is explicitly zero. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Complex
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def Bounded (χ : Ids K →* ℂ) : Prop := ∀ I, ‖χ I‖≤1

def term (χ : Ids K →* ℂ) (I : Ids K) (s : ℂ) : ℂ :=
  if I=0 then 0 else χ I * (absNorm I:ℂ)^(-s)

def L (χ : Ids K →* ℂ) (s : ℂ) : ℂ := ∑' I, term χ I s

variable (χ : Ids K →* ℂ)

theorem term_zero (s : ℂ) : term χ 0 s=0 := by simp [term]

theorem term_one (s : ℂ) : term χ 1 s=1 := by
  rw [term,ite_eq_right one_ne_zero,map_one,map_one,Nat.cast_one,one_cpow,one_mul]

theorem term_mul (s : ℂ) (I J : Ids K) :
    term χ (I*J) s = term χ I s * term χ J s := by
  by_cases hi : I=0
  · rw [hi,zero_mul,term_zero,zero_mul]
  by_cases hj : J=0
  · rw [hj,mul_zero,term_zero,mul_zero]
  have he := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (absNorm I))
    (Nat.cast_nonneg (absNorm J)) (-s)
  push_cast at he
  simp only [term,ite_eq_right (mul_ne_zero hi hj),ite_eq_right hi,ite_eq_right hj,
    map_mul,Nat.cast_mul,he]
  ring

variable {χ} {s : ℂ}

theorem norm_term (hχ : Bounded χ) (I : Ids K) (s : ℂ) :
    ‖term χ I s‖ ≤ (absNorm I:ℝ)^(-s.re) := by
  by_cases hi : I=0
  · rw [hi,term_zero,norm_zero]
    positivity
  have hn : 0<absNorm I := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hi)
  rw [term,ite_eq_right hi,norm_mul,Complex.norm_natCast_cpow_of_pos hn,neg_re]
  exact mul_le_of_le_one_left (by positivity) (hχ I)

theorem summable_term (hχ : Bounded χ) (hs : 1<s.re) :
    Summable (fun I => term χ I s) :=
  Summable.of_norm_bounded (ideal_converges K hs) (fun I => norm_term hχ I s)

def dterm (χ : Ids K →* ℂ) (I : Ids K) (s : ℂ) : ℂ :=
  -(Real.log (absNorm I):ℂ) * term χ I s

theorem derivative_term (χ : Ids K →* ℂ) (I : Ids K) (s : ℂ) :
    HasDerivAt (term χ I) (dterm χ I s) s := by
  by_cases hi : I=0
  · rw [hi,dterm,term_zero,mul_zero,show term χ 0=(fun _ => 0) from funext (term_zero χ)]
    exact hasDerivAt_const _ _
  have hn : (absNorm I:ℂ) ≠ 0 := by
    exact_mod_cast (mt absNorm_eq_zero_iff.mp hi : absNorm I≠0)
  have hh := ((hasDerivAt_id' s).neg.const_cpow (Or.inl hn)).const_mul (χ I)
  have he : dterm χ I s =
      χ I * ((absNorm I:ℂ)^(-s)*Complex.log (absNorm I)*(-1)) := by
    rw [dterm,term,ite_eq_right hi,Complex.ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
    ring
  rw [he]
  unfold term
  simp only [ite_eq_right hi]
  exact hh

end G5.AstraHecke




end

end

-- AstraHeckeLift
section



/-! A circle-valued multiplicative character on the fractional ideal group,
restricted to integral ideals and set to zero on ideals meeting the modulus.
This is the extension by zero used in the angular prime-ideal sums. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal
open scoped Classical nonZeroDivisors

abbrev FractionalGroup (K : Type*) [Field K] [NumberField K] :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ

variable {K : Type*} [Field K] [NumberField K]

def away (M I : Ids K) := I ⊔ M = 1

theorem away_mul (M I J : Ids K) :
    away M (I*J) ↔ away M I ∧ away M J := by
  simp only [away,Ideal.one_eq_top]
  constructor
  · intro h
    exact ⟨top_unique (h ▸ sup_le_sup_right Ideal.mul_le_left M),
      top_unique (h ▸ sup_le_sup_right Ideal.mul_le_right M)⟩
  rintro ⟨hi,hj⟩
  exact (Ideal.mul_sup_eq_of_coprime_left hi).trans hj

def unitLift {I : Ids K} (h : I≠0) : FractionalGroup K :=
  FractionalIdeal.mk0 K ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩

theorem unitLift_mul {I J : Ids K} (hi : I≠0) (hj : J≠0) :
    unitLift (mul_ne_zero hi hj) = unitLift hi * unitLift hj := by
  apply Units.ext
  exact FractionalIdeal.coeIdeal_mul _ _

variable (M : Ids K) (Ψ : FractionalGroup K →* Circle)

def lifted (Ψ : FractionalGroup K →* Circle) (I : Ids K) : ℂ :=
  if h : I≠0 then (Ψ (unitLift h):ℂ) else 0

theorem lifted_zero : lifted Ψ 0 = 0 := by simp [lifted]

theorem lifted_one : lifted Ψ 1 = 1 := by
  have h : unitLift (K:=K) one_ne_zero = 1 := by
    apply Units.ext
    change ((1:Ids K):FractionalIdeal (𝓞 K)⁰ K) = 1
    simp
  rw [lifted,dite_eq_left one_ne_zero,h,map_one,Circle.coe_one]

theorem lifted_mul (I J : Ids K) : lifted Ψ (I*J) = lifted Ψ I * lifted Ψ J := by
  by_cases hi : I=0
  · rw [hi,zero_mul,lifted_zero,zero_mul]
  by_cases hj : J=0
  · rw [hj,mul_zero,lifted_zero,mul_zero]
  simp only [lifted,dite_eq_left (mul_ne_zero hi hj),dite_eq_left hi,dite_eq_left hj]
  rw [unitLift_mul hi hj,map_mul,Circle.coe_mul]

def twist : Ids K →* ℂ where
  toFun I := if away M I then lifted Ψ I else 0
  map_one' := by
    rw [ite_eq_left (show away M 1 by simp [away]),lifted_one]
  map_mul' I J := by
    by_cases hi : away M I <;> by_cases hj : away M J <;>
      simp [away_mul,hi,hj,lifted_mul]

theorem twist_apply (I : Ids K) :
    twist M Ψ I = if away M I then lifted Ψ I else 0 := rfl

theorem twist_bound : Bounded (twist M Ψ) := by
  intro I
  rw [twist_apply,lifted]
  split
  · split
    · rw [Circle.norm_coe]
    rw [norm_zero]; exact zero_le_one
  rw [norm_zero]; exact zero_le_one

theorem twist_sq : twist M (Ψ^2) = twist M Ψ ^ 2 := by
  ext I
  rw [MonoidHom.pow_apply,twist_apply,twist_apply,lifted,lifted]
  split
  · split
    · rw [MonoidHom.pow_apply,Circle.coe_pow]
    simp
  simp

end G5.AstraHecke





end

end

-- KaiLaplace
section


open scoped Classical NumberField
open AstraMean AstraMean.Lattice AstraBuchstab Finset DotsRaw DotsRectangle DotsDegreeOne Filter
noncomputable section
namespace DotsKai
open G5.RootCompleteSieve G5.RootSubsetMoment
open G5.AstraTransference G5.AstraCount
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

variable {Z n : ℕ}

open DotsFiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open G5.AstraCRT G5.AstraLattice G5.AstraMoments G5.AstraDensity
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

open MeasureTheory
variable {r₁ r₂ s₁ s₂ z₁ z₂ δ h : ℝ} {μ : Measure (ℝ × ℝ)}

variable {U : Finset (Ideal (𝓞 E) × 𝓞 E)}

variable {σ τ : E →+* ℂ}





variable {u₀ : (𝓞 E)ˣ} {W : Set RP}

open scoped ComplexConjugate

variable {L₀ : ℝ} {f : RP → ℂ}

variable {Λ : Type} {Ω' : Finset Λ} {p₀ : Λ → RP} {ω : Λ → ℂ} {A₀ : ℂ}
variable {g₀ : RP → ℂ} {θ : ℝ}

variable {Y : Set RP} {ξ₀ : Λ → ℝ} {τ₀ ε₀ : ℝ} {g₁ g₂ : RP → ℝ}

variable {P₀ : ℝ}

open scoped nonZeroDivisors

variable {F G : E →+* ℝ} {I : Ideal (𝓞 E)} {v₀ : Eˣ}

variable {χ : MulChar (Fibre E m) ℂ} {i : ℤ}


variable {Ψ : IFI E →* Circle}



variable {J : Ideal (𝓞 E)} {s₀ : ℂ} {x' : ℝ}



def heightP (z : IP E × ℕ) := (Ideal.absNorm z.1.val:ℝ)^(z.2+1)
def ampP (m : ℕ) (Ψ : IFI E →* Circle) (z : IP E × ℕ) := ppWeight m Ψ (z.1.val,z.2)

theorem heightP_ge (z : IP E × ℕ) : 2 ≤ heightP z :=
  (norm_prime z.1.property).trans (le_self_pow₀ (by linarith [norm_prime z.1.property]) (by omega))

theorem seriesTerm_eq (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (z : IP E × ℕ) :
    seriesTerm m Ψ s z = ampP m Ψ z * Complex.exp (-(Real.log (heightP z):ℂ)*s) := by
  rw [seriesTerm,ampP,ppWeight,wgt,fm]
  by_cases hp : primeTo m z.1.val
  · simp only [ite_eq_left hp,logN,mul_pow,←Complex.exp_nat_mul,heightP,Real.log_pow,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [show ((z.2+1:ℕ):ℂ)*(-↑(Real.log (Ideal.absNorm z.1.val))*s) =
      -(((z.2+1:ℕ):ℂ)*↑(Real.log (Ideal.absNorm z.1.val)))*s by ring]
    ring
  · simp [hp]

theorem ideal_laplace (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s₀.re) :
    HasSum (fun z => ampP m Ψ z * Complex.exp (-(Real.log (heightP z):ℂ)*s₀))
      (-logDeriv (HL m Ψ) s₀) :=
  (HL_powers m Ψ hs).congr_fun (fun z => (seriesTerm_eq m Ψ s₀ z).symm)

theorem ideal_cutoff (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) :
    (∑' z, if heightP z<Y then ampP m Ψ z else 0) = mangoldtSum m Ψ Y := by
  let f : IP E × ℕ → Ideal (𝓞 E) × ℕ := fun z => (z.1.val,z.2)
  have hf : Function.Injective f := fun x y h => Prod.ext
    (Subtype.ext (congrArg (fun z:Ideal (𝓞 E)×ℕ => z.1) h)) (congrArg (fun z:Ideal (𝓞 E)×ℕ => z.2) h)
  let b : Ideal (𝓞 E) × ℕ → ℂ := fun z => if z∈ppRange E Y then ppWeight m Ψ z else 0
  have hb : Function.support b ⊆ Set.range f := by
    rintro ⟨I,k⟩ h
    change (if (I,k)∈ppRange E Y then ppWeight m Ψ (I,k) else 0) ≠ 0 at h
    split at h
    · rename_i hh; exact ⟨(⟨I,((ppRange_iff I k Y).mp hh).1⟩,k),rfl⟩
    · exact (h rfl).elim
  have he : (∑' z,b z) = mangoldtSum m Ψ Y := by
    rw [tsum_eq_sum (s:=ppRange E Y) (fun z hz => by simp [b,hz])]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  rw [←he,←hf.tsum_eq hb]
  exact tsum_congr fun z => by
    apply ite_congr
    · simp [f,ppRange_iff,z.1.property,heightP]
    · intro; rfl
    · intro; rfl

theorem fm_eq_twist (m : ℕ) (Ψ : IFI E →* Circle) (I : Ideal (𝓞 E)) :
    fm m Ψ I = G5.AstraHecke.twist (modI E m) Ψ I := rfl

theorem HL_eq_Astra (m : ℕ) (Ψ : IFI E →* Circle) :
    HL m Ψ = G5.AstraHecke.L (G5.AstraHecke.twist (modI E m) Ψ) := by
  funext s
  apply tsum_congr
  intro I
  by_cases hi : I=0
  · rw [hi,wgt_zero,G5.AstraHecke.term_zero]
  have hn : (Ideal.absNorm I:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hi)
  rw [G5.AstraHecke.term,ite_eq_right hi,wgt,fm_eq_twist,Complex.cpow_def_of_ne_zero hn,
    logN,Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast,neg_mul,mul_neg]




end DotsKai
end

end

-- KaiSun
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ}

def Sun (σ τ : E →+* ℂ) (c I : Ideal (𝓞 E)) (α : 𝓞 E) : Prop :=
  gen α = c*I ∧ 0 < (points σ τ α).1 ∧ 0 < (points σ τ α).2

theorem Sun.mem (ha : Sun σ τ c I α) : α ∈ c :=
  (Ideal.span_singleton_le_iff_mem _).mp (ha.1.le.trans Ideal.mul_le_left)

theorem Sun_class {F G : E →+* ℝ}
    (he : ∀ a : 𝓞 E, points σ τ a = (F (incl E a),G (incl E a)))
    (hc : c ≠ 0) (hi : I ≠ 0) :
    (∃ α, Sun σ τ c I α) ↔ narrowClass F G I = (narrowClass F G c)⁻¹ := by
  have hr : narrowClass F G I = (narrowClass F G c)⁻¹ ↔
      narrowClass F G c * narrowClass F G I = 1 :=
    eq_comm.trans mul_eq_one_iff_inv_eq.symm
  rw [hr,←narrowClass_mul F G hc hi]
  constructor
  · rintro ⟨a,ha,hx,hy⟩
    rw [←ha]
    exact narrow_pos he hx hy
  · intro hh
    rw [narrowClass,dite_eq_left (mul_ne_zero hc hi),←map_one (narrowMk F G)] at hh
    obtain ⟨v,hv,hv'⟩ := QuotientGroup.eq_iff_div_mem.mp hh
    rw [div_one] at hv'
    obtain ⟨a,hg,ha⟩ := iLift_exists (mul_ne_zero hc hi) hv'.symm
    exact ⟨a,hg,by rw [he,ha];exact ⟨hv.1,hv.2⟩⟩

/-- One fixed narrow-class transversal, shared by all moduli, shifts and frequencies. -/
def SunCover (σ τ : E →+* ℂ) (T : Finset (Ideal (𝓞 E))) : Prop :=
  (∀ c ∈ T, c ≠ 0) ∧
    ∀ I : Ideal (𝓞 E), I≠0 → ∃! c, c ∈ T ∧ ∃ α, Sun σ τ c I α

theorem suncover_exists (hp : PlacePair σ τ) :
    ∃ T : Finset (Ideal (𝓞 E)), SunCover σ τ T := by
  obtain ⟨F,G,_,he⟩ := real_sites hp
  let _ : Fintype (NC F G) := Fintype.ofFinite _
  have hmap (x : NC F G) : ∃ I : Ideal (𝓞 E), I ≠ 0 ∧ narrowClass F G I = x := by
    obtain ⟨J,rfl⟩ := QuotientGroup.mk'_surjective (plusPrin F G) x
    obtain ⟨a,c,ha,hc,hJ⟩ := iLift_fraction J
    obtain ⟨b,hb,_,hab⟩ := coprime_class_inv he (show 0 < (1:ℕ) by decide) ha
    have hr : narrowClass F G a * narrowMk F G J = narrowClass F G c := by
      rw [narrowClass,dite_eq_left ha,narrowClass,dite_eq_left hc,←map_mul,hJ]
    refine ⟨c*b,mul_ne_zero hc hb,?_⟩
    rw [narrowClass_mul F G hc hb,←hr]
    exact (mul_right_comm (narrowClass F G a) (narrowMk F G J) (narrowClass F G b)).trans
      ((congrArg (fun z : NC F G => z * narrowMk F G J) hab).trans (one_mul (narrowMk F G J)))
  have hRay (x : NC F G) : ∃ I : Ideal (𝓞 E), I ≠ 0 ∧ (narrowClass F G I)⁻¹ = x := by
    obtain ⟨I,hI,hv₀⟩ := hmap x⁻¹
    exact ⟨I,hI,by rw [hv₀];exact inv_inv x⟩
  choose C hC hd using hRay
  refine ⟨univ.image C,?_,?_⟩
  · intro J hJ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hJ
    exact hC x
  · intro I hi
    refine ⟨C (narrowClass F G I),⟨mem_image_of_mem _ (mem_univ _),
      (Sun_class he (hC _) hi).mpr (hd _).symm⟩,?_⟩
    rintro J ⟨hm,ht⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact congrArg C (((Sun_class he (hC x) hi).mp ht).trans (hd x)).symm

def owner (c : Ideal (𝓞 E)) (α : 𝓞 E) : Ideal (𝓞 E) :=
  if h : ∃ I : Ideal (𝓞 E), gen α = c*I then h.choose else 0

theorem owner_spec (ha : α∈c) : gen α = c*owner c α := by
  have hd : ∃ I : Ideal (𝓞 E), gen α=c*I := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [owner,dite_eq_left hd]
  exact hd.choose_spec

theorem Sun.owner_eq (ha : Sun σ τ c I α) (hc : c≠0) : owner c α = I :=
  mul_left_cancel₀ hc ((owner_spec ha.mem).symm.trans ha.1)

theorem Sun.nonzero (ha : Sun σ τ c I α) : α≠0 ∧ I≠0 := by
  have hx := ha.2.1
  have hn : α ≠ 0 := by rintro rfl; simp [points] at hx
  refine ⟨hn,?_⟩
  intro hI
  apply hn
  apply Ideal.span_singleton_eq_bot.mp
  exact ha.1.trans (by rw [hI,mul_zero]; rfl)

theorem Sun.dvd_iff (ha : Sun σ τ c I α) (hc : c ≠ 0) (J : Ideal (𝓞 E)) :
    J ∣ I ↔ α ∈ J*c := by
  rw [←Ideal.span_singleton_le_iff_mem,show Ideal.span {α}=I*c by
    rw [mul_comm]; exact ha.1,←Ideal.dvd_iff_le,mul_dvd_mul_iff_right hc]

theorem Sun.admit (ha : Sun σ τ c I α) (hi : primeTo m I) : primitive c m α := by
  rw [primitive, ha.1,mul_comm c I,←Ideal.sup_mul, show I ⊔ modI E m = 1 from hi, one_mul]

theorem Sun.sameGate (ha : Sun σ τ c I α) (hb : Sun σ τ c J β) (hc : c ≠ 0)
    (hd : α-β ∈ modI E m*c) : primeTo m I ↔ primeTo m J := by
  constructor
  · intro hi
    have h := ha.admit hi
    rw [←admitted_iff h hc hb.1,←(h.congr hc ha.mem hb.mem).mpr hd,h.one hc]
    exact isUnit_one
  · intro hj
    have h := hb.admit hj
    rw [←admitted_iff h hc ha.1,(h.congr hc ha.mem hb.mem).mpr hd,h.one hc]
    exact isUnit_one

theorem sun_link (hp : PlacePair σ τ) (hm : 0 < m)
    (hc : c ≠ 0) (h : primitive c m α)
    (ha : Sun σ τ c I α) (hb : Sun σ τ c J β)
    (hI : primeTo m I) (hJ : primeTo m J) (hj : J≠0) :
    ∃ a b : 𝓞 E, admissibleElt σ τ m a ∧ admissibleElt σ τ m b ∧
      b*α = a*β ∧ gen b*I = gen a*J := by
  obtain ⟨_,_,_,he⟩ := real_sites hp
  obtain ⟨b,hb₀,hb'⟩ := hJ.positiveRep he hm hj
  have hh : b*α ∈ gen β := by
    rw [hb.1,mul_comm]
    exact Ideal.mul_mem_mul hb₀ ha.mem
  obtain ⟨a,heq⟩ := Ideal.mem_span_singleton.mp hh
  rw [mul_comm β] at heq
  have ha₁ := congrArg (points σ τ) heq
  rw [points_mul hp,points_mul hp,Prod.mk.injEq] at ha₁
  have ha₂ := congrArg (ratio c m α) heq
  rw [h.scale hc ha.mem,h.scale hc hb.mem] at ha₂
  have hu : IsUnit (redO E m a * ratio c m α β) :=
    ha₂ ▸ hb'.2.2.mul ((admitted_iff h hc ha.1).mpr hI)
  refine ⟨a,b,⟨pos_of_mul_pos_left (ha₁.1 ▸ mul_pos hb'.1 ha.2.1) hb.2.1.le,
    pos_of_mul_pos_left (ha₁.2 ▸ mul_pos hb'.2.1 ha.2.2) hb.2.2.le,
    isUnit_of_mul_isUnit_left hu⟩,hb',heq,?_⟩
  apply mul_right_cancel₀ hc
  rw [mul_assoc,mul_assoc,mul_comm I c,mul_comm J c,←ha.1,←hb.1]
  simp only [gen,Ideal.span_singleton_mul_span_singleton,heq]

theorem shift_phase (hp : PlacePair σ τ) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hc : c ≠ 0)
    (ha : Sun σ τ c I α) (hb : Sun σ τ c J β)
    (hd : α-β ∈ modI E m*c) :
    fm m Ψ I = fm m Ψ J * wave (r*(Real.log (points σ τ α).1-Real.log (points σ τ β).1)) := by
  have hg := ha.sameGate hb hc hd
  by_cases hi : primeTo m I
  · have h := ha.admit hi
    have hj := hg.mp hi
    obtain ⟨a,b,ha',hb',heq,he⟩ := sun_link hp hm hc h ha hb hi hj hb.nonzero.2
    have he₁ : redO E m b = redO E m a := by
      have h₁ := congrArg (ratio c m α) heq
      rwa [h.scale hc ha.mem,h.scale hc hb.mem,←(h.congr hc ha.mem hb.mem).mpr hd,
        h.one hc,mul_one,mul_one] at h₁
    have he₂ := congrArg (fun z => Real.log (points σ τ z).1) heq
    simp only [points_mul hp,Real.log_mul hb'.1.ne' ha.2.1.ne',
      Real.log_mul ha'.1.ne' hb.2.1.ne'] at he₂
    have h₁ : lifted Ψ (gen a) = lifted Ψ (gen b) *
        wave (r*(Real.log (points σ τ α).1-Real.log (points σ τ β).1)) := by
      rw [lifted,dite_eq_left ha'.gen_ne,lifted,dite_eq_left hb'.gen_ne,
        hΨ a ha',hΨ b hb',he₁,mul_assoc,←wave_add]
      rw [show r * Real.log (points σ τ a).1 = r * Real.log (points σ τ b).1 +
        r*(Real.log (points σ τ α).1-Real.log (points σ τ β).1) by linear_combination -r * he₂]
    rw [fm,ite_eq_left hi,fm,ite_eq_left hj]
    have hu : lifted Ψ (gen b) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [lifted_norm Ψ hb'.gen_ne];norm_num)
    apply mul_left_cancel₀ hu
    rw [←lifted_mul Ψ hb'.gen_ne ha.nonzero.2,he,lifted_mul Ψ ha'.gen_ne hb.nonzero.2,h₁]
    ring
  · rw [fm,ite_eq_right hi,fm,ite_eq_right (mt hg.mpr hi),zero_mul]




variable {P : ℝ} {u : (𝓞 E)ˣ} {x y x' y' : ℝ}

theorem points_trace (hp : PlacePair σ τ) (a : 𝓞 E) :
    (Algebra.trace ℤ (𝓞 E) a : ℝ) = (points σ τ a).1 + (points σ τ a).2 := by
  have hu : (univ : Finset (E →+* ℂ)) = {σ,τ} := by
    ext f
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact hp.2.1 _
  have he : ((Algebra.trace ℤ (𝓞 E) a:ℤ):ℂ) = σ (incl E a)+τ (incl E a) := by
    have hq := trace_eq_sum_embeddings (K:=ℚ) (E:=ℂ) (x:=(a:E))
    rw [eq_ratCast] at hq
    rw [← Rat.cast_intCast (α:=ℂ),Algebra.coe_trace_int,hq]
    rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ)
      (fun f => f (incl E a)) (fun φ => φ (a:E)) (fun _ => rfl)]
    rw [hu,Finset.sum_pair hp.1]
  simpa only [points,Complex.intCast_re,Complex.add_re] using congrArg Complex.re he

theorem points_injective (hp : PlacePair σ τ) : Function.Injective (points σ τ) := by
  intro a b h
  apply Subtype.ext
  apply σ.injective
  exact Complex.ext (congrArg Prod.fst h) ((hp.2.2 a).1.trans (hp.2.2 b).1.symm)

def sunD (P : ℝ) := (Real.exp P - Real.exp (-P))^2
def sx (σ τ : E →+* ℂ) (P : ℝ) (a : 𝓞 E) :=
  (Real.exp P * (points σ τ a).2 - Real.exp (-P) * (points σ τ a).1) /
    (Real.exp P - Real.exp (-P))
def sy (σ τ : E →+* ℂ) (P : ℝ) (a : 𝓞 E) :=
  ((points σ τ a).1 - (points σ τ a).2)/(Real.exp P - Real.exp (-P))
def XY (σ τ : E →+* ℂ) (P : ℝ) (a : 𝓞 E) (x y : ℝ) : Prop :=
  points σ τ a = (x+y*Real.exp P,x+y*Real.exp (-P))

theorem sunGap (hP : 0 < P) : 0 < Real.exp P - Real.exp (-P) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem sunD_pos (hP : 0 < P) : 0 < sunD P := pow_pos (sunGap hP) _

theorem sunUV (P : ℝ) : Real.exp P * Real.exp (-P) = 1 := by
  rw [←Real.exp_add,add_neg_cancel, Real.exp_zero]

theorem XY_all (σ τ : E →+* ℂ) (hP : 0 < P) (a : 𝓞 E) :
    XY σ τ P a (sx σ τ P a) (sy σ τ P a) := by
  have hg := (sunGap hP).ne'
  rw [XY]
  apply Prod.ext <;> simp only [sx,sy] <;> field_simp <;> ring

theorem XY.coords (h : XY σ τ P α x y) (hP : 0<P) :
    sx σ τ P α=x ∧ sy σ τ P α=y := by
  have hg := (sunGap hP).ne'
  simp only [sx,sy,show points σ τ α=_ from h]
  constructor <;> field_simp <;> ring

theorem XY.unique (h : XY σ τ P α x y) (h' : XY σ τ P β x y) (hp : PlacePair σ τ) :
    α=β := points_injective hp (h.trans h'.symm)

theorem XY.add (h : XY σ τ P α x y) (h' : XY σ τ P β x' y') :
    XY σ τ P (α+β) (x+x') (y+y') := by
  rw [XY] at *
  simp only [points,map_add,Complex.add_re,Prod.mk.injEq] at *
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

theorem XY.sub (h : XY σ τ P α x y) (h' : XY σ τ P β x' y') :
    XY σ τ P (α-β) (x-x') (y-y') := by
  rw [XY] at *
  simp only [points,map_sub,Complex.sub_re,Prod.mk.injEq] at *
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

theorem XY.smul_int (h : XY σ τ P α x y) (t : ℤ) :
    XY σ τ P ((t : 𝓞 E)*α) (t*x) (t*y) := by
  rw [XY] at *
  simp only [points,map_mul,map_intCast,Complex.mul_re,Complex.intCast_re,
    Complex.intCast_im,zero_mul,sub_zero,Prod.mk.injEq] at *
  exact ⟨by rw [h.1]; ring,by rw [h.2];ring⟩

theorem XY.smul_nat (h : XY σ τ P α x y) (n : ℕ) :
    XY σ τ P ((n : 𝓞 E)*α) (n*x) (n*y) := by
  simpa only [Int.cast_natCast] using h.smul_int n

theorem XY_unit (hu : Period σ τ u P) : XY σ τ P u 0 1 := by
  simp only [XY,points,hu.2.1,hu.2.2,Complex.ofReal_re,one_mul,zero_add]

theorem XY_nat (σ τ : E →+* ℂ) (P : ℝ) (n : ℕ) : XY σ τ P (n:𝓞 E) n 0 := by
  simp [XY,points]

theorem XY.unit_mul (h : XY σ τ P α x y) (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    XY σ τ P ((u:𝓞 E)*α) (-y) (x+(Real.exp P+Real.exp (-P))*y) := by
  rw [XY,points_mul hp,show points σ τ (u:𝓞 E) = _ from XY_unit hu,
    show points σ τ α=_ from h]
  apply Prod.ext <;> dsimp only <;> linear_combination -y * (sunUV P)

theorem XY.grid (h : XY σ τ P α x y) (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    (∃ n : ℤ, sunD P * x = n) ∧ (∃ n : ℤ, sunD P * y = n) := by
  let A := Algebra.trace ℤ (𝓞 E) (u:𝓞 E)
  let B := Algebra.trace ℤ (𝓞 E) α
  let C := Algebra.trace ℤ (𝓞 E) ((u:𝓞 E)*α)
  have ha : (A:ℝ) = Real.exp P + Real.exp (-P) := by
    unfold A
    rw [points_trace hp,show points σ τ (u:𝓞 E) = _ from XY_unit hu]
    simp
  have hb : (B:ℝ) = (x+y*Real.exp P)+(x+y*Real.exp (-P)) := by
    unfold B; rw [points_trace hp,show points σ τ α=_ from h]
  have hq : (C:ℝ) = Real.exp P*(x+y*Real.exp P)+Real.exp (-P)*(x+y*Real.exp (-P)) := by
    unfold C
    rw [points_trace hp,points_mul hp,show points σ τ (u:𝓞 E)=_ from XY_unit hu,
      show points σ τ α=_ from h]
    simp
  refine ⟨⟨(A^2-2)*B-A*C,?_⟩,⟨2*C-A*B,?_⟩⟩ <;> push_cast <;> rw [ha,hb,hq,sunD]
  · linear_combination -2*((x+y*Real.exp P)+(x+y*Real.exp (-P))) * (sunUV P)
  · ring



variable {P : ℝ} {u : (𝓞 E)ˣ} {x y : ℝ}

def rayIndex (σ τ : E →+* ℂ) (P : ℝ) (α : 𝓞 E) :=
  (Real.log (points σ τ α).1-Real.log (points σ τ α).2)/(2*P)

def Sector (σ τ : E →+* ℂ) (P : ℝ) (c I : Ideal (𝓞 E)) (α : 𝓞 E) : Prop :=
  Sun σ τ c I α ∧ rayIndex σ τ P α ∈ Set.Ico (0:ℝ) 1

theorem sector_iff (h : XY σ τ P α x y) (hP : 0 < P) (c I : Ideal (𝓞 E)) :
    Sector σ τ P c I α ↔ gen α = c * I ∧ 0 < x ∧ 0 ≤ y := by
  have hg := sunGap hP
  have h₁ := Real.exp_pos P
  have h₂ := Real.exp_pos (-P)
  rw [Sector,Sun,rayIndex,show points σ τ α=_ from h]
  dsimp only [Set.mem_Ico]
  have hl (ha : 0 < x+y*Real.exp P) (hb : 0 < x+y*Real.exp (-P)) :
      ((0 ≤ (Real.log (x+y*Real.exp P)-Real.log (x+y*Real.exp (-P)))/(2*P) ∧
        (Real.log (x+y*Real.exp P)-Real.log (x+y*Real.exp (-P)))/(2*P) < 1)
        ↔ 0 < x ∧ 0 ≤ y) := by
    have h₂p : 0 < 2*P := by linarith
    have hx : (Real.log (x+y*Real.exp P)-Real.log (x+y*Real.exp (-P)) < 2*P) ↔ 0 < x := by
      have hh : (Real.log (x+y*Real.exp P)-Real.log (x+y*Real.exp (-P)) < 2*P) ↔
          Real.log (x+y*Real.exp P)+Real.log (Real.exp (-P)) <
            Real.log (Real.exp P)+Real.log (x+y*Real.exp (-P)) := by
        rw [Real.log_exp,Real.log_exp]
        constructor <;> intro hl' <;> linarith
      rw [hh,←Real.log_mul h₁.ne' hb.ne',←Real.log_mul ha.ne' h₂.ne', Real.log_lt_log_iff (mul_pos ha h₂) (mul_pos h₁ hb)]
      rw [←sub_pos, show Real.exp P*(x+y*Real.exp (-P))-(x+y*Real.exp P)*Real.exp (-P)
        = x * (Real.exp P-Real.exp (-P)) by ring, mul_pos_iff_of_pos_right hg]
    have hy : 0 ≤ Real.log (x+y*Real.exp P)-Real.log (x+y*Real.exp (-P)) ↔ 0 ≤ y := by
      rw [sub_nonneg,Real.log_le_log_iff hb ha,←sub_nonneg,
        show x+y*Real.exp P-(x+y*Real.exp (-P))=y*(Real.exp P-Real.exp (-P)) by ring,
        mul_nonneg_iff_of_pos_right hg]
    rw [le_div_iff₀ h₂p,zero_mul,div_lt_iff₀ h₂p,one_mul,hx,hy,and_comm]
  constructor
  · rintro ⟨⟨he,ha,hb⟩,ht⟩
    exact ⟨he,(hl ha hb).mp ht⟩
  · rintro ⟨he,hx,hy⟩
    have ha : 0 < x+y*Real.exp P := by positivity
    have hb : 0 < x+y*Real.exp (-P) := by positivity
    exact ⟨⟨he,ha,hb⟩,(hl ha hb).mpr ⟨hx,hy⟩⟩

theorem Sun.by_unit (ha : Sun σ τ c I α) (hp : PlacePair σ τ)
    {v : (𝓞 E)ˣ} (h : posUnit σ τ v) : Sun σ τ c I ((v:𝓞 E)*α) := by
  rw [Sun,gen,Ideal.span_singleton_mul_left_unit v.isUnit,points_mul hp]
  exact ⟨ha.1,mul_pos h.1 ha.2.1,mul_pos h.2 ha.2.2⟩

theorem Sun.slide (ha : Sun σ τ c I α) (hu : Period σ τ u P) (n : ℤ) :
    Sun σ τ c I ((↑(u^n):𝓞 E)*α) ∧
    rayIndex σ τ P ((↑(u^n):𝓞 E)*α) = rayIndex σ τ P α + n := by
  have h : points σ τ ((↑(u^n):𝓞 E)*α) =
      (Real.exp (n*P)*(points σ τ α).1,Real.exp (-(n*P))*(points σ τ α).2) := by
    simpa [pts] using zaction hu 1 α n
  refine ⟨?_,?_⟩
  · rw [Sun,gen,Ideal.span_singleton_mul_left_unit (u^n).isUnit,h]
    exact ⟨ha.1,mul_pos (Real.exp_pos _) ha.2.1,mul_pos (Real.exp_pos _) ha.2.2⟩
  · simp only [rayIndex,h,Real.log_mul (Real.exp_pos _).ne' ha.2.1.ne',
      Real.log_mul (Real.exp_pos _).ne' ha.2.2.ne',Real.log_exp]
    have hP := hu.1.ne'
    field_simp
    ring

theorem Sun.slide_unique (ha : Sun σ τ c I α) (hu : Period σ τ u P) :
    ∃! n : ℤ, Sector σ τ P c I ((↑(u^n):𝓞 E)*α) := by
  have hh (n : ℤ) : Sector σ τ P c I ((↑(u^n):𝓞 E)*α) ↔
      rayIndex σ τ P α+n ∈ Set.Ico (0:ℝ) 1 := by
    rw [Sector,(ha.slide hu n).2,and_iff_right (ha.slide hu n).1]
  simp_rw [hh]
  exact angle_representative _

theorem Sun.associate (ha : Sun σ τ c I α) (hb : Sun σ τ c I β)
    (hp : PlacePair σ τ) : ∃ v : (𝓞 E)ˣ, posUnit σ τ v ∧ (v:𝓞 E)*α = β := by
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp (ha.1.trans hb.1.symm)
  rw [mul_comm] at hv
  refine ⟨v,?_,hv⟩
  have h := hb.2
  rw [←hv,points_mul hp] at h
  exact ⟨pos_of_mul_pos_left h.1 ha.2.1.le,pos_of_mul_pos_left h.2 ha.2.2.le⟩

theorem Sun.reps (ha : Sun σ τ c I α) (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    Nonempty (basisUnits σ τ P ≃ {a : 𝓞 E // Sector σ τ P c I a}) := by
  have hx (v : basisUnits σ τ P) : ∃ n : ℤ,
      Sector σ τ P c I ((↑(u^n):𝓞 E)*((v.val:𝓞 E)*α)) :=
    ((ha.by_unit hp v.property.1).slide_unique hu).exists
  choose n hn using hx
  let F (v : basisUnits σ τ P) : {a : 𝓞 E // Sector σ τ P c I a} := ⟨_,hn v⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · intro v w h
    have hh : ↑(u^(n v)*v.val)*α = (↑(u^(n w)*w.val):𝓞 E)*α := by
      rw [Units.val_mul,Units.val_mul,mul_assoc,mul_assoc]
      exact congrArg Subtype.val h
    have he : u^(n v)*v.val = u^(n w)*w.val :=
      Units.ext (mul_right_cancel₀ ha.nonzero.1 hh)
    have he' : u^(n v-n w)*v.val = w.val := by
      rw [zpow_sub,mul_comm _ ((u^(n w))⁻¹),mul_assoc,he,inv_mul_cancel_left]
    have hz : n v-n w=0 := (unit_unique hu v.property.1).unique
      (by rw [he'];exact w.property) (by simp)
    rw [hz,zpow_zero,one_mul] at he'
    exact Subtype.ext he'
  · intro b
    obtain ⟨v,hv,hb⟩ := ha.associate b.property.1 hp
    obtain ⟨j,hj⟩ := (unit_unique hu hv).exists
    let w : basisUnits σ τ P := ⟨_,hj⟩
    have ht : (F w).val = (↑(u^(n w+j)):𝓞 E)*b.val := by
      change (↑(u^n w):𝓞 E)*((↑(u^j*v):𝓞 E)*α) = _
      rw [←hb,zpow_add,Units.val_mul,Units.val_mul,mul_assoc,mul_assoc]
    have he : n w+j = 0 := (b.property.1.slide_unique hu).unique
      (by rw [←ht];exact (F w).property) (by simpa using b.property)
    rw [he,zpow_zero,Units.val_one,one_mul] at ht
    exact ⟨w,Subtype.ext ht⟩




variable {P : ℝ} {u : (𝓞 E)ˣ} {H : ℕ} {r₁ r₂ : ℝ}

def sunBase (m : ℕ) (c : Ideal (𝓞 E)) := m * Ideal.absNorm c

theorem sunBase_pos (hm : 0 < m) (hc : c ≠ 0) : 0 < (sunBase m c:ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos hm (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)))

theorem base_mem (m : ℕ) (c : Ideal (𝓞 E)) : (sunBase m c : 𝓞 E) ∈ modI E m*c := by
  rw [sunBase,Nat.cast_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) c.absNorm_mem

def SunCell (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E)) (H : ℕ) :=
  {z : 𝓞 E // z ∈ c ∧ sx σ τ P z ∈ Set.Ioc (0:ℝ) H ∧ sy σ τ P z ∈ Set.Ico (0:ℝ) H}

def αs (a : SunCell σ τ P c H) := sx σ τ P a.val / H
def βs (a : SunCell σ τ P c H) := sy σ τ P a.val / H

theorem SunCell.bounds (a : SunCell σ τ P c H) (hh : 0 < (H:ℝ)) :
    αs a ∈ Set.Ioc (0:ℝ) 1 ∧ βs a ∈ Set.Ico (0:ℝ) 1 :=
  ⟨⟨div_pos a.property.2.1.1 hh,div_le_one_of_le₀ a.property.2.1.2 hh.le⟩,
    ⟨div_nonneg a.property.2.2.1 hh.le,(div_lt_one hh).mpr a.property.2.2.2⟩⟩

theorem SunCell.sector (a : SunCell σ τ P c H) (hP : 0<P) :
    Sector σ τ P c (owner c a.val) a.val :=
  (sector_iff (XY_all σ τ hP a.val) hP _ _).mpr
    ⟨owner_spec a.property.1,a.property.2.1.1,a.property.2.2.1⟩

theorem floor_exact {x : ℝ} (hx : 0 ≤ x) (h : ∃ n : ℤ, x=n) : (⌊x⌋₊:ℝ) = x := by
  obtain ⟨n,rfl⟩ := h
  have hn : 0 ≤ n := by exact_mod_cast hx
  rw [←Int.toNat_of_nonneg hn,Int.cast_natCast,Nat.floor_natCast]

theorem SunCell.alpha_inv (a : SunCell σ τ P c H) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hh : 0 < (H:ℝ)) :
    (αs a)⁻¹ ≤ sunD P * H := by
  have hh' := a.property.2.1.1
  have hd := sunD_pos hu.1
  have hx := (XY_all σ τ hu.1 a.val).grid hp hu
  obtain ⟨n,hn⟩ := hx.1
  have hn' : (1:ℝ) ≤ (n:ℝ) := by
    have hp' : 0 < (n:ℝ) := hn ▸ mul_pos hd hh'
    have h' : 0 < n := by exact_mod_cast hp'
    exact_mod_cast (show 1≤n by omega)
  rw [inv_le_iff_one_le_mul₀' (a.bounds hh).1.1,αs,div_mul_eq_mul_div,div_eq_mul_inv]
  rw [show sx σ τ P a.val * (sunD P * (H:ℝ)) * (H:ℝ)⁻¹ = sunD P * sx σ τ P a.val by
    field_simp,hn]
  exact hn'

def sunGrid (P : ℝ) (H : ℕ) := ⌊sunD P * H⌋₊ + 1

theorem SunCell.grid_embed (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (c : Ideal (𝓞 E)) (H : ℕ) :
    Nonempty (SunCell σ τ P c H ↪ (Fin (sunGrid P H) × Fin (sunGrid P H))) := by
  have hd := sunD_pos hu.1
  let f (a : SunCell σ τ P c H) : Fin (sunGrid P H) × Fin (sunGrid P H) :=
    (⟨⌊sunD P * sx σ τ P a.val⌋₊,Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_mul_of_nonneg_left a.property.2.1.2 hd.le))⟩,
     ⟨⌊sunD P * sy σ τ P a.val⌋₊,Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_mul_of_nonneg_left a.property.2.2.2.le hd.le))⟩)
  have hf (a : SunCell σ τ P c H) :
      ((f a).1.val:ℝ) = sunD P * sx σ τ P a.val ∧
      ((f a).2.val:ℝ) = sunD P * sy σ τ P a.val :=
    ⟨floor_exact (mul_pos hd a.property.2.1.1).le ((XY_all σ τ hu.1 a.val).grid hp hu).1,
      floor_exact (mul_nonneg hd.le a.property.2.2.1) ((XY_all σ τ hu.1 a.val).grid hp hu).2⟩
  refine ⟨⟨f,?_⟩⟩
  intro a b hab
  have hx := hf a
  rw [hab] at hx
  have hx' := mul_left_cancel₀ hd.ne' (hx.1.symm.trans (hf b).1)
  have hy' := mul_left_cancel₀ hd.ne' (hx.2.symm.trans (hf b).2)
  apply Subtype.ext
  symm
  apply (XY_all σ τ hu.1 b.val).unique _ hp
  rw [←hx',←hy']
  exact XY_all _ _ hu.1 _

theorem SunCell.finite (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (c : Ideal (𝓞 E)) (H : ℕ) : Finite (SunCell σ τ P c H) :=
  Finite.of_injective _ (Classical.choice (SunCell.grid_embed hp hu c H)).injective

theorem SunCell.card (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (c : Ideal (𝓞 E)) (H : ℕ) :
    (Nat.card (SunCell σ τ P c H):ℝ) ≤ (sunD P * H + 1)^2 := by
  obtain ⟨j⟩ := SunCell.grid_embed hp hu c H
  have h := Nat.card_le_card_of_injective _ j.injective
  rw [Nat.card_prod,Nat.card_fin] at h
  have he : (sunGrid P H:ℝ) ≤ sunD P * H + 1 := by
    unfold sunGrid
    push_cast
    exact add_le_add (Nat.floor_le (mul_nonneg (sunD_pos hu.1).le (Nat.cast_nonneg H))) le_rfl
  calc
    _ ≤ (sunGrid P H : ℝ)^2 := by rw [sq]; exact_mod_cast h
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) he _





variable {P : ℝ} {u : (𝓞 E)ˣ} {H : ℕ}

def sunColor (σ : E →+* ℂ) (c : Ideal (𝓞 E)) (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ)
    (a : 𝓞 E) :=
  fm m Ψ (owner c a) * wave (-r*Real.log (σ (incl E a)).re)

theorem Sun.color (ha : Sun σ τ c I α) (hc : c ≠ 0) (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) :
    sunColor σ c m Ψ r α = fm m Ψ I * wave (-r*Real.log (points σ τ α).1) := by
  rw [sunColor,ha.owner_eq hc]
  rfl

theorem Sun.color_le (ha : Sun σ τ c I α) (hc : c ≠ 0) (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) :
    ‖sunColor σ c m Ψ r α‖ ≤ 1 := by
  rw [ha.color hc,norm_mul,wave_norm,mul_one,fm]
  split
  · exact (lifted_norm _ ha.nonzero.2).le
  · simp

theorem Sun.color_shift (ha : Sun σ τ c I α) (hb : Sun σ τ c J β)
    (hp : PlacePair σ τ) (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r)
    (hd : α-β ∈ modI E m*c) :
    sunColor σ c m Ψ r α = sunColor σ c m Ψ r β := by
  rw [ha.color hc,hb.color hc,shift_phase hp hm hΨ hc ha hb hd,mul_assoc,←wave_add]
  have hv : r*(Real.log (points σ τ α).1-Real.log (points σ τ β).1) + -r*Real.log (points σ τ α).1 = -r*Real.log (points σ τ β).1 := by ring
  rw [hv]

theorem posPeriod (hu : Period σ τ u P) : posUnit σ τ u := by
  rw [posUnit,show points σ τ (u:𝓞 E) = _ from XY_unit hu]
  simp only [one_mul,zero_add]
  exact ⟨Real.exp_pos _,Real.exp_pos _⟩

theorem Sun.color_unit (ha : Sun σ τ c I α) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hc : c ≠ 0) (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) :
    sunColor σ c m Ψ r ((u:𝓞 E)*α) = wave (-r*P) * sunColor σ c m Ψ r α := by
  rw [(ha.by_unit hp (posPeriod hu)).color hc,ha.color hc,points_mul hp,
    show points σ τ (u:𝓞 E) = _ from XY_unit hu]
  simp only [one_mul,zero_add]
  rw [Real.log_mul (Real.exp_pos P).ne' ha.2.1.ne',Real.log_exp,mul_add,wave_add,mul_left_comm]

theorem slide_unique_cell {x y H : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) H)
    (hy : y ∈ Set.Ioc (0:ℝ) H) (i j : ℤ) (he : x-y=(i-j:ℝ)*H) : x=y := by
  have hh := lt_of_lt_of_le hx.1 hx.2
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
    nlinarith [hx.1,hy.2,mul_le_mul_of_nonneg_right h' hh.le]
  · rw [h,sub_self,zero_mul] at he
    exact sub_eq_zero.mp he
  · have h' : (j:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
    nlinarith [hy.1,hx.2,mul_le_mul_of_nonneg_right h' hh.le]

theorem SunCell.turn_exists (a : SunCell σ τ P c H)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hh : 0 < (H:ℝ)) (hH : (H:𝓞 E)∈c) :
    ∃ b : SunCell σ τ P c H, ∃ i : ℤ,
      b.val = (u:𝓞 E)*a.val+H-i*(H*(u:𝓞 E)) ∧
      sx σ τ P b.val = H - sy σ τ P a.val ∧
      sy σ τ P b.val = sx σ τ P a.val + (Real.exp P+Real.exp (-P))*sy σ τ P a.val - (i:ℝ)*H := by
  let t := sx σ τ P a.val + (Real.exp P + Real.exp (-P))*sy σ τ P a.val
  let i := ⌊t/H⌋
  let z := (u:𝓞 E)*a.val+H-i*(H*(u:𝓞 E))
  have hz : z∈c := c.sub_mem (c.add_mem (Ideal.mul_mem_left c _ a.property.1) hH)
    (Ideal.mul_mem_left c _ (Ideal.mul_mem_right _ c hH))
  have hxy : XY σ τ P z (H-sy σ τ P a.val) (t-(i:ℝ)*H) := by
    have h := (((XY_all σ τ hu.1 a.val).unit_mul hp hu).add (XY_nat σ τ P H)).sub
      (((XY_unit hu).smul_nat H).smul_int i)
    simpa only [mul_zero,mul_one,sub_zero,add_zero,neg_add_eq_sub,z,t] using h
  obtain ⟨hx,hy⟩ := hxy.coords hu.1
  have hx' : sx σ τ P z ∈ Set.Ioc (0:ℝ) H := by
    rw [hx]
    exact ⟨sub_pos.mpr a.property.2.2.2,sub_le_self _ a.property.2.2.1⟩
  have hy' : sy σ τ P z ∈ Set.Ico (0:ℝ) H := by
    rw [hy]
    have hb : t < ((i:ℝ)+1)*H := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hh).mp (Int.floor_le _)),by linarith⟩
  exact ⟨⟨z,hz,hx',hy'⟩,i,rfl,hx,hy⟩

theorem SunCell.perm (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r) :
    ∃ e : Equiv.Perm (SunCell σ τ P c (sunBase m c)), ∀ a,
      αs (e a) = 1-βs a ∧
      sunColor σ c m Ψ r (e a).val = wave (-r*P) * sunColor σ c m Ψ r a.val := by
  let H := sunBase m c
  have hh : 0 < (H:ℝ) := sunBase_pos hm hc
  have hH : (H:𝓞 E)∈modI E m*c := base_mem m c
  let _ : Finite (SunCell σ τ P c H) := SunCell.finite hp hu c H
  choose f i hr hx hy using fun (a : SunCell σ τ P c H) =>
    a.turn_exists hp hu hh (Ideal.mul_le_right hH)
  have hf : Function.Injective f := by
    intro a b hab
    have he := hx a
    rw [hab,hx] at he
    have hey : sy σ τ P b.val = sy σ τ P a.val := by linarith
    have ht := hy a
    rw [hab,hy,←hey] at ht
    have hex := slide_unique_cell a.property.2.1 b.property.2.1 (i a) (i b)
      (by linarith)
    apply Subtype.ext
    apply (XY_all σ τ hu.1 a.val).unique _ hp
    rw [hex,←hey]
    exact XY_all _ _ hu.1 _
  refine ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),?_⟩
  intro a
  change αs (f a) = 1-βs a ∧ sunColor σ c m Ψ r (f a).val = _
  constructor
  · rw [αs,βs,hx,sub_div,div_self hh.ne']
  · have hd : (f a).val - (u:𝓞 E)*a.val ∈ modI E m*c := by
      rw [hr,show (u:𝓞 E)*a.val+H-i a*(H*(u:𝓞 E)) - (u:𝓞 E)*a.val =
        (H:𝓞 E)-i a*(H*(u:𝓞 E)) by ring]
      exact (modI E m*c).sub_mem hH (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hH))
    have ha := (a.sector hu.1).1
    exact (((f a).sector hu.1).1.color_shift (ha.by_unit hp (posPeriod hu)) hp hm hc hΨ hd).trans
      (ha.color_unit hp hu hc _ _ _)




variable {P : ℝ} {u : (𝓞 E)ˣ} {H : ℕ} {i j i' j' : ℕ}

/-- The whole half-open positive cone, before assigning its ideal. -/
def Solar (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E)) :=
  {z : 𝓞 E // Sector σ τ P c (owner c z) z}

def sunTile (u : (𝓞 E)ˣ) (a : SunCell σ τ P c H) (i j : ℕ) :=
  a.val + (H:𝓞 E)*((i:𝓞 E)+(j:𝓞 E)*(u:𝓞 E))

theorem tileXY (hu : Period σ τ u P) (a : SunCell σ τ P c H) (i j : ℕ) :
    XY σ τ P (sunTile u a i j) (sx σ τ P a.val + (H:ℝ)*i) (sy σ τ P a.val + (H:ℝ)*j) := by
  have h := (XY_all σ τ hu.1 a.val).add (((XY_nat σ τ P i).add
    ((XY_unit hu).smul_nat j)).smul_nat H)
  simpa only [mul_one,mul_zero,zero_add,add_zero,sunTile] using h

theorem tile_shift (u : (𝓞 E)ˣ) (a : SunCell σ τ P c (sunBase m c)) (i j : ℕ) :
    sunTile u a i j - a.val ∈ modI E m*c := by
  rw [sunTile,add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (base_mem m c)

def tiling (hu : Period σ τ u P) (m : ℕ) (c : Ideal (𝓞 E))
    (a : SunCell σ τ P c (sunBase m c)) (i j : ℕ) : Solar σ τ P c := by
  have hz : sunTile u a i j ∈ c := c.add_mem a.property.1
    (Ideal.mul_mem_right _ _ (Ideal.mul_le_right (base_mem m c)))
  exact ⟨sunTile u a i j,(sector_iff (tileXY hu a i j) hu.1 _ _).mpr
    ⟨owner_spec hz,add_pos_of_pos_of_nonneg a.property.2.1.1 (by positivity),
      add_nonneg a.property.2.2.1 (by positivity)⟩⟩

theorem tileX_unique {x y H : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) H)
    (hy : y ∈ Set.Ioc (0:ℝ) H) (he : x+H*i = y+H*i') : x=y ∧ i=i' := by
  have hh : 0 < H := hx.1.trans_le hx.2
  have he' : x = y := slide_unique_cell hx hy i' i (by push_cast; linarith)
  rw [he'] at he
  have h := mul_left_cancel₀ hh.ne' (add_left_cancel he)
  exact ⟨he',by exact_mod_cast h⟩

theorem tileY_unique {x y H : ℝ} (hx : x ∈ Set.Ico (0:ℝ) H)
    (hy : y ∈ Set.Ico (0:ℝ) H) (he : x+H*j = y+H*j') : x=y ∧ j=j' := by
  have hh : 0 < H := hx.1.trans_lt hx.2
  have he' : H-x = H-y := slide_unique_cell
    ⟨sub_pos.mpr hx.2,sub_le_self _ hx.1⟩ ⟨sub_pos.mpr hy.2,sub_le_self _ hy.1⟩ j j'
      (by push_cast; linarith)
  have hxy : x=y := by linarith
  rw [hxy] at he
  have h := mul_left_cancel₀ hh.ne' (add_left_cancel he)
  exact ⟨hxy,by exact_mod_cast h⟩

theorem decompX {x H : ℝ} (hh : 0 < H) (hx : 0 < x) :
    ∃ i : ℕ, x-H*i ∈ Set.Ioc (0:ℝ) H := by
  have hx' := div_pos hx hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx').ne'
  have h₁ := Nat.ceil_lt_add_one hx'.le
  have h₂ := Nat.le_ceil (x/H)
  rw [hi,Nat.cast_succ] at h₁ h₂
  refine ⟨i,?_,?_⟩
  · have h₃ : (i:ℝ)<x/H := by linarith
    rw [mul_comm]
    exact sub_pos.mpr ((lt_div_iff₀ hh).mp h₃)
  · linarith [(div_le_iff₀ hh).mp h₂]

theorem decompY {y H : ℝ} (hh : 0 < H) (hy : 0 ≤ y) :
    ∃ j : ℕ, y-H*j ∈ Set.Ico (0:ℝ) H := by
  refine ⟨⌊y/H⌋₊,?_,?_⟩
  · rw [mul_comm]
    exact sub_nonneg.mpr ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hy hh.le)))
  · linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (y/H))]

theorem tiling_bijective (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c≠0) :
    Function.Bijective (fun t : SunCell σ τ P c (sunBase m c) × (ℕ × ℕ) =>
      tiling hu m c t.1 t.2.1 t.2.2) := by
  constructor
  · rintro ⟨a,i,j⟩ ⟨b,i',j'⟩ he
    have ht : sunTile u a i j = sunTile u b i' j' := congrArg Subtype.val he
    have ha := tileXY hu a i j
    rw [ht] at ha
    have heq := ha.coords hu.1
    rw [((tileXY hu b i' j').coords hu.1).1,((tileXY hu b i' j').coords hu.1).2] at heq
    obtain ⟨hx,rfl⟩ := tileX_unique b.property.2.1 a.property.2.1 heq.1
    obtain ⟨hy,rfl⟩ := tileY_unique b.property.2.2 a.property.2.2 heq.2
    have hab : a=b := by
      apply Subtype.ext
      apply (XY_all σ τ hu.1 a.val).unique _ hp
      rw [←hx,←hy]
      exact XY_all _ _ hu.1 _
    rw [hab]
  · intro z
    let H := sunBase m c
    have hh := sunBase_pos hm hc
    obtain ⟨_,hx,hy⟩ := (sector_iff (XY_all σ τ hu.1 z.val) hu.1 _ _).mp z.property
    obtain ⟨i,hi⟩ := decompX hh hx
    obtain ⟨j,hj⟩ := decompY hh hy
    let v := (H:𝓞 E)*((i:𝓞 E)+(j:𝓞 E)*(u:𝓞 E))
    have hv : v ∈ c := Ideal.mul_mem_right _ _ (Ideal.mul_le_right (base_mem m c))
    have hxv : XY σ τ P v ((H:ℝ)*i) ((H:ℝ)*j) := by
      simpa only [mul_one,mul_zero,zero_add,add_zero,v] using
        (((XY_nat σ τ P i).add ((XY_unit hu).smul_nat j)).smul_nat H)
    obtain ⟨hx',hy'⟩ := ((XY_all σ τ hu.1 z.val).sub hxv).coords hu.1
    let a : SunCell σ τ P c (sunBase m c) := ⟨z.val-v,c.sub_mem z.property.1.mem hv,
      by rw [hx']; exact hi,by rw [hy']; exact hj⟩
    refine ⟨(a,i,j),Subtype.ext ?_⟩
    exact sub_add_cancel z.val v




variable {P : ℝ} {u : (𝓞 E)ˣ}

def solars (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) :=
  {I : Ideal (𝓞 E) | ∃ z, Sun σ τ c I z}

theorem solar_equiv (hp : PlacePair σ τ) (hu : Period σ τ u P) (hc : c≠0) :
    ∃ e : (solars σ τ c × basisUnits σ τ P) ≃ Solar σ τ P c, ∀ x, owner c (e x).val = x.1.val := by
  have he (I : solars σ τ c) : Nonempty (basisUnits σ τ P ≃
      {a : 𝓞 E // Sector σ τ P c I.val a}) := by
    obtain ⟨a,ha⟩ := I.property
    exact ha.reps hp hu
  let g (I : solars σ τ c) := Classical.choice (he I)
  let f : solars σ τ c × basisUnits σ τ P → Solar σ τ P c := fun x =>
    ⟨g x.1 x.2,by
      rw [((g x.1 x.2).property.1.owner_eq hc)]
      exact (g x.1 x.2).property⟩
  have hf (x : solars σ τ c × basisUnits σ τ P) : owner c (f x).val = x.1.val :=
    (g x.1 x.2).property.1.owner_eq hc
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · rintro ⟨I,v⟩ ⟨J,w⟩ hv
    have hij : I=J := by
      apply Subtype.ext
      exact (hf (I,v)).symm.trans ((congrArg (fun z => owner c z.val) hv).trans (hf (J,w)))
    subst J
    have hval := congrArg Subtype.val hv
    have h : v=w := (g I).injective (Subtype.ext hval)
    rw [h]
  · intro z
    let I : solars σ τ c := ⟨owner c z.val,z.val,z.property.1⟩
    let t : {a : 𝓞 E // Sector σ τ P c I.val a} := ⟨z.val,z.property⟩
    have hval := congrArg Subtype.val ((g I).apply_symm_apply t)
    exact ⟨(I,(g I).symm t),Subtype.ext hval⟩

def solarValue (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (a : Solar σ τ P c) :=
  wgt m Ψ (owner c a.val) s

theorem sum_solar (hp : PlacePair σ τ) (hu : Period σ τ u P) (hc : c≠0)
    (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s.re) :
    Summable (fun a : Solar σ τ P c => solarValue m Ψ s a) ∧
    (∑' a : Solar σ τ P c, solarValue m Ψ s a) =
      (multiplicity σ τ P:ℂ)*(∑' I, (solars σ τ c).indicator (fun J => wgt m Ψ J s) I) := by
  obtain ⟨e,he⟩ := solar_equiv hp hu hc
  have hi := (wgt_summable m Ψ hs).subtype (fun I => I∈solars σ τ c)
  let _ : Finite (basisUnits σ τ P) := (Nat.card_pos_iff.mp (multiplicity_pos hp hu.1)).2
  let _ : Fintype (basisUnits σ τ P) := Fintype.ofFinite _
  have h : Summable (fun x : solars σ τ c × basisUnits σ τ P => wgt m Ψ x.1.val s) := by
    simpa only [mul_one,Function.comp_apply] using
      (summable_mul_of_summable_norm (f:=fun I : solars σ τ c => wgt m Ψ I.val s)
        (g:=fun _ : basisUnits σ τ P => (1:ℂ)) hi.norm Summable.of_finite)
  constructor
  · apply e.summable_iff.mp
    simpa only [Function.comp_def,solarValue,he] using h
  · rw [←e.tsum_eq (fun a => solarValue m Ψ s a)]
    simp only [solarValue,he]
    rw [h.tsum_prod,←_root_.tsum_subtype,←tsum_mul_left]
    apply tsum_congr
    intro I
    change (∑' _b : basisUnits σ τ P, wgt m Ψ I.val s) = _
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      multiplicity,Nat.card_eq_fintype_card]

theorem sum_solar_all {T : Finset (Ideal (𝓞 E))} (hT : SunCover σ τ T)
    (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s.re) :
    (∑ c ∈ T, ∑' a : Solar σ τ P c, solarValue m Ψ s a) =
      (multiplicity σ τ P:ℂ)*HL m Ψ s := by
  let f := fun c I => (solars σ τ c).indicator (fun J => wgt m Ψ J s) I
  have hf (c) (_hc : c∈T) : Summable (f c) := (wgt_summable m Ψ hs).indicator _
  calc
    _ = ∑ c ∈ T, (multiplicity σ τ P:ℂ) * ∑' I, f c I :=
      Finset.sum_congr rfl (fun c hc => (sum_solar hp hu (hT.1 c hc) m Ψ hs).2)
    _ = _ := by
      rw [←Finset.mul_sum,←Summable.tsum_finsetSum hf,HL]
      apply congrArg ((multiplicity σ τ P:ℂ)*·)
      apply tsum_congr
      intro I
      by_cases hi : I=0
      · subst I
        simp only [f,Set.indicator,wgt_zero,ite_self,Finset.sum_const_zero]
      obtain ⟨c,⟨hc,h⟩,h'⟩ := hT.2 I hi
      rw [Finset.sum_eq_single_of_mem c hc]
      · exact Set.indicator_of_mem (show I ∈ solars σ τ c from h) _
      · intro a ha hne
        exact Set.indicator_of_notMem (show I ∉ solars σ τ a from fun hx => hne (h' a ⟨ha,hx⟩)) _

theorem triangle_tsum {f : ℕ×ℕ → ℂ} (hf : Summable f) :
    ∑' x : ℕ×ℕ, f x = ∑' n : ℕ, ∑ a ∈ range (n+1), f (a,n-a) := by
  rw [←HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf).tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  change (∑' p : ↥(HasAntidiagonal.antidiagonal n), f p.val) = _
  rw [tsum_fintype]
  refine (Finset.sum_finset_coe f (HasAntidiagonal.antidiagonal n)).trans ?_
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk f n





variable {P : ℝ} {u : (𝓞 E)ˣ} {H : ℕ}

/-- Positive real bases, complex exponents; no choice of complex branch. -/
def sunPow (x : ℝ) (z : ℂ) := Complex.exp ((Real.log x : ℂ)*z)

def sunArg (U a b : ℝ) (i j : ℕ) := ((i:ℝ)+a)+((j:ℝ)+b)*U

def sunTerm (U V a b r : ℝ) (s : ℂ) (i j : ℕ) : ℂ :=
  sunPow (sunArg U a b i j) ((r:ℂ)*Complex.I-s) *
  sunPow (sunArg V a b i j) (-s)

def sunInner (U V a b r : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ∑ i ∈ range (n+1), sunTerm U V a b r s i (n-i)

def sunScale (c : Ideal (𝓞 E)) (H : ℕ) (r : ℝ) (s : ℂ) :=
  sunPow H ((r:ℂ)*Complex.I-2*s) * sunPow (Ideal.absNorm c) s

theorem sunArg_pos {U a b : ℝ} (hu : 0 < U) (ha : 0<a) (hb : 0 ≤ b) (i j : ℕ) :
    0 < sunArg U a b i j := by unfold sunArg; positivity

theorem Sun.logN_eq (ha : Sun σ τ c I α) (hp : PlacePair σ τ) (hc : c≠0) :
    logN I = (Real.log (points σ τ α).1:ℂ)+(Real.log (points σ τ α).2:ℂ)-logN c := by
  have hn := points_norm hp α
  rw [abs_of_pos (mul_pos ha.2.1 ha.2.2),ha.1,map_mul,Nat.cast_mul] at hn
  have hc' : (Ideal.absNorm c:ℝ)≠0 := by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp hc
  have hi' : (Ideal.absNorm I:ℝ)≠0 := by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp ha.nonzero.2
  rw [←Complex.ofReal_add,←Real.log_mul ha.2.1.ne' ha.2.2.ne',hn,
    Real.log_mul hc' hi',Complex.ofReal_add,logN,logN]
  ring

theorem Sun.wgt_eq (ha : Sun σ τ c I α) (hp : PlacePair σ τ) (hc : c≠0)
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :
    wgt m Ψ I s =
      sunPow (Ideal.absNorm c) s * sunColor σ c m Ψ r α *
      (sunPow (points σ τ α).1 ((r:ℂ)*Complex.I-s) * sunPow (points σ τ α).2 (-s)) := by
  rw [ha.color hc,wgt,ha.logN_eq hp hc]
  unfold wave sunPow logN
  rw [mul_left_comm _ (fm m Ψ I),mul_assoc (fm m Ψ I),←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  apply congrArg ((fm m Ψ I)*·)
  apply congrArg Complex.exp
  push_cast
  ring

theorem tile_point (hu : Period σ τ u P) (a : SunCell σ τ P c H)
    (hh : 0 < (H:ℝ)) (i j : ℕ) :
    points σ τ (sunTile u a i j) =
      ((H:ℝ)*sunArg (Real.exp P) (αs a) (βs a) i j,
        (H:ℝ)*sunArg (Real.exp (-P)) (αs a) (βs a) i j) := by
  rw [show points σ τ (sunTile u a i j) = _ from tileXY hu a i j]
  simp only [Prod.mk.injEq,sunArg,αs,βs]
  constructor <;> field_simp <;> ring

theorem tiling_eval (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c≠0) (hΨ : HasRayType σ τ m Ψ χ r)
    (a : SunCell σ τ P c (sunBase m c)) (i j : ℕ) (s : ℂ) :
    solarValue m Ψ s (tiling hu m c a i j) =
      sunScale c (sunBase m c) r s * sunColor σ c m Ψ r a.val *
      sunTerm (Real.exp P) (Real.exp (-P)) (αs a) (βs a) r s i j := by
  have hh := sunBase_pos hm hc
  have hz : Sun σ τ c (owner c (sunTile u a i j)) (sunTile u a i j) :=
    (tiling hu m c a i j).property.1
  obtain ⟨ha,hb⟩ := a.bounds hh
  have hX := sunArg_pos (Real.exp_pos P) ha.1 hb.1 i j
  have hY := sunArg_pos (Real.exp_pos (-P)) ha.1 hb.1 i j
  change wgt m Ψ (owner c (sunTile u a i j)) s = _
  rw [hz.wgt_eq hp hc m Ψ r,hz.color_shift (a.sector hu.1).1 hp hm hc hΨ (tile_shift u a i j),
    tile_point hu a hh]
  unfold sunScale sunTerm sunPow
  simp only [Real.log_mul hh.ne' hX.ne',Real.log_mul hh.ne' hY.ne',Complex.ofReal_add]
  simp only [add_mul]
  rw [show ((r:ℂ)*Complex.I-2*s) = ((r:ℂ)*Complex.I-s) + (-s) by ring,
    mul_add (Real.log (sunBase m c):ℂ) ((r:ℂ)*Complex.I-s) (-s)]
  simp only [Complex.exp_add]
  ring

def sunChart (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E))
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  sunScale c (sunBase m c) r s *
    ∑' a : SunCell σ τ P c (sunBase m c),
      sunColor σ c m Ψ r a.val * sunInner (Real.exp P) (Real.exp (-P)) (αs a) (βs a) r s

theorem solar_chart (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c≠0) (hΨ : HasRayType σ τ m Ψ χ r) (hs : 1 < s.re) :
    (∑' a : Solar σ τ P c, solarValue m Ψ s a) = sunChart σ τ P c m Ψ r s := by
  let f := fun a : Solar σ τ P c => solarValue m Ψ s a
  let e := Equiv.ofBijective _ (tiling_bijective hp hu hm hc)
  have h : Summable (fun x => f (e x)) :=
    e.summable_iff.mpr (sum_solar hp hu hc m Ψ hs).1
  rw [←e.tsum_eq f,h.tsum_prod,sunChart,←tsum_mul_left]
  apply tsum_congr
  intro a
  rw [triangle_tsum (h.prod_factor a),sunInner,←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc]
  exact tiling_eval hp hu hm hc hΨ a i (n-i) s

theorem HL_shintani {T : Finset (Ideal (𝓞 E))} (hT : SunCover σ τ T)
    (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hΨ : HasRayType σ τ m Ψ χ r) (hs : 1 < s.re) :
    HL m Ψ s = (∑ c ∈ T, sunChart σ τ P c m Ψ r s)/(multiplicity σ τ P:ℂ) := by
  have hM : (multiplicity σ τ P:ℂ)≠0 := by exact_mod_cast (multiplicity_pos hp hu.1).ne'
  rw [eq_div_iff hM,mul_comm,←sum_solar_all hT hp hu m Ψ hs]
  exact Finset.sum_congr rfl (fun c hc => solar_chart hp hu hm (hT.1 _ hc) hΨ hs)



end DotsKai


end

end

-- AstraConeSmooth
section




/-! A complex trapezoidal estimate on a cell of the unit interval.
Pairing reflected points avoids choosing a vector-valued mean-value point. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set MeasureTheory intervalIntegral Complex
open scoped Interval

structure Smooth (f d : ℝ → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  first : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (d x) x
  bounded : ∀ x ∈ Icc (0:ℝ) 1, ‖d x‖ ≤ A
  variation : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖d x-d y‖ ≤ A*|x-y|

variable {f d : ℝ → ℂ} {A a b : ℝ}

theorem Smooth.continuous (h : Smooth f d A) :
    ContinuousOn f (Icc (0:ℝ) 1) :=
  fun x hx => (h.first x hx).continuousAt.continuousWithinAt

theorem Smooth.integrable (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab
    (h.continuous.mono (Set.Icc_subset_Icc ha hb))

theorem segment_bound (hab : a≤b) (h : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a b, ‖d x‖≤A) :
    ‖f b-f a‖≤A*(b-a) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (h x hx).hasDerivWithinAt)
    (fun x hx => hd x ⟨hx.1,hx.2.le⟩) b (Set.right_mem_Icc.mpr hab)

theorem Smooth.difference (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    ‖f b-f a‖ ≤ A*(b-a) :=
  segment_bound hab (fun x hx => h.first x (Set.Icc_subset_Icc ha hb hx))
    (fun x hx => h.bounded x (Set.Icc_subset_Icc ha hb hx))

theorem integral_error {z : ℂ} (hab : a≤b) (hf : IntervalIntegrable f volume a b)
    (hz : ∀ x ∈ Icc a b, ‖f x-z‖ ≤ A) :
    ‖(∫ x in a..b, f x) - ((b-a:ℝ):ℂ)*z‖ ≤ A*(b-a) := by
  have h : ∀ x ∈ Ι a b, ‖f x-z‖ ≤ A := by
    rw [Set.uIoc_of_le hab]
    exact fun x hx => hz x (Set.Ioc_subset_Icc_self hx)
  have h' := norm_integral_le_of_norm_le_const (f:=fun x => f x-z) h
  rw [integral_sub hf intervalIntegrable_const,intervalIntegral.integral_const,Complex.real_smul,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h'
  exact h'

theorem Smooth.endpoint (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    {c : ℝ} (hc : c ∈ Icc a b) :
    ‖(∫ x in a..b, f x) - ((b-a:ℝ):ℂ)*f c‖ ≤ A*(b-a)^2 := by
  rw [sq,←mul_assoc]
  refine integral_error hab (h.integrable ha hab hb) ?_
  intro x hx
  rcases le_total c x with hcx|hxc
  · exact (h.difference (ha.trans hc.1) hcx (hx.2.trans hb)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 hc.1) h.nonneg)
  rw [norm_sub_rev]
  exact (h.difference (ha.trans hx.1) hxc (hc.2.trans hb)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hc.2 hx.1) h.nonneg)

theorem Smooth.trapezoid (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    ‖((b-a:ℝ):ℂ)*((f a+f b)/2) - (∫ x in a..b, f x)‖ ≤ A*(b-a)^3 := by
  let g := fun x => f x + f (a+b-x)
  have hv : ∀ x ∈ Icc a b, a+b-x ∈ Icc a b := by
    rintro x ⟨hl,hu⟩
    constructor <;> linarith
  have hg : ∀ x ∈ Icc a b, HasDerivAt g (d x-d (a+b-x)) x := by
    intro x hx
    have h₁ := h.first x (Icc_subset_Icc ha hb hx)
    have h₂ := h.first _ (Icc_subset_Icc ha hb (hv x hx))
    have h₃ := h₂.scomp x ((hasDerivAt_id' x).const_sub (a+b))
    rw [neg_one_smul] at h₃
    exact h₁.add h₃
  have hv' : ∀ x ∈ Icc a b, ‖d x-d (a+b-x)‖ ≤ A*(b-a) := by
    intro x hx
    refine (h.variation x (Icc_subset_Icc ha hb hx) _
      (Icc_subset_Icc ha hb (hv x hx))).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have he : ∀ x ∈ Icc a b, ‖g x-(f a+f b)‖ ≤ A*(b-a)^2 := by
    intro x hx
    have ht := segment_bound (d:=fun x => d x-d (a+b-x)) hx.1
      (fun y hy => hg y (Icc_subset_Icc (le_refl a) hx.2 hy))
      (fun y hy => hv' y (Icc_subset_Icc (le_refl a) hx.2 hy))
    rw [show g a = f a+f b by simp [g] ] at ht
    rw [sq,←mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl a))
      (mul_nonneg h.nonneg (sub_nonneg.mpr hab)))
  have hf := h.integrable ha hab hb
  have hi : IntervalIntegrable (fun x => f (a+b-x)) volume a b := by
    simpa only [add_sub_cancel_right,add_sub_cancel_left] using (hf.comp_sub_left (a+b)).symm
  have hh := integral_error (f:=g) hab (hf.add hi) he
  unfold g at hh
  rw [intervalIntegral.integral_add hf hi,integral_comp_sub_left,add_sub_cancel_right,add_sub_cancel_left] at hh
  rw [norm_sub_rev, show (∫ x in a..b, f x) - ((b-a:ℝ):ℂ)*((f a+f b)/2) =
    ((∫ x in a..b, f x)+(∫ x in a..b, f x) - ((b-a:ℝ):ℂ)*(f a+f b))/2 by ring,
    norm_div,Complex.norm_ofNat]
  rw [show A*(b-a)^3 = A*(b-a)^2*(b-a) by ring]
  linarith [norm_nonneg ((∫ x in a..b, f x)+(∫ x in a..b, f x) -
    ((b-a:ℝ):ℂ)*(f a+f b))]

end G5.AstraCone



end

end

-- AstraConeJet
section


/-! Uniform zeroth, first and second derivative estimates on [0,1].
The phase-size parameter is charged only for actual derivatives. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set

structure Jet (f d e : ℝ → ℂ) (A L : ℝ) : Prop where
  amplitude : 0 ≤ A
  frequency : 1 ≤ L
  first : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (d x) x
  second : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt d (e x) x
  b₀ : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ A
  b₁ : ∀ x ∈ Icc (0:ℝ) 1, ‖d x‖ ≤ A*L
  b₂ : ∀ x ∈ Icc (0:ℝ) 1, ‖e x‖ ≤ A*L^2

variable {f d e g u v : ℝ → ℂ} {A L : ℝ}

theorem Jet.smooth (h : Jet f d e A L) : Smooth f d (A*L^2) := by
  have ha := h.amplitude
  have hl := h.frequency
  have hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      ‖d y-d x‖ ≤ A*L^2*(y-x) := by
    intro x hx y hy hxy
    exact segment_bound (d:=e) hxy (fun t ht => h.second t (Icc_subset_Icc hx.1 hy.2 ht))
      (fun t ht => h.b₂ t (Icc_subset_Icc hx.1 hy.2 ht))
  refine ⟨by positivity,h.first,?_,?_⟩
  · intro x hx
    exact (h.b₁ x hx).trans (mul_le_mul_of_nonneg_left (by nlinarith) ha)
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hd x hx y hy hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  exact hd y hy x hx hyx

theorem norm_times {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem Jet.prod (hf : Jet f d e A L) (hg : Jet g u v A L) :
    Jet (fun x => f x*g x)
      (fun x => d x*g x + f x*u x)
      (fun x => (e x*g x + d x*u x)+(d x*u x + f x*v x)) (A*A) (2*L) := by
  have ha := hf.amplitude
  have hl := hf.frequency
  refine ⟨mul_nonneg ha ha,by linarith,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hf.first x hx).mul (hg.first x hx)
  · intro x hx
    exact ((hf.second x hx).mul (hg.first x hx)).add
      ((hf.first x hx).mul (hg.second x hx))
  · intro x hx
    exact norm_times (hf.b₀ x hx) (hg.b₀ x hx)
  · intro x hx
    exact (norm_add_le_of_le (norm_times (hf.b₁ x hx) (hg.b₀ x hx))
      (norm_times (hf.b₀ x hx) (hg.b₁ x hx))).trans_eq (by ring)
  intro x hx
  have hm := norm_times (hf.b₁ x hx) (hg.b₁ x hx)
  exact (norm_add_le_of_le
    (norm_add_le_of_le (norm_times (hf.b₂ x hx) (hg.b₀ x hx)) hm)
    (norm_add_le_of_le hm (norm_times (hf.b₀ x hx) (hg.b₂ x hx)))).trans_eq (by ring)

end G5.AstraCone



end

end

-- AstraConePower
section



/-! Powers of the real affine coordinate on a positive cone. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex

def affine (U x : ℝ) : ℝ := x+(1-x)*U

def apow (U : ℝ) (z : ℂ) (x : ℝ) : ℂ := (affine U x:ℂ)^z

def factor (U : ℝ) (z : ℂ) : ℂ := ((1-U:ℝ):ℂ)*z

variable {U C x : ℝ} {z : ℂ}

theorem real_power_deriv (hx : 0<x) (z : ℂ) :
    HasDerivAt (fun x : ℝ => (x:ℂ)^z) (z*(x:ℂ)^(z-1)) x := by
  by_cases hz : z=0
  · simpa [hz] using (hasDerivAt_const x (1:ℂ))
  exact hasDerivAt_ofReal_cpow_const hx.ne' hz

theorem affine_deriv (U x : ℝ) : HasDerivAt (affine U) (1-U) x := by
  have hh := (hasDerivAt_id' x).add (((hasDerivAt_id' x).const_sub 1).mul_const U)
  rw [neg_one_mul,←sub_eq_add_neg] at hh
  exact hh

theorem apow_deriv (hx : 0<affine U x) (z : ℂ) :
    HasDerivAt (apow U z) (factor U z * apow U (z-1) x) x := by
  have hh := (real_power_deriv hx z).scomp x (affine_deriv U x)
  rw [Complex.real_smul,←mul_assoc] at hh
  exact hh

theorem affine_lower (hC : 1≤C) (hU : 1/C≤U) (hx : x ∈ Icc (0:ℝ) 1) :
    1/C ≤ affine U x := by
  have hc : 1/C≤1 := (div_le_iff₀ (by linarith : 0<C)).mpr (by linarith)
  unfold affine
  nlinarith only [mul_le_mul_of_nonneg_left hc hx.1,
    mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hx.2)]

theorem affine_pos (hU : 0<U) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < affine U x := by
  by_cases h : x=0
  · simpa [affine,h] using hU
  exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hx.1 (Ne.symm h))
    (mul_nonneg (sub_nonneg.mpr hx.2) hU.le)

theorem apow_bound (hC : 1≤C) (hU : 1/C≤U) (hx : x ∈ Icc (0:ℝ) 1)
    (hl : -4≤z.re) (hu : z.re≤0) : ‖apow U z x‖ ≤ C^4 := by
  have hc : 0<C := by linarith
  have ht := affine_lower hC hU hx
  have hp : 0<1/C := by positivity
  rw [apow,norm_cpow_eq_rpow_re_of_pos (hp.trans_le ht)]
  refine (Real.rpow_le_rpow_of_nonpos hp ht hu).trans ?_
  have hv : 1/C≤1 := (div_le_iff₀ hc).mpr (by linarith)
  refine (Real.rpow_le_rpow_of_exponent_ge hp hv hl).trans_eq ?_
  rw [Real.rpow_neg hp.le,show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp

theorem factor_bound (hC : 1≤C) (hU : 0<U) (hu : U≤C) {D : ℝ} (hz : ‖z‖≤D) :
    ‖factor U z‖ ≤ C*D := by
  refine norm_times ?_ hz
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end G5.AstraCone




end

end

-- AstraConeShift
section


/-! Translating one diagonal by α+β in [0,2]. The second estimate keeps
the linear translation term even when the endpoint corrections cancel. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex

variable {w : ℂ} {u v : ℝ}

theorem shift_power (hw : 0≤w.re) (hu : 0<u) (hv : v ∈ Icc u (u+2)) :
    ‖(v:ℂ)^(-w) - (u:ℂ)^(-w)‖ ≤ 2*‖w‖ * u^(-w.re-1) := by
  let D := fun x : ℝ => -w * (x:ℂ)^(-w-1)
  have hD : ∀ x ∈ Icc u v, ‖D x‖ ≤ ‖w‖ * u^(-w.re-1) := by
    intro x hx
    rw [show D x = -w * (x:ℂ)^(-w-1) from rfl,norm_mul,norm_neg,
      norm_cpow_eq_rpow_re_of_pos (hu.trans_le hx.1),sub_re,neg_re,one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu hx.1 (by linarith)) (norm_nonneg _)
  have hh := segment_bound (f:=fun x : ℝ => (x:ℂ)^(-w)) (d:=D)
    hv.1 (fun x hx => real_power_deriv (hu.trans_le hx.1) (-w)) hD
  refine hh.trans ?_
  calc
    _ ≤ ‖w‖ * u^(-w.re-1) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hv.2]) (by positivity)
    _ = _ := by ring

theorem shift_linear (hw : 0≤w.re) (hu : 0<u) (hv : v ∈ Icc u (u+2)) :
    ‖(v:ℂ)^(1-w) - (u:ℂ)^(1-w) - (1-w)*((v-u:ℝ):ℂ)*(u:ℂ)^(-w)‖ ≤
      4*‖1-w‖*‖w‖ * u^(-w.re-1) := by
  let c := (1-w)*(u:ℂ)^(-w)
  let F := fun x : ℝ => (x:ℂ)^(1-w)-c*(x:ℂ)
  let D := fun x : ℝ => (1-w)*((x:ℂ)^(-w)-(u:ℂ)^(-w))
  have hd : ∀ x ∈ Icc u v, HasDerivAt F (D x) x := by
    intro x hx
    have hp := hu.trans_le hx.1
    have ht := (real_power_deriv hp (1-w)).sub ((hasDerivAt_id' x).ofReal_comp.const_mul c)
    rw [show 1-w-1= -w by ring,ofReal_one,mul_one] at ht
    rw [show D x = (1-w)*(x:ℂ)^(-w)-c by unfold D c; ring]
    exact ht
  have hb : ∀ x ∈ Icc u v, ‖D x‖ ≤ ‖1-w‖*(2*‖w‖*u^(-w.re-1)) := by
    intro x hx
    exact norm_times (le_refl _) (shift_power hw hu ⟨hx.1,hx.2.trans hv.2⟩)
  have hh := segment_bound hv.1 hd hb
  rw [show (v:ℂ)^(1-w) - (u:ℂ)^(1-w) - (1-w)*((v-u:ℝ):ℂ)*(u:ℂ)^(-w) =
      F v-F u by unfold F c; rw [ofReal_sub]; ring]
  refine hh.trans ?_
  calc
    _ ≤ ‖1-w‖*(2*‖w‖*u^(-w.re-1)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hv.2]) (by positivity)
    _ = _ := by ring

end G5.AstraCone



end

end

-- AstraConeAngle
section


/-! The two angular coordinates of a real quadratic positive cone. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex

def dPower (U : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  factor U z * apow U (z-1) x

def ddPower (U : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  factor U z * dPower U (z-1) x

variable {U V C D r x : ℝ} {z s : ℂ}

theorem power_jet (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hl : -2≤z.re) (hv : z.re≤0) (hD : 1+‖z‖≤D) :
    Jet (apow U z) (dPower U z) (ddPower U z) (C^4) (C*D) := by
  have hc : 0<C := by linarith
  have hd : 1≤D := by linarith [norm_nonneg z]
  have hp : 0<U := lt_of_lt_of_le (by positivity : 0<1/C) hU
  have h₀ := factor_bound hC hp hu (show ‖z‖≤D by linarith)
  have h₁ := factor_bound hC hp hu (show ‖z-1‖≤D by
    have hh := norm_sub_le z 1
    rw [norm_one] at hh
    linarith)
  refine ⟨by positivity,one_le_mul_of_one_le_of_one_le hC hd,?_,?_,?_,?_,?_⟩
  · exact fun x hx => apow_deriv (affine_pos hp hx) z
  · exact fun x hx => (apow_deriv (affine_pos hp hx) (z-1)).const_mul (factor U z)
  · exact fun x hx => apow_bound hC hU hx (by linarith) hv
  · intro x hx
    have hg := apow_bound (z:=z-1) hC hU hx (by rw [sub_re,one_re]; linarith)
      (by rw [sub_re,one_re]; linarith)
    exact (norm_times h₀ hg).trans_eq (mul_comm _ _)
  intro x hx
  have hg := apow_bound (z:=z-1-1) hC hU hx (by simp only [sub_re,one_re]; linarith)
    (by simp only [sub_re,one_re]; linarith)
  exact (norm_times h₀ (norm_times h₁ hg)).trans_eq (by ring)

def angle (U V r : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  apow U (I*(r:ℂ)-s) x * apow V (-s) x

def amplitude (C : ℝ) : ℝ := C^4*C^4

def frequency (C r : ℝ) (s : ℂ) : ℝ := 2*(C*(1+|r|+‖s‖))

theorem angle_jet (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hV : 1/C≤V) (hv : V≤C) (r : ℝ) (hl : 0 ≤ s.re) (hs : s.re≤2) :
    ∃ d e, Jet (angle U V r s) d e (amplitude C) (frequency C r s) := by
  have hre : (I*(r:ℂ)-s).re = -s.re := by simp
  have hn : 1+‖I*(r:ℂ)-s‖≤1+|r|+‖s‖ := by
    have h := norm_sub_le (I*(r:ℂ)) s
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs] at h
    linarith
  have hn' : 1+‖-s‖≤1+|r|+‖s‖ := by rw [norm_neg]; linarith [abs_nonneg r]
  have hp := power_jet (z:=I*(r:ℂ)-s) hC hU hu (by rw [hre]; linarith) (by rw [hre]; linarith) hn
  have hq := power_jet (z:=-s) hC hV hv (by rw [neg_re]; linarith) (by rw [neg_re]; linarith) hn'
  exact ⟨_,_,hp.prod hq⟩

end G5.AstraCone



end

end

-- AstraConeEdges
section


/-! Edge pieces and full mesh cells, both normalized by the mesh size. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set MeasureTheory intervalIntegral Complex

variable {f d : ℝ → ℂ} {A a b N ξ : ℝ}

theorem Smooth.edge (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hN : 0<N) (he : N*(b-a)=ξ) (hu : ξ≤1)
    {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    ‖f p / 2 - (1/2-(ξ:ℂ))*f q - (N:ℂ)*(∫ x in a..b, f x)‖ ≤ 2*A/N := by
  have hA := h.nonneg
  have hd : ‖f p - f q‖ ≤ A*(b-a) := by
    rcases le_total q p with hqp|hpq
    · exact (h.difference (ha.trans hq.1) hqp (hp.2.trans hb)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub hp.2 hq.1) hA)
    rw [norm_sub_rev]
    exact (h.difference (ha.trans hp.1) hpq (hq.2.trans hb)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hq.2 hp.1) hA)
  have hn : b-a ≤ 1/N := (le_div_iff₀ hN).mpr (by rw [mul_comm,he]; exact hu)
  have hei : N*(A*(b-a)^2) ≤ A/N := by
    calc
      _ ≤ N*(A*(1/N)^2) := by
        have hh := sub_nonneg.mpr hab
        gcongr
      _ = _ := by field_simp
  have hed : ‖f p - f q‖ ≤ A/N :=
    hd.trans ((mul_le_mul_of_nonneg_left hn hA).trans_eq (by ring))
  have heq : f p / 2 - (1/2-(ξ:ℂ))*f q - (N:ℂ)*(∫ x in a..b, f x) =
      (f p-f q)/2 - (N:ℂ)*((∫ x in a..b, f x) - ((b-a:ℝ):ℂ)*f q) := by
    rw [←he,ofReal_mul]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  have hi := mul_le_mul_of_nonneg_left (h.endpoint ha hab hb hq) hN.le
  linarith [norm_nonneg (f p-f q),show 2*A/N = 2*(A/N) by ring]

theorem Smooth.cell (h : Smooth f d A) (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hN : 0<N) (he : b-a=1/N) :
    ‖(f a + f b)/2 - (N:ℂ)*(∫ x in a..b, f x)‖ ≤ A/N^2 := by
  have h' := mul_le_mul_of_nonneg_left (h.trapezoid ha hab hb) hN.le
  rw [show N * ‖((b-a:ℝ):ℂ)*((f a+f b)/2) - (∫ x in a..b, f x)‖ =
      ‖(N:ℂ)‖ * ‖((b-a:ℝ):ℂ)*((f a+f b)/2) - (∫ x in a..b, f x)‖ by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN],
    ←norm_mul,mul_sub,←mul_assoc,←ofReal_mul,he,
    show N*(1/N)=1 by field_simp,ofReal_one,one_mul] at h'
  exact h'.trans_eq (by field_simp)

end G5.AstraCone



end

end

-- AstraConeMesh
section


/-! Summing normalized cells without rounding away either fractional edge. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set MeasureTheory intervalIntegral Complex Finset

theorem pair_sum (v : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ range n, (v k + v (k+1))/2) =
      (∑ k ∈ range (n+1), v k) - v 0 / 2 - v n / 2 := by
  have hs := sum_range_sub v n
  rw [sum_sub_distrib] at hs
  rw [←sum_div,sum_add_distrib,sum_range_succ,eq_add_of_sub_eq hs]
  ring

variable {f d : ℝ → ℂ} {A N : ℝ} {n : ℕ}

theorem Smooth.middle (h : Smooth f d A) (u : ℕ → ℝ)
    (hu : ∀ k ≤ n, u k ∈ Icc (0:ℝ) 1)
    (hd : ∀ k < n, u (k+1)-u k = 1/N) (hN : 0<N) (hn : (n:ℝ)≤N) :
    ‖(∑ k ∈ range (n+1), f (u k)) - f (u 0)/2 - f (u n)/2 -
      (N:ℂ)*(∫ x in u 0..u n, f x)‖ ≤ A/N := by
  have hs : ∀ k < n, u k ≤ u (k+1) := by
    intro k hk
    apply sub_nonneg.mp
    rw [hd k hk]
    positivity
  have hi : ∀ k < n, IntervalIntegrable f volume (u k) (u (k+1)) :=
    fun k hk => h.integrable (hu k hk.le).1 (hs k hk) (hu (k+1) hk).2
  rw [←pair_sum (fun k => f (u k)) n,
    ←sum_integral_adjacent_intervals hi,mul_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range n, A/N^2 := by
      refine sum_le_sum ?_
      intro k hk
      have hkn := mem_range.mp hk
      exact h.cell (hu k hkn.le).1 (hs k hkn) (hu (k+1) hkn).2 hN (hd k hkn)
    _ = (n:ℝ)*(A/N^2) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ N*(A/N^2) := mul_le_mul_of_nonneg_right hn (div_nonneg h.nonneg (sq_nonneg _))
    _ = A/N := by field_simp

def edgeCorrection (f : ℝ → ℂ) (α β : ℝ) : ℂ :=
  (1/2 - (α:ℂ))*f 0 + (1/2 - (β:ℂ))*f 1

theorem Smooth.mesh (h : Smooth f d A) {α β : ℝ}
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1)
    (hN : 0<N) (he : N=(n:ℝ)+α+β) :
    ‖(∑ k ∈ range (n+1), f (((k:ℝ)+α)/N)) -
      ((N:ℂ)*(∫ x in (0:ℝ)..1, f x) + edgeCorrection f α β)‖ ≤ 5*A/N := by
  let u := fun k : ℕ => ((k:ℝ)+α)/N
  have hu : ∀ k ≤ n, u k ∈ Icc (0:ℝ) 1 := by
    intro k hk
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1) hN.le,?_⟩
    exact (div_le_iff₀ hN).mpr (by linarith [(Nat.cast_le.mpr hk : (k:ℝ)≤n),hb.1])
  have hd : ∀ k < n, u (k+1)-u k = 1/N := by
    intro k _
    unfold u
    push_cast
    ring
  have hu₀ := hu 0 (Nat.zero_le n)
  have huₙ := hu n (le_refl n)
  have h₀ₙ : u 0 ≤ u n := by
    unfold u
    exact div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr (Nat.zero_le n)) (le_refl α)) hN.le
  have h₀ : N*(u 0-0)=α := by unfold u; push_cast; field_simp; ring
  have hₙ : N*(1-u n)=β := by unfold u; field_simp; linarith
  have hl := h.edge (le_refl 0) hu₀.1 hu₀.2 hN h₀ ha.2
    (right_mem_Icc.mpr hu₀.1) (left_mem_Icc.mpr hu₀.1)
  have hr := h.edge huₙ.1 huₙ.2 (le_refl 1) hN hₙ hb.2
    (left_mem_Icc.mpr huₙ.2) (right_mem_Icc.mpr huₙ.2)
  have hm := h.middle u hu hd hN (by linarith [ha.1,hb.1])
  have hi := integral_add_adjacent_intervals
    (h.integrable (le_refl 0) hu₀.1 hu₀.2) (h.integrable hu₀.1 h₀ₙ huₙ.2)
  have hj := integral_add_adjacent_intervals
    (h.integrable (le_refl 0) huₙ.1 huₙ.2) (h.integrable huₙ.1 huₙ.2 (le_refl 1))
  rw [←hi] at hj
  rw [←hj,edgeCorrection]
  convert norm_add_le_of_le (norm_add_le_of_le hm hl) hr using 1
  · congr 1
    dsimp [u]
    ring
  ring

end G5.AstraCone




end

end

-- AstraConeBoundary
section



/-! Cancellation of the constant edge contribution over the finite residue
orbits. The shift of the diagonal length is kept separate. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Finset Complex

variable {R : Type*} [Fintype R]

theorem cancel_edges (e : R ≃ R) (α β : R → ℝ) (w : R → ℂ)
    (f : ℝ → ℂ) (ha : ∀ j, α (e j) = 1 - β j)
    (hw : ∀ j, w (e j) * f 0 = w j * f 1) :
    ∑ j, w j * edgeCorrection f (α j) (β j) = 0 := by
  let v : R → ℂ := fun j => w j * ((1/2 - (α j:ℂ))*f 0)
  have h : ∀ j, w j * edgeCorrection f (α j) (β j) = v j - v (e j) := by
    intro j
    unfold v edgeCorrection
    rw [ha j,ofReal_sub,ofReal_one]
    linear_combination ((1/2:ℂ)-(1 - (β j:ℂ))) * hw j
  simp_rw [h]
  rw [sum_sub_distrib,e.sum_comp v,sub_self]

end G5.AstraCone


end

end

-- AstraConeAngleMesh
section



/-! Trapezoidal expansion for the actual angular function and exact
edge cancellation for the permutation induced by a totally positive unit. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex Finset

def average (U V r : ℝ) (s : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, angle U V r s x

def phase (U r : ℝ) : ℂ := Complex.exp (I*(r:ℂ)*(Real.log U:ℂ))

variable {U V C N α β : ℝ} {s : ℂ} {n : ℕ}

theorem angle_zero (hU : 0<U) (hV : V=1/U) (r : ℝ) (s : ℂ) :
    angle U V r s 0 = phase U r := by
  have hv : 0<V := hV.symm ▸ (by positivity : (0:ℝ)<1/U)
  simp only [angle,apow,affine,sub_zero,one_mul,zero_add]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hU.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hv.ne'),
    ←ofReal_log hU.le,←ofReal_log hv.le,hV,one_div,Real.log_inv,ofReal_neg,
    ←Complex.exp_add,phase]
  congr 1
  ring

theorem angle_one (U V r : ℝ) (s : ℂ) : angle U V r s 1 = 1 := by
  simp [angle,apow,affine]

theorem average_bound (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hV : 1/C≤V) (hv : V≤C) (r : ℝ) (hl : 0 ≤ s.re) (hs : s.re≤2) :
    ‖average U V r s‖ ≤ amplitude C := by
  obtain ⟨d,e,h⟩ := angle_jet hC hU hu hV hv r hl hs
  unfold average
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=angle U V r s) (a:=0) (b:=1) (C:=amplitude C) (by
      rw [Set.uIoc_of_le zero_le_one]
      exact fun x hx => h.b₀ x (Ioc_subset_Icc_self hx))
  simpa using h'

theorem angle_mesh (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hV : 1/C≤V) (hv : V≤C) (r : ℝ) (hl : 0 ≤ s.re) (hs : s.re≤2)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1)
    (hN : 0<N) (he : N=(n:ℝ)+α+β) :
    ‖(∑ k ∈ range (n+1), angle U V r s (((k:ℝ)+α)/N)) -
      ((N:ℂ)*average U V r s + edgeCorrection (angle U V r s) α β)‖ ≤
        5*(amplitude C * frequency C r s^2)/N := by
  obtain ⟨d,e,h⟩ := angle_jet hC hU hu hV hv r hl hs
  exact h.smooth.mesh ha hb hN he

theorem angle_cancel {R : Type*} [Fintype R] (hU : 0<U) (hV : V=1/U) (r : ℝ)
    (e : R ≃ R) (α β : R → ℝ) (w : R → ℂ)
    (ha : ∀ j, α (e j) = 1 - β j)
    (hw : ∀ j, w (e j) = Complex.exp (-(I*(r:ℂ)*(Real.log U:ℂ)))*w j)
    (s : ℂ) :
    ∑ j, w j * edgeCorrection (angle U V r s) (α j) (β j) = 0 := by
  refine cancel_edges e α β w (angle U V r s) ha ?_
  intro j
  rw [hw j,angle_zero hU hV,angle_one,phase,Complex.exp_neg,
    mul_comm _ (w j),mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _)]

end G5.AstraCone






end

end

-- AstraConeDiagonal
section


/-! A diagonal in a translated positive real quadratic cone.
The powers here are the actual powers of the two real lattice coordinates. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex Finset

def exponent (r : ℝ) (s : ℂ) : ℂ := 2*s-I*(r:ℂ)

def coord (U α β : ℝ) (n k : ℕ) : ℝ :=
  ((k:ℝ)+α) + ((n:ℝ)-(k:ℝ)+β)*U

def point (U V r α β : ℝ) (s : ℂ) (n k : ℕ) : ℂ :=
  (coord U α β n k:ℂ)^(I*(r:ℂ)-s) * (coord V α β n k:ℂ)^(-s)

def diagonal (U V r α β : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), point U V r α β s n k

variable {U V N α β a b : ℝ} {n k : ℕ}

theorem exponent_re (r : ℝ) (s : ℂ) : (exponent r s).re = 2*s.re := by
  simp [exponent]

theorem cpow_product (ha : 0<a) (hb : 0<b) (z : ℂ) :
    ((a*b:ℝ):ℂ)^z = (a:ℂ)^z * (b:ℂ)^z := by
  have h := mul_pos ha hb
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'),
    ←ofReal_log h.le,←ofReal_log ha.le,←ofReal_log hb.le,Real.log_mul ha.ne' hb.ne',
    ofReal_add,add_mul,Complex.exp_add]

theorem coord_power (hU : 0<U) (ha : 0≤α) (hb : 0≤β) (hk : k≤n)
    (hN : 0<N) (he : N=(n:ℝ)+α+β) (z : ℂ) :
    (coord U α β n k:ℂ)^z = (N:ℂ)^z * apow U z (((k:ℝ)+α)/N) := by
  have hx : ((k:ℝ)+α)/N ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hN.le,(div_le_iff₀ hN).mpr ?_⟩
    linarith [(Nat.cast_le.mpr hk : (k:ℝ)≤n)]
  have ht : coord U α β n k = N * affine U (((k:ℝ)+α)/N) := by
    unfold coord affine
    have hn : N * (((k:ℝ)+α)/N) = (k:ℝ)+α := by rw [mul_comm,div_mul_cancel₀ _ hN.ne']
    rw [mul_add,←mul_assoc N (1-_),mul_sub,mul_one,hn]
    rw [he]
    ring
  rw [ht,cpow_product hN (affine_pos hU hx),apow]

theorem point_eq (hU : 0<U) (hV : 0<V) (ha : 0≤α) (hb : 0≤β) (hk : k≤n)
    (hN : 0<N) (he : N=(n:ℝ)+α+β) (r : ℝ) (s : ℂ) :
    point U V r α β s n k =
      (N:ℂ)^(-exponent r s) * angle U V r s (((k:ℝ)+α)/N) := by
  rw [point,coord_power hU ha hb hk hN he,coord_power hV ha hb hk hN he,
    show -exponent r s = (I*(r:ℂ)-s)+(-s) by unfold exponent; ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hN.ne'),angle]
  ring

theorem diagonal_eq (hU : 0<U) (hV : 0<V) (ha : 0≤α) (hb : 0≤β)
    (hN : 0<N) (he : N=(n:ℝ)+α+β) (r : ℝ) (s : ℂ) :
    diagonal U V r α β s n =
      (N:ℂ)^(-exponent r s) * ∑ k ∈ range (n+1), angle U V r s (((k:ℝ)+α)/N) := by
  rw [diagonal,mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  exact point_eq hU hV ha hb (Nat.le_of_lt_succ (mem_range.mp hk)) hN he r s

end G5.AstraCone





end

end

-- AstraConeTranslate
section



/-! A uniform remainder when replacing both translated powers by powers
of the unshifted positive integer. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex

def loss (L B D : ℝ) (w : ℂ) : ℝ :=
  L + 4*‖1-w‖*‖w‖*B + 2*‖w‖*D

variable {w a b g : ℂ} {u v B D L : ℝ}

theorem shrink (hw : 0≤w.re) (hu : 0<u) (huv : u≤v)
    (hL : 0≤L) (hg : ‖g‖ ≤ L/v) :
    ‖(v:ℂ)^(-w)*g‖ ≤ L * u^(-w.re-1) := by
  have hv := hu.trans_le huv
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hv,neg_re]
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0≤v^(-w.re))).trans ?_
  calc
    v^(-w.re)*(L/v) = L * v^(-w.re-1) := by
      rw [Real.rpow_sub hv,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu huv
      (by linarith)) hL

theorem translated (hw : 0≤w.re) (hu : 0<u) (hv : v ∈ Icc u (u+2))
    (ha : ‖a‖≤B) (hb : ‖b‖≤D) (hL : 0≤L)
    (hg : ‖g - ((v:ℂ)*a + b)‖ ≤ L/v) :
    ‖(v:ℂ)^(-w)*g -
      ((u:ℂ)^(1-w)*a + (u:ℂ)^(-w)*((1-w)*((v-u:ℝ):ℂ)*a + b))‖ ≤
      loss L B D w * u^(-w.re-1) := by
  have hv' := hu.trans_le hv.1
  have he : (v:ℂ)^(1-w) = (v:ℂ)*(v:ℂ)^(-w) := by
    rw [sub_eq_add_neg,cpow_add _ _ (ofReal_ne_zero.mpr hv'.ne'),cpow_one]
  have h₁ := shrink hw hu hv.1 hL hg
  have h₂ := norm_times (shift_linear hw hu hv) ha
  have h₃ := norm_times (shift_power hw hu hv) hb
  convert norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃ using 1
  · congr 1
    rw [he]
    ring
  unfold loss
  ring

end G5.AstraCone



end

end

-- AstraConeRemainder
section


/-! An absolutely summable remainder in Re s > 0 for a real quadratic
cone. Both the endpoint and translation terms are displayed. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraCone
open Set Complex

def linear (U V r α β : ℝ) (s : ℂ) : ℂ :=
  (1-exponent r s)*((α+β:ℝ):ℂ)*average U V r s +
    edgeCorrection (angle U V r s) α β

def remainder (U V r α β : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  diagonal U V r α β s n -
    ((n:ℂ)^(1-exponent r s)*average U V r s +
     (n:ℂ)^(-exponent r s)*linear U V r α β s)

def budget (C r : ℝ) (s : ℂ) : ℝ :=
  loss (5*(amplitude C*frequency C r s^2)) (amplitude C)
    (2*amplitude C) (exponent r s)

variable {U V C α β : ℝ} {s : ℂ} {n : ℕ}

theorem edge_scalar (ha : α ∈ Icc (0:ℝ) 1) : ‖1/2-(α:ℂ)‖ ≤ 1 := by
  rw [show 1/2-(α:ℂ) = ((1/2-α:ℝ):ℂ) by push_cast <;> ring,
    norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [ha.1,ha.2]

theorem edge_bound (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hV : 1/C≤V) (hv : V≤C) (r : ℝ) (hl : 0 ≤ s.re) (hs : s.re≤2)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) :
    ‖edgeCorrection (angle U V r s) α β‖ ≤ 2*amplitude C := by
  obtain ⟨d,e,h⟩ := angle_jet hC hU hu hV hv r hl hs
  exact (norm_add_le_of_le
    (norm_times (edge_scalar ha) (h.b₀ 0 (left_mem_Icc.mpr zero_le_one)))
    (norm_times (edge_scalar hb) (h.b₀ 1 (right_mem_Icc.mpr zero_le_one)))).trans_eq (by ring)

theorem remainder_bound (hC : 1≤C) (hU : 1/C≤U) (hu : U≤C)
    (hV : 1/C≤V) (hv : V≤C) (r : ℝ) (hl : 0 ≤ s.re) (hs : s.re≤2)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) (hn : 0<n) :
    ‖remainder U V r α β s n‖ ≤ budget C r s * (n:ℝ)^(-2*s.re-1) := by
  let N := (n:ℝ)+α+β
  have hc : 0<C := by linarith
  have hp : 0<1/C := by positivity
  have hx : 0<(n:ℝ) := by positivity
  have hy : N ∈ Icc (n:ℝ) (n+2) := by
    unfold N
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hN := hx.trans_le hy.1
  have hg := angle_mesh (n:=n) hC hU hu hV hv r hl hs ha hb hN rfl
  have hm := translated (w:=exponent r s) (by rw [exponent_re]; positivity) hx hy
    (average_bound hC hU hu hV hv r hl hs) (edge_bound hC hU hu hV hv r hl hs ha hb)
    (by unfold amplitude; positivity) hg
  rw [show N-(n:ℝ)=α+β by unfold N; ring,ofReal_natCast,exponent_re,
    ←neg_mul] at hm
  rw [remainder,diagonal_eq (hp.trans_le hU) (hp.trans_le hV) ha.1 hb.1 hN rfl]
  exact hm

end G5.AstraCone




end

end

-- KaiSunExtend
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

/-- Every place pair, not just a presentation by the special Pell polynomial,
has the period required by the finite chart. -/
theorem PlacePair.period (hp : PlacePair σ τ) : ∃ u : (𝓞 E)ˣ, ∃ P : ℝ, Period σ τ u P := by
  have he : NumberField.ComplexEmbedding.conjugate τ = τ := by
    apply RingHom.ext
    intro z
    change conj (τ z) = _
    have hr : (τ z).im=0 := embed_real (fun a => (hp.2.2 a).2) z
    exact Complex.ext rfl (by rw [Complex.conj_im,hr,neg_zero])
  have hne : NumberField.InfinitePlace.mk τ ≠ NumberField.InfinitePlace.mk σ := by
    intro h
    apply hp.1.symm
    exact (NumberField.InfinitePlace.mk_eq_iff.mp h).elim id (fun h' => he.symm.trans h')
  obtain ⟨v,hv⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit E
    (NumberField.InfinitePlace.mk σ)
  have hlog : Real.log ‖τ (incl E v)‖ < 0 := hv _ hne
  have hsq (φ : E →+* ℂ) (h : (φ (incl E v)).im=0) :
      φ (incl E (v^2 : (𝓞 E)ˣ)) = ((‖φ (incl E v)‖^2:ℝ):ℂ) := by
    have heq : ((φ (incl E v)).re:ℂ) = φ (incl E v) := by
      apply Complex.ext <;> simp [h]
    rw [Units.val_pow_eq_pow_val,map_pow,map_pow]
    conv_rhs => rw [←heq,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,heq]
  have hpos (φ : E →+* ℂ) : 0 < ‖φ (incl E v)‖ :=
    norm_pos_iff.mpr ((map_ne_zero φ).mpr (NumberField.Units.coe_ne_zero v))
  have ht : ‖τ (incl E v)‖ < 1 := by
    simpa only [Real.exp_zero,Real.exp_log (hpos τ)] using Real.exp_lt_exp.mpr hlog
  have hv' : posUnit σ τ (v^2) := by
    rw [posUnit,points,hsq σ (hp.2.2 v).1,hsq τ (hp.2.2 v).2]
    exact ⟨pow_pos (hpos σ) _,pow_pos (hpos τ) _⟩
  have hn := hv'.prod hp
  simp only [points,hsq σ (hp.2.2 v).1,hsq τ (hp.2.2 v).2,Complex.ofReal_re] at hn
  have hu : 1 < ‖σ (incl E v)‖^2 := by
    have h := mul_lt_mul_of_pos_left (show ‖τ (incl E v)‖^2 < 1 by nlinarith [hpos τ])
      (pow_pos (hpos σ) 2)
    rwa [hn,mul_one] at h
  refine ⟨v^2,Real.log (‖σ (incl E v)‖^2),Real.log_pos hu,?_,?_⟩
  · rw [Real.exp_log (zero_lt_one.trans hu),hsq σ (hp.2.2 v).1]
  · rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans hu),hsq τ (hp.2.2 v).2]
    apply congrArg Complex.ofReal
    apply mul_left_cancel₀ (zero_lt_one.trans hu).ne'
    rw [hn,mul_inv_cancel₀ (zero_lt_one.trans hu).ne']



open G5.AstraCone

theorem sunPow_eq {x : ℝ} (hx : 0 < x) (z : ℂ) : sunPow x z = (x:ℂ)^z := by
  rw [sunPow,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ←Complex.ofReal_log hx.le]

theorem sunInner_eq {U V a b : ℝ} (hh : 0 < U) (hv : 0 < V) (ha : 0 < a)
    (hb : 0 ≤ b) (r : ℝ) (s : ℂ) :
    sunInner U V a b r s = ∑' n, diagonal U V r a b s n := by
  apply tsum_congr
  intro n
  apply Finset.sum_congr rfl
  intro i hi
  have hl : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sunTerm,sunPow_eq (sunArg_pos hh ha hb _ _),sunPow_eq (sunArg_pos hv ha hb _ _)]
  simp only [sunArg,Nat.cast_sub hl,point,G5.AstraCone.coord,mul_comm (r:ℂ) Complex.I]

/-- The true coefficient of the first zeta term at 2s-ir=2. -/
def sunHead (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E))
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  sunScale c (sunBase m c) r s * (∑' a : SunCell σ τ P c (sunBase m c),
    sunColor σ c m Ψ r a.val) * average (Real.exp P) (Real.exp (-P)) r s

theorem sunAngle_edges (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r) (s : ℂ) :
    ∑' a : SunCell σ τ P c (sunBase m c),
      sunColor σ c m Ψ r a.val * edgeCorrection (angle (Real.exp P) (Real.exp (-P)) r s)
        (αs a) (βs a) = 0 := by
  let _ := SunCell.finite hp hu c (sunBase m c)
  let _ : Fintype (SunCell σ τ P c (sunBase m c)) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := SunCell.perm hp hu hm hc hΨ
  rw [tsum_fintype]
  apply angle_cancel (Real.exp_pos P) (by rw [Real.exp_neg,one_div]) r e αs βs
    (fun a => sunColor σ c m Ψ r a.val) (fun a => (he a).1) _ s
  intro a
  rw [Real.log_exp,(he a).2]
  have h : wave (-r*P) = Complex.exp (-(Complex.I*(r:ℂ)*(P:ℂ))) := by
    unfold wave
    apply congrArg Complex.exp
    push_cast
    ring
  rw [h]

def poleAt (r : ℝ) : ℂ := 1 + Complex.I * (r:ℂ) / 2

theorem apow_step {x U : ℝ} (hx : 0 < affine U x) (z : ℂ) :
    apow U z x = (affine U x:ℂ) * apow U (z-1) x := by
  conv_lhs => rw [show z = 1+(z-1) by ring]
  rw [apow,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.cpow_one]
  rfl

/-- Primitive for the integral at its possible pole. No division by the frequency. -/
theorem sunPhase_derivative {U V x : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    let z := Complex.I * (r:ℂ) / 2
    HasDerivAt (apow U z * apow V (-z))
      (((V:ℂ)-U)*z * angle U V r (poleAt r) x) x := by
  dsimp only
  let z := Complex.I * (r:ℂ) / 2
  have hu := affine_pos hU hx
  have hv := affine_pos hV hx
  have hz : Complex.I * (r:ℂ) - poleAt r = z-1 := by unfold poleAt z; ring
  have hz' : -poleAt r = -z-1 := by unfold poleAt z; ring
  have hh := (apow_deriv hu z).mul (apow_deriv hv (-z))
  rw [apow_step hu z,apow_step hv (-z)] at hh
  rw [angle,hz,hz']
  convert hh using 1
  unfold G5.AstraCone.factor affine
  push_cast
  ring

theorem sunPhase_identity (P r : ℝ) :
    (((Real.exp (-P):ℝ):ℂ) - Real.exp P) * (Complex.I * (r:ℂ) / 2) *
      average (Real.exp P) (Real.exp (-P)) r (poleAt r) = 1 - wave (r*P) := by
  let U := Real.exp P
  let V := Real.exp (-P)
  let z := Complex.I * (r:ℂ) / 2
  let D := ((V:ℂ)-U) * z
  let f := angle U V r (poleAt r)
  have hu : 0 < U := Real.exp_pos _
  have hv : 0 < V := Real.exp_pos _
  have ht : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((apow_deriv (affine_pos hu hx) (Complex.I * (r:ℂ) - poleAt r)).continuousAt.mul
      (apow_deriv (affine_pos hv hx) (-poleAt r)).continuousAt).continuousWithinAt
  have h₁ : (∫ x in (0:ℝ)..1, D*f x) = (apow U z * apow V (-z)) 1 -
      (apow U z * apow V (-z)) 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact sunPhase_derivative hu hv hx r
    · exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul ht)
  rw [intervalIntegral.integral_const_mul] at h₁
  refine h₁.trans ?_
  simp only [Pi.mul_apply,apow,affine,sub_self,zero_mul,add_zero,Complex.ofReal_one,
    Complex.one_cpow,sub_zero,one_mul,zero_add,U,V,←sunPow_eq (Real.exp_pos P),
    ←sunPow_eq (Real.exp_pos (-P)),sunPow,Real.log_exp,←Complex.exp_add]
  rw [wave]
  apply congrArg (fun z : ℂ => 1-z)
  apply congrArg Complex.exp
  unfold z
  push_cast
  ring

theorem sun_nonzero_head (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r) (hr : r ≠ 0) :
    sunHead σ τ P c m Ψ r (poleAt r) = 0 := by
  let _ := SunCell.finite hp hu c (sunBase m c)
  let _ : Fintype (SunCell σ τ P c (sunBase m c)) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := SunCell.perm hp hu hm hc hΨ
  let C : SunCell σ τ P c (sunBase m c) → ℂ := fun a => sunColor σ c m Ψ r a.val
  have h : (∑' a, C a) = wave (-r*P) * (∑' a, C a) := by
    rw [tsum_fintype,Finset.mul_sum]
    exact (Equiv.sum_comp e C).symm.trans (Finset.sum_congr rfl (fun a _ => (he a).2))
  have ht : (1 - wave (r*P)) * (∑' a, C a) = 0 := by
    rw [sub_mul,one_mul]
    apply sub_eq_zero.mpr
    conv_rhs => rhs; rw [h]
    rw [←mul_assoc,←wave_add,neg_mul,add_neg_cancel,wave_zero,one_mul]
  have d : ((Real.exp (-P):ℝ):ℂ) - Real.exp P ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (sub_pos.mp (sunGap hu.1)).ne)
  have hz : Complex.I * (r:ℂ) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)) (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero d hz)
  rw [mul_zero]
  rw [←sunPhase_identity] at ht
  unfold sunHead
  change _ * (_ * (∑' a, C a) * _) = _
  linear_combination sunScale c (sunBase m c) r (poleAt r) * ht






/-- A full-period sum: translation by every target value is implemented upstairs.
The sets need not have a chosen group law upstairs. -/
theorem sun_uniform {A B : Type*} [Finite A] [AddCommGroup B] [Finite B]
    (v : A → B) (hv : ∀ b : B, ∃ e : Equiv.Perm A, ∀ a, v (e a) = v a + b)
    (w : B → ℂ) :
    (Nat.card B:ℂ) * (∑' a, w (v a)) = (Nat.card A:ℂ) * (∑' b, w b) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  simp only [tsum_fintype,Nat.card_eq_fintype_card]
  calc
    _ = ∑ _b : B, ∑ a : A, w (v a) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ b : B, ∑ a : A, w (v a + b) := by
      apply Finset.sum_congr rfl
      intro b _
      obtain ⟨e,he⟩ := hv b
      rw [←Equiv.sum_comp e (fun a => w (v a))]
      exact Finset.sum_congr rfl fun a _ => congrArg w (he a)
    _ = ∑ _a : A, ∑ b : B, w b := by
      rw [sum_comm]
      exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft (v a)) w
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem sun_uniform_card {A B : Type*} [Finite A] [AddCommGroup B] [Finite B]
    (v : A → B) (hv : ∀ b : B, ∃ e : Equiv.Perm A, ∀ a, v (e a) = v a + b) :
    Nat.card B * Nat.card {a : A // v a = 0} = Nat.card A := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have h := sun_uniform v hv (fun x => if x=0 then 1 else 0)
  rw [tsum_fintype,tsum_fintype,Finset.sum_boole,←Fintype.card_subtype] at h
  have hz : (∑ b : B, if b=0 then (1:ℂ) else 0) = 1 := by simp
  rw [hz,mul_one,←Nat.card_eq_fintype_card] at h
  exact_mod_cast h

theorem sun_move_X (x H : ℝ) (hh : 0 < H) :
    ∃ i : ℤ, x-H*i ∈ Set.Ioc (0:ℝ) H := by
  refine ⟨⌈x/H⌉-1,?_⟩
  rw [Int.cast_sub,Int.cast_one]
  have h : (⌈x/H⌉:ℝ)-1 < x/H := by linarith [Int.ceil_lt_add_one (x/H)]
  constructor
  · linarith [(lt_div_iff₀ hh).mp h]
  · linarith [(div_le_iff₀ hh).mp (Int.le_ceil (x/H))]

theorem sun_move_Y (y H : ℝ) (hh : 0 < H) :
    ∃ j : ℤ, y-H*j ∈ Set.Ico (0:ℝ) H := by
  refine ⟨⌊y/H⌋,?_,?_⟩
  · linarith [(le_div_iff₀ hh).mp (Int.floor_le (y/H))]
  · linarith [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y/H))]

theorem SunCell.translate (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hh : 0 < (H:ℝ)) (hc : (H:𝓞 E)∈c) {z : 𝓞 E} (hz : z∈c) :
    ∃ e : Equiv.Perm (SunCell σ τ P c H), ∀ a,
      (e a).val - (a.val+z) ∈ modI E H := by
  let _ : Finite (SunCell σ τ P c H) := SunCell.finite hp hu c H
  have hat (a : SunCell σ τ P c H) :
      ∃ b : SunCell σ τ P c H, ∃ i j : ℤ,
        b.val - (a.val+z) ∈ modI E H ∧
        sx σ τ P b.val = sx σ τ P a.val + sx σ τ P z - H*(i:ℝ) ∧
        sy σ τ P b.val = sy σ τ P a.val + sy σ τ P z - H*(j:ℝ) := by
    obtain ⟨i,hi⟩ := sun_move_X (sx σ τ P a.val+sx σ τ P z) H hh
    obtain ⟨j,hj⟩ := sun_move_Y (sy σ τ P a.val+sy σ τ P z) H hh
    let t := (H:𝓞 E)*((i:𝓞 E)+j*(u:𝓞 E))
    have ht : t ∈ modI E H :=
      Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (H:𝓞 E))
    have ht' : t ∈ c := Ideal.mul_mem_right _ _ hc
    have hxy : XY σ τ P t ((H:ℝ)*i) ((H:ℝ)*j) := by
      simpa only [Nat.cast_one,mul_one,mul_zero,zero_add,add_zero,t] using
        ((((XY_nat σ τ P 1).smul_int i).add ((XY_unit hu).smul_int j)).smul_nat H)
    obtain ⟨hx,hy⟩ := (((XY_all σ τ hu.1 a.val).add (XY_all σ τ hu.1 z)).sub hxy).coords hu.1
    refine ⟨⟨a.val+z-t,c.sub_mem (c.add_mem a.property.1 hz) ht',
      by rw [hx]; exact hi,by rw [hy]; exact hj⟩,i,j,?_,hx,hy⟩
    change a.val+z-t-(a.val+z) ∈ modI E H
    rw [sub_right_comm,sub_self,zero_sub]
    exact (modI E H).neg_mem ht
  choose f i j hf hx hy using hat
  have hi : Function.Injective f := by
    intro a b hab
    have h₁ := hx a
    have h₂ := hy a
    rw [hab,hx] at h₁
    rw [hab,hy] at h₂
    have he := slide_unique_cell a.property.2.1 b.property.2.1 (i a) (i b) (by linarith)
    have he' : (H:ℝ) - sy σ τ P a.val = (H:ℝ) - sy σ τ P b.val :=
      slide_unique_cell ⟨sub_pos.mpr a.property.2.2.2,sub_le_self _ a.property.2.2.1⟩
        ⟨sub_pos.mpr b.property.2.2.2,sub_le_self _ b.property.2.2.1⟩ (j b) (j a) (by linarith)
    apply Subtype.ext
    apply (XY_all σ τ hu.1 a.val).unique _ hp
    have hey : sy σ τ P a.val = sy σ τ P b.val := by linarith
    rw [he,hey]
    exact XY_all _ _ hu.1 _
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩

theorem SunCell.index (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hh : 0 < (H:ℝ)) (hc : c ≠ 0) (hH : (H:𝓞 E)∈c) :
    Ideal.absNorm c * Nat.card (SunCell σ τ P c H) =
      Nat.card (SunCell σ τ P 1 H) := by
  let R := SunCell σ τ P (1:Ideal (𝓞 E)) H
  let _ : Finite R := SunCell.finite hp hu 1 H
  let _ : Finite (𝓞 E ⧸ c) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (𝓞 E ⧸ c) by
      rw [←Ideal.absNorm_eq_natCard]
      exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc))).2
  let v : R → 𝓞 E ⧸ c := fun a => Ideal.Quotient.mk c a.val
  have hv (b : 𝓞 E ⧸ c) : ∃ e : Equiv.Perm R, ∀ a, v (e a) = v a + b := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨e,he⟩ := SunCell.translate hp hu hh (show (H:𝓞 E) ∈ (1:Ideal (𝓞 E)) by simp)
      (show z ∈ (1:Ideal (𝓞 E)) by simp)
    refine ⟨e,?_⟩
    intro a
    unfold v
    rw [←map_add,Ideal.Quotient.eq]
    exact ((Ideal.span_singleton_le_iff_mem c).mpr hH) (he a)
  let e : {a : R // v a = 0} ≃ SunCell σ τ P c H :=
    { toFun := fun a => ⟨a.val.val,Ideal.Quotient.eq_zero_iff_mem.mp a.property,a.val.property.2⟩
      invFun := fun a => ⟨⟨a.val,by simp,a.property.2⟩,Ideal.Quotient.eq_zero_iff_mem.mpr a.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := sun_uniform_card v hv
  rw [Nat.card_congr e,←Ideal.absNorm_eq_natCard] at h
  exact h



/-- This constant is independent of the auxiliary periods of the ideal grid. -/
def sunIndex (σ τ : E →+* ℂ) (P : ℝ) := Nat.card (SunCell σ τ P 1 1)

theorem sunIndex_pos (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    0 < sunIndex σ τ P := by
  obtain ⟨hx,hy⟩ := (XY_nat σ τ P 1).coords hu.1
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨(1:ℕ),by simp,by rw [hx]; simp,by rw [hy]; simp⟩⟩, SunCell.finite hp hu 1 1⟩

theorem SunCell.dilate (hu : Period σ τ u P) (hh : 0 < (H:ℝ)) :
    Nat.card (SunCell σ τ P (modI E H) H) = sunIndex σ τ P := by
  let f (a : SunCell σ τ P (1:Ideal (𝓞 E)) 1) : SunCell σ τ P (modI E H) H := by
    have hxy := ((XY_all σ τ hu.1 a.val).smul_nat H).coords hu.1
    have hx' := a.property.2.1
    have hy' := a.property.2.2
    simp only [Set.mem_Ioc, Set.mem_Ico,Nat.cast_one] at hx' hy'
    exact ⟨(H:𝓞 E)*a.val,Ideal.mem_span_singleton.mpr ⟨a.val,rfl⟩,
      by rw [hxy.1]; exact ⟨mul_pos hh hx'.1,mul_le_of_le_one_right hh.le hx'.2⟩,
      by rw [hxy.2]; exact ⟨mul_nonneg hh.le hy'.1,mul_lt_of_lt_one_right hh hy'.2⟩⟩
  have hn : (H:𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hh).ne'
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val hab))
    · intro z
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp z.property.1
      obtain ⟨hx,hy⟩ := ((XY_all σ τ hu.1 a).smul_nat H).coords hu.1
      have hx' := z.property.2.1
      have hy' := z.property.2.2
      rw [ha,hx] at hx'
      rw [ha,hy] at hy'
      refine ⟨⟨a,by simp,?_,?_⟩,Subtype.ext ha.symm⟩
      · simp only [Set.mem_Ioc,Nat.cast_one]
        exact ⟨pos_of_mul_pos_right hx'.1 hh.le,le_of_mul_le_mul_left
          (hx'.2.trans_eq (mul_one _).symm) hh⟩
      · simp only [Set.mem_Ico,Nat.cast_one]
        exact ⟨nonneg_of_mul_nonneg_right hy'.1 hh,lt_of_mul_lt_mul_left
          (hy'.2.trans_eq (mul_one _).symm) hh.le⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem SunCell.count (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (hc : c ≠ 0) :
    Ideal.absNorm c * Nat.card (SunCell σ τ P c (sunBase m c)) =
      sunBase m c ^ 2 * sunIndex σ τ P := by
  have hh := sunBase_pos hm hc
  have hg : modI E (sunBase m c) ≠ 0 := by
    apply mt Ideal.absNorm_eq_zero_iff.mpr
    rw [modI,rational_norm hE]
    exact pow_ne_zero _ (Nat.cast_pos.mp hh).ne'
  rw [SunCell.index hp hu hh hc (Ideal.mul_le_right (base_mem m c)),
    ←SunCell.index hp hu hh hg (Ideal.mem_span_singleton_self _),
    SunCell.dilate hu hh,modI,rational_norm hE]

/-- The reduction map in a nonprincipal ideal is uniformly distributed on the
actual cone representatives, even if the period unit is not fundamental. -/
theorem SunCell.ratio_uniform (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (hc : c ≠ 0) (ha : primitive c m α)
    (w : Fibre E m → ℂ) :
    (m:ℂ)^2 * (∑' a : SunCell σ τ P c (sunBase m c), w (ratio c m α a.val)) =
      (Nat.card (SunCell σ τ P c (sunBase m c)):ℂ) * ∑' z, w z := by
  let R := SunCell σ τ P c (sunBase m c)
  let _ : Finite R := SunCell.finite hp hu c _
  let _ : Finite (Fibre E m) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Fibre E m) by rw [fibre_card hE]; positivity)).2
  let v : R → Fibre E m := fun a => ratio c m α a.val
  have he (b : Fibre E m) : ∃ e : Equiv.Perm R, ∀ a, v (e a) = v a + b := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨e,h⟩ := SunCell.translate hp hu (sunBase_pos hm hc)
      (Ideal.mul_le_right (base_mem m c)) (Ideal.mul_mem_left c z ha.mem)
    refine ⟨e,?_⟩
    intro a
    have hz : (e a).val - (a.val + z*α) ∈ modI E m*c :=
      ((Ideal.span_singleton_le_iff_mem _).mpr (base_mem m c)) (h a)
    change ratio c m α (e a).val = redO E m (representative c m α a.val) + redO E m z
    rw [←map_add,ha.reads hc (e a).property.1]
    rw [show (e a).val - (representative c m α a.val + z)*α =
      ((e a).val - (a.val + z*α)) + (a.val - representative c m α a.val * α) by ring]
    exact Ideal.add_mem _ hz (ha.spec a.property.1)
  have h := sun_uniform v he w
  rw [fibre_card hE,Nat.cast_pow] at h
  exact h





open G5.AstraCone

/-- The zero-frequency scale is exactly inverse area: after multiplication
by the cell count it no longer depends on the ideal or on m. -/
theorem sun_area (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (hc : c ≠ 0) :
    sunScale c (sunBase m c) 0 1 *
      (Nat.card (SunCell σ τ P c (sunBase m c)):ℂ) = (sunIndex σ τ P:ℂ) := by
  have hh := sunBase_pos hm hc
  have hg : (sunBase m c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hh).ne'
  have hNc : 0 < (Ideal.absNorm c:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc))
  have h : (Ideal.absNorm c:ℂ) * (Nat.card (SunCell σ τ P c (sunBase m c)):ℂ) =
      (sunBase m c:ℂ)^2 * (sunIndex σ τ P:ℂ) := by
    exact_mod_cast SunCell.count hE hp hu hm hc
  rw [sunScale,sunPow_eq hh,sunPow_eq hNc,Complex.ofReal_zero,zero_mul,mul_one,zero_sub,
    Complex.cpow_neg,Complex.cpow_two,Complex.cpow_one,Complex.ofReal_natCast,
    Complex.ofReal_natCast,mul_assoc,h,inv_mul_cancel_left₀ (pow_ne_zero _ hg)]

theorem Sun.zero_color (ha : Sun σ τ c I α) (hp : PlacePair σ τ)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ 0)
    (hb : Sun σ τ c J β) (hj : primeTo m J) :
    sunColor σ c m Ψ 0 α = χ (ratio c m β α) * lifted Ψ J := by
  rw [ha.color hc,neg_zero,zero_mul,wave_zero,mul_one,fm]
  have h := hb.admit hj
  by_cases hi : primeTo m I
  · rw [ite_eq_left hi]
    obtain ⟨a,b,ha',hb',heq,he⟩ := sun_link hp hm hc (ha.admit hi) ha hb hi hj hb.nonzero.2
    have hd := congrArg (ratio c m β) heq
    rw [h.scale hc ha.mem,h.scale hc hb.mem,h.one hc,mul_one] at hd
    have hn : lifted Ψ (gen b) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [lifted_norm Ψ hb'.gen_ne];norm_num)
    apply mul_left_cancel₀ hn
    have hgen (z) (hz : admissibleElt σ τ m z) : lifted Ψ (gen z) = χ (redO E m z) := by
      rw [lifted,dite_eq_left hz.gen_ne,hΨ z hz,zero_mul,wave_zero,mul_one]
    rw [←lifted_mul Ψ hb'.gen_ne ha.nonzero.2,he,lifted_mul Ψ ha'.gen_ne hb.nonzero.2,
      hgen a ha',hgen b hb',←hd,map_mul,mul_assoc]
  · rw [ite_eq_right hi,MulChar.map_nonunit χ (mt (admitted_iff h hc ha.1).mp hi),zero_mul]

def sunMean (σ τ : E →+* ℂ) (P : ℝ) (χ : MulChar (Fibre E m) ℂ) :=
  (sunIndex σ τ P:ℂ) * (∑' z, χ z) * average (Real.exp P) (Real.exp (-P)) 0 1

theorem sun_area_color (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ 0)
    (hb : Sun σ τ c J β) (hj : primeTo m J) :
    (m:ℂ)^2 * sunHead σ τ P c m Ψ 0 1 = sunMean σ τ P χ * lifted Ψ J := by
  have ht : (∑' a : SunCell σ τ P c (sunBase m c),sunColor σ c m Ψ 0 a.val) =
      (∑' a : SunCell σ τ P c (sunBase m c),χ (ratio c m β a.val)) * lifted Ψ J := by
    rw [←tsum_mul_right]
    apply tsum_congr
    intro a
    exact (a.sector hu.1).1.zero_color hp hm hc hΨ hb hj
  rw [sunHead,ht,sunMean]
  have hh := SunCell.ratio_uniform hE hp hu hm hc (hb.admit hj) χ
  rw [←sun_area hE hp hu hm hc]
  linear_combination (sunScale c (sunBase m c) 0 1 * lifted Ψ J *
    average (Real.exp P) (Real.exp (-P)) 0 1) * hh



variable {T : Finset (Ideal (𝓞 E))}

/-- A genuinely prime-to-m representative in the inverse narrow class. -/
theorem sun_point (hp : PlacePair σ τ) (hm : 0 < m) (hc : c≠0) :
    ∃ (I : Ideal (𝓞 E)) (α : 𝓞 E), primeTo m I ∧ Sun σ τ c I α := by
  obtain ⟨F,G,_,he⟩ := real_sites hp
  obtain ⟨I,hi,hj,hx⟩ := coprime_class_inv he hm hc
  have hd : narrowClass F G I = (narrowClass F G c)⁻¹ :=
    (mul_eq_one_iff_inv_eq.mp hx).symm
  obtain ⟨a,ha⟩ := (Sun_class he hc hi).mpr hd
  exact ⟨I,a,hj,ha⟩

/-- Multiplication by J permutes the *actual* narrow-class representatives.
The factor is read at the coprime ideal, not at a possibly bad representative c. -/
theorem SunCover.head_turn (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hj : J≠0) (hJ : primeTo m J) :
    (∑ c ∈ T, sunHead σ τ P c m Ψ 0 1) =
      (∑ c ∈ T, sunHead σ τ P c m Ψ 0 1) * lifted Ψ J := by
  obtain ⟨F,G,_,he⟩ := real_sites hp
  have hc (c : T) : c.val ≠ 0 := hT.1 c.val c.property
  choose I a hi ha using fun c : T => sun_point hp hm (hc c)
  have hn (c : T) : I c ≠ 0 := (ha c).nonzero.2
  have hn' (c : T) : I c * J ≠ 0 := mul_ne_zero (hn c) hj
  have hperm (c : T) : ∃ d : T, ∃ b, Sun σ τ d.val (I c * J) b := by
    obtain ⟨d,⟨hd,hs⟩,_⟩ := hT.2 _ (hn' c)
    exact ⟨⟨d,hd⟩,hs⟩
  choose d hd using hperm
  have hinj : Function.Injective d := by
    intro c c' h
    have h₁ := (Sun_class he (hc (d c)) (hn' c)).mp (hd c)
    have h₂ := (Sun_class he (hc (d c')) (hn' c')).mp (hd c')
    rw [h,narrowClass_mul F G (hn c) hj] at h₁
    rw [narrowClass_mul F G (hn c') hj] at h₂
    have hi' := congrArg (fun x : NC F G => x * (narrowClass F G J)⁻¹) (h₁.trans h₂.symm)
    simp only [mul_inv_cancel_right] at hi'
    apply Subtype.ext
    apply (hT.2 _ (hn c)).unique
    · exact ⟨c.property,a c,ha c⟩
    · refine ⟨c'.property,(Sun_class he (hc c') (hn c)).mpr ?_⟩
      exact hi'.trans ((Sun_class he (hc c') (hn c')).mp ⟨a c',ha c'⟩)
  let e := Equiv.ofBijective d ((Nat.bijective_iff_injective_and_card d).mpr ⟨hinj,rfl⟩)
  let g := fun c => sunHead σ τ P c m Ψ 0 1
  change (∑ c ∈ T, g c) = (∑ c ∈ T, g c)*_
  rw [←Finset.sum_coe_sort T g]
  conv_lhs => rw [←Equiv.sum_comp e (fun c : T => g c.val)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨b,hb⟩ := hd c
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (m:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne'))
  change (m:ℂ)^2 * sunHead σ τ P (d c).val m Ψ 0 1 =
    (m:ℂ)^2 * (sunHead σ τ P c.val m Ψ 0 1 * lifted Ψ J)
  rw [sun_area_color hE hp hu hm (hc _) hΨ hb (primeTo_mul.mpr ⟨hi c,hJ⟩),
    lifted_mul Ψ (hn c) hj,←mul_assoc,←mul_assoc,
    sun_area_color hE hp hu hm (hc c) hΨ (ha c) (hi c)]

theorem SunCover.remove_head (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (h : ¬ IsNormType m Ψ 0) :
    ∑ c ∈ T, sunHead σ τ P c m Ψ r (poleAt r) = 0 := by
  by_cases hr : r = 0
  · subst r
    simp only [poleAt,Complex.ofReal_zero,mul_zero,zero_div,add_zero]
    by_contra hne
    apply h
    intro J hj hJ
    rw [zero_mul,wave_zero]
    apply mul_left_cancel₀ hne
    rw [mul_one]
    exact (hT.head_turn hE hp hu hm hΨ hj hJ).symm
  · exact Finset.sum_eq_zero (fun c hc => sun_nonzero_head hp hu hm (hT.1 c hc) hΨ hr)



end DotsKai

end

end

-- KaiSunResidue
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

variable {T : Finset (Ideal (𝓞 E))}
open G5.AstraCone

theorem sun_area_average (hP : 0 < P) :
    average (Real.exp P) (Real.exp (-P)) 0 1 =
      ((2 * P / (Real.exp P - Real.exp (-P)) : ℝ):ℂ) := by
  let U := Real.exp P
  let V := Real.exp (-P)
  let f := fun x : ℝ => (affine U x)⁻¹ * (affine V x)⁻¹
  have ha (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) := affine_pos (Real.exp_pos P) hx
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) := affine_pos (Real.exp_pos (-P)) hx
  have h : (U-V) * (∫ x in (0:ℝ)..1, f x) = 2*P := by
    let g := fun x : ℝ => Real.log (affine V x) - Real.log (affine U x)
    have hg : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt g ((U-V)*f x) x := by
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      have hu : affine U x ≠ 0 := (ha x hx).ne'
      have hv : affine V x ≠ 0 := (hb x hx).ne'
      convert ((affine_deriv V x).log hv).sub ((affine_deriv U x).log hu) using 1
      unfold f
      field_simp
      unfold affine
      ring
    have hf : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
      ((show Continuous (affine U) from by unfold affine; fun_prop).continuousOn.inv₀
        (fun x hx => (ha x hx).ne')).mul
        ((show Continuous (affine V) from by unfold affine; fun_prop).continuousOn.inv₀
        (fun x hx => (hb x hx).ne'))
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul hf))]
    simp only [g,affine,U,V,sub_self,zero_mul,add_zero,sub_zero,one_mul,zero_add,Real.log_exp]
    ring
  have hh : (∫ x in (0:ℝ)..1, f x) = 2*P/(U-V) :=
    (eq_div_iff (sunGap hP).ne').mpr ((mul_comm _ _).trans h)
  rw [average,←show (∫ x in (0:ℝ)..1, f x) = _ from hh,←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x _
  simp [angle,apow,f,U,V,Complex.cpow_neg_one]

theorem sun_one_sum (hE : Module.finrank ℚ E = 2) (hm : 0 < m) :
    (∑' z, (1 : MulChar (Fibre E m) ℂ) z) = (phiE E m:ℂ) := by
  let _ : Finite (Fibre E m) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Fibre E m) by rw [fibre_card hE]; positivity)).2
  let _ : Fintype (Fibre E m) := Fintype.ofFinite _
  have h (z : Fibre E m) :
      (1 : MulChar (Fibre E m) ℂ) z = if IsUnit z then 1 else 0 := by
    split
    · exact MulChar.one_apply ‹_›
    · exact MulChar.map_nonunit _ ‹_›
  simp only [h,tsum_fintype,Finset.sum_boole,←Fintype.card_subtype,phiE,
    Nat.card_congr (unitPred (Fibre E m)),Nat.card_eq_fintype_card]

/-- The coefficient after the change w=2s−ir and the division by the
actual positive-unit multiplicity. Not the zeta term before either change. -/
def sunResidue (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) (m : ℕ) : ℝ :=
  (T.card:ℝ) * sunIndex σ τ P * phiE E m *
    (2*P/(Real.exp P - Real.exp (-P))) /
    ((m:ℝ)^2 * 2 * multiplicity σ τ P)

theorem SunCover.nonempty (hT : SunCover σ τ T) : T.Nonempty := by
  obtain ⟨c,⟨hc,_⟩,_⟩ := hT.2 1 one_ne_zero
  exact ⟨c,hc⟩

theorem SunCover.residue_pos (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m) :
    0 < sunResidue σ τ P T m := by
  have h₁ := Finset.card_pos.mpr hT.nonempty
  have h₂ := sunIndex_pos hp hu
  have h₃ := phi_pos hE hm
  have h₄ := multiplicity_pos hp hu.1
  have h₅ := sunGap hu.1
  have h₆ := hu.1
  unfold sunResidue
  positivity

theorem SunCover.exact_mass (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) :
    (∑ c ∈ T, sunHead σ τ P c m Ψ r (poleAt r)) / (2 * (multiplicity σ τ P:ℂ)) =
      if IsNormType m Ψ 0 then (sunResidue σ τ P T m : ℂ) else 0 := by
  by_cases hpr : IsNormType m Ψ 0
  · rw [ite_eq_left hpr]
    obtain ⟨rfl,rfl,_⟩ := hΨ.rigid hp hm hpr
    simp only [poleAt,Complex.ofReal_zero,mul_zero,zero_div,add_zero]
    have h : (m:ℂ)^2 * (∑ c ∈ T,sunHead σ τ P c m Ψ 0 1) =
        (T.card:ℂ) * sunMean σ τ P (1 : MulChar (Fibre E m) ℂ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl (g:=fun _ => sunMean σ τ P (1 : MulChar (Fibre E m) ℂ)) ?_).trans ?_
      · intro c hc
        obtain ⟨I,a,hi,ha⟩ := sun_point hp hm (hT.1 c hc)
        rw [sun_area_color hE hp hu hm (hT.1 c hc) hΨ ha hi,
          hpr I ha.nonzero.2 hi,zero_mul,wave_zero,mul_one]
      · rw [Finset.sum_const,nsmul_eq_mul]
    rw [sunMean,sun_one_sum hE hm,sun_area_average hu.1] at h
    have h₁ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h₂ : (multiplicity σ τ P:ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiplicity_pos hp hu.1).ne'
    unfold sunResidue
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_ofNat] at h ⊢
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) h₂)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₁) (by norm_num)) h₂)]
    linear_combination (2*(multiplicity σ τ P:ℂ)) * h
  · rw [ite_eq_right hpr,hT.remove_head hE hp hu hm hΨ hpr,zero_div]



end DotsKai

end

end

-- KaiSunSeries
section



open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraCone
variable {T : Finset (Ideal (𝓞 E))}
variable {a b : ℝ}

/-- n=0 is separate for the analytic series identity, not a split of
any input domain: all positive frequencies use the identical remainder. -/
def sunTail (P r a b : ℝ) (s : ℂ) :=
  ∑' n : ℕ, G5.AstraCone.remainder (Real.exp P) (Real.exp (-P)) r a b s (n+1)

def sunSmooth (P r a b : ℝ) (s : ℂ) :=
  diagonal (Real.exp P) (Real.exp (-P)) r a b s 0 + sunTail P r a b s -
    riemannZeta₁ (exponent r s) * ((a+b:ℝ):ℂ) * average (Real.exp P) (Real.exp (-P)) r s

def sunPart (σ τ : E →+* ℂ) (P : ℝ) (c : Ideal (𝓞 E)) (m : ℕ)
    (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  sunScale c (sunBase m c) r s * ∑' a : SunCell σ τ P c (sunBase m c),
    sunColor σ c m Ψ r a.val * sunSmooth P r (αs a) (βs a) s

theorem sun_remainder (hP : 0 < P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) (hs : 0 < s.re) (hs' : s.re ≤ 2)
    (n : ℕ) :
    ‖G5.AstraCone.remainder (Real.exp P) (Real.exp (-P)) r a b s (n+1)‖ ≤
      G5.AstraCone.budget (Real.exp P) r s * ((n+1:ℕ):ℝ)^(-2*s.re-1) := by
  have hc : 1 ≤ Real.exp P := Real.one_le_exp hP.le
  have ht : 1/Real.exp P = Real.exp (-P) := by rw [one_div,Real.exp_neg]
  have hv : Real.exp (-P) ≤ Real.exp P := Real.exp_le_exp.mpr (by linarith)
  exact remainder_bound hc (ht.le.trans hv) le_rfl ht.le hv r hs.le hs'
    ⟨ha.1.le,ha.2⟩ ⟨hb.1,hb.2.le⟩ (Nat.succ_pos _)

theorem sun_summable (hP : 0 < P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) (hs : 0 < s.re) (hs' : s.re ≤ 2) :
    Summable (fun n : ℕ => G5.AstraCone.remainder (Real.exp P) (Real.exp (-P)) r a b s (n+1)) := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-2*s.re-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr h).mul_left _)
    (sun_remainder hP ha hb r hs hs')

theorem sun_zeta {w : ℂ} (h : 1 < w.re) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℂ)^(-w)) (riemannZeta w) := by
  have ht := ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr h)).hasSum
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h]
  simpa only [Complex.cpow_neg,one_div,Nat.cast_add,Nat.cast_one] using ht

theorem sun_split (hP : 0 < P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) (hs : 1 < s.re) (hs' : s.re ≤ 2) :
    sunInner (Real.exp P) (Real.exp (-P)) a b r s =
      sunSmooth P r a b s +
      riemannZeta (exponent r s - 1) * average (Real.exp P) (Real.exp (-P)) r s +
      riemannZeta (exponent r s) * edgeCorrection (angle (Real.exp P) (Real.exp (-P)) r s) a b := by
  let U := Real.exp P
  let V := Real.exp (-P)
  let w := exponent r s
  have hw : 1 < w.re := by unfold w; rw [exponent_re]; linarith
  have hw' : 1 < (w - 1).re := by unfold w; rw [Complex.sub_re,Complex.one_re,exponent_re]; linarith
  have hw₁ : w ≠ 1 := by rintro he; rw [he,Complex.one_re] at hw; exact lt_irrefl _ hw
  have hh : HasSum (fun n : ℕ => diagonal U V r a b s (n+1))
      (sunTail P r a b s + (riemannZeta (w-1) * average U V r s +
        riemannZeta w * linear U V r a b s)) := by
    refine HasSum.congr_fun ((sun_summable hP ha hb r (by linarith : 0 < s.re) hs').hasSum.add
      (((sun_zeta hw').mul_right (average U V r s)).add
      ((sun_zeta hw).mul_right (linear U V r a b s)))) ?_
    intro n
    simp only [G5.AstraCone.remainder,neg_sub,w,U,V,sub_add_cancel]
  have hz : riemannZeta₁ w = (w-1) * riemannZeta w := by
    rw [riemannZeta_eq_inv_sub_mul hw₁,mul_inv_cancel_left₀ (sub_ne_zero.mpr hw₁)]
  rw [sunInner_eq (Real.exp_pos _) (Real.exp_pos _) ha.1 hb.1 r s,
    ((summable_nat_add_iff (f:=diagonal U V r a b s) 1).mp hh.summable).tsum_eq_zero_add,
    hh.tsum_eq,sunSmooth]
  unfold linear
  unfold U V w at *
  rw [hz]
  ring

theorem sun_chart_split (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r)
    (hs : 1 < s.re) (hs' : s.re ≤ 2) :
    sunChart σ τ P c m Ψ r s =
      sunPart σ τ P c m Ψ r s + riemannZeta (exponent r s - 1) * sunHead σ τ P c m Ψ r s := by
  let F := SunCell σ τ P c (sunBase m c)
  let _ : Finite F := SunCell.finite hp hu c _
  let _ : Fintype F := Fintype.ofFinite _
  have hz := sunAngle_edges hp hu hm hc hΨ s
  rw [tsum_fintype] at hz
  let g := sunScale c (sunBase m c) r s
  refine Eq.trans (b:= sunPart σ τ P c m Ψ r s + riemannZeta (exponent r s - 1) *
    sunHead σ τ P c m Ψ r s + g * riemannZeta (exponent r s) *
    (∑ a : F, sunColor σ c m Ψ r a.val *
      edgeCorrection (angle (Real.exp P) (Real.exp (-P)) r s) (αs a) (βs a))) ?_ ?_
  · rw [sunChart,sunPart,sunHead,tsum_fintype,tsum_fintype,tsum_fintype,
      mul_sum,mul_sum,mul_sum,sum_mul,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hb := a.bounds (sunBase_pos hm hc)
    rw [sun_split hu.1 hb.1 hb.2 r hs hs']
    unfold g
    ring
  · rw [hz,mul_zero,add_zero]

def sunCombined (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  ∑ c ∈ T, sunHead σ τ P c m Ψ r s

/-- Genuine regularization: the dslope acts on the full coefficient, so
a zero on the candidate pole becomes a regular function, not a deleted chart. -/
def sunBalanced (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  ((∑ c ∈ T, sunPart σ τ P c m Ψ r s) +
   riemannZeta₀ (exponent r s-1) * sunCombined σ τ P T m Ψ r s +
   dslope (sunCombined σ τ P T m Ψ r) (poleAt r) s / 2) / (multiplicity σ τ P:ℂ)

theorem sun_balance_algebra {s : ℂ} (r : ℝ) (hs : 1 < s.re)
    (f : ℂ → ℂ) (b d : ℂ) :
    (b + riemannZeta (exponent r s - 1) * f s) / d =
      (b + riemannZeta₀ (exponent r s-1) * f s + dslope f (poleAt r) s / 2) / d +
      f (poleAt r) / (2*d) / (s-poleAt r) := by
  have hh : exponent r s - 1 ≠ 1 := by
    intro h
    have hd := congrArg Complex.re h
    rw [Complex.sub_re,exponent_re,Complex.one_re] at hd
    linarith
  have h₁ : exponent r s - 1 - 1 = 2*(s-poleAt r) := by unfold exponent poleAt; ring
  have hn : s - poleAt r ≠ 0 := fun h => (sub_ne_zero.mpr hh) (by rw [h₁,h,mul_zero])
  have ht := sub_smul_dslope f (poleAt r) s
  rw [smul_eq_mul] at ht
  rw [riemannZeta_eq_inv_sub_add hh,h₁]
  simp only [div_eq_mul_inv,mul_inv_rev]
  have hq := congrArg (fun z : ℂ => (s-poleAt r)⁻¹ * z) ht
  simp only [inv_mul_cancel_left₀ hn,mul_sub] at hq
  rw [hq]
  ring

theorem SunCover.balance (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hΨ : HasRayType σ τ m Ψ χ r)
    (hs : 1 < s.re) (hs' : s.re ≤ 2) :
    HL m Ψ s = sunBalanced σ τ P T m Ψ r s +
      (if IsNormType m Ψ 0 then (sunResidue σ τ P T m:ℂ)/(s-1) else 0) := by
  have h : (∑ c ∈ T, sunChart σ τ P c m Ψ r s) = ∑ c ∈ T,
      (sunPart σ τ P c m Ψ r s + riemannZeta (exponent r s - 1) *
        sunHead σ τ P c m Ψ r s) := Finset.sum_congr rfl fun c hc =>
          sun_chart_split hp hu hm (hT.1 c hc) hΨ hs hs'
  rw [HL_shintani hT hp hu hm hΨ hs,h,Finset.sum_add_distrib,←Finset.mul_sum]
  change (_ + _ * sunCombined σ τ P T m Ψ r s) / _ = _
  rw [sun_balance_algebra r hs]
  refine congrArg (fun z => sunBalanced σ τ P T m Ψ r s + z) ?_
  rw [sunCombined,hT.exact_mass hE hp hu hm hΨ]
  split
  · rename_i hnorm
    rw [(hΨ.rigid hp hm hnorm).2.1]
    simp [poleAt]
  · rw [zero_div]





end DotsKai

end

end

-- KaiSunRegular
section



open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraCone
variable {T : Finset (Ideal (𝓞 E))}
variable {a b : ℝ}

set_option maxHeartbeats 550000
theorem sun_angular {U V : ℝ} (hu : 0<U) (hv : 0<V) (r : ℝ) :
    Differentiable ℂ (average U V r) := by
  let A := fun x : ℝ => (Real.log (affine U x):ℂ) * (Complex.I * (r:ℂ))
  let B := fun x : ℝ => -(Real.log (affine U x):ℂ) - (Real.log (affine V x):ℂ)
  let F := fun (s : ℂ) (x : ℝ) => Complex.exp (A x + B x * s)
  have heq : average U V r = fun s => ∫ x in (0:ℝ)..1, F s x := by
    funext s
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [angle,apow,apow,←sunPow_eq (affine_pos hu hx),←sunPow_eq (affine_pos hv hx),
      sunPow,sunPow,←Complex.exp_add]
    unfold F
    apply congrArg Complex.exp
    unfold A B
    ring
  let D := (Set.univ : Set ℂ) ×ˢ Set.uIcc (0:ℝ) 1
  have hl (C : ℝ) (hc : 0 < C) :
      ContinuousOn (fun z : ℂ × ℝ => (Real.log (affine C z.2) : ℂ)) D := by
    apply Complex.continuous_ofReal.comp_continuousOn'
    apply ContinuousOn.log (show Continuous (fun z : ℂ × ℝ => affine C z.2)
      from by unfold affine; fun_prop).continuousOn
    intro z hz
    exact (affine_pos hc (show z.2 ∈ Set.Icc (0:ℝ) 1 from by
      simpa only [Set.uIcc_of_le zero_le_one] using hz.2)).ne'
  have hA : ContinuousOn (fun z : ℂ × ℝ => A z.2) D := (hl U hu).mul continuousOn_const
  have hB : ContinuousOn (fun z : ℂ × ℝ => B z.2) D := (hl U hu).neg.sub (hl V hv)
  have hf : ContinuousOn F.uncurry D := (hA.add (hB.mul continuous_fst.continuousOn)).cexp
  have hd (x : ℝ) (s : ℂ) :
      HasDerivAt (fun z => F z x) (F s x * B x) s := by
    simpa only [F,mul_one] using (((hasDerivAt_id' s).const_mul (B x)).const_add (A x)).cexp
  rw [heq]
  intro s
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜:=ℂ) (μ:=MeasureTheory.volume) (f:=F) (a:=(0:ℝ)) (b:=1)
    (Filter.univ_mem : Set.univ ∈ 𝓝 s) hf (fun t _ z _ =>
      (hd t z).differentiableAt.differentiableWithinAt) ?_).differentiableAt
  refine ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn
    (hf.mul hB)).congr ?_
  intro z _
  exact (hd z.2 z.1).hasFDerivAt.fderiv

theorem sun_diag {U V : ℝ} (hu : 0<U) (hv : 0<V) (ha : 0<a) (hb : 0≤b)
    (r : ℝ) (n : ℕ) : Differentiable ℂ (fun z => diagonal U V r a b z n) := by
  have h : (fun z => diagonal U V r a b z n) =
      fun z => ∑ i ∈ range (n+1), sunTerm U V a b r z i (n-i) := by
    funext z
    apply Finset.sum_congr rfl
    intro i hi
    have h' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [sunTerm,sunPow_eq (sunArg_pos hu ha hb _ _),sunPow_eq (sunArg_pos hv ha hb _ _)]
    simp only [sunArg,Nat.cast_sub h',point,G5.AstraCone.coord,mul_comm (r:ℂ) Complex.I]
  rw [h]
  unfold sunTerm sunPow
  fun_prop

theorem sun_rest (ha : 0<a) (hb : 0≤b) (P r : ℝ) (n : ℕ) :
    Differentiable ℂ (fun z => G5.AstraCone.remainder (Real.exp P) (Real.exp (-P))
      r a b z (n+1)) := by
  have h₁ := sun_diag (Real.exp_pos P) (Real.exp_pos (-P)) ha hb r (n+1)
  have h₂ := sun_angular (Real.exp_pos P) (Real.exp_pos (-P)) r
  have h₃ : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [G5.AstraCone.remainder,linear,edgeCorrection,angle_one,
    angle_zero (Real.exp_pos P) (show Real.exp (-P) = 1 / Real.exp P by rw [Real.exp_neg,one_div]),
    Complex.cpow_def_of_ne_zero h₃]
  unfold exponent
  fun_prop

def sunStrip := {z : ℂ | 0 < z.re ∧ z.re < 2}

theorem sunStrip_open : IsOpen sunStrip := by
  change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 2})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem sun_tail_regular (hP : 0<P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) :
    DifferentiableOn ℂ (sunTail P r a b) sunStrip := by
  intro s hs
  let B := G5.AstraCone.budget (Real.exp P) r
  have hc : Continuous B := by
    unfold B G5.AstraCone.budget G5.AstraCone.loss frequency exponent
    fun_prop
  let W := {z : ℂ | s.re/2 < z.re ∧ z.re < 2 ∧ B z < B s + 1}
  have hw : IsOpen W := by
    change IsOpen ({z : ℂ | s.re/2 < z.re} ∩ ({z : ℂ | z.re < 2} ∩ {z : ℂ | B z < B s+1}))
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt hc continuous_const))
  have hs₀ : 0<s.re := hs.1
  have hh : s ∈ W := ⟨by linarith,hs.2,lt_add_one _⟩
  have hu : Summable (fun n : ℕ => (n:ℝ)^(-2*(s.re/2)-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hn : 0 ≤ B s := by
    simpa only [Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one] using
      (norm_nonneg _).trans (sun_remainder hP ha hb r hs₀ hs.2.le 0)
  refine DifferentiableAt.differentiableWithinAt (DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun n z => G5.AstraCone.remainder (Real.exp P) (Real.exp (-P)) r a b z (n+1))
      (((summable_nat_add_iff 1).mpr hu).mul_left (B s + 1))
      (fun n => (sun_rest ha.1 hb.1 P r n).differentiableOn) hw ?_) (hw.mem_nhds hh))
  intro n z hz
  have hz₀ : s.re/2 < z.re := hz.1
  refine (sun_remainder hP ha hb r (by linarith : 0 < z.re) hz.2.1.le n).trans ?_
  apply mul_le_mul hz.2.2.le _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.succ_pos n
  · linarith




theorem sun_smooth_regular (hP : 0 < P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) :
    DifferentiableOn ℂ (sunSmooth P r a b) sunStrip := by
  have h₀ := (sun_diag (Real.exp_pos P) (Real.exp_pos (-P)) ha.1 hb.1 r 0).differentiableOn
    (s:=sunStrip)
  have ha' := sun_angular (Real.exp_pos P) (Real.exp_pos (-P)) r
  have hw : Differentiable ℂ (exponent r) := by unfold exponent; fun_prop
  exact (h₀.add (sun_tail_regular hP ha hb r)).sub
    ((((differentiable_riemannZeta₁.comp hw).mul_const _).mul ha').differentiableOn)

theorem sun_part_regular (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (Ψ : IFI E →* Circle) (r : ℝ) :
    DifferentiableOn ℂ (sunPart σ τ P c m Ψ r) sunStrip := by
  let _ := SunCell.finite hp hu c (sunBase m c)
  let _ : Fintype (SunCell σ τ P c (sunBase m c)) := Fintype.ofFinite _
  have hscale : Differentiable ℂ (sunScale c (sunBase m c) r) := by
    unfold sunScale sunPow
    fun_prop
  unfold sunPart
  simp only [tsum_fintype]
  apply hscale.differentiableOn.mul
  apply DifferentiableOn.fun_sum
  intro a _
  obtain ⟨ha,hb⟩ := a.bounds (sunBase_pos hm hc)
  exact (sun_smooth_regular hu.1 ha hb r).const_mul _

theorem sun_head_regular (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (m : ℕ) (Ψ : IFI E →* Circle) (r : ℝ) :
    DifferentiableOn ℂ (sunCombined σ τ P T m Ψ r) sunStrip := by
  unfold sunCombined
  apply DifferentiableOn.fun_sum
  intro c _
  have hscale : Differentiable ℂ (sunScale c (sunBase m c) r) := by
    unfold sunScale sunPow
    fun_prop
  exact ((hscale.mul_const _).mul
    (sun_angular (Real.exp_pos P) (Real.exp_pos (-P)) r)).differentiableOn

theorem SunCover.regular (hT : SunCover σ τ T) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (Ψ : IFI E →* Circle) (r : ℝ) :
    DifferentiableOn ℂ (sunBalanced σ τ P T m Ψ r) sunStrip := by
  have hw : Differentiable ℂ (fun z => exponent r z - 1) := by unfold exponent; fun_prop
  have hh := sun_head_regular σ τ P T m Ψ r
  have hz := (Complex.differentiableOn_dslope (c:=poleAt r) (sunStrip_open.mem_nhds
    (by simp [poleAt,sunStrip] <;> norm_num))).mpr hh
  unfold sunBalanced
  exact (((DifferentiableOn.fun_sum fun c hc =>
    sun_part_regular hp hu hm (hT.1 c hc) Ψ r).add
    ((differentiable_riemannZeta₀.comp hw).differentiableOn.mul hh)).add
      (hz.div_const _)).div_const _

/-- A single holomorphic regular part for the actual Euler series; all
quantifiers except the genuine incoming ideal character are discharged. -/
theorem true_regular (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hm : 0 < m) (hΨ : HasRayType σ τ m Ψ χ r) :
    ∃ (G : ℂ → ℂ) (A : ℝ), 0 < A ∧ DifferentiableOn ℂ G sunStrip ∧
      ∀ s : ℂ, 1 < s.re → s.re < 2 →
        HL m Ψ s = G s + if IsNormType m Ψ 0 then (A:ℂ)/(s-1) else 0 := by
  obtain ⟨T,hT⟩ := suncover_exists hp
  obtain ⟨u,P,hu⟩ := hp.period
  exact ⟨_,_,hT.residue_pos hE hp hu hm,hT.regular hp hu hm Ψ r,
    fun _ hs hs' => hT.balance hE hp hu hm hΨ hs hs'.le⟩



end DotsKai

end

end

-- KaiSunCompare
section




open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open scoped ComplexOrder
variable {f g : ℂ → ℂ} {x d : ℝ}

/-- Normalizing each germ by its own nonzero value avoids assuming a sign
of a continuation, and makes the initial coefficient exactly one. -/
def sunJet (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / f 0

theorem sunJet_zero (hf₀ : f 0 ≠ 0) : sunJet f 0 = 1 := by
  simp [sunJet, hf₀]

theorem sunJet_step (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 ≠ 0) (n : ℕ) :
    sunJet f (n+1) = ∑ i ∈ range (n+1), (n.choose i:ℂ) * sunJet f i *
      iteratedDeriv (n-i) (logDeriv f) 0 := by
  have he : deriv f =ᶠ[𝓝 0] f * logDeriv f := by
    filter_upwards [hf.continuousAt.eventually_ne hf₀] with z hz
    rw [Pi.mul_apply,logDeriv_apply,mul_div_cancel₀ _ hz]
  have hlog : AnalyticAt ℂ (logDeriv f) 0 := hf.deriv.div hf hf₀
  unfold sunJet
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq,
    iteratedDeriv_mul hf.contDiffAt hlog.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sunJet_compare (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 ≠ 0)
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 ≠ 0)
    (h : ∀ n : ℕ, 0 ≤ iteratedDeriv n (logDeriv g) 0 ∧
      iteratedDeriv n (logDeriv g) 0 ≤ iteratedDeriv n (logDeriv f) 0)
    (n : ℕ) : 0 ≤ sunJet g n ∧ sunJet g n ≤ sunJet f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [sunJet_zero hf₀,sunJet_zero hg₀]; exact ⟨zero_le_one,le_rfl⟩
    | succ n =>
      rw [sunJet_step hg hg₀,sunJet_step hf hf₀]
      constructor
      · apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih i (mem_range.mp hi)).1)
          (h (n-i)).1
      · apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi₀,hi₁⟩ := ih i (mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hi₁ (Nat.cast_nonneg _))
          (h (n-i)).2 (h (n-i)).1 (mul_nonneg (Nat.cast_nonneg _) (hi₀.trans hi₁))

/-- Logarithmic dominance only has to hold at the center. It need not
extend to the larger disk, and f and g need not be zero-free there. -/
theorem sunTaylor_compare (hd : 0<d)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 d)) (hf₀ : f 0 ≠ 0)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 d)) (hg₀ : g 0 ≠ 0)
    (h : ∀ n : ℕ, 0 ≤ iteratedDeriv n (logDeriv g) 0 ∧
      iteratedDeriv n (logDeriv g) 0 ≤ iteratedDeriv n (logDeriv f) 0)
    (hx : 0 ≤ x) (hxd : x < d) :
    ‖g x / g 0‖ ≤ ‖f x / f 0‖ := by
  have h₀ : (0:ℂ) ∈ Metric.ball (0:ℂ) d := Metric.mem_ball_self hd
  have hx' : (x:ℂ) ∈ Metric.ball (0:ℂ) d := by
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hx]
      using hxd
  have hj := sunJet_compare (hf.analyticOnNhd Metric.isOpen_ball _ h₀) hf₀
    (hg.analyticOnNhd Metric.isOpen_ball _ h₀) hg₀ h
  let C := fun n : ℕ => (n.factorial:ℂ)⁻¹ * (x:ℂ)^n
  have hc (n : ℕ) : 0 ≤ C n := by
    unfold C
    apply mul_nonneg _ (pow_nonneg (Complex.zero_le_real.mpr hx) n)
    simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using
      Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg n.factorial : (0:ℝ)≤_))
  have hs (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a (Metric.ball 0 d)) :
      HasSum (fun n => C n * sunJet a n) (a x / a 0) := by
    simpa only [smul_eq_mul,sub_zero,C,sunJet,iteratedDeriv_div_const,mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball (ha.div_const (a 0)) hx'
  have hn : 0 ≤ g x / g 0 := by
    rw [←(hs _ hg).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (hc n) (hj n).1
  have he : g x / g 0 ≤ f x / f 0 :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_left (hj n).2 (hc n)) (hs _ hg) (hs _ hf)
  rw [←Complex.re_eq_norm.mpr hn,←Complex.re_eq_norm.mpr (hn.trans he)]
  exact Complex.re_le_re he




end DotsKai

end

end

-- KaiSunMoment
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open scoped ComplexOrder

theorem sunMoment_bound {x y t : ℝ} (n : ℕ) (w : ℂ)
    (h : x < y) (ht : 0 ≤ t) {s : ℂ} (hs : s.re < x) :
    ‖w*Complex.exp ((t:ℂ)*s)*(t:ℂ)^n‖ ≤
      ‖w*Complex.exp ((t:ℂ)*(y:ℂ))‖ * ((n.factorial:ℝ)/(y-x)^n) := by
  simp only [norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.norm_real,Real.norm_of_nonneg ht,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
  have hxy := sub_pos.mpr h
  have hf : (0:ℝ) < n.factorial := by positivity
  have hp : t^n ≤ Real.exp (t*(y-x)) * ((n.factorial:ℝ)/(y-x)^n) := by
    rw [←mul_div_assoc,le_div_iff₀ (pow_pos hxy n),←mul_pow]
    exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (t*(y-x)) (mul_nonneg ht hxy.le) n)
  refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le ht))
    hp (pow_nonneg ht _) (Real.exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add,show t*x+t*(y-x) = t*y by ring]

theorem sunMoments {ι : Type*} (w : ι → ℂ) (t : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ t i) {δ : ℝ} (f : ℂ → ℂ)
    (h : ∀ s : ℂ, s.re < δ →
      HasSum (fun i => w i * Complex.exp ((t i:ℂ)*s)) (f s))
    (n : ℕ) (s : ℂ) (hs : s.re < δ) :
    HasSum (fun i => w i * Complex.exp ((t i:ℂ)*s) * (t i:ℂ)^n)
      (iteratedDeriv n f s) := by
  induction n generalizing s with
  | zero => simpa only [pow_zero,mul_one,iteratedDeriv_zero] using h s hs
  | succ n ih =>
    obtain ⟨x,hx,hx'⟩ := exists_between hs
    obtain ⟨y,hy,hy'⟩ := exists_between hx'
    let F := fun (i : ι) (s : ℂ) => w i * Complex.exp ((t i:ℂ)*s) * (t i:ℂ)^n
    have hU : IsOpen {z : ℂ | z.re < x} := isOpen_lt Complex.continuous_re continuous_const
    have hd (i : ι) (z : ℂ) :
        HasDerivAt (F i) (w i * Complex.exp ((t i:ℂ)*z) * (t i:ℂ)^(n+1)) z := by
      simpa only [F,pow_succ',mul_assoc,mul_one] using
        ((((hasDerivAt_id' z).const_mul (t i:ℂ)).cexp.const_mul (w i)).mul_const ((t i:ℂ)^n))
    have he : iteratedDeriv n f =ᶠ[𝓝 s] fun z => ∑' i, F i z := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact (ih z (lt_trans hz hx')).tsum_eq.symm
    have hsum := Complex.hasSum_deriv_of_summable_norm (F:=F)
      ((h y hy').summable.norm.mul_right ((n.factorial:ℝ)/(y-x)^n))
      (fun i z _ => (hd i z).differentiableAt.differentiableWithinAt)
      hU (fun i z hz => sunMoment_bound n (w i) hy (h₀ i) hz) (z:=s) hx
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact hsum.congr_fun (fun i => (hd i s).deriv.symm)

def sunShift (d : ℝ) (s : ℂ) := (d:ℂ) * (9/8-s)

def sunScaled (m : ℕ) (Ψ : IFI E →* Circle) (d : ℝ) : ℂ → ℂ :=
  HL m Ψ ∘ sunShift d

def sunProduct (m : ℕ) (Ψ : IFI E →* Circle) :=
  sunScaled m (1 : IFI E →* Circle) 1 * sunScaled m Ψ 1

def sunRate (d : ℝ) (i : IP E × ℕ) : ℝ :=
  d * Real.log (heightP i)

def sunWeight (m : ℕ) (Ψ : IFI E →* Circle) (d : ℝ) (i : IP E × ℕ) : ℂ :=
  ampP m Ψ i * ((d*Real.exp (-(sunRate d i)*(9/8)):ℝ):ℂ)

variable {d : ℝ}

theorem sunShift_deriv (d : ℝ) (z : ℂ) :
    HasDerivAt (sunShift d) (-(d:ℂ)) z := by
  have h := ((hasDerivAt_id' z).const_sub (9/8)).const_mul (d:ℂ)
  rw [mul_neg,mul_one] at h
  exact h

theorem sunShift_re (d : ℝ) (s : ℂ) : (sunShift d s).re = d*(9/8-s.re) := by
  rw [sunShift,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re]
  norm_num

theorem sunShift_right (hd : 1≤d) (hs : s.re < 1/8) : 1 < (sunShift d s).re := by
  rw [sunShift_re]
  exact (show (1:ℝ) < 9/8-s.re by linarith).trans_le (le_mul_of_one_le_left (by linarith) hd)

theorem sunRate_nonneg (hd : 1≤d) (i : IP E × ℕ) : 0 ≤ sunRate d i :=
  mul_nonneg (zero_le_one.trans hd) (Real.log_nonneg (by linarith [heightP_ge i]))

theorem sunScaled_laplace (m : ℕ) (Ψ : IFI E →* Circle) (hd : 1≤d) (s : ℂ)
    (hs : s.re < 1/8) :
    HasSum (fun i => sunWeight m Ψ d i * Complex.exp ((sunRate d i:ℂ)*s))
      (logDeriv (sunScaled m Ψ d) s) := by
  have h := sunShift_right hd hs
  rw [sunScaled,logDeriv_comp (HL_deriv m Ψ h).differentiableAt
    (sunShift_deriv d s).differentiableAt,(sunShift_deriv d s).deriv,
    show logDeriv (HL m Ψ) (sunShift d s) * (-(d:ℂ)) =
      (d:ℂ) * (-logDeriv (HL m Ψ) (sunShift d s)) by ring]
  refine ((ideal_laplace m Ψ h).mul_left (d:ℂ)).congr_fun ?_
  intro i
  simp only [sunWeight,sunRate,sunShift,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [show -(Real.log (heightP i):ℂ) * ((d:ℂ)*(9/8-s)) =
    -((d:ℂ)*↑(Real.log (heightP i)))*(9/8) + ((d:ℂ)*↑(Real.log (heightP i))) * s by ring,
    Complex.exp_add]
  ring

theorem sunScaled_ne (m : ℕ) (Ψ : IFI E →* Circle) (hd : 1≤d)
    (hs : s.re < 1/8) : sunScaled m Ψ d s ≠ 0 :=
  HL_ne m Ψ (sunShift_right hd hs)

theorem sunScaled_diff (m : ℕ) (Ψ : IFI E →* Circle) {s : ℂ} {d : ℝ}
    (hs : 1 < (sunShift d s).re) : DifferentiableAt ℂ (sunScaled m Ψ d) s :=
  (HL_deriv m Ψ hs).differentiableAt.comp s (sunShift_deriv d s).differentiableAt

def sunTotal (m : ℕ) (Ψ : IFI E →* Circle) (i : IP E × ℕ) :=
  sunWeight m 1 1 i + sunWeight m Ψ 1 i

theorem sunProduct_laplace (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) (hs : s.re < 1/8) :
    HasSum (fun i => sunTotal m Ψ i * Complex.exp ((sunRate 1 i:ℂ)*s))
      (logDeriv (sunProduct m Ψ) s) := by
  have h := sunShift_right (d:=1) le_rfl hs
  rw [sunProduct,logDeriv_mul _ (sunScaled_ne m 1 le_rfl hs)
    (sunScaled_ne m Ψ le_rfl hs) (sunScaled_diff m 1 h) (sunScaled_diff m Ψ h)]
  simp only [sunTotal,add_mul]
  exact (sunScaled_laplace m 1 le_rfl s hs).add (sunScaled_laplace m Ψ le_rfl s hs)

theorem sunLog_coeff (m : ℕ) (Ψ : IFI E →* Circle) (n : ℕ) :
    HasSum (fun i => sunTotal m Ψ i * (sunRate 1 i:ℂ)^n)
      (iteratedDeriv n (logDeriv (sunProduct m Ψ)) 0) := by
  simpa only [mul_zero,Complex.exp_zero,mul_one] using
    sunMoments (sunTotal m Ψ) (sunRate 1) (sunRate_nonneg le_rfl) _ (sunProduct_laplace m Ψ)
      n 0 (by norm_num)

theorem sunSquare_coeff (m : ℕ) (E : Type) [Field E] [NumberField E] (n : ℕ) :
    HasSum (fun i : IP E × ℕ => sunWeight m 1 2 i * (sunRate 2 i:ℂ)^n)
      (iteratedDeriv n (logDeriv (sunScaled m (1 : IFI E →* Circle) 2)) 0) := by
  simpa only [mul_zero,Complex.exp_zero,mul_one] using
    sunMoments (sunWeight m (1 : IFI E →* Circle) 2) (sunRate 2) (sunRate_nonneg (show (1:ℝ) ≤ 2 by norm_num)) _
      (sunScaled_laplace m (1 : IFI E →* Circle) (by norm_num)) n 0 (by norm_num)




end DotsKai

end

end

-- KaiSunSquare
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open scoped ComplexOrder

theorem sunPrincipal (σ τ : E →+* ℂ) (m : ℕ) :
    HasRayType σ τ m 1 1 0 := by
  intro a ha
  rw [MulChar.one_apply ha.2.2,zero_mul,wave_zero,one_mul]
  rfl

theorem sunLiftOne (hI : I≠0) : lifted (1 : IFI E →* Circle) I = 1 := by
  rw [lifted,dite_eq_left hI]
  rfl

theorem sunNormOne (m : ℕ) (E : Type) [Field E] [NumberField E] :
    IsNormType m (1 : IFI E →* Circle) 0 := by
  intro I hI _
  rw [sunLiftOne hI,zero_mul,wave_zero]

theorem sunLiftTwo (hΨ : IsNormType m (Ψ^2) 0) (hI : I ≠ 0) (h : primeTo m I) :
    lifted Ψ I ^ 2 = 1 := by
  have hh := hΨ I hI h
  simpa only [lifted,dite_eq_left hI,sq,MonoidHom.mul_apply,Circle.coe_mul,
    zero_mul,wave_zero] using hh

theorem sunPlus {z : ℂ} (h : z ^ 2 = 1) (n : ℕ) : 0 ≤ 1 + z ^ n := by
  have ht : (z^n)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul,h,one_pow]
  rcases sq_eq_one_iff.mp ht with h'|h'
  · rw [h']; exact add_nonneg zero_le_one zero_le_one
  · rw [h',add_neg_cancel]

theorem sunLog_nonneg (P : IP E) : 0 ≤ (Real.log (Ideal.absNorm P.val):ℂ) :=
  Complex.zero_le_real.mpr (Real.log_nonneg (by linarith [norm_prime P.property]))

theorem sunTotal_nonneg (hΨ : IsNormType m (Ψ^2) 0) (i : IP E × ℕ) :
    0 ≤ sunTotal m Ψ i := by
  rw [sunTotal,sunWeight,sunWeight,←add_mul]
  apply mul_nonneg _ (Complex.zero_le_real.mpr (by positivity))
  by_cases h : primeTo m i.1.val
  · simp only [ampP,ppWeight,ite_eq_left h,sunLiftOne i.1.property.ne_zero,one_pow,
      ←add_mul]
    exact mul_nonneg (sunPlus (sunLiftTwo hΨ i.1.property.ne_zero h) _) (sunLog_nonneg _)
  · simp [ampP,ppWeight,h]

theorem sunSquare_nonneg (m : ℕ) (i : IP E × ℕ) : 0 ≤ sunWeight m 1 2 i := by
  rw [sunWeight]
  apply mul_nonneg _ (Complex.zero_le_real.mpr (by positivity))
  by_cases h : primeTo m i.1.val
  · simp only [ampP,ppWeight,ite_eq_left h,sunLiftOne i.1.property.ne_zero,
      one_pow,one_mul]
    exact sunLog_nonneg _
  · simp [ampP,ppWeight,h]

/-- One injection is sufficient: every coefficient is read from the
same ideal, and its power is doubled. Nothing is reindexed by norm. -/
def sunEven (i : IP E × ℕ) : IP E × ℕ := (i.1,2*i.2+1)

theorem sunEven_inj (E : Type) [Field E] [NumberField E] :
    Function.Injective (sunEven (E:=E)) := by
  rintro ⟨P,x⟩ ⟨Q,y⟩ h
  simp only [sunEven,Prod.mk.injEq] at h
  exact Prod.ext h.1 (show x=y by omega)

theorem sunEven_rate (i : IP E × ℕ) : sunRate 1 (sunEven i) = sunRate 2 i := by
  simp only [sunEven,sunRate,heightP,Real.log_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  ring

theorem sunEven_coeff (hΨ : IsNormType m (Ψ^2) 0) (i : IP E × ℕ) :
    sunTotal m Ψ (sunEven i) = sunWeight m 1 2 i := by
  rw [sunTotal,sunWeight,sunWeight,sunWeight,sunEven_rate]
  by_cases h : primeTo m i.1.val
  · have hh : lifted Ψ i.1.val ^ (2*i.2+1+1) = 1 := by
      rw [show 2*i.2+1+1 = 2*(i.2+1) by omega,pow_mul,
        sunLiftTwo hΨ i.1.property.ne_zero h,one_pow]
    simp only [ampP,ppWeight,sunEven,ite_eq_left h,sunLiftOne i.1.property.ne_zero,
      one_pow,hh,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  · simp [ampP,ppWeight,sunEven,h]

theorem sunLog_compare (hΨ : IsNormType m (Ψ^2) 0) (n : ℕ) :
    0 ≤ iteratedDeriv n (logDeriv (sunScaled m (1 : IFI E →* Circle) 2)) 0 ∧
    iteratedDeriv n (logDeriv (sunScaled m (1 : IFI E →* Circle) 2)) 0 ≤
      iteratedDeriv n (logDeriv (sunProduct m Ψ)) 0 := by
  have h₁ := sunLog_coeff m Ψ n
  have h₂ := sunSquare_coeff m E n
  rw [←h₁.tsum_eq,←h₂.tsum_eq]
  constructor
  · exact tsum_nonneg fun i => mul_nonneg (sunSquare_nonneg m i)
      (pow_nonneg (Complex.zero_le_real.mpr (sunRate_nonneg (by norm_num) i)) _)
  · refine h₂.summable.tsum_le_tsum_of_inj sunEven (sunEven_inj E) ?_ ?_ h₁.summable
    · intro i _
      exact mul_nonneg (sunTotal_nonneg hΨ i)
        (pow_nonneg (Complex.zero_le_real.mpr (sunRate_nonneg le_rfl i)) _)
    · intro i
      rw [sunEven_coeff hΨ,sunEven_rate]



end DotsKai

end

end

-- KaiSunLandau
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

set_option maxHeartbeats 540000

theorem sun_ball {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) (5/8)) :
    sunShift 1 z ∈ sunStrip ∧ 1 < (sunShift 2 z).re := by
  rw [Metric.mem_ball,dist_zero_right] at hz
  have h := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)
  change (0 < (sunShift 1 z).re ∧ (sunShift 1 z).re < 2) ∧ _
  rw [sunShift_re,sunShift_re]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- The approach to the pole only uses a weighted limit, not any
unproved claim that a formal continuation equals a divergent tsum. -/
theorem sun_no_domination {A F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hA : DifferentiableOn ℂ A sunStrip) (hF : DifferentiableOn ℂ F sunStrip)
    (hz : ∀ s : ℂ, 1 < s.re → s.re < 2 →
      HL m (1 : IFI E →* Circle) s = A s + (R:ℂ)/(s-1))
    (hd : ∀ x : ℝ, 0 ≤ x → x < 5/8 →
      ‖sunScaled m (1 : IFI E →* Circle) 2 x / sunScaled m (1 : IFI E →* Circle) 2 0‖ ≤
      ‖F (sunShift 1 x) / F (sunShift 1 0)‖) : False := by
  let d : ℝ := 5/8
  let X := fun x : ℝ => sunShift 2 x
  let Y := fun x : ℝ => sunShift 1 x
  let g := sunScaled m (1 : IFI E →* Circle) 2
  have hg : g 0 ≠ 0 := sunScaled_ne _ _ (by norm_num) (by norm_num)
  have hx : X d = 1 := by norm_num [X,d,sunShift]
  have hy : Y d = 1/2 := by norm_num [Y,d,sunShift]
  have hcX : ContinuousAt X d :=
    (sunShift_deriv 2 d).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hcY : ContinuousAt Y d :=
    (sunShift_deriv 1 d).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have ha : ContinuousAt (fun x => A (X x)) d :=
    (hA.differentiableAt (sunStrip_open.mem_nhds (show X d ∈ sunStrip by rw [hx]; norm_num [sunStrip]))).continuousAt.comp hcX
  have hf : ContinuousAt (fun x => F (Y x)) d :=
    (hF.differentiableAt (sunStrip_open.mem_nhds (show Y d ∈ sunStrip by rw [hy]; norm_num [sunStrip]))).continuousAt.comp hcY
  have hL : ContinuousAt (fun x => ‖((X x-1)*A (X x)+(R:ℂ))/g 0‖) d :=
    ((((hcX.sub continuousAt_const).mul ha).add continuousAt_const).div_const _).norm
  have hD : ContinuousAt (fun x => ‖(X x-1)*(F (Y x)/F (sunShift 1 0))‖) d :=
    ((hcX.sub continuousAt_const).mul (hf.div_const _)).norm
  have hle : ‖((X d-1)*A (X d)+(R:ℂ))/g 0‖ ≤ ‖(X d-1)*(F (Y d)/F (sunShift 1 0))‖ := by
    apply le_of_tendsto_of_tendsto (hL.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio d)))
      (hD.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num [d] : (1:ℝ)/8 < d)] with x hh
    obtain ⟨h₁,h₂⟩ := hh
    change x < 5/8 at h₂
    have hw : 1 < (X x).re ∧ (X x).re < 2 := by
      unfold X
      rw [sunShift_re,Complex.ofReal_re]
      exact ⟨by linarith,by linarith⟩
    have hn : X x-1 ≠ 0 := sub_ne_zero.mpr fun he => by
      have h := hw.1
      rw [he,Complex.one_re] at h
      exact lt_irrefl _ h
    have hi : (X x-1)*A (X x)+(R:ℂ) = (X x-1)*g x := by
      change _ = _ * HL m (1 : IFI E →* Circle) (X x)
      rw [hz _ hw.1 hw.2,mul_add,mul_div_cancel₀ _ hn]
    change ‖((X x-1)*A (X x)+(R:ℂ))/g 0‖ ≤ ‖(X x-1)*(F (Y x)/F (sunShift 1 0))‖
    rw [hi,mul_div_assoc,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hd x (by linarith) h₂) (norm_nonneg _)
  rw [hx,sub_self,zero_mul,zero_add,zero_mul,norm_zero] at hle
  exact (norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hg)).not_ge hle

/-- The removable product and its Euler germ, before differentiating. -/
theorem sun_product_germ {G A : ℂ → ℂ} {R : ℝ} (hzero : G 1 = 0)
    (hz : ∀ s : ℂ, 1 < s.re → s.re < 2 →
      HL m (1 : IFI E →* Circle) s = A s + (R:ℂ)/(s-1))
    (hΨ : ∀ s : ℂ, 1 < s.re → s.re < 2 → HL m Ψ s = G s) :
    (fun w => A w * G w + (R:ℂ) * dslope G 1 w) ∘ sunShift 1 =ᶠ[𝓝 0] sunProduct m Ψ := by
  have hu : IsOpen {z : ℂ | z.re < 1/8} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<5/8),
    hu.mem_nhds (by change (0:ℂ).re < 1/8; norm_num)] with z hb hsmall
  let w := sunShift 1 z
  have h₁ : 1<w.re := sunShift_right (s:=z) (d:=1) le_rfl hsmall
  have h₂ : w.re < 2 := (sun_ball hb).1.2
  have hne : w-1 ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [h,Complex.one_re] at h₁
    exact lt_irrefl _ h₁
  have hs : dslope G 1 w = G w/(w-1) := by
    have hc := sub_smul_dslope G 1 w
    rw [smul_eq_mul,hzero,sub_zero] at hc
    exact (eq_div_iff hne).mpr ((mul_comm _ _).trans hc)
  change A w * G w + (R:ℂ) * dslope G 1 w =
    HL m (1 : IFI E →* Circle) w * HL m Ψ w
  rw [hz w h₁ h₂,hΨ w h₁ h₂,hs]
  ring

open scoped ComplexOrder in
theorem sun_domination {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F sunStrip)
    (hsq : IsNormType m (Ψ^2) 0) (hnear : F ∘ sunShift 1 =ᶠ[𝓝 0] sunProduct m Ψ)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 5/8) :
    ‖sunScaled m (1 : IFI E →* Circle) 2 x / sunScaled m (1 : IFI E →* Circle) 2 0‖ ≤
      ‖F (sunShift 1 x) / F (sunShift 1 0)‖ := by
  let f := F ∘ sunShift 1
  let g := sunScaled m (1 : IFI E →* Circle) 2
  have hf : DifferentiableOn ℂ f (Metric.ball 0 (5/8)) := by
    intro z hz
    exact ((hF.differentiableAt (sunStrip_open.mem_nhds (sun_ball hz).1)).comp z
      (sunShift_deriv 1 z).differentiableAt).differentiableWithinAt
  have hg : DifferentiableOn ℂ g (Metric.ball 0 (5/8)) :=
    fun _ h => (sunScaled_diff m (1 : IFI E →* Circle) (sun_ball h).2).differentiableWithinAt
  have he : f =ᶠ[𝓝 0] sunProduct m Ψ := hnear
  have hf₀ : f 0 ≠ 0 := by
    rw [he.eq_of_nhds,sunProduct,Pi.mul_apply]
    exact mul_ne_zero (sunScaled_ne m (1 : IFI E →* Circle) le_rfl (by norm_num : (0:ℂ).re<1/8))
      (sunScaled_ne m Ψ le_rfl (by norm_num))
  have hg₀ : g 0 ≠ 0 := sunScaled_ne m (1 : IFI E →* Circle) (by norm_num) (by norm_num)
  have hlog : logDeriv f =ᶠ[𝓝 0] logDeriv (sunProduct m Ψ) := by
    filter_upwards [he,he.deriv] with z hz hd
    rw [logDeriv_apply,logDeriv_apply,hd,hz]
  refine sunTaylor_compare (d:=5/8) (f:=f) (g:=g) (x:=x) (by norm_num)
    hf hf₀ hg hg₀ ?_ hx hx'
  intro n
  have h := sunLog_compare hsq n
  exact ⟨h.1,h.2.trans_eq (hlog.iteratedDeriv_eq n).symm⟩

/-- Any holomorphic representative agreeing on the Euler overlap has
nonzero value at 1 for a real character. No Siegel estimate is used. -/
theorem real_value_ne (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hm : 0 < m) (hsq : IsNormType m (Ψ^2) 0)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G sunStrip)
    (hΨ : ∀ s : ℂ, 1 < s.re → s.re < 2 → HL m Ψ s = G s) : G 1 ≠ 0 := by
  intro hzero
  obtain ⟨A,R,hR,hA,hz'⟩ := true_regular hE hp hm (sunPrincipal σ τ m)
  have hz (s : ℂ) (h₁ : 1<s.re) (h₂ : s.re < 2) :
      HL m (1 : IFI E →* Circle) s = A s + (R:ℂ)/(s-1) := by
    rw [hz' s h₁ h₂,ite_eq_left (sunNormOne m E)]
  let F := fun w => A w * G w + (R:ℂ) * dslope G 1 w
  have hF : DifferentiableOn ℂ F sunStrip :=
    (hA.mul hG).add (((Complex.differentiableOn_dslope (c:=1)
      (sunStrip_open.mem_nhds (by norm_num [sunStrip]))).mpr hG).const_mul (R:ℂ))
  have he := sun_product_germ (E:=E) (Ψ:=Ψ) (m:=m) (R:=R) (A:=A) (G:=G) hzero hz hΨ
  exact sun_no_domination (E:=E) (m:=m) (A:=A) (F:=F) (R:=R) hR hA hF hz
    (sun_domination (E:=E) (m:=m) (Ψ:=Ψ) (F:=F) hF hsq he)

theorem true_real_nonzero (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hm : 0 < m) (hΨ : HasRayType σ τ m Ψ χ r) (hne : ¬ IsNormType m Ψ 0)
    (hsq : IsNormType m (Ψ^2) 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G sunStrip ∧ G 1 ≠ 0 ∧
      ∀ s : ℂ, 1 < s.re → s.re < 2 → HL m Ψ s = G s := by
  obtain ⟨G,A,_,hG,h⟩ := true_regular hE hp hm hΨ
  have he (s : ℂ) (h₁ : 1<s.re) (h₂ : s.re<2) : HL m Ψ s = G s := by
    rw [h s h₁ h₂,ite_eq_right hne,add_zero]
  exact ⟨G,hG,real_value_ne hE hp hm hsq hG he,he⟩






end DotsKai

end

end

-- AstraThreeLogs
section


/-!
A common Euler series of nonnegative weights produces the three-logarithm
inequality. The pole terms are kept explicit for primitive, quadratic and
principal twists. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex

theorem trig_nonneg {z : ℂ} (hz : ‖z‖≤1) :
    0 ≤ 3 + 4*z.re + (z^2).re := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  rw [sq,Complex.mul_re]
  nlinarith [sq_nonneg (1+z.re)]

variable {F f g : ℂ → ℂ} {η B t A C : ℝ}

theorem three_logarithms {ι : Type*} (w : ι → ℝ) (v : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, ‖v i‖≤1)
    (hF : HasSum w (1-slopeAt F η 0))
    (hf : HasSum (fun i => w i * (v i).re) (A-slopeAt f η t))
    (hg : HasSum (fun i => w i * (v i ^ 2).re) (C-slopeAt g η (2*t))) :
    3*slopeAt F η 0 + 4*slopeAt f η t + slopeAt g η (2*t) ≤ 3+4*A+C := by
  have hh := ((hF.mul_left 3).add (hf.mul_left 4)).add hg
  have hp : 0 ≤ 3*(1-slopeAt F η 0)+4*(A-slopeAt f η t)+(C-slopeAt g η (2*t)) := by
    rw [← hh.tsum_eq]
    apply tsum_nonneg
    intro i
    change 0 ≤ 3*w i+4*(w i*(v i).re)+w i*(v i^2).re
    linarith [mul_nonneg (hw i) (trig_nonneg (hv i))]
  linarith

theorem exclude_root (hη : 0<η) (hs : η≤1/128) (hb : 896*η*B ≤ 1/64)
    (hF : window F B 0) (hf : window f B t) (hg : window g B (2*t))
    (h : 3*slopeAt F η 0 + 4*slopeAt f η t + slopeAt g η (2*t) ≤ 3+1/3)
    {δ : ℝ} (hδ : 0≤δ) (hd : δ≤η/8) : f (line (-δ) t) ≠ 0 := by
  intro hz
  linarith [slope_lower hF hη hs hb,slope_lower hg hη hs hb,
    slope_root hf hη hs hb hδ hd hz]

theorem exclude_nonreal (hη : 0<η) (hs : η≤1/128) (hb : 896*η*B ≤ 1/64)
    (hF : window F B 0) (hf : window f B t) (hg : window g B (2*t))
    (h : 3*slopeAt F η 0 + 4*slopeAt f η t + slopeAt g η (2*t) ≤ 3+η*kernel η (2*t))
    {δ : ℝ} (hδ : 0≤δ) (hd : δ≤η/8) (ht : t≠0)
    (hconj : f (line (-δ) t) = 0 → f (line (-δ) (-t)) = 0) :
    f (line (-δ) t) ≠ 0 := by
  rcases le_total η |t| with hfar|hnear
  · exact exclude_root hη hs hb hF hf hg (by linarith [pole_far hη hfar]) hδ hd
  intro hz
  linarith [slope_lower hF hη hs hb,slope_lower hg hη hs hb,
    slope_pair hf hη hs hb hδ hd hnear ht hz (hconj hz),pole_cap hη (2*t)]

theorem exclude_principal_far (hη : 0<η) (hs : η≤1/128) (hb : 896*η*B ≤ 1/64)
    (hF : window F B 0) (hf : window F B t) (hg : window F B (2*t))
    (h : 3*slopeAt F η 0 + 4*slopeAt F η t + slopeAt F η (2*t) ≤
      3+4*(η*kernel η t)+η*kernel η (2*t))
    {δ : ℝ} (hδ : 0≤δ) (hd : δ≤η/8) (ht : 4*η ≤ |t|) :
    F (line (-δ) t) ≠ 0 := by
  have ht' : 4*η ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  exact exclude_root hη hs hb hF hf hg
    (by linarith [pole_large hη ht,pole_large hη ht']) hδ hd

end G5.AstraLogDisc





end

end

-- AstraDirichletTerms
section



/-! Untwisted nonnegative von Mangoldt weights and genuine character phases.
The factor at n=0 is explicitly zero. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex DirichletCharacter ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (η t : ℝ)

def weight (η : ℝ) (n : ℕ) : ℝ := η * vonMangoldt n / (n:ℝ)^(1+η)

def phase (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  if n=0 then 0 else χ n / (n:ℂ)^((t:ℂ)*I)

theorem weight_nonneg {η : ℝ} (hη : 0<η) (n : ℕ) : 0 ≤ weight η n :=
  div_nonneg (mul_nonneg hη.le vonMangoldt_nonneg) (Real.rpow_nonneg (by positivity) _)

theorem phase_le (n : ℕ) : ‖phase χ t n‖ ≤ 1 := by
  by_cases hn : n=0
  · simp [phase,hn]
  rw [phase, ite_eq_right hn, norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simpa using χ.norm_le_one n

theorem phase_sq (n : ℕ) : phase (χ^2) (2*t) n = phase χ t n ^ 2 := by
  by_cases hn : n=0
  · simp [phase,hn]
  rw [phase,phase,ite_eq_right hn,ite_eq_right hn,div_pow,MulChar.pow_apply' χ (by decide : 2≠0),
    ← Complex.cpow_nat_mul]
  push_cast
  rw [mul_assoc]

theorem term_eq (n : ℕ) :
    (η:ℂ) * LSeries.term ((fun n : ℕ => χ n) * fun n => ((vonMangoldt n : ℝ):ℂ)) (line η t) n =
      (weight η n : ℂ) * phase χ t n := by
  by_cases hn : n=0
  · simp [LSeries.term_def,hn,phase]
  have he : line η t = ((1+η:ℝ):ℂ)+(t:ℂ)*I := by
    apply Complex.ext <;> simp [line]
  rw [LSeries.term_of_ne_zero hn,Pi.mul_apply,he,Complex.cpow_add _ _ (by exact_mod_cast hn),
    phase,ite_eq_right hn,weight,ofReal_div,ofReal_mul,ofReal_cpow (by positivity : 0≤(n:ℝ)),
    ofReal_natCast]
  ring

theorem phase_baseline {n : ℕ} (hn : n≠0) :
    phase (1 : DirichletCharacter ℂ 1) 0 n = 1 := by
  have hu : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [phase,ite_eq_right hn,hu,map_one]
  simp

end G5.AstraLogDisc






end

end

-- AstraDirichletSums
section


/-! Exact HasSum formulas for the logarithmic derivative of a Dirichlet
L-function on the line Re s=1+η, including the removed principal pole. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex DirichletCharacter ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (t : ℝ)

theorem hasSum_twist (hη : 0<η) :
    HasSum (fun n => weight η n * (phase χ t n).re) (-slopeAt (LFunction χ) η t) := by
  have hs : 1 < (line η t).re := by rw [line_re]; linarith
  let v : ℕ → ℂ := ((fun n : ℕ => χ n) * fun n => ((vonMangoldt n : ℝ):ℂ))
  have hL : Summable (LSeries.term v (line η t)) :=
    LSeriesSummable_twist_vonMangoldt χ hs
  have hh : HasSum (LSeries.term v (line η t))
      (-logDeriv (LFunction χ) (line η t)) := by
    rw [logDeriv,Pi.div_apply,deriv_LFunction_eq_deriv_LSeries _ hs,LFunction_eq_LSeries _ hs,
      ←neg_div,← LSeries_twist_vonMangoldt_eq _ hs]
    exact hL.hasSum
  have hm := Complex.hasSum_re (hh.mul_left (η:ℂ))
  simpa only [v,term_eq,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,neg_re,mul_neg,slopeAt] using hm

theorem principal_slope (q : ℕ) [NeZero q] (hη : 0<η) :
    -slopeAt (LFunction (1 : DirichletCharacter ℂ q)) η t =
      η * kernel η t - slopeAt (LFunctionTrivChar₁ q) η t := by
  have hs : 1 < (line η t).re := by rw [line_re]; linarith
  have hne : line η t ≠ 1 := fun h => by rw [h,one_re] at hs; exact lt_irrefl _ hs
  have hχ := LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q) (.inr hne) hs.le
  have hu : logDeriv (LFunctionTrivChar₁ q) (line η t) =
      logDeriv (LFunction (1 : DirichletCharacter ℂ q)) (line η t) + 1/(line η t - 1) := by
    rw [logDeriv,logDeriv,Pi.div_apply,Pi.div_apply,deriv_LFunctionTrivChar₁_apply_of_ne_one q hne,
      LFunctionTrivChar₁,Function.update_of_ne hne,LFunctionTrivChar,add_div,
      mul_div_mul_left _ _ (sub_ne_zero_of_ne hne)]
    congr 1
    field_simp
  have hk : (1/(line η t - 1)).re = kernel η t := by
    simpa only [sub_zero,show line 0 0 = 1 by apply Complex.ext <;> simp [line]]
      using kernel_value η 0 t 0
  rw [slopeAt,slopeAt,hu,add_re,hk]
  ring

theorem hasSum_baseline (hη : 0<η) :
    HasSum (weight η) (1-slopeAt (LFunctionTrivChar₁ 1) η 0) := by
  have hh := hasSum_twist (1 : DirichletCharacter ℂ 1) 0 hη
  rw [principal_slope 0 1 hη,kernel_zero hη,mul_one_div,div_self hη.ne'] at hh
  apply hh.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [phase_baseline hn,one_re,mul_one]

end G5.AstraLogDisc




end

end

-- AstraDirichletThree
section


/-! Uniform positivity law for actual Dirichlet L-functions, valid for every
modulus and every character. Each principal pole contributes its exact kernel. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex DirichletCharacter
open scoped Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (t : ℝ)

def regular (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

def charge (χ : DirichletCharacter ℂ q) (η t : ℝ) :=
  if χ = 1 then η * kernel η t else (0:ℝ)

theorem hasSum_regular (hη : 0<η) : HasSum
    (fun n => weight η n * (phase χ t n).re)
    (charge χ η t - slopeAt (regular χ) η t) := by
  have h := hasSum_twist χ t hη
  by_cases hc : χ = 1
  · subst χ
    rw [principal_slope t q hη] at h
    simpa only [regular,charge,ite_true] using h
  simpa only [charge,regular,ite_eq_right hc,zero_sub] using h

theorem character_three (hη : 0<η) :
    3*slopeAt (LFunctionTrivChar₁ 1) η 0 + 4*slopeAt (regular χ) η t +
        slopeAt (regular (χ^2)) η (2*t) ≤ 3+4*charge χ η t+charge (χ^2) η (2*t) := by
  refine three_logarithms (F:=LFunctionTrivChar₁ 1) (f:=regular χ) (g:=regular (χ^2))
    (A:=charge χ η t) (C:=charge (χ^2) η (2*t)) (η:=η) (t:=t) (weight η) (phase χ t) (weight_nonneg hη)
    (phase_le χ t) (hasSum_baseline hη) (hasSum_regular χ t hη) ?_
  exact (hasSum_regular (χ^2) (2*t) hη).congr_fun fun n =>
    congrArg (fun z : ℂ => weight η n * z.re) (phase_sq χ t n).symm

theorem zeta_three (hη : 0<η) :
    3*slopeAt (LFunctionTrivChar₁ 1) η 0 + 4*slopeAt (LFunctionTrivChar₁ 1) η t +
        slopeAt (LFunctionTrivChar₁ 1) η (2*t) ≤ 3+4*(η*kernel η t)+η*kernel η (2*t) := by
  simpa [regular,charge] using character_three (1 : DirichletCharacter ℂ 1) t hη

end G5.AstraLogDisc




end

end

-- AstraWindowDisk
section





/-! Uniform geometry of the disks and an explicit convergent majorant. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Filter
open scoped Topology

abbrev centre (t : ℝ) := line (1/16) t

def arch (t : ℝ) : ℝ := 3 + |t|

def decay (n : ℕ) : ℝ := (n:ℝ)^(-(3/2:ℝ))

def cost : ℝ := 1 + ∑' n : ℕ, decay n

theorem arch_pos (t : ℝ) : 0 < arch t := by unfold arch; positivity

theorem decay_summable : Summable decay :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem decay_nonneg (n : ℕ) : 0 ≤ decay n := Real.rpow_nonneg (by positivity) _

theorem one_le_cost : 1 ≤ cost := le_add_of_nonneg_right (tsum_nonneg decay_nonneg)

theorem cost_pos : 0 < cost := lt_of_lt_of_le zero_lt_one one_le_cost

variable {t : ℝ} {s : ℂ}

theorem centre_re (t : ℝ) : 1 < (centre t).re := by rw [centre,line_re]; norm_num

theorem disk_re (hs : s ∈ ball (centre t) (9/16)) : 1/2 < s.re := by
  have hh := neg_le_abs (s-centre t).re |>.trans (abs_re_le_norm _)
  rw [sub_re,centre,line_re] at hh
  linarith [mem_ball_iff_norm.mp hs]

theorem disk_norm (hs : s ∈ ball (centre t) (9/16)) : ‖s‖ ≤ arch t := by
  have hc : ‖centre t‖ ≤ 2+|t| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm,normSq_apply,centre,line_re,line_im]
    nlinarith [sq_abs t,abs_nonneg t]
  unfold arch
  linarith [norm_sub_norm_le s (centre t),mem_ball_iff_norm.mp hs]

theorem disk_decay (hs : s ∈ ball (centre t) (9/16)) {n : ℕ} (hn : 0<n) :
    (n:ℝ)^(-s.re-1) ≤ decay n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (by linarith [disk_re hs])

theorem decay_bound {f : ℕ → ℂ} {C : ℝ} (hc : 0≤C) (h : ∀ n, ‖f n‖≤C*decay n) :
    ‖∑' n, f n‖ ≤ C*cost := by
  have hm := decay_summable.mul_left C
  have hu := (Summable.of_norm_bounded hm h).norm
  calc
    _ ≤ ∑' n, C * decay n :=
      (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum h hm)
    _ ≤ _ := by rw [tsum_mul_left,cost]; linarith

theorem disk_sum {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hu : ∀ n, Differentiable ℂ (u n)) (hf : Differentiable ℂ f)
    (hb : ∀ n, ∀ z ∈ ball (centre t) (9/16), ‖u n z‖ ≤ C * decay n)
    (he : ∀ z : ℂ, 1 < z.re → HasSum (fun n => u n z) (f z))
    (hs : s ∈ ball (centre t) (9/16)) : ∑' n, u n s = f s := by
  have hd : DifferentiableOn ℂ (fun z => ∑' n, u n z) (ball (centre t) (9/16)) :=
    Complex.differentiableOn_tsum_of_summable_norm (decay_summable.mul_left C)
      (fun n => (hu n).differentiableOn) isOpen_ball hb
  have ha : (fun z => ∑' n, u n z) =ᶠ[𝓝 (centre t)] f := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (centre_re t))] with z hz
    exact (he z hz).tsum_eq
  exact (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hf.analyticAt z) (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) ha hs

end G5.AstraLogDisc






end

end

-- AstraZetaDifference
section




/-! One-step Euler difference for the pole-cancelled zeta function.
The first estimate extends DotsSiegel.difference to a variable endpoint.
Two applications of the mean-value inequality yield a convergent majorant. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric

variable {s : ℂ} {u v : ℝ}

theorem power_difference (hs : 0<s.re) (hu : 0<u) (hv : v ∈ Set.Icc u (u+1)) :
    ‖(v:ℂ)^(-s) - (u:ℂ)^(-s)‖ ≤ ‖s‖ * u^(-s.re-1) := by
  have h₁ : -s ≠ 0 := by simp only [neg_ne_zero]; rintro rfl; simp at hs
  have H (x : ℝ) (hx : x ∈ Set.Icc u (u+1)) :=
    (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hu hx.1).ne' h₁).hasDerivWithinAt
      (s:=Set.Icc u (u+1))
  have B (x : ℝ) (hx : x ∈ Set.Ico u (u+1)) :
      ‖-s * (x:ℂ)^(-s-1)‖ ≤ ‖s‖ * u^(-s.re-1) := by
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (hu.trans_le hx.1),sub_re,
      neg_re,one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu hx.1 (by linarith)) (norm_nonneg _)
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' H B v hv
  exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith [hv.2]))

theorem euler_difference (hs : 0<s.re) (hu : 0<u) :
    ‖(s-1)*(u:ℂ)^(-s)+((u+1:ℝ):ℂ)^(1-s)-(u:ℂ)^(1-s)‖ ≤
      ‖1-s‖ * (‖s‖ * u^(-s.re-1)) := by
  by_cases hn : s=1
  · simp [hn]
  let F := fun x : ℝ => (x:ℂ)^(1-s)+((s-1)*(u:ℂ)^(-s))*(x:ℂ)
  let D := fun x : ℝ => (1-s)*((x:ℂ)^(-s)-(u:ℂ)^(-s))
  have hd (x : ℝ) (hx : x ∈ Set.Icc u (u+1)) :
      HasDerivWithinAt F (D x) (Set.Icc u (u+1)) x := by
    have hp := (hu.trans_le hx.1).ne'
    have hf : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := by
      simpa using hasDerivAt_ofReal_cpow_const hp (one_ne_zero : (1:ℂ)≠0)
    have hg := hasDerivAt_ofReal_cpow_const hp (sub_ne_zero_of_ne (Ne.symm hn))
    have h := hg.add (hf.const_mul ((s-1)*(u:ℂ)^(-s)))
    rw [show (1:ℂ)-s-1= -s by ring] at h
    have he : D x = (1-s)*(x:ℂ)^(-s)+((s-1)*(u:ℂ)^(-s))*1 := by dsimp [D]; ring
    rw [he]
    exact h.hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ico u (u+1)) :
      ‖D x‖ ≤ ‖1-s‖ * (‖s‖ * u^(-s.re-1)) := by
    dsimp only [D]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (power_difference hs hu ⟨hx.1,hx.2.le⟩) (norm_nonneg _)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (u+1)
    (Set.right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left,mul_one] at hh
  have he : (s-1)*(u:ℂ)^(-s)+((u+1:ℝ):ℂ)^(1-s)-(u:ℂ)^(1-s) = F (u+1)-F u := by
    dsimp [F]
    push_cast
    ring
  rw [he]
  exact hh

end G5.AstraLogDisc



end

end

-- AstraZetaStep
section


/-! The pole-cancelled Euler difference, including its exact finite sum. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Finset DirichletCharacter

def eulerStep (n : ℕ) (s : ℂ) : ℂ :=
  if n=0 then 0 else (s-1)*(n:ℂ)^(-s)+((n+1:ℕ):ℂ)^(1-s)-(n:ℂ)^(1-s)

theorem eulerStep_diff (n : ℕ) : Differentiable ℂ (eulerStep n) := by
  by_cases hn : n=0
  · rw [hn,show eulerStep 0=(fun _ => (0:ℂ)) by funext s; simp [eulerStep]]
    exact differentiable_const _
  have hw : (n:ℂ)≠0 := by exact_mod_cast hn
  have hv : (↑(n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd : Differentiable ℂ (fun z : ℂ => 1-z) :=
    (differentiable_const _).sub differentiable_id
  unfold eulerStep
  simp only [ite_eq_right hn]
  exact (((differentiable_id.sub (differentiable_const _)).mul
    (differentiable_id.neg.const_cpow (Or.inl hw))).add
    (hd.const_cpow (Or.inl hv))).sub (hd.const_cpow (Or.inl hw))

def zetaCoef : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ 1) n

theorem zetaCoef_eq (n : ℕ) : zetaCoef n=1 := by
  rw [zetaCoef,show (n:ZMod 1)=1 from Subsingleton.elim _ _,map_one]

theorem partial_euler (s : ℂ) (m : ℕ) :
    ∑ n ∈ range (m+1), eulerStep n s =
      (s-1)*(∑ n ∈ range (m+1), LSeries.term zetaCoef s n)
      + ((m+1:ℕ):ℂ)^(1-s)-1 := by
  induction m with
  | zero => simp [eulerStep]
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun n => LSeries.term zetaCoef s n) (m+1),
      eulerStep,ite_eq_right (Nat.succ_ne_zero _),LSeries.term_of_ne_zero (Nat.succ_ne_zero _),
      zetaCoef_eq,Complex.cpow_neg,one_div]
    ring

theorem eulerStep_bound {s : ℂ} (hs : 0<s.re) (n : ℕ) :
    ‖eulerStep n s‖ ≤ ‖1-s‖ * (‖s‖ * (n:ℝ)^(-s.re-1)) := by
  by_cases hn : n=0
  · rw [hn,eulerStep,ite_eq_left rfl,norm_zero]
    positivity
  rw [eulerStep,ite_eq_right hn]
  have hh := euler_difference hs (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  push_cast at hh ⊢
  exact hh

end G5.AstraLogDisc




end

end

-- AstraZetaSeries
section


/-! Exact regularized zeta series in the initial convergence half-plane. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Finset DirichletCharacter Filter
open scoped Topology

theorem zeta_series {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n => eulerStep n s) (LFunctionTrivChar₁ 1 s - 1) := by
  have hh : s ≠ 1 := by rintro rfl; simp at hs
  have hδ : 0 < s.re-1 := sub_pos.mpr hs
  have hs0 : 0<s.re := by linarith
  have ht : Tendsto (fun m : ℕ => ((m+1:ℕ):ℂ)^(1-s)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)^(-(s.re-1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero_norm (fun m => ?_) ht'
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _),sub_re,one_re,neg_sub]
  have hc : HasSum (LSeries.term zetaCoef s) (LFunctionTrivChar 1 s) := by
    rw [LFunctionTrivChar,LFunction_eq_LSeries _ hs]
    exact (ZMod.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs).LSeriesHasSum

  have hv : Tendsto (fun m : ℕ => ∑ n ∈ range (m+1), eulerStep n s) atTop
      (𝓝 (LFunctionTrivChar₁ 1 s - 1)) := by
    have hv' := hc.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [LFunctionTrivChar₁,Function.update_of_ne hh]
    simpa only [Function.comp_def,partial_euler,add_zero] using
      (((hv'.const_mul (s-1)).add ht).sub_const 1)
  have hu : Summable (fun n => eulerStep n s) := by
    have ha : Summable (fun n : ℕ => (n:ℝ)^(-s.re-1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact Summable.of_norm_bounded ((ha.mul_left ‖s‖).mul_left ‖1-s‖) (eulerStep_bound hs0)
  have hw := hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact (tendsto_nhds_unique hw hv) ▸ hu.hasSum

end G5.AstraLogDisc


end

end

-- KaiSunPole
section





open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
open Metric
set_option maxHeartbeats 480000

/-- Cancel a simple factor continuously throughout an open domain, including
its removable point. -/
theorem sun_cancel {D : Set ℂ} (hd : IsOpen D) {p : ℂ} {f g : ℂ → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (h : ∀ s ∈ D, ‖s-p‖ * f s ≤ ‖s-p‖ * g s) {z : ℂ} (hz : z ∈ D) :
    f z ≤ g z := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (dense_compl_singleton p z)
  have hu := hd.mem_nhds hz
  refine le_of_tendsto_of_tendsto
    ((hf.continuousAt hu).tendsto.mono_left (nhdsWithin_le_nhds (s:={p}ᶜ)))
    ((hg.continuousAt hu).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with s hs hs'
  exact le_of_mul_le_mul_left (h s hs')
    (norm_pos_iff.mpr (sub_ne_zero.mpr (show s ≠ p from hs)))

def sunCore := {z : ℂ | 1/2 < z.re ∧ z.re < 7/4}

theorem sunCore_open : IsOpen sunCore := by
  change IsOpen ({z : ℂ | 1/2 < z.re} ∩ {z : ℂ | z.re < 7/4})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem sunCore_inside : sunCore ⊆ sunStrip := by
  rintro z ⟨h,h'⟩
  exact ⟨by linarith,by linarith⟩

/-- The derivative bound is uniform in vertical separation from the
removable point. We do not divide by an angular separation. -/
theorem sunSlope {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F sunStrip) {C : ℝ}
    (hh : ∀ z ∈ sunStrip, ‖F z‖ ≤ C) {w : ℂ} (hw : w ∈ sunCore)
    (hs : s ∈ sunCore) : ‖dslope F w s‖ ≤ 8*C := by
  have hd (z : ℂ) (hz : z ∈ sunCore) : DifferentiableAt ℂ F z :=
    hF.differentiableAt (sunStrip_open.mem_nhds (sunCore_inside hz))
  have hb (z : ℂ) (hz : z ∈ sunCore) : ‖deriv F z‖ ≤ 8*C := by
    have h : closedBall z (1/8) ⊆ sunStrip := by
      intro v hv
      have hu := (Complex.abs_re_le_norm (v-z)).trans (mem_closedBall_iff_norm.mp hv)
      rw [Complex.sub_re,abs_le] at hu
      rcases hz with ⟨h₁,h₂⟩
      exact ⟨by linarith,by linarith⟩
    rw [show 8*C = C/(1/8) by ring]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (hF.diffContOnCl_ball h) (fun u hu => hh u (h (sphere_subset_closedBall hu)))
  have hcv : Convex ℝ sunCore :=
    (convex_halfSpace_re_gt (1/2)).inter (convex_halfSpace_re_lt (7/4))
  have hc := ((Complex.differentiableOn_dslope
    (sunCore_open.mem_nhds hw)).mpr (hF.mono sunCore_inside)).continuousOn.norm
  refine sun_cancel sunCore_open (p:=w) hc (continuousOn_const (c:=8*C)) ?_ hs
  intro v hv
  change ‖v-w‖ * ‖dslope F w v‖ ≤ ‖v-w‖ * (8*C)
  rw [←norm_mul,←smul_eq_mul,sub_smul_dslope,mul_comm _ (8*C)]
  exact hcv.norm_image_sub_le_of_norm_deriv_le hd hb hw hv

def sunDecay (n : ℕ) : ℝ := (n:ℝ)^(-(1:ℝ)/16-1)
def sunCost := ∑' n, sunDecay n

theorem sunDecay_sum : Summable sunDecay :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem sunCost_pos : 0 ≤ sunCost :=
  tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem sunStep_bound (n : ℕ) {z : ℂ} (hz : 1/16 < z.re) :
    ‖eulerStep n z‖ ≤ (‖z-1‖*‖z‖)*sunDecay n := by
  refine (eulerStep_bound (by linarith : 0<z.re) n).trans ?_
  rw [norm_sub_rev,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold sunDecay
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,Nat.cast_zero,Real.zero_rpow (by linarith : -z.re-1 ≠ 0)]
    positivity
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n from h)) (by linarith)

theorem sun_zeta_identity {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n => eulerStep n z) ((z-1)*riemannZeta₀ z) := by
  have hn : z ≠ 1 := fun he => by rw [he,Complex.one_re] at hz; exact lt_irrefl _ hz
  have h := zeta_series hz
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hn,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
    riemannZeta_eq_inv_sub_add hn,mul_add,mul_inv_cancel₀ (sub_ne_zero.mpr hn),
    add_sub_cancel_left] at h
  exact h

theorem sun_zeta_expand {s : ℂ} (hs : 1/16 < s.re) :
    (∑' n, eulerStep n s) = (s-1)*riemannZeta₀ s := by
  let D := {z : ℂ | 1/16 < z.re}
  let F := fun z : ℂ => (z-1)*riemannZeta₀ z
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hF : Differentiable ℂ F :=
    (differentiable_id.sub (differentiable_const _)).mul differentiable_riemannZeta₀
  have hd : DifferentiableOn ℂ (fun z => ∑' n, eulerStep n z) D := by
    intro z hz
    let C := ‖z-1‖*‖z‖ + 1
    let U := D ∩ {w : ℂ | ‖w-1‖*‖w‖ < C}
    have hU : IsOpen U := hD.inter (isOpen_lt (by fun_prop) continuous_const)
    have hm : z ∈ U := ⟨hz,lt_add_one (‖z-1‖*‖z‖)⟩
    have hb (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖eulerStep n w‖ ≤ C*sunDecay n :=
      (sunStep_bound n hw.1).trans (mul_le_mul_of_nonneg_right hw.2.le
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    exact ((Complex.differentiableOn_tsum_of_summable_norm (sunDecay_sum.mul_left C)
      (fun n => (eulerStep_diff n).differentiableOn) hU hb).differentiableAt
      (hU.mem_nhds hm)).differentiableWithinAt
  have ha : (fun z => ∑' n, eulerStep n z) =ᶠ[𝓝 (2:ℂ)] F := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))] with z hz
    exact (sun_zeta_identity hz).tsum_eq
  exact (hd.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hF.analyticAt z) (convex_halfSpace_re_gt (1/16)).isPreconnected
    (show (2:ℂ) ∈ D by norm_num [D]) ha hs

theorem sun_zeta_growth (hs : 1/16 < s.re) : ‖riemannZeta₀ s‖ ≤ ‖s‖*sunCost := by
  let D := {z : ℂ | 1/16 < z.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  refine sun_cancel (f:=fun z => ‖riemannZeta₀ z‖) (g:=fun z => ‖z‖*sunCost) (p:=1)
    hD differentiable_riemannZeta₀.continuous.norm.continuousOn
      ((continuous_norm.mul continuous_const).continuousOn) ?_ hs
  intro z hz
  rw [←norm_mul,←sun_zeta_expand hz,←mul_assoc,sunCost,←tsum_mul_left]
  have hu := sunDecay_sum.mul_left (‖z-1‖*‖z‖)
  have hw : Summable (fun n => eulerStep n z) :=
    Summable.of_norm_bounded hu (fun n => sunStep_bound n hz)
  exact (norm_tsum_le_tsum_norm hw.norm).trans
    (hw.norm.tsum_le_tsum (fun n => sunStep_bound n hz) hu)




end DotsKai

end

end

-- KaiSunMajor
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraCone
set_option maxHeartbeats 460000

def sunLevel (r : ℝ) (s : ℂ) := 1+|r|+‖s‖
def sunAmp (P : ℝ) := amplitude (Real.exp P)
def sunFee (P : ℝ) := 20*sunAmp P*Real.exp P^2 + 16*sunAmp P + 8*sunAmp P

theorem sunLevel_ge (r : ℝ) (s : ℂ) : 1 ≤ sunLevel r s := by
  unfold sunLevel
  linarith [abs_nonneg r,norm_nonneg s]

theorem sunAmp_nn (P : ℝ) : 0 ≤ sunAmp P := by unfold sunAmp amplitude; positivity
theorem sunFee_nn (P : ℝ) : 0 ≤ sunFee P := by
  have h := sunAmp_nn P
  unfold sunFee
  positivity

theorem sunAmp_le (hP : 0 < P) (r : ℝ) (hs : s ∈ sunStrip) :
    ‖average (Real.exp P) (Real.exp (-P)) r s‖ ≤ sunAmp P := by
  have hc : 1 ≤ Real.exp P := Real.one_le_exp hP.le
  have ht : 1/Real.exp P = Real.exp (-P) := by rw [one_div,Real.exp_neg]
  have hv : Real.exp (-P) ≤ Real.exp P := Real.exp_le_exp.mpr (by linarith)
  exact average_bound hc (ht.le.trans hv) le_rfl ht.le hv r hs.1.le hs.2.le

theorem sunExp_bd (r : ℝ) (s : ℂ) :
    ‖exponent r s‖ ≤ 2*sunLevel r s ∧ ‖1 - exponent r s‖ ≤ 2*sunLevel r s := by
  have hh := norm_sub_le (2*s) (Complex.I*(r:ℂ))
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat] at hh
  have h' := norm_sub_le (1:ℂ) (2*s-Complex.I*(r:ℂ))
  rw [norm_one] at h'
  unfold exponent sunLevel
  constructor <;> linarith [abs_nonneg r]

theorem sunBudget_bd (P r : ℝ) (s : ℂ) :
    G5.AstraCone.budget (Real.exp P) r s ≤ sunFee P * sunLevel r s ^ 2 := by
  obtain ⟨h₁,h₂⟩ := sunExp_bd r s
  have hg := sunLevel_ge r s
  have he : 0 ≤ sunLevel r s := zero_le_one.trans hg
  have ha := sunAmp_nn P
  unfold G5.AstraCone.budget loss frequency
  change 5*(sunAmp P*(2*(Real.exp P*sunLevel r s))^2) +
      4*‖1-exponent r s‖*‖exponent r s‖*sunAmp P + 2*‖exponent r s‖*(2*sunAmp P) ≤ _
  calc
    _ ≤ 5*(sunAmp P*(2*(Real.exp P*sunLevel r s))^2) +
      4*(2*sunLevel r s)*(2*sunLevel r s)*sunAmp P + 2*(2*sunLevel r s)*(2*sunAmp P) := by
      gcongr
    _ ≤ 5*(sunAmp P*(2*(Real.exp P*sunLevel r s))^2) +
      4*(2*sunLevel r s)*(2*sunLevel r s)*sunAmp P +
      2*(2*sunLevel r s)*(2*sunAmp P)*sunLevel r s := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hg)
    _ = _ := by unfold sunFee; ring

theorem sunTail_bound {a b : ℝ} (hP : 0 < P) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) (hs : s ∈ sunCore) :
    ‖sunTail P r a b s‖ ≤ (sunFee P * sunCost) * sunLevel r s ^ 2 := by
  have hw := sunCore_inside hs
  have hB := sunFee_nn P
  have hf := sun_summable hP ha hb r hw.1 hw.2.le
  have hd := (summable_nat_add_iff 1).mpr sunDecay_sum
  have hh : ∑' n : ℕ, sunDecay (n+1) ≤ sunCost := by
    rw [sunCost,sunDecay_sum.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (by unfold sunDecay; positivity)
  unfold sunTail
  refine (norm_tsum_le_tsum_norm hf.norm).trans
    ((hf.norm.tsum_le_tsum (g:= fun n => (sunFee P * sunLevel r s ^ 2)*sunDecay (n+1))
      ?_ (hd.mul_left _)).trans ?_)
  · intro n
    refine (sun_remainder hP ha hb r hw.1 hw.2.le n).trans ?_
    refine mul_le_mul (sunBudget_bd _ _ _) ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n)
      (by linarith [hs.1] : -2*s.re-1 ≤ -(1:ℝ)/16-1)
  · rw [tsum_mul_left]
    calc
      _ ≤ sunFee P * sunLevel r s ^ 2 * sunCost := by gcongr
      _ = _ := by ring

theorem sunZeta_pair (r : ℝ) (hs : (9:ℝ)/16 ≤ s.re) :
    ‖riemannZeta₁ (exponent r s)‖ ≤ (1+4*sunCost) * sunLevel r s ^ 2 ∧
    ‖riemannZeta₀ (exponent r s-1)‖ ≤ 2*sunCost * sunLevel r s ^ 2 := by
  have hc := sunCost_pos
  have ht := sunLevel_ge r s
  have hl : sunLevel r s ≤ sunLevel r s ^ 2 := by nlinarith
  have hp : 0 ≤ sunLevel r s := zero_le_one.trans ht
  obtain ⟨h₁,h₂⟩ := sunExp_bd r s
  rw [norm_sub_rev] at h₂
  have hz : 1/16 < (exponent r s).re := by rw [exponent_re]; linarith
  have hz' : 1/16 < (exponent r s-1).re := by rw [Complex.sub_re,Complex.one_re,exponent_re]; linarith
  constructor
  · rw [riemannZeta₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    calc
      _ ≤ 1 + (2*sunLevel r s) * ((2*sunLevel r s)*sunCost) := by
        exact add_le_add le_rfl (mul_le_mul h₂ ((sun_zeta_growth hz).trans
          (mul_le_mul_of_nonneg_right h₁ hc)) (norm_nonneg _) (by positivity))
      _ ≤ _ := by linarith
  · calc
      _ ≤ (2*sunLevel r s)*sunCost :=
        (sun_zeta_growth hz').trans (mul_le_mul_of_nonneg_right h₂ hc)
      _ ≤ 2*sunLevel r s^2*sunCost := by gcongr
      _ = _ := by ring

theorem sunScale_bd (hm : 0 < m) (hc : c ≠ 0) (r : ℝ) (hs : 0 ≤ s.re) :
    ‖sunScale c (sunBase m c) r s‖ ≤ 1 := by
  have hn : (1:ℝ) ≤ Ideal.absNorm c := by
    exact_mod_cast (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc))
  have hh : (Ideal.absNorm c:ℝ) ≤ sunBase m c := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.zero_le _) hm :
      Ideal.absNorm c ≤ m * Ideal.absNorm c)
  have hl := Real.log_nonneg hn
  have ht := Real.log_le_log (zero_lt_one.trans_le hn) hh
  rw [sunScale,sunPow,sunPow,norm_mul,Complex.norm_exp,Complex.norm_exp,←Real.exp_add,
    Real.exp_le_one_iff]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    Complex.sub_re,Complex.I_re,mul_zero,zero_sub,
    show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hs,mul_nonneg hl hs]

/-- Do not lose inverse lattice spacing to the fourth power at n=0.
With its true prefactor this term is one actual ideal weight. -/
theorem sunZero_bd (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r)
    (a : SunCell σ τ P c (sunBase m c)) (hs : 0 ≤ s.re) :
    ‖sunScale c (sunBase m c) r s * sunColor σ c m Ψ r a.val *
      diagonal (Real.exp P) (Real.exp (-P)) r (αs a) (βs a) s 0‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := a.bounds (sunBase_pos hm hc)
  have he : diagonal (Real.exp P) (Real.exp (-P)) r (αs a) (βs a) s 0 =
      sunTerm (Real.exp P) (Real.exp (-P)) (αs a) (βs a) r s 0 0 := by
    rw [sunTerm,sunPow_eq (sunArg_pos (Real.exp_pos _) ha.1 hb.1 _ _),
      sunPow_eq (sunArg_pos (Real.exp_pos _) ha.1 hb.1 _ _)]
    simp [diagonal,point,sunArg,G5.AstraCone.coord,mul_comm (r:ℂ) Complex.I]
  rw [he,←tiling_eval hp hu hm hc hΨ]
  let v := tiling hu m c a 0 0
  have hh : 1 ≤ (Ideal.absNorm (owner c v.val):ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.property.1.nonzero.2))
  exact (wgt_norm m Ψ s (owner c v.val)).trans
    (inv_le_one_of_one_le₀ (Real.one_le_rpow hh hs))





end DotsKai

end

end

-- KaiSunFamily
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraCone
set_option maxHeartbeats 540000
variable {T : Finset (Ideal (𝓞 E))}

def sunBulk (P : ℝ) := 1 + sunFee P * sunCost + (1+4*sunCost)*2*sunAmp P
def sunVolume (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :=
  ∑ c ∈ T, (Ideal.absNorm c:ℝ)*(sunIndex σ τ P:ℝ)

theorem sunEach (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hc : c ≠ 0) (hΨ : HasRayType σ τ m Ψ χ r)
    (a : SunCell σ τ P c (sunBase m c)) (hs : s ∈ sunCore) (hz : 9/16 ≤ s.re) :
    ‖sunScale c (sunBase m c) r s * sunColor σ c m Ψ r a.val *
      sunSmooth P r (αs a) (βs a) s‖ ≤ sunBulk P * sunLevel r s ^ 2 := by
  let D := sunScale c (sunBase m c) r s * sunColor σ c m Ψ r a.val
  have he := sunCore_inside hs
  have hD : ‖D‖ ≤ 1 := by
    unfold D
    rw [norm_mul]
    exact mul_le_one₀ (sunScale_bd hm hc r he.1.le) (norm_nonneg _)
      ((a.sector hu.1).1.color_le hc m Ψ r)
  obtain ⟨ha,hb⟩ := a.bounds (sunBase_pos hm hc)
  have hh : ‖((αs a + βs a:ℝ):ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (add_nonneg ha.1.le hb.1)]
    linarith [ha.2,hb.2]
  have hf : ‖riemannZeta₁ (exponent r s) * ((αs a+βs a:ℝ):ℂ) *
      average (Real.exp P) (Real.exp (-P)) r s‖ ≤
      ((1+4*sunCost)*sunLevel r s^2)*2*sunAmp P := by
    rw [norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (sunZeta_pair r hz).1 hh (norm_nonneg _) ?_)
      (sunAmp_le hu.1 r he) (norm_nonneg _) ?_
    all_goals have := sunCost_pos; positivity
  have ht := sunLevel_ge r s
  have h₂ : 1 ≤ sunLevel r s ^ 2 := by nlinarith
  unfold sunSmooth
  rw [mul_sub,mul_add]
  refine (norm_sub_le _ _).trans
    ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (sunZero_bd hp hu hm hc hΨ a he.1.le)
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hD).trans
      (sunTail_bound hu.1 ha hb r hs))))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hD).trans hf))).trans ?_
  unfold sunBulk
  linarith

theorem sunCount (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (hc : c ≠ 0) :
    (Nat.card (SunCell σ τ P c (sunBase m c)):ℝ) =
    (Ideal.absNorm c:ℝ)*sunIndex σ τ P*(m:ℝ)^2 := by
  have hn : Nat.card (SunCell σ τ P c (sunBase m c)) =
      Ideal.absNorm c*sunIndex σ τ P*m^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc))
    rw [SunCell.count hE hp hu hm hc,sunBase]; ring
  exact_mod_cast hn

theorem sunMany {ι : Type} [Finite ι] (v : ι → ℂ) (A B : ℂ) (C : ℝ)
    (hv : ∀ i, ‖A * v i * B‖ ≤ C) :
    ‖A * (∑' i, v i) * B‖ ≤ (Nat.card ι:ℝ)*C := by
  let _ : Fintype ι := Fintype.ofFinite _
  rw [tsum_fintype,mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hv i)).trans_eq ?_)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem SunCover.smooth_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : s ∈ sunCore) (hz : 9/16 ≤ s.re) :
    ‖∑ c ∈ T, sunPart σ τ P c m Ψ r s‖ ≤
    sunVolume σ τ P T * (m:ℝ)^2 * (sunBulk P * sunLevel r s ^ 2) := by
  rw [sunVolume,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro c hc
  let _ := SunCell.finite hp hu c (sunBase m c)
  rw [←sunCount hE hp hu hm (hT.1 c hc),sunPart]
  simpa only [mul_one,mul_assoc] using
    sunMany (fun a : SunCell σ τ P c (sunBase m c) =>
      sunColor σ c m Ψ r a.val * sunSmooth P r (αs a) (βs a) s)
      (sunScale c (sunBase m c) r s) 1 (sunBulk P * sunLevel r s ^ 2)
      (fun a => by simpa only [mul_one,mul_assoc] using sunEach hp hu hm (hT.1 c hc) hΨ a hs hz)

theorem SunCover.head_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (Ψ : IFI E →* Circle) (r : ℝ) (hs : s ∈ sunStrip) :
    ‖sunCombined σ τ P T m Ψ r s‖ ≤ sunVolume σ τ P T * (m:ℝ)^2 * sunAmp P := by
  rw [sunCombined,sunVolume,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro c hc
  let _ := SunCell.finite hp hu c (sunBase m c)
  have h := hT.1 c hc
  rw [←sunCount hE hp hu hm h,sunHead]
  refine sunMany _ _ _ _ ?_
  intro a
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (sunScale_bd hm h r hs.1.le)
    (norm_nonneg _) ((a.sector hu.1).1.color_le h m Ψ r))).trans (sunAmp_le hu.1 r hs)




end DotsKai

end

end

-- KaiSunGrowth
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraCone
set_option maxHeartbeats 550000
variable {T : Finset (Ideal (𝓞 E))}

def sunBill (P : ℝ) := sunBulk P + 2*sunCost*sunAmp P + 4*sunAmp P

theorem sunBill_nn (P : ℝ) : 0 ≤ sunBill P := by
  have := sunCost_pos
  have ha := sunAmp_nn P
  have hf := sunFee_nn P
  unfold sunBill sunBulk
  positivity

theorem sunVolume_nn (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :
    0 ≤ sunVolume σ τ P T := Finset.sum_nonneg fun _ _ => by positivity

theorem sunPole_core (r : ℝ) : poleAt r ∈ sunCore := by
  simp [poleAt,sunCore]; norm_num

theorem sunMulti_ge (hp : PlacePair σ τ) (hP : 0 < P) :
    1 ≤ ‖(multiplicity σ τ P:ℂ)‖ := by
  rw [Complex.norm_natCast]
  exact_mod_cast multiplicity_pos hp hP

theorem SunCover.bulk_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : s ∈ sunCore) (hz : 9/16 ≤ s.re) :
    ‖sunBalanced σ τ P T m Ψ r s‖ ≤
    (sunBill P * sunVolume σ τ P T) * (m:ℝ)^2 * sunLevel r s ^ 2 := by
  have he := sunCore_inside hs
  have hα := sunAmp_nn P
  have hV := sunVolume_nn σ τ P T
  have hc := sunCost_pos
  have hh {z : ℂ} (h : z ∈ sunStrip) := hT.head_bd hE hp hu hm Ψ r h
  have hd := sunSlope (sun_head_regular σ τ P T m Ψ r)
    (fun _ ht => hh ht) (sunPole_core r) hs
  have hZ := (norm_mul_le _ _).trans (mul_le_mul (sunZeta_pair r hz).2
    (hh he) (norm_nonneg _) (by positivity))
  have hD : ‖dslope (sunCombined σ τ P T m Ψ r) (poleAt r) s / 2‖ ≤
      4 * sunVolume σ τ P T * (m:ℝ)^2 * sunAmp P * sunLevel r s ^ 2 := by
    rw [norm_div,Complex.norm_ofNat]
    have hg := sunLevel_ge r s
    exact (show ‖dslope (sunCombined σ τ P T m Ψ r) (poleAt r) s‖ / 2 ≤
      4 * sunVolume σ τ P T * (m:ℝ)^2 * sunAmp P from by linarith).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  unfold sunBalanced
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) (sunMulti_ge hp hu.1)).trans ?_
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hT.smooth_bd hE hp hu hm hΨ hs hz) hZ)) hD).trans_eq ?_)
  unfold sunBill
  ring

theorem SunCover.residue_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m) :
    ‖(sunResidue σ τ P T m:ℂ)‖ ≤ sunVolume σ τ P T * (m:ℝ)^2 * sunAmp P := by
  have h := hT.exact_mass hE hp hu hm (sunPrincipal σ τ m)
  rw [ite_eq_left (sunNormOne m E)] at h
  rw [←h,norm_div,norm_mul,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) ?_).trans
    (hT.head_bd hE hp hu hm 1 0 (sunCore_inside (sunPole_core 0)))
  linarith [sunMulti_ge hp hu.1]

/-- The global completion is glued along equality on the nonempty open overlap.
Outside the domain Re s>0 it is just a totalization. -/
def sunFactor (m : ℕ) (Ψ : IFI E →* Circle) (s : ℂ) :=
  if IsNormType m Ψ 0 then s-1 else 1

def sunComplete (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) (m : ℕ)
    (Ψ : IFI E →* Circle) (r : ℝ) (s : ℂ) :=
  if s ∈ sunStrip then
    sunFactor m Ψ s * sunBalanced σ τ P T m Ψ r s +
      (if IsNormType m Ψ 0 then (sunResidue σ τ P T m:ℂ) else 0)
  else sunFactor m Ψ s * HL m Ψ s

theorem sunFactor_ne (m : ℕ) (Ψ : IFI E →* Circle) (hs : 1 < s.re) :
    sunFactor m Ψ s ≠ 0 := by
  unfold sunFactor
  split
  · exact sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ hs)
  · exact one_ne_zero

theorem SunCover.right (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : 1 < s.re) :
    sunComplete σ τ P T m Ψ r s = sunFactor m Ψ s * HL m Ψ s := by
  unfold sunComplete
  split
  · rename_i hi
    rw [hT.balance hE hp hu hm hΨ hs hi.2.le,mul_add]
    have h₀ : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ hs)
    by_cases h : IsNormType m Ψ 0
    · simp only [h,sunFactor,ite_true,← mul_div_assoc,mul_div_cancel_left₀ _ h₀]
    · simp [h]
  · rfl

theorem SunCover.regular_complete (hT : SunCover σ τ T) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (Ψ : IFI E →* Circle) (r : ℝ) :
    DifferentiableOn ℂ (sunComplete σ τ P T m Ψ r) sunStrip := by
  have hf : Differentiable ℂ (sunFactor m Ψ) := by
    by_cases h : IsNormType m Ψ 0
    · have hh : sunFactor m Ψ = (fun z => z-1) := funext fun _ => ite_eq_left h
      rw [hh]; fun_prop
    · have hh : sunFactor m Ψ = (fun _ => 1) := funext fun _ => ite_eq_right h
      rw [hh]; fun_prop
  refine ((hf.differentiableOn.mul (hT.regular hp hu hm Ψ r)).add
    (differentiableOn_const (c := if IsNormType m Ψ 0 then
      (sunResidue σ τ P T m:ℂ) else 0))).congr ?_
  exact fun z hz => ite_eq_left hz

def sunConstant (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :=
  (sunBill P + sunAmp P) * sunVolume σ τ P T

theorem sunConstant_nn (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :
    0 ≤ sunConstant σ τ P T :=
  mul_nonneg (add_nonneg (sunBill_nn P) (sunAmp_nn P)) (sunVolume_nn σ τ P T)

theorem SunCover.complete_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : s ∈ sunCore) (hz : 9/16 ≤ s.re) :
    ‖sunComplete σ τ P T m Ψ r s‖ ≤
    sunConstant σ τ P T * (m:ℝ)^2 * sunLevel r s ^ 3 := by
  have hL := sunLevel_ge r s
  have hv := sunVolume_nn σ τ P T
  have ha := sunAmp_nn P
  have ht : 0 ≤ sunLevel r s := zero_le_one.trans hL
  have h : ‖sunFactor m Ψ s‖ ≤ sunLevel r s := by
    unfold sunFactor
    split
    · refine (norm_sub_le s 1).trans ?_
      rw [norm_one]
      unfold sunLevel
      linarith [abs_nonneg r]
    · rw [norm_one]; exact hL
  have hc : ‖(if IsNormType m Ψ 0 then (sunResidue σ τ P T m:ℂ) else 0)‖ ≤
      sunVolume σ τ P T * (m:ℝ)^2 * sunAmp P * sunLevel r s^3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
    split
    · exact hT.residue_bd hE hp hu hm
    · rw [norm_zero]; positivity
  rw [sunComplete,ite_eq_left (sunCore_inside hs)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h (hT.bulk_bd hE hp hu hm hΨ hs hz) (norm_nonneg _) ht)) hc).trans_eq ?_)
  unfold sunConstant
  ring





end DotsKai

end

end

-- AstraHeckeRemoval
section


/-! Finite Euler-factor removal identities on the actual integral ideals.
Only multiplicativity and absolute convergence are used here. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
  {S : Finset (PrimeIdeal K)} {p : PrimeIdeal K} {I : Ids K} {f : Ids K → ℂ}

def avoids (S : Finset (PrimeIdeal K)) (I : Ids K) : Prop :=
  ∀ p ∈ S, ¬p.val ∣ I

def sift (S : Finset (PrimeIdeal K)) (f : Ids K → ℂ) (I : Ids K) : ℂ :=
  if avoids S I then f I else 0

theorem avoids_mul (hp : p ∉ S) (I : Ids K) :
    avoids S (p.val*I) ↔ avoids S I := by
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_right hd _)
  intro h q hq hd
  rcases q.property.dvd_or_dvd hd with he|he
  · have heq : q=p := Subtype.ext
      (associated_iff_eq.mp ((q.property.dvd_prime_iff_associated p.property).mp he))
    exact hp (heq ▸ hq)
  exact h q hq he

theorem sift_summable (S : Finset (PrimeIdeal K)) (hs : Summable f) :
    Summable (sift S f) := by
  apply Summable.of_norm_bounded hs.norm
  intro I
  unfold sift
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem sift_prime_mul (hp : p ∉ S) (hm : ∀ a b, f (a*b)=f a*f b) :
    ∑' I, (sift S f I - sift (insert p S) f I) =
      f p.val * ∑' I, sift S f I := by
  let r := fun I => sift S f I - sift (insert p S) f I
  have hr : Function.support r ⊆ Set.range (fun x => p.val*x) := by
    intro I hI
    by_contra hh
    have hd : ¬p.val ∣ I := by
      rintro ⟨x,hx⟩
      exact hh ⟨x,hx.symm⟩
    have he : avoids (insert p S) I ↔ avoids S I := by simp [avoids,hd]
    exact hI (by simp [r,sift,he])
  have he (x : Ids K) : r (p.val*x) = f p.val * sift S f x := by
    have hn : ¬avoids (insert p S) (p.val*x) :=
      fun h => h p (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    dsimp only [r]
    simp only [sift,ite_eq_right hn,sub_zero,avoids_mul hp,hm]
    split <;> simp
  change ∑' I, r I = _
  rw [← (mul_right_injective₀ p.property.ne_zero).tsum_eq hr,← tsum_mul_left]
  exact tsum_congr he

theorem finite_removal (S : Finset (PrimeIdeal K)) (hm : ∀ a b, f (a*b)=f a*f b)
    (hs : Summable f) :
    ∑' I, sift S f I = (∏ p ∈ S, (1-f p.val)) * ∑' I, f I := by
  induction S using Finset.induction_on with
  | empty => simp [sift,avoids]
  | @insert p S hp ih =>
    have hh := sift_prime_mul hp hm
    rw [(sift_summable S hs).tsum_sub (sift_summable _ hs)] at hh
    rw [Finset.prod_insert hp,mul_assoc,←ih,sub_mul,one_mul,←hh]
    ring

end G5.AstraHecke




end

end

-- AstraHeckeLimit
section



/-! Deleting all finite sets of prime divisors leaves exactly the unit ideal. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {f : Ids K → ℂ}

theorem prime_factor {I : Ids K} (h0 : I≠0) (h1 : I≠1) :
    ∃ p : PrimeIdeal K, p.val ∣ I := by
  obtain ⟨P,hP,hi⟩ := Ideal.exists_le_maximal I
    (by rw [←Ideal.one_eq_top]; exact h1)
  have hne : P≠⊥ := fun hp => h0 (le_bot_iff.mp (hp ▸ hi))
  exact ⟨⟨P,(Ideal.prime_iff_isPrime hne).mpr hP.isPrime⟩,Ideal.dvd_iff_le.mpr hi⟩

theorem sift_tends (hf : Summable f) (h0 : f 0=0) :
    Tendsto (fun S => ∑' I, sift S f I) atTop (𝓝 (f 1)) := by
  let g (I : Ids K) := if I=1 then f 1 else 0
  have he : ∑' I, g I = f 1 := by
    rw [tsum_eq_single 1 (fun I hi => by simp only [g,ite_eq_right hi])]
    simp [g]
  rw [←he]
  refine tendsto_tsum_of_dominated_convergence hf.norm ?_ ?_
  · intro I
    apply tendsto_const_nhds.congr'
    by_cases hi : I=0
    · exact Eventually.of_forall fun S => by
        rw [hi]; simp only [sift,g,ite_eq_right zero_ne_one,h0,ite_self]
    by_cases hu : I=1
    · exact Eventually.of_forall fun S => by
        have hh : avoids S 1 := fun p _ => p.property.not_dvd_one
        rw [hu]; simp only [g,sift,ite_eq_left hh,ite_true]
    obtain ⟨p,hp⟩ := prime_factor hi hu
    filter_upwards [eventually_ge_atTop ({p} : Finset (PrimeIdeal K))] with S hs
    have hn : ¬avoids S I := fun h => h p (hs (Finset.mem_singleton_self _)) hp
    simp only [g,ite_eq_right hu,sift,ite_eq_right hn]
  exact Eventually.of_forall fun S I => by
    unfold sift
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _

theorem product_limit (hf : Summable f) (h0 : f 0=0) (h1 : f 1=1)
    (hm : ∀ a b, f (a*b)=f a*f b) :
    Tendsto (fun S : Finset (PrimeIdeal K) =>
      (∏ p ∈ S, (1-f p.val)) * ∑' I, f I) atTop (𝓝 1) := by
  have h := sift_tends hf h0
  rw [h1] at h
  exact h.congr fun S => finite_removal S hm hf

end G5.AstraHecke




end

end

-- AstraHeckeLower
section



/-! Unconditional nonvanishing and a lower bound uniform in the character.
The bound follows from the finite Euler removal identity before taking limits. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ} {s : ℂ}

def baseMass (K : Type*) [Field K] [NumberField K] (a : ℝ) : ℝ :=
  ∑' I : Ids K, (absNorm I:ℝ)^(-a)

theorem product_upper (hχ : Bounded χ) (hs : 1<s.re)
    (S : Finset (PrimeIdeal K)) :
    ‖∏ p ∈ S, (1-term χ p.val s)‖ ≤ Real.exp (baseMass K s.re) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ S, Real.exp ((absNorm p.val:ℝ)^(-s.re)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p _
      have h := norm_sub_le (1:ℂ) (term χ p.val s)
      rw [norm_one] at h
      linarith [norm_term hχ p.val s, Real.add_one_le_exp ((absNorm p.val:ℝ)^(-s.re))]
    _ ≤ _ := by
      rw [←Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have hi : Function.Injective (fun p : PrimeIdeal K => p.val) := Subtype.val_injective
      have hb := (ideal_converges K hs).sum_le_tsum
        (S.image fun p : PrimeIdeal K => p.val) (fun _ _ => by positivity)
      rw [Finset.sum_image hi.injOn] at hb
      exact hb

theorem L_lower (hχ : Bounded χ) (hs : 1<s.re) :
    1 ≤ Real.exp (baseMass K s.re) * ‖L χ s‖ := by
  have ht := (product_limit (summable_term hχ hs) (term_zero χ s)
    (term_one χ s) (term_mul χ s)).norm
  rw [norm_one] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun S => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (product_upper hχ hs S) (norm_nonneg _)

theorem L_ne_zero (hχ : Bounded χ) (hs : 1<s.re) : L χ s ≠ 0 := by
  intro h
  have hh := L_lower hχ hs
  rw [h,norm_zero,mul_zero] at hh
  exact not_le_of_gt zero_lt_one hh

theorem L_upper (hχ : Bounded χ) (hs : 1<s.re) :
    ‖L χ s‖ ≤ baseMass K s.re :=
  (norm_tsum_le_tsum_norm (summable_term hχ hs).norm).trans
    ((summable_term hχ hs).norm.tsum_le_tsum (fun I => norm_term hχ I s) (ideal_converges K hs))

end G5.AstraHecke




end

end

-- AstraHeckeEnvelope
section


/-! A summable logarithmic majorant uniform on every right half-plane
bounded away from 1. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Complex

def envelope {K : Type*} [Field K] [NumberField K] (a : ℝ) (I : Ids K) :=
  Real.log (absNorm I) * (absNorm I:ℝ)^(-a)

theorem summable_envelope (K : Type*) [Field K] [NumberField K]
    {a : ℝ} (ha : 1<a) : Summable (envelope (K:=K) a) := by
  let ε := (a-1)/2
  have he : 0<ε := by unfold ε; linarith
  have hb : 1<a-ε := by unfold ε; linarith
  refine Summable.of_nonneg_of_le (fun I => mul_nonneg (Real.log_natCast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    ((ideal_converges K hb).mul_left ε⁻¹)
  intro I
  by_cases hn : absNorm I=0
  · rw [envelope,hn,Nat.cast_zero,Real.log_zero,zero_mul]; positivity
  have hN : 0<(absNorm I:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc
    _ ≤ ((absNorm I:ℝ)^ε/ε) * (absNorm I:ℝ)^(-a) :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hN.le he) (by positivity)
    _ = _ := by
      rw [show -(a-ε) = ε + -a by ring,Real.rpow_add hN]
      ring

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ} {s : ℂ}

theorem norm_dterm (hχ : Bounded χ) {a : ℝ} (ha : a ≤ s.re) (I : Ids K) :
    ‖dterm χ I s‖ ≤ envelope a I := by
  rw [dterm,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _),envelope]
  by_cases hn : absNorm I=0
  · rw [hn,Nat.cast_zero,Real.log_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left ((norm_term hχ I s).trans
    (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Nat.pos_of_ne_zero hn : 1≤absNorm I)) (neg_le_neg ha)))
    (Real.log_natCast_nonneg _)

theorem summable_dterm (hχ : Bounded χ) (hs : 1<s.re) :
    Summable (fun I => dterm χ I s) :=
  Summable.of_norm_bounded (summable_envelope K hs) (norm_dterm hχ le_rfl)

end G5.AstraHecke




end

end

-- AstraHeckeDifferentiable
section





/-! Differentiability and limits after deleting finitely many Euler factors. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Filter Complex
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ} {s : ℂ}

def restricted (S : Finset (PrimeIdeal K)) (χ : Ids K →* ℂ) (s : ℂ) :=
  ∑' I, sift S (fun J => term χ J s) I

theorem restricted_empty (χ : Ids K →* ℂ) : restricted ∅ χ = L χ := by
  funext s
  simp [restricted,sift,avoids,L]

theorem derivative_restricted (hχ : Bounded χ) (hs : 1<s.re) (S : Finset (PrimeIdeal K)) :
    HasDerivAt (restricted S χ) (∑' I, sift S (fun J => dterm χ J s) I) s := by
  let a := (1+s.re)/2
  have ha : 1<a := by unfold a; linarith
  have hm : s ∈ {z : ℂ | a<z.re} := by change a<s.re; unfold a; linarith
  have hop : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const continuous_re
  have hcon : IsPreconnected {z : ℂ | a<z.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear a).isPreconnected
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun I z => sift S (fun J => term χ J z) I)
    (g':=fun I z => sift S (fun J => dterm χ J z) I)
    (summable_envelope K ha) hop hcon ?_ ?_ hm
    (sift_summable S (summable_term hχ hs)) hm
  · intro I z _
    by_cases hi : avoids S I
    · simp only [sift,ite_eq_left hi]
      exact derivative_term χ I z
    simp only [sift,ite_eq_right hi]
    exact hasDerivAt_const _ _
  intro I z hz
  by_cases hi : avoids S I
  · rw [sift,ite_eq_left hi]
    exact norm_dterm hχ (le_of_lt hz) I
  rw [sift,ite_eq_right hi,norm_zero]
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem differentiableAt_L (hχ : Bounded χ) (hs : 1<s.re) :
    DifferentiableAt ℂ (L χ) s := by
  rw [←restricted_empty]
  exact (derivative_restricted hχ hs _).differentiableAt

theorem logarithmic_limit (hχ : Bounded χ) (hs : 1<s.re) :
    Tendsto (fun S => logDeriv (restricted S χ) s) atTop (𝓝 0) := by
  have hd := sift_tends (summable_dterm hχ hs)
    (show dterm χ 0 s = 0 by rw [dterm,term_zero,mul_zero])
  have hu := sift_tends (summable_term hχ hs) (term_zero χ s)
  rw [show dterm χ 1 s = 0 by rw [dterm,map_one,Nat.cast_one,Real.log_one,
    ofReal_zero,neg_zero,zero_mul]] at hd
  rw [term_one] at hu
  have hh := hd.div hu one_ne_zero
  rw [zero_div] at hh
  apply hh.congr
  intro S
  change (∑' I, sift S (fun J => dterm χ J s) I) / restricted S χ s =
    logDeriv (restricted S χ) s
  rw [logDeriv,Pi.div_apply,(derivative_restricted hχ hs S).deriv]

end G5.AstraHecke




end

end

-- AstraHeckeLocal
section



/-! One local Euler factor and its exact logarithmic derivative. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Complex
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def localFactor (χ : Ids K →* ℂ) (p : PrimeIdeal K) (s : ℂ) : ℂ :=
  1-term χ p.val s

def geo (z : ℂ) : ℂ := z / (1-z)

def localLog (χ : Ids K →* ℂ) (s : ℂ) (p : PrimeIdeal K) : ℂ :=
  Real.log (absNorm p.val) * geo (term χ p.val s)

variable {χ : Ids K →* ℂ} {s : ℂ}

theorem prime_norm (p : PrimeIdeal K) : 1<absNorm p.val := by
  have h₀ : absNorm p.val≠0 := mt absNorm_eq_zero_iff.mp p.property.ne_zero
  have h₁ : absNorm p.val≠1 := by
    intro he
    have hm := absNorm_eq_one_iff.mp he
    rw [←Ideal.one_eq_top] at hm
    exact p.property.not_dvd_one (by rw [hm])
  omega

theorem term_strict (hχ : Bounded χ) (hs : 1<s.re) (p : PrimeIdeal K) :
    ‖term χ p.val s‖ < 1 :=
  (norm_term hχ p.val s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast prime_norm p) (by linarith))

theorem factor_ne (hχ : Bounded χ) (hs : 1<s.re) (p : PrimeIdeal K) :
    localFactor χ p s ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h).symm
  have hh := term_strict hχ hs p
  rw [he,norm_one] at hh
  exact lt_irrefl _ hh

theorem factor_deriv (χ : Ids K →* ℂ) (s : ℂ) (p : PrimeIdeal K) :
    HasDerivAt (localFactor χ p) ((Real.log (absNorm p.val):ℂ)*term χ p.val s) s := by
  have h := (derivative_term χ p.val s).const_sub (1:ℂ)
  rw [dterm,neg_mul,neg_neg] at h
  exact h

theorem local_logDeriv (χ : Ids K →* ℂ) (s : ℂ) (p : PrimeIdeal K) :
    logDeriv (localFactor χ p) s = localLog χ s p := by
  rw [logDeriv,Pi.div_apply,(factor_deriv χ s p).deriv,localLog,geo,
    localFactor,mul_div_assoc]

end G5.AstraHecke




end

end

-- AstraHeckeEuler
section




/-! The logarithmic derivative is the prime-ideal series in the absolute
convergence half-plane. No Euler product or logarithmic formula is assumed. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Filter Complex Finset
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ} {s : ℂ}

theorem prod_diff (S : Finset (PrimeIdeal K)) :
    DifferentiableAt ℂ (∏ p ∈ S, localFactor χ p) s := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact differentiableAt_const _
  | @insert p S hp ih =>
    rw [prod_insert hp]
    exact (factor_deriv χ s p).differentiableAt.mul ih

theorem restricted_log (hχ : Bounded χ) (hs : 1<s.re) (S : Finset (PrimeIdeal K)) :
    logDeriv (restricted S χ) s = (∑ p ∈ S, localLog χ s p) + logDeriv (L χ) s := by
  have he : restricted S χ =ᶠ[𝓝 s] ((∏ p ∈ S, localFactor χ p) * L χ) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    rw [Pi.mul_apply,Finset.prod_apply]
    exact finite_removal S (term_mul χ z) (summable_term hχ hz)
  have hp : (∏ p ∈ S, localFactor χ p) s ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => factor_ne hχ hs p
  have hh : logDeriv (restricted S χ) s = logDeriv ((∏ p ∈ S, localFactor χ p) * L χ) s := by
    rw [logDeriv,logDeriv,Pi.div_apply,Pi.div_apply,he.deriv_eq,he.self_of_nhds]
  rw [hh,logDeriv_mul s hp (L_ne_zero hχ hs) (prod_diff _) (differentiableAt_L hχ hs),
    logDeriv_prod (fun p _ => factor_ne hχ hs p)
      (fun p _ => (factor_deriv χ s p).differentiableAt)]
  simp only [local_logDeriv]

theorem logDeriv_series (hχ : Bounded χ) (hs : 1<s.re) :
    HasSum (localLog χ s) (-logDeriv (L χ) s) := by
  have hh := (logarithmic_limit hχ hs).sub_const (logDeriv (L χ) s)
  rw [zero_sub] at hh
  change Tendsto (fun S : Finset (PrimeIdeal K) => ∑ p ∈ S, localLog χ s p)
    atTop (𝓝 (-logDeriv (L χ) s))
  exact hh.congr fun S => by rw [restricted_log hχ hs S,add_sub_cancel_right]

end G5.AstraHecke



end

end

-- AstraHeckeGeo
section



/-! The de la Vallée Poussin inequality summed over all positive powers
of a single prime ideal. The factor may vanish at excluded primes. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open Complex

theorem geo_sum {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => (z^(n+1)).re) (geo z).re := by
  have hh := (hasSum_geometric_of_norm_lt_one hz).mul_right z
  rw [mul_comm,← div_eq_mul_inv] at hh
  simpa only [geo,pow_succ] using Complex.hasSum_re hh

theorem geo_nonneg {x : ℝ} {z : ℂ} (hx : 0≤x) (hl : x<1) (hz : ‖z‖≤1) :
    0 ≤ 3*(geo x).re + 4*(geo ((x:ℂ)*z)).re + (geo ((x:ℂ)*z^2)).re := by
  have h0 : ‖(x:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]; exact hl
  have h1 : ‖(x:ℂ)*z‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt h0
  have h2 : ‖(x:ℂ)*z^2‖<1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hz)).trans_lt h0
  have hh := (((geo_sum h0).mul_left 3).add ((geo_sum h1).mul_left 4)).add (geo_sum h2)
  rw [←hh.tsum_eq]
  apply tsum_nonneg
  intro n
  have hm : ‖z^(n+1)‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have he : (z^2)^(n+1) = (z^(n+1))^2 := by rw [←pow_mul,mul_comm, pow_mul]
  have ht := mul_nonneg (pow_nonneg hx (n+1)) (AstraLogDisc.trig_nonneg hm)
  rw [mul_pow,mul_pow,he,← ofReal_pow]
  simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith

end G5.AstraHecke



end

end

-- AstraHeckePhase
section



/-! Angular phases of actual ideal terms on the line Re s=1+η. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Complex AstraLogDisc

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ}

def radiusAt (p : PrimeIdeal K) (η : ℝ) : ℝ :=
  (absNorm p.val:ℝ)^(-(1+η))

def phaseAt (χ : Ids K →* ℂ) (p : PrimeIdeal K) (t : ℝ) : ℂ :=
  χ p.val * (absNorm p.val:ℂ)^(-(t:ℂ)*I)

theorem phaseAt_bound (hχ : Bounded χ) (p : PrimeIdeal K) (t : ℝ) :
    ‖phaseAt χ p t‖≤1 := by
  have hn := lt_trans Nat.zero_lt_one (prime_norm p)
  rw [phaseAt,norm_mul,Complex.norm_natCast_cpow_of_pos hn]
  simpa using hχ p.val

theorem phaseAt_sq (χ : Ids K →* ℂ) (p : PrimeIdeal K) (t : ℝ) :
    phaseAt (χ^2) p (2*t) = phaseAt χ p t ^ 2 := by
  rw [phaseAt,phaseAt,MonoidHom.pow_apply,mul_pow,←Complex.cpow_nat_mul]
  congr 2
  push_cast
  ring

theorem term_factor (χ : Ids K →* ℂ) (p : PrimeIdeal K) (η t : ℝ) :
    term χ p.val (line η t) = (radiusAt p η : ℂ) * phaseAt χ p t := by
  have hn := lt_trans Nat.zero_lt_one (prime_norm p)
  have he : -line η t = ((-(1+η):ℝ):ℂ) + -(t:ℂ)*I := by
    apply Complex.ext <;> simp [line]
  rw [term,ite_eq_right p.property.ne_zero,he,Complex.cpow_add _ _
    (by exact_mod_cast hn.ne'),radiusAt,ofReal_cpow (Nat.cast_nonneg _),ofReal_natCast,
    phaseAt]
  ring

theorem term_base (p : PrimeIdeal K) (η : ℝ) :
    term 1 p.val (line η 0) = (radiusAt p η:ℂ) := by
  rw [term_factor]
  simp [phaseAt]

theorem local_nonneg (hχ : Bounded χ) (p : PrimeIdeal K)
    {η : ℝ} (hη : 0<η) (t : ℝ) :
    0 ≤ 3*(localLog 1 (line η 0) p).re + 4*(localLog χ (line η t) p).re +
      (localLog (χ^2) (line η (2*t)) p).re := by
  have hr : 0≤radiusAt p η := by unfold radiusAt; positivity
  have hv : radiusAt p η < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast prime_norm p) (by linarith)
  have hm := mul_nonneg (Real.log_natCast_nonneg (absNorm p.val))
    (geo_nonneg hr hv (phaseAt_bound hχ p t))
  rw [localLog,localLog,localLog,term_base,term_factor,term_factor,phaseAt_sq]
  simp only [Complex.mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith

end G5.AstraHecke




end

end

-- AstraHeckeThree
section




/-! Three actual ideal logarithmic derivatives, with no analytic input
other than the right half-plane condition. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraHecke
open NumberField Ideal Complex AstraLogDisc
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {χ : Ids K →* ℂ} {η : ℝ}

theorem bounded_one (K : Type*) [Field K] [NumberField K] :
    Bounded (1 : Ids K →* ℂ) := by
  intro I
  change ‖(1:ℂ)‖ ≤ 1
  rw [norm_one]

theorem Bounded.squared (hχ : Bounded χ) : Bounded (χ^2) := by
  intro I
  rw [MonoidHom.pow_apply,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hχ I)

theorem negative_slope (hχ : Bounded χ) (hη : 0<η) (t : ℝ) :
    HasSum (fun p => η * (localLog χ (line η t) p).re) (-slopeAt (L χ) η t) := by
  have hs : 1 < (line η t).re := by rw [line_re]; linarith
  simpa only [slopeAt,neg_re,mul_neg] using
    (Complex.hasSum_re (logDeriv_series hχ hs)).mul_left η

theorem three (hχ : Bounded χ) (hη : 0<η) (t : ℝ) :
    3*slopeAt (L (1 : Ids K →* ℂ)) η 0 +
      4*slopeAt (L χ) η t + slopeAt (L (χ^2)) η (2*t) ≤ 0 := by
  have hh := (((negative_slope (bounded_one K) hη 0).mul_left 3).add
    ((negative_slope hχ hη t).mul_left 4)).add (negative_slope hχ.squared hη (2*t))
  have hn : 0 ≤ 3*(-slopeAt (L (1 : Ids K →* ℂ)) η 0) +
      4*(-slopeAt (L χ) η t) + (-slopeAt (L (χ^2)) η (2*t)) := by
    rw [←hh.tsum_eq]
    apply tsum_nonneg
    intro p
    linarith [mul_nonneg hη.le (local_nonneg hχ p hη t)]
  linarith

theorem ray_three (M : Ids K) (Ψ : FractionalGroup K →* Circle) (hη : 0<η) (t : ℝ) :
    3*slopeAt (L (1 : Ids K →* ℂ)) η 0 +
      4*slopeAt (L (twist M Ψ)) η t + slopeAt (L (twist M (Ψ^2))) η (2*t) ≤ 0 := by
  rw [twist_sq]
  exact three (twist_bound M Ψ) hη t

end G5.AstraHecke





end

end

-- KaiSunWindow
section




open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
set_option maxHeartbeats 520000
variable {T : Finset (Ideal (𝓞 E))} {d t : ℝ}

def sunBaseMass (E : Type) [Field E] [NumberField E] :=
  Real.exp (G5.AstraHecke.baseMass E (17/16))

def sunWindowRate (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :=
  5 + (16 * sunConstant σ τ P T * sunBaseMass E)/Real.log 2

theorem sunCenter_geom (t : ℝ) : 1 < (line (1/16) t).re := by
  norm_num [line_re]

theorem sunWindow_geom {z : ℂ}
    (hz : z ∈ Metric.closedBall (line (1/16) t) (4*(1/8))) :
    z ∈ sunCore ∧ 9/16 ≤ z.re ∧ ‖z‖ ≤ 2 + |t| := by
  have he := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm] at he
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,line_re,abs_le] at ht
  have hc := Complex.norm_le_abs_re_add_abs_im (line (1/16) t)
  rw [line_re,line_im,abs_of_pos (by norm_num : 0 < (1:ℝ) + 1/16)] at hc
  refine ⟨⟨by linarith,by linarith⟩,by linarith,?_⟩
  have hq := norm_add_le (z-line (1/16) t) (line (1/16) t)
  rw [sub_add_cancel] at hq
  linarith

theorem sunWindowRate_pos (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :
    0 < sunWindowRate σ τ P T := by
  have ha := sunConstant_nn σ τ P T
  have hh := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold sunWindowRate sunBaseMass
  positivity

theorem sunFactor_center (m : ℕ) (Ψ : IFI E →* Circle) (t : ℝ) :
    1 ≤ 16 * ‖sunFactor m Ψ (line (1/16) t)‖ := by
  unfold sunFactor
  split
  · have h := Complex.re_le_norm (line (1/16) t-1)
    rw [Complex.sub_re,line_re,Complex.one_re] at h
    linarith
  · norm_num

theorem sunHL_center (m : ℕ) (Ψ : IFI E →* Circle) (t : ℝ) :
    1 ≤ sunBaseMass E * ‖HL m Ψ (line (1/16) t)‖ := by
  rw [HL_eq_Astra]
  have h := G5.AstraHecke.L_lower (G5.AstraHecke.twist_bound (modI E m) Ψ)
    (sunCenter_geom t)
  rw [line_re,show (1:ℝ)+1/16=17/16 by norm_num] at h
  exact h

theorem SunCover.center_bd (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (t : ℝ) :
    1 ≤ 16 * sunBaseMass E * ‖sunComplete σ τ P T m Ψ r (line (1/16) t)‖ := by
  rw [hT.right hE hp hu hm hΨ (sunCenter_geom t),norm_mul]
  have ht := sunHL_center m Ψ t
  have hr := sunFactor_center m Ψ t
  linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hr)]

theorem sunWindowRate_bound (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) (hd : 2 ≤ d) :
    sunConstant σ τ P T * d^2 * d^3 * (16*sunBaseMass E) ≤
    Real.exp (sunWindowRate σ τ P T * Real.log d) := by
  let a := 16 * sunConstant σ τ P T * sunBaseMass E
  have hc := sunConstant_nn σ τ P T
  have ha : 0 ≤ a := by unfold a sunBaseMass; positivity
  have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd' : 0 < d := by linarith
  have ht : a ≤ Real.exp (a / Real.log 2 * Real.log d) := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<2) hd
    have hz := mul_le_mul_of_nonneg_left he (div_nonneg ha hh.le)
    rw [div_mul_cancel₀ _ hh.ne'] at hz
    exact hz.trans (by linarith [Real.add_one_le_exp (a / Real.log 2 * Real.log d)])
  rw [sunWindowRate,add_mul,Real.exp_add,show (5:ℝ)*Real.log d = Real.log (d^5)
    by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ d^5))
  unfold a
  exact le_of_eq (by ring)

/-- One actual budget for the pole-completed functions; d can be
raised for a larger height or a simultaneous squared character. -/
theorem SunCover.controlled (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hm' : (m:ℝ) ≤ d) (hd : 3 + |r| + |t| ≤ d) :
    window (sunComplete σ τ P T m Ψ r) (sunWindowRate σ τ P T * Real.log d) t := by
  have h₂ : 2 ≤ d := by linarith [abs_nonneg r,abs_nonneg t]
  have hp' : 0 < d := by linarith
  have hR (z : ℂ) (hz : 1 < z.re) : sunComplete σ τ P T m Ψ r z ≠ 0 := by
    rw [hT.right hE hp hu hm hΨ hz]
    exact mul_ne_zero (sunFactor_ne m Ψ hz) (HL_ne m Ψ hz)
  refine ⟨by norm_num,mul_pos (sunWindowRate_pos σ τ P T) (Real.log_pos (by linarith)),
      ?_,hR _ (sunCenter_geom t),?_,hR⟩
  · intro z hz
    exact ((hT.regular_complete hp hu hm Ψ r).analyticOnNhd sunStrip_open) z
      (sunCore_inside (sunWindow_geom hz).1)
  intro z hz
  obtain ⟨hc,hg,hh⟩ := sunWindow_geom (Metric.sphere_subset_closedBall hz)
  have hL : sunLevel r z ≤ d := by unfold sunLevel; linarith
  have hn := sunConstant_nn σ τ P T
  have h0 : 0 ≤ sunLevel r z := zero_le_one.trans (sunLevel_ge r z)
  let D := sunConstant σ τ P T * d^2 * d^3
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ sunConstant σ τ P T * (m:ℝ)^2 * sunLevel r z^3 := hT.complete_bd hE hp hu hm hΨ hc hg
    _ ≤ D := by unfold D; gcongr
    _ ≤ D * (16 * sunBaseMass E * ‖sunComplete σ τ P T m Ψ r (line (1/16) t)‖) :=
      le_mul_of_one_le_right hD (hT.center_bd hE hp hu hm hΨ t)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (sunWindowRate_bound σ τ P T h₂) (norm_nonneg _)




end DotsKai

end

end

-- KaiSunCharge
section



open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
set_option maxHeartbeats 500000
variable {T : Finset (Ideal (𝓞 E))} {η t : ℝ}

open G5.AstraHecke in
theorem sunLocal (m : ℕ) (Ψ : IFI E →* Circle) (p : G5.AstraHecke.PrimeIdeal E)
    (hη : 0 < η) (t : ℝ) :
    0 ≤ 3*(G5.AstraHecke.localLog (G5.AstraHecke.twist (modI E m) 1) (line η 0) p).re +
      4*(G5.AstraHecke.localLog (G5.AstraHecke.twist (modI E m) Ψ) (line η t) p).re +
      (G5.AstraHecke.localLog (G5.AstraHecke.twist (modI E m) (Ψ^2)) (line η (2*t)) p).re := by
  by_cases hp : primeTo m p.val
  · have he : G5.AstraHecke.localLog (G5.AstraHecke.twist (modI E m) 1) (line η 0) p =
        G5.AstraHecke.localLog 1 (line η 0) p := by
      rw [G5.AstraHecke.localLog,G5.AstraHecke.localLog,G5.AstraHecke.term,G5.AstraHecke.term,←fm_eq_twist,fm,ite_eq_left hp,sunLiftOne p.property.ne_zero]
      rfl
    rw [he,G5.AstraHecke.twist_sq]
    exact G5.AstraHecke.local_nonneg (G5.AstraHecke.twist_bound (modI E m) Ψ) p hη t
  · simp [G5.AstraHecke.localLog,G5.AstraHecke.geo,G5.AstraHecke.term,←fm_eq_twist,fm,hp]

open G5.AstraHecke in
theorem sunTriple (m : ℕ) (Ψ : IFI E →* Circle) (hη : 0 < η) (t : ℝ) :
    3*slopeAt (HL m (1 : IFI E →* Circle)) η 0 +
      4*slopeAt (HL m Ψ) η t + slopeAt (HL m (Ψ^2)) η (2*t) ≤ 0 := by
  rw [HL_eq_Astra,HL_eq_Astra,HL_eq_Astra]
  have hh := (((G5.AstraHecke.negative_slope (G5.AstraHecke.twist_bound (modI E m) 1) hη 0).mul_left 3).add
    ((G5.AstraHecke.negative_slope (G5.AstraHecke.twist_bound (modI E m) Ψ) hη t).mul_left 4)).add
    (G5.AstraHecke.negative_slope (G5.AstraHecke.twist_bound (modI E m) (Ψ^2)) hη (2*t))
  have hn : 0 ≤ 3*(-slopeAt (G5.AstraHecke.L (G5.AstraHecke.twist (modI E m) 1)) η 0) +
      4*(-slopeAt (G5.AstraHecke.L (G5.AstraHecke.twist (modI E m) Ψ)) η t) +
      (-slopeAt (G5.AstraHecke.L (G5.AstraHecke.twist (modI E m) (Ψ^2))) η (2*t)) := by
    rw [←hh.tsum_eq]
    apply tsum_nonneg
    intro p
    linarith [mul_nonneg hη.le (sunLocal m Ψ p hη t)]
  linarith

def sunCharge (m : ℕ) (Ψ : IFI E →* Circle) (η t : ℝ) :=
  if IsNormType m Ψ 0 then η * G5.AstraLogDisc.kernel η t else 0

theorem sunBaseline (m : ℕ) (E : Type) [Field E] [NumberField E] (hη : 0 < η) :
    sunCharge m (1 : IFI E →* Circle) η 0 = 1 := by
  rw [sunCharge,ite_eq_left (sunNormOne m E),kernel_zero hη,one_div,mul_inv_cancel₀ hη.ne']

theorem sunFactor_diff (m : ℕ) (Ψ : IFI E →* Circle) :
    Differentiable ℂ (sunFactor m Ψ) := by
  by_cases h : IsNormType m Ψ 0
  · have hh : sunFactor m Ψ = (fun z => z-1) := funext fun _ => ite_eq_left h
    rw [hh]; fun_prop
  · have hh : sunFactor m Ψ = (fun _ => 1) := funext fun _ => ite_eq_right h
    rw [hh]; fun_prop

theorem sunFactor_slope (m : ℕ) (Ψ : IFI E →* Circle) (η t : ℝ) :
    slopeAt (sunFactor m Ψ) η t = sunCharge m Ψ η t := by
  unfold sunCharge
  by_cases h : IsNormType m Ψ 0
  · have hh : sunFactor m Ψ = (fun z => z-1) := funext fun _ => ite_eq_left h
    have hj := kernel_value η 0 t 0
    rw [show line 0 0 = 1 by apply Complex.ext <;> simp [line],sub_zero,sub_zero] at hj
    rw [hh,slopeAt,logDeriv,Pi.div_apply,
      ((hasDerivAt_id' (line η t)).sub_const 1).deriv,hj,ite_eq_left h]
  · have hh : sunFactor m Ψ = (fun _ => 1) := funext fun _ => ite_eq_right h
    simp [hh,slopeAt,logDeriv,h]

theorem SunCover.log_hl (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : 1 < s.re) :
    logDeriv (sunComplete σ τ P T m Ψ r) s =
      logDeriv (sunFactor m Ψ) s + logDeriv (HL m Ψ) s := by
  have h : sunComplete σ τ P T m Ψ r =ᶠ[𝓝 s] sunFactor m Ψ * HL m Ψ := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds hs)] with z hz
    exact hT.right hE hp hu hm hΨ hz
  exact (logDeriv_congr_nhds h).eq_of_nhds.trans (logDeriv_mul _
    (sunFactor_ne m Ψ hs) (HL_ne m Ψ hs) (sunFactor_diff m Ψ s)
    (HL_deriv m Ψ hs).differentiableAt)

theorem SunCover.slope (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hη : 0 < η) (t : ℝ) :
    slopeAt (sunComplete σ τ P T m Ψ r) η t =
      sunCharge m Ψ η t + slopeAt (HL m Ψ) η t := by
  have hs : 1 < (line η t).re := by rw [line_re]; linarith
  rw [← sunFactor_slope,slopeAt,hT.log_hl hE hp hu hm hΨ hs,Complex.add_re,mul_add]
  rfl

/-- All three Euler terms remove the same bad primes. -/
theorem SunCover.triad (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hη : 0 < η) (t : ℝ) :
    3*slopeAt (sunComplete σ τ P T m 1 0) η 0 +
    4*slopeAt (sunComplete σ τ P T m Ψ r) η t +
      slopeAt (sunComplete σ τ P T m (Ψ^2) (2*r)) η (2*t) ≤
    3 + 4*sunCharge m Ψ η t + sunCharge m (Ψ^2) η (2*t) := by
  have hh := sunTriple m Ψ hη t
  rw [hT.slope hE hp hu hm (sunPrincipal σ τ m) hη,
    hT.slope hE hp hu hm hΨ hη,hT.slope hE hp hu hm hΨ.squared hη,sunBaseline m E hη]
  linarith




end DotsKai

end

end

-- KaiSunMirror
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
set_option maxHeartbeats 500000
variable {T : Finset (Ideal (𝓞 E))}

theorem sunIdentity {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f sunStrip) (hg : DifferentiableOn ℂ g sunStrip)
    (he : ∀ z : ℂ, 1 < z.re → f z = g z) : Set.EqOn f g sunStrip := by
  have h : f =ᶠ[𝓝 (3/2:ℂ)] g := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1 < (3/2:ℂ).re))] with z hz
    exact he z hz
  have hcv : Convex ℝ sunStrip :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)
  exact (hf.analyticOnNhd sunStrip_open).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd sunStrip_open) hcv.isPreconnected
    (show (3/2:ℂ) ∈ sunStrip by norm_num [sunStrip]) h

theorem sunRealFM (h : IsNormType m (Ψ^2) 0) (I : Ideal (𝓞 E)) :
    conj (fm m Ψ I) = fm m Ψ I := by
  by_cases hi : I = 0
  · simp [fm,hi,lifted]
  unfold fm
  split
  · rename_i ht
    rcases sq_eq_one_iff.mp (sunLiftTwo h hi ht) with ho|ho
    · rw [ho,map_one]
    · rw [ho,map_neg,map_one]
  · rw [map_zero]

theorem sunRealHL (h : IsNormType m (Ψ^2) 0) (s : ℂ) :
    conj (HL m Ψ s) = HL m Ψ (conj s) := by
  rw [HL,HL,Complex.conj_tsum]
  apply tsum_congr
  intro I
  rw [wgt,wgt,map_mul,sunRealFM h,←Complex.exp_conj,map_mul,map_neg,logN,
    Complex.conj_ofReal]

theorem SunCover.mirror (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (h : IsNormType m (Ψ^2) 0) (hs : s ∈ sunStrip) :
    sunComplete σ τ P T m Ψ r (conj s) = conj (sunComplete σ τ P T m Ψ r s) := by
  let f := sunComplete σ τ P T m Ψ r
  have hd := hT.regular_complete hp hu hm Ψ r
  have had : DifferentiableOn ℂ (conj ∘ f ∘ conj) sunStrip := by
    intro z hz
    have ha := hd.differentiableAt (sunStrip_open.mem_nhds (show conj z ∈ sunStrip from hz))
    exact (differentiableAt_conj_conj_iff.mpr ha).differentiableWithinAt
  have hi : Set.EqOn (conj ∘ f ∘ conj) f sunStrip := by
    refine sunIdentity had hd ?_
    intro z hz
    have hb : 1 < (conj z).re := hz
    simp only [Function.comp_apply,f,hT.right hE hp hu hm hΨ hb,hT.right hE hp hu hm hΨ hz,
      map_mul,sunRealHL h,starRingEnd_self_apply]
    by_cases hc : IsNormType m Ψ 0 <;> simp [sunFactor,hc]
  have hh : conj (f (conj s)) = f s := hi hs
  simpa only [starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) hh

theorem SunCover.one_ne (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (h : IsNormType m (Ψ^2) 0) :
    sunComplete σ τ P T m Ψ r 1 ≠ 0 := by
  by_cases he : IsNormType m Ψ 0
  · have hh : (1:ℂ) ∈ sunStrip := by norm_num [sunStrip]
    have hn := hT.residue_pos hE hp hu hm
    simpa only [sunComplete,ite_eq_left hh,sunFactor,ite_eq_left he,sub_self,
      zero_mul,zero_add,ne_eq,Complex.ofReal_eq_zero] using hn.ne'
  · refine real_value_ne hE hp hm h (hT.regular_complete hp hu hm Ψ r) ?_
    intro z hz _
    rw [hT.right hE hp hu hm hΨ hz,sunFactor,ite_eq_right he,one_mul]

theorem sunConjPoint (δ t : ℝ) : conj (line (-δ) t) = line (-δ) (-t) := by
  apply Complex.ext <;> simp [line]




end DotsKai

end

end

-- KaiSunZone
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
set_option maxHeartbeats 470000
variable {T : Finset (Ideal (𝓞 E))} {d η t δ : ℝ}

/-- A budget per fixed field/pair/period/transversal, independent of
the varying true modulus and both frequencies. -/
def sunWidth (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :=
  min (Real.log 2 / 128) (1/(64*896*sunWindowRate σ τ P T))

theorem sunWidth_pos (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :
    0 < sunWidth σ τ P T := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hr := sunWindowRate_pos σ τ P T
  unfold sunWidth
  positivity

theorem sunWidth_le (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (hd : 2 ≤ d) :
    let η := sunWidth σ τ P T / Real.log d
    0 < η ∧ η ≤ 1/128 ∧ 896*η*(sunWindowRate σ τ P T * Real.log d) ≤ 1/64 := by
  have hn := Real.log_pos (by linarith : 1 < d)
  have hr := sunWindowRate_pos σ τ P T
  have h₁ : sunWidth σ τ P T ≤ Real.log 2 / 128 := min_le_left _ _
  have h₂ : sunWidth σ τ P T ≤ 1/(64*896*sunWindowRate σ τ P T) := min_le_right _ _
  have h₃ := (le_div_iff₀ (by positivity : 0<64*896*sunWindowRate σ τ P T)).mp h₂
  dsimp only
  refine ⟨div_pos (sunWidth_pos σ τ P T) hn,(div_le_iff₀ hn).mpr ?_,?_⟩
  · linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hd]
  rw [show 896*(sunWidth σ τ P T/Real.log d)*(sunWindowRate σ τ P T * Real.log d) =
    896*sunWidth σ τ P T*sunWindowRate σ τ P T by field_simp]
  linarith

theorem SunCover.force_real (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hn : ¬ IsNormType m Ψ 0)
    (hm' : (m:ℝ) ≤ d) (hd : 3 + 2*|r| + 2*|t| ≤ d)
    (hη : 0 < η) (hs : η ≤ 1/128)
    (hb : 896*η*(sunWindowRate σ τ P T * Real.log d) ≤ 1/64)
    (hδ : 0 ≤ δ) (hd' : δ ≤ η/8)
    (hz : sunComplete σ τ P T m Ψ r (line (-δ) t) = 0) :
    IsNormType m (Ψ^2) 0 ∧ t = 0 ∧ 0 < δ := by
  have hF := hT.controlled hE hp hu hm (sunPrincipal σ τ m) hm' (t:=0)
    (by rw [abs_zero]; linarith [abs_nonneg r, abs_nonneg t])
  have hf := hT.controlled hE hp hu hm hΨ hm' (t:=t)
    (by linarith [abs_nonneg r, abs_nonneg t])
  have hg := hT.controlled hE hp hu hm hΨ.squared hm' (t:=2*t) (by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact hd)
  have ht := hT.triad hE hp hu hm hΨ hη t
  rw [sunCharge,ite_eq_right hn,mul_zero,add_zero,sunCharge] at ht
  have hc : IsNormType m (Ψ^2) 0 := by
    by_contra h
    rw [ite_eq_right h] at ht
    exact exclude_root hη hs hb hF hf hg (ht.trans (by norm_num)) hδ hd' hz
  rw [ite_eq_left hc] at ht
  have he : line (-δ) t ∈ sunStrip :=
    ⟨by rw [line_re]; linarith, by rw [line_re]; linarith⟩
  have hi : t = 0 := by
    by_contra ht'
    refine exclude_nonreal hη hs hb hF hf hg ht hδ hd' ht' ?_ hz
    intro hz'
    rw [←sunConjPoint,hT.mirror hE hp hu hm hΨ hc he,hz',map_zero]
  refine ⟨hc,hi,lt_of_le_of_ne hδ ?_⟩
  intro h
  rw [←h,hi,show line (-0) 0 = 1 by apply Complex.ext <;> simp [line]] at hz
  exact hT.one_ne hE hp hu hm hΨ hc hz

theorem SunCover.principal_close (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hm' : (m:ℝ) ≤ d) (hd : 3 + 2*|t| ≤ d) (hη : 0 < η)
    (hs : η ≤ 1/128) (hb : 896*η*(sunWindowRate σ τ P T * Real.log d) ≤ 1/64)
    (hδ : 0 ≤ δ) (hd' : δ ≤ η/8)
    (hz : sunComplete σ τ P T m 1 0 (line (-δ) t) = 0) : |t| < 4*η := by
  have hF := hT.controlled hE hp hu hm (sunPrincipal σ τ m) hm' (t:=0)
    (by rw [abs_zero]; linarith [abs_nonneg t])
  have hf := hT.controlled hE hp hu hm (sunPrincipal σ τ m) hm' (t:=t)
    (by rw [abs_zero]; linarith [abs_nonneg t])
  have hg := hT.controlled hE hp hu hm (sunPrincipal σ τ m) hm' (t:=2*t) (by
    rw [abs_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have ht := hT.triad hE hp hu hm (sunPrincipal σ τ m) hη t
  rw [one_pow,mul_zero,sunCharge,ite_eq_left (sunNormOne m E),
    sunCharge,ite_eq_left (sunNormOne m E)] at ht
  exact lt_of_not_ge fun hi => exclude_principal_far hη hs hb hF hf hg ht hδ hd' hi hz

theorem SunCover.nonprincipal_strip (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hn : ¬ IsNormType m Ψ 0)
    (hm' : (m:ℝ) ≤ d) (hd : 3 + 2*|r| + 2*|s.im| ≤ d)
    (hs : 1 - (sunWidth σ τ P T / Real.log d) / 8 ≤ s.re)
    (hz : sunComplete σ τ P T m Ψ r s = 0) :
    IsNormType m (Ψ^2) 0 ∧ χ^2 = 1 ∧ r = 0 ∧ s.im = 0 ∧ s.re < 1 := by
  obtain ⟨hη,he,hb⟩ := sunWidth_le σ τ P T
    (by linarith [abs_nonneg r, abs_nonneg s.im] : 2 ≤ d)
  have hi : s.re ≤ 1 := by
    by_contra! h
    rw [hT.right hE hp hu hm hΨ h] at hz
    exact (mul_ne_zero (sunFactor_ne m Ψ h) (HL_ne m Ψ h)) hz
  have ht : line (-(1-s.re)) s.im = s := by
    apply Complex.ext
    · rw [line_re]; ring
    · rfl
  obtain ⟨hc,ht',hr⟩ := hT.force_real hE hp hu hm hΨ hn hm' hd hη he hb
    (sub_nonneg.mpr hi) (by linarith) (by rw [ht];exact hz)
  exact ⟨hc,(hΨ.quadratic hp hm hc).1,(hΨ.quadratic hp hm hc).2.1,ht',sub_pos.mp hr⟩




end DotsKai

end

end

-- KaiSunRemove
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraHecke
set_option maxHeartbeats 500000
variable {T : Finset (Ideal (𝓞 E))} {k : ℕ}

theorem sunMod_ne (E : Type) [Field E] [NumberField E] (hm : 0 < m) :
    modI E m ≠ 0 := fun h => hm.ne' (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))

theorem sunBadFinite (E : Type) [Field E] [NumberField E] (hk : 0 < k) :
    {p : PrimeIdeal E | p.val ∣ modI E k}.Finite := by
  have hf : {I : Ideal (𝓞 E) | Ideal.absNorm I ≤ Ideal.absNorm (modI E k)}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le _
  refine (hf.preimage (f:=fun p : PrimeIdeal E => p.val) Subtype.val_injective.injOn).subset ?_
  intro p h
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (sunMod_ne E hk)))
    (map_dvd Ideal.absNorm h)

def sunBad (E : Type) [Field E] [NumberField E] {k : ℕ} (hk : 0 < k) :=
  (sunBadFinite E hk).toFinset

theorem sunAvoids (hk : 0 < k) (I : Ideal (𝓞 E)) :
    avoids (sunBad E hk) I ↔ primeTo k I := by
  have he (p : PrimeIdeal E) : p ∈ sunBad E hk ↔ p.val ∣ modI E k :=
    Set.Finite.mem_toFinset _
  constructor
  · intro h
    by_contra hj
    have hx : I ⊔ modI E k ≠ 0 := fun hz =>
      sunMod_ne E hk (le_bot_iff.mp (le_sup_right.trans_eq hz))
    obtain ⟨p,hp⟩ := G5.AstraHecke.prime_factor hx hj
    have hp' := sup_le_iff.mp (Ideal.dvd_iff_le.mp hp)
    exact h p ((he p).mpr (Ideal.dvd_iff_le.mpr hp'.2)) (Ideal.dvd_iff_le.mpr hp'.1)
  · intro h p hp hi
    exact p.property.not_dvd_one (by
      rw [←show I ⊔ modI E k = 1 from h,Ideal.dvd_iff_le]
      exact sup_le (Ideal.dvd_iff_le.mp hi) (Ideal.dvd_iff_le.mp ((he p).mp hp)))

theorem sunBad_mem (hk : 0 < k) (p : PrimeIdeal E) :
    p ∈ sunBad E hk ↔ p.val ∣ modI E k := Set.Finite.mem_toFinset _

theorem sunOld_wgt (hm : 0 < m) (Ψ : IFI E →* Circle) (p : PrimeIdeal E)
    (hp : p ∈ sunBad E hm) (s : ℂ) : wgt m Ψ p.val s = 0 := by
  have hi : ¬primeTo m p.val := fun hh =>
    (sunAvoids hm p.val).mpr hh p hp (dvd_refl _)
  rw [wgt,fm,ite_eq_right hi,zero_mul]

theorem sunBoth (m k : ℕ) (I : Ideal (𝓞 E)) :
    primeTo (m*k) I ↔ primeTo m I ∧ primeTo k I := by
  have h : modI E (m*k) = modI E m * modI E k := by
    rw [modI,modI,modI,gen,gen,gen,Nat.cast_mul,Ideal.span_singleton_mul_span_singleton]
  rw [primeTo,primeTo,primeTo,h,Ideal.one_eq_top]
  constructor
  · intro hi
    exact ⟨top_unique (hi.symm.le.trans (sup_le_sup_left Ideal.mul_le_left _)),
      top_unique (hi.symm.le.trans (sup_le_sup_left Ideal.mul_le_right _))⟩
  rintro ⟨hi,hk⟩
  rw [Ideal.sup_mul_eq_of_coprime_left hi,hk]

def sunProductAt (m : ℕ) (Ψ : IFI E →* Circle) (S : Finset (PrimeIdeal E)) (s : ℂ) :=
  ∏ p ∈ S, (1-wgt m Ψ p.val s)

theorem sunProductAt_diff (m : ℕ) (Ψ : IFI E →* Circle) (S : Finset (PrimeIdeal E)) :
    Differentiable ℂ (sunProductAt m Ψ S) := by
  unfold sunProductAt
  exact Differentiable.fun_finsetProd fun p _ =>
    (differentiable_const _).sub (fun s => (wgt_deriv m Ψ s p.val).differentiableAt)

theorem sunProductAt_ne (m : ℕ) (Ψ : IFI E →* Circle) (S : Finset (PrimeIdeal E))
    (hs : 0 < s.re) : sunProductAt m Ψ S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  have ht : ‖wgt m Ψ p.val s‖ < 1 := by
    refine (wgt_norm m Ψ s p.val).trans_lt (inv_lt_one_of_one_lt₀ ?_)
    exact Real.one_lt_rpow (by exact_mod_cast G5.AstraHecke.prime_norm p) hs
  exact sub_ne_zero.mpr fun hh => ht.ne (by rw [←hh,norm_one])

theorem sunRemove (m : ℕ) (hk : 0 < k) (Ψ : IFI E →* Circle) (hs : 1 < s.re) :
    HL (m*k) Ψ s = sunProductAt m Ψ (sunBad E hk) s * HL m Ψ s := by
  rw [HL,HL,sunProductAt,←finite_removal (sunBad E hk) (wgt_mul m Ψ s)
    (wgt_summable m Ψ hs)]
  apply tsum_congr
  intro I
  rw [G5.AstraHecke.sift,sunAvoids,wgt,fm,sunBoth]
  by_cases h : primeTo k I <;> simp [h,wgt,fm]





end DotsKai

end

end

-- KaiSunPilot
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open G5.AstraLogDisc
set_option maxHeartbeats 500000
variable {T : Finset (Ideal (𝓞 E))} {d η t δ : ℝ}

theorem sunHL_principal (h : IsNormType m Ψ 0) :
    HL m Ψ = HL m (1 : IFI E →* Circle) := by
  funext z
  apply tsum_congr
  intro I
  by_cases hi : I = 0
  · rw [hi,wgt_zero,wgt_zero]
  rw [wgt,wgt,fm,fm]
  by_cases hm : primeTo m I
  · rw [ite_eq_left hm,ite_eq_left hm,h I hi hm,(sunNormOne m E) I hi hm]
  · rw [ite_eq_right hm,ite_eq_right hm]

theorem SunCover.principal_eq (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hn : IsNormType m Ψ 0) :
    Set.EqOn (sunComplete σ τ P T m Ψ r) (sunComplete σ τ P T m 1 0) sunStrip := by
  refine sunIdentity (hT.regular_complete hp hu hm Ψ r)
    (hT.regular_complete hp hu hm 1 0) ?_
  intro z hz
  rw [hT.right hE hp hu hm hΨ hz,hT.right hE hp hu hm (sunPrincipal σ τ m) hz,
    sunFactor,sunFactor,ite_eq_left hn,ite_eq_left (sunNormOne m E),sunHL_principal hn]

theorem SunCover.principal_transfer (hT : SunCover σ τ T)
    (hE : Module.finrank ℚ E = 2) (hp : PlacePair σ τ) (hu : Period σ τ u P)
    (hm : 0 < m) (hs : s ∈ sunStrip) :
    sunComplete σ τ P T m 1 0 s =
      sunProductAt 1 1 (sunBad E hm) s * sunComplete σ τ P T 1 1 0 s := by
  refine sunIdentity (hT.regular_complete hp hu hm 1 0)
    ((sunProductAt_diff 1 1 (sunBad E hm)).differentiableOn.mul
      (hT.regular_complete hp hu one_pos 1 0)) ?_ hs
  intro z hz
  have he := sunRemove 1 hm (1 : IFI E →* Circle) hz
  rw [one_mul] at he
  rw [hT.right hE hp hu hm (sunPrincipal σ τ m) hz,Pi.mul_apply,
    hT.right hE hp hu one_pos (sunPrincipal σ τ 1) hz,he,sunFactor,sunFactor,
    ite_eq_left (sunNormOne m E),ite_eq_left (sunNormOne 1 E)]
  ring

/-- The disc about one can be fixed before the modulus is chosen. -/
theorem SunCover.pilot (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ), 0 < m → ∀ z : ℂ, z ∈ sunStrip →
      ‖z-1‖ < ε → sunComplete σ τ P T m 1 0 z ≠ 0 := by
  have h1 : IsNormType 1 ((1 : IFI E →* Circle)^2) 0 := by
    rw [one_pow]; exact sunNormOne 1 E
  have ht := hT.one_ne hE hp hu one_pos (sunPrincipal σ τ 1) h1
  have hc := (hT.regular_complete hp hu one_pos 1 0).continuousOn.continuousAt
    (sunStrip_open.mem_nhds (show (1:ℂ) ∈ sunStrip by norm_num [sunStrip]))
  have hn : {z : ℂ | sunComplete σ τ P T 1 1 0 z ≠ 0} ∈ 𝓝 (1:ℂ) :=
    hc.eventually_ne ht
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε,he,fun m hm z hz hw => ?_⟩
  rw [hT.principal_transfer hE hp hu hm hz]
  exact mul_ne_zero (sunProductAt_ne _ _ _ hz.1) (hh (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hw)))

/-- One constant for the whole family including the principal characters.
Every zero in the indicated strip is strictly real and exceptional of
quadratic type. This does not yet exclude such exceptional real zeros. -/
theorem SunCover.strip (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ sunWidth σ τ P T ∧
      ∀ {m : ℕ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r d : ℝ} {s : ℂ},
        0 < m → HasRayType σ τ m Ψ χ r → (m:ℝ) ≤ d → 3+2*|r|+2*|s.im| ≤ d →
        1-(b/Real.log d)/8 ≤ s.re → sunComplete σ τ P T m Ψ r s = 0 →
        ¬IsNormType m Ψ 0 ∧ IsNormType m (Ψ^2) 0 ∧ χ^2 = 1 ∧
          r = 0 ∧ s.im = 0 ∧ s.re < 1 := by
  obtain ⟨ε,he,hn⟩ := hT.pilot hE hp hu
  let b := min (sunWidth σ τ P T) (ε*Real.log 2/5)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hb : 0 < b := lt_min (sunWidth_pos σ τ P T) (by positivity)
  have hw : b ≤ sunWidth σ τ P T := min_le_left _ _
  refine ⟨b,hb,hw,?_⟩
  intro m Ψ χ r d s hm hΨ hm' hd hs hz
  have hd2 : 2 ≤ d := by linarith [abs_nonneg r,abs_nonneg s.im]
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hd2
  have hd0 := hl.trans_le hlog
  let η := b/Real.log d
  have hη : 0 < η := div_pos hb hd0
  have hw' : η ≤ sunWidth σ τ P T / Real.log d := div_le_div_of_nonneg_right hw hd0.le
  suffices hnp : ¬ IsNormType m Ψ 0 from
    ⟨hnp,hT.nonprincipal_strip hE hp hu hm hΨ hnp hm' hd
      ((sub_le_sub_left (div_le_div_of_nonneg_right hw' (by norm_num : (0:ℝ)≤8)) 1).trans hs) hz⟩
  intro h
  obtain ⟨_,hc,hr⟩ := sunWidth_le σ τ P T hd2
  have he' := hw'.trans hc
  have h₁ : s.re ≤ 1 := by
    by_contra! h'
    rw [hT.right hE hp hu hm hΨ h'] at hz
    exact (mul_ne_zero (sunFactor_ne m Ψ h') (HL_ne m Ψ h')) hz
  have hδ : 1-s.re ≤ η/8 := by change 1-η/8 ≤ s.re at hs; linarith
  have hi : s ∈ sunStrip := ⟨by linarith,by linarith⟩
  rw [hT.principal_eq hE hp hu hm hΨ h hi] at hz
  have ht : line (-(1-s.re)) s.im = s := by
    apply Complex.ext
    · rw [line_re]; ring
    · rfl
  have hr' := sunWindowRate_pos σ τ P T
  have h₂ := hT.principal_close hE hp hu hm hm' (t:=s.im)
    (by linarith [abs_nonneg r]) hη he'
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤896))
      (mul_pos hr' hd0).le).trans hr)
    (sub_nonneg.mpr h₁) hδ (by rw [ht]; exact hz)
  have h₃ : η ≤ ε/5 := (div_le_iff₀ hd0).mpr (calc
    b ≤ ε*Real.log 2/5 := min_le_right _ _
    _ ≤ ε/5*Real.log d := by linarith [mul_le_mul_of_nonneg_left hlog he.le])
  refine hn m hm s hi ?_ hz
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith






end DotsKai

end

end

-- KaiSunLocal
section




noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsKai
open DotsSiegel

/-- Local-disc adaptation of the all-order interpolation proof in DotsSiegelInterp.
Our true functions need not be entire. -/
abbrev sunHolomorphicFour (D : ℂ → ℂ) := DifferentiableOn ℂ D (ball 2 4)

theorem sunC_norm {D : ℂ → ℂ} {R M : ℝ} (hD : sunHolomorphicFour D) (hR : 0 < R) (hR4 : R < 4)
    (hm : ∀ z ∈ sphere (2:ℂ) R, ‖D z‖ ≤ M) (n : ℕ) :
    ‖c D n‖ * R^n ≤ M := by
  have a := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR (hD.diffContOnCl_ball (closedBall_subset_ball hR4)) hm
  rw [c,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_natCast]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm M]
  exact (le_div_iff₀ (by positivity)).mp a

theorem sunC_sum {D : ℂ → ℂ} (hD : sunHolomorphicFour D) (x : ℝ) (hx : 0 ≤ 2-x) (hx4 : 2-x < 4) :
    HasSum (fun n : ℕ => (c D n).re * (2-x)^n) (D x).re := by
  have hh : HasSum (fun n : ℕ => c D n * ((2-x:ℝ) : ℂ)^n) (D x) := by
    have hz : (x:ℂ) ∈ ball (2:ℂ) 4 := by
      rw [mem_ball_iff_norm,←ofReal_ofNat 2,←ofReal_sub,norm_real,Real.norm_eq_abs,
        abs_of_nonpos (by linarith : x - 2 ≤ 0)]
      linarith
    refine (hasSum_taylorSeries_on_ball hD hz).congr_fun fun n => ?_
    rw [c,smul_eq_mul,smul_eq_mul,ofReal_sub,ofReal_ofNat,
      show (x:ℂ)-2=(-1)*(2-(x:ℂ)) by ring,mul_pow]
    ring
  simpa only [← ofReal_pow, mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using hasSum_re hh

/-- No cutoff in Taylor order: interpolate the coefficient lower bound
from arithmetic positivity with the upper bound from Cauchy's estimate. -/
theorem sunInterp {D : ℂ → ℂ} {r x A M W : ℝ} (hD : sunHolomorphicFour D)
    (hx : 0 ≤ 2-x) (hr : 2-x < r) (hr4 : r^2 < 4)
    (hm : ∀ z ∈ sphere (2:ℂ) (r^2), ‖D z‖ ≤ M)
    (ha : 0 ≤ A) (hw : A ≤ W) (he : A*M ≤ W^2)
    (hs : ∀ n, (if n=0 then 1 else 0) - (c D n).re ≤ A) :
    1 - (D x).re ≤ W*(1 - (2-x)/r)⁻¹ := by
  have hr' : 0 < r := hx.trans_lt hr
  have hw' := ha.trans hw
  have hc (n : ℕ) : ((if n=0 then 1 else 0) - (c D n).re) * r^n ≤ W := by
    by_cases h : n=0
    · simpa only [h,pow_zero,mul_one] using (hs n).trans hw
    simp only [h,↓reduceIte,zero_sub]
    have h1 : -(c D n).re ≤ A := by simpa only [h,↓reduceIte,zero_sub] using hs n
    have h2 : -(c D n).re * (r^2)^n ≤ M :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _ |>.trans (abs_re_le_norm _))
        (by positivity)).trans (sunC_norm hD (sq_pos_of_pos hr') hr4 hm n)
    by_cases hy : 0 ≤ -(c D n).re
    · apply le_of_sq_le_sq _ hw'
      calc
        _ = -(c D n).re * (-(c D n).re * (r^2)^n) := by
          rw [mul_pow,pow_right_comm r 2 n]; ring
        _ ≤ A*M := mul_le_mul h1 h2 (by positivity) ha
        _ ≤ _ := he
    exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hy).le (by positivity)).trans hw'
  have h0 : HasSum (fun n : ℕ => if n = 0 then (1:ℝ) else 0) 1 := by
    simpa only [eq_comm] using hasSum_ite_eq (0:ℕ) (1:ℝ)
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hx hr'.le)
    ((div_lt_one hr').mpr hr)).mul_left W
  refine hasSum_le (fun n => ?_) (h0.sub (sunC_sum hD x hx (by nlinarith))) hg
  have hu := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (div_nonneg hx hr'.le) n)
  rw [mul_assoc,←mul_pow,show r*((2-x)/r)=2-x by field_simp,sub_mul] at hu
  split_ifs at hu ⊢ with hn
  · simpa [hn] using hu
  · simpa using hu

/-- A pair of true zeros and arithmetic coefficient positivity force a quantitative
gap. No truncation in the derivative order and no asymptotic error terms. -/
theorem sunPair_gap {G : ℂ → ℂ} {r M x y : ℝ} (hG : sunHolomorphicFour G) (hr4 : r^2 < 4) (hM : 0 ≤ M)
    (hx : x < 1) (hy : 0 < y) (hy' : y < 1) (hr : 2-x < r) (hs : 2-y < r)
    (hzx : G x=0) (hzy : G y=0)
    (hm : ∀ z ∈ sphere (2:ℂ) (r^2), ‖dslope G 1 z‖ ≤ M)
    (hc : ∀ n, (if n=0 then 1 else 0) - (c (dslope G 1) n).re ≤ ‖G 1‖) :
    1 ≤ (1-y) * (M*expense r x)^2 := by
  have hr0 : 1 < r := by linarith
  have hD : sunHolomorphicFour (dslope G 1) :=
    fun z hz => ((hG.analyticOnNhd isOpen_ball z hz).dslope 1).differentiableAt.differentiableWithinAt
  have hdm : ‖dslope G 1 y‖ ≤ M := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hD.diffContOnCl_ball (closedBall_subset_ball hr4))
      (fun z hz => hm z (frontier_ball_subset_sphere hz)) (subset_closure ?_)
    rw [mem_ball_iff_norm, ← ofReal_ofNat 2, ← ofReal_sub, norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith : y - 2 < 0)]
    nlinarith
  have hd : 0 ≤ 1-y := by linarith
  have hA : ‖G 1‖ ≤ (1-y)*M := by rw [←zero_norm hy' hzy]; gcongr
  let W := Real.sqrt (1-y) * M
  have hw : ‖G 1‖ ≤ W := by
    apply hA.trans
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith)) hM
  have he : ‖G 1‖ * M ≤ W^2 := by
    unfold W
    rw [mul_pow,Real.sq_sqrt hd,pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hM
  have hT := sunInterp hD (by linarith : 0 ≤ 2-x) hr hr4 hm (norm_nonneg _) hw he hc
  have hf : (dslope G 1 x).re ≤ W*(1-x)⁻¹ := by
    apply (re_le_norm _).trans
    rw [←div_eq_mul_inv,le_div_iff₀ (by linarith),mul_comm,zero_norm hx hzx]
    exact hw
  have hu : 1 ≤ W*expense r x := by unfold expense; rw [mul_add]; linarith
  have hp := pow_le_pow_left₀ zero_le_one hu 2
  simpa only [W,one_pow,mul_assoc,mul_pow,Real.sq_sqrt hd] using hp





end DotsKai

end

end

-- KaiSunBlend
section

noncomputable section
open Finset Filter Complex Metric DotsSiegel
open scoped Classical Topology
namespace DotsKai
set_option autoImplicit false
variable {a r A M B : ℝ} {k : ℕ} {G : ℂ → ℂ}

theorem sunBlend_coeff (hg : sunHolomorphicFour G)
    (ha : 0 < a) (ha' : a < 1) (hr : 1 < r) (hk : (r^3)^(k+1) ≤ a^k*3)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : A^k*M ≤ B^(k+1))
    (hin : ∀ z ∈ sphere (2:ℂ) a, ‖G z‖ ≤ A)
    (hout : ∀ z ∈ sphere (2:ℂ) 3, ‖G z‖ ≤ M) (n : ℕ) :
    ‖c G n‖ * (r^3)^n ≤ B := by
  have hr0 : 0 < r := by linarith
  have hi := sunC_norm hg ha (by linarith) hin n
  have ho := sunC_norm hg (by norm_num : (0:ℝ) < 3) (by norm_num) hout n
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) hB
  calc
    _ = ‖c G n‖^(k+1) * ((r^3)^(k+1))^n := by rw [mul_pow,pow_right_comm (r^3)]
    _ ≤ ‖c G n‖^(k+1) * (a^k*3)^n := by gcongr
    _ = (‖c G n‖*a^n)^k * (‖c G n‖*3^n) := by
      rw [mul_pow (a^k) (3:ℝ), pow_right_comm a k n,pow_succ ‖c G n‖ k, mul_pow]; ring
    _ ≤ A^k*M := mul_le_mul (pow_le_pow_left₀ (by positivity) hi _) ho
      (by positivity) (by positivity)
    _ ≤ B^(k+1) := hb

theorem sunBlend_major (hG : sunHolomorphicFour G)
    (hr : 1 < r) (hr4 : r^2 < 4)
    (hc : ∀ n, ‖c G n‖ * (r^3)^n ≤ B) (z : ℂ) (hz : z ∈ closedBall (2:ℂ) (r^2)) :
    ‖G z‖ ≤ B * (1-r⁻¹)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hz4 := closedBall_subset_ball hr4 hz
  have hh : HasSum (fun n : ℕ => c G n * (2-z)^n) (G z) := by
    refine (hasSum_taylorSeries_on_ball hG hz4).congr_fun fun n => ?_
    rw [c,smul_eq_mul,smul_eq_mul, show z-2=(-1)*(2-z) by ring,mul_pow]
    ring
  refine hh.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
      (inv_lt_one_of_one_lt₀ hr)).mul_left B) (fun n => ?_)
  rw [norm_mul,norm_pow,norm_sub_rev]
  have hv : ‖z-2‖ ≤ r^2 := mem_closedBall_iff_norm.mp hz
  have hh' := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (inv_nonneg.mpr hr0.le) n)
  rw [mul_assoc,←mul_pow,show r^3*r⁻¹=r^2 by field_simp] at hh'
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (norm_nonneg _)).trans hh'


/-- Choose the two fixed radii before any varying modulus or character. -/
theorem sunBlend_radii (k : ℕ) : ∃ a r : ℝ, 0 < a ∧ a < 1 ∧ 1 < r ∧ r^2 < 4 ∧
    (r^3)^(k+1) ≤ a^k*3 := by
  have hc : ContinuousAt (fun x:ℝ => (x^3)^(k+1)) 1 := by fun_prop
  have hd : ContinuousAt (fun x:ℝ => (2-x)^k*3) 1 := by fun_prop
  have he : ∀ᶠ x:ℝ in 𝓝[>] (1:ℝ), 1 < x ∧ x < 3/2 ∧ (x^3)^(k+1) < (2-x)^k*3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (1:ℝ)<3/2)),mem_nhdsWithin_of_mem_nhds
      (hc.eventually_lt hd (by norm_num))] with x hx hx' hh
    exact ⟨hx,hx',hh⟩
  obtain ⟨x,hx,hx',hh⟩ := he.exists
  exact ⟨2-x,x,by linarith,by linarith,hx,by nlinarith,hh.le⟩

/-- A genuine local convexity bound. In the application N=m is the
common modulus; m^8 is the product of four CP17 growth factors. -/
theorem sunBlend (hG : sunHolomorphicFour G)
    (ha : 0 < a) (ha' : a < 1) (hr : 1 < r) (hr4 : r^2 < 4)
    (hk : (r^3)^(k+1) ≤ a^k*3) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {N : ℝ} (hn : 0 ≤ N)
    (hin : ∀ z ∈ sphere (2:ℂ) a, ‖G z‖ ≤ A)
    (hout : ∀ z ∈ sphere (2:ℂ) 3, ‖G z‖ ≤ M*N^8)
    (z : ℂ) (hz : z ∈ closedBall (2:ℂ) (r^2)) :
    ‖G z‖ ≤ ((A^k*M)^((↑(k+1 : ℕ):ℝ)⁻¹) * (1-r⁻¹)⁻¹) * N^(8*((↑(k+1 : ℕ):ℝ)⁻¹)) := by
  let W := (A^k*(M*N^8))^((↑(k+1:ℕ):ℝ)⁻¹)
  have hw : A^k*(M*N^8) ≤ W^(k+1) :=
    (Real.rpow_inv_natCast_pow (by positivity : 0 ≤ A^k*(M*N^8)) (Nat.succ_ne_zero k)).symm.le
  refine (sunBlend_major hG hr hr4
    (sunBlend_coeff hG ha ha' hr hk hA (show 0 ≤ W by unfold W; positivity) hw hin hout) z hz).trans ?_
  have hp := Real.rpow_natCast_mul hn 8 ((↑(k+1:ℕ):ℝ)⁻¹)
  rw [Nat.cast_ofNat] at hp
  rw [hp]
  unfold W
  rw [←mul_assoc (A^k),Real.mul_rpow (by positivity : 0 ≤ A^k*M) (by positivity)]
  exact le_of_eq (by ring)





end DotsKai

end

end

-- KaiSunQuad
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open scoped ComplexOrder
variable {Ω : IFI E →* Circle}

def sunQuad (m : ℕ) (Ψ Ω : IFI E →* Circle) :=
  sunProduct m Ψ * (sunScaled m Ω 1 * sunScaled m (Ψ*Ω) 1)

def sunFour (m : ℕ) (Ψ Ω : IFI E →* Circle) (i : IP E × ℕ) :=
  sunTotal m Ψ i + (sunWeight m Ω 1 i + sunWeight m (Ψ*Ω) 1 i)

theorem sunLiftProd (Ψ Ω : IFI E →* Circle) (hi : I ≠ 0) :
    lifted (Ψ*Ω) I = lifted Ψ I * lifted Ω I := by
  simp only [lifted,dite_eq_left hi,MonoidHom.mul_apply,Circle.coe_mul]

theorem sunFour_nonneg (hΨ : IsNormType m (Ψ^2) 0) (hΩ : IsNormType m (Ω^2) 0)
    (i : IP E × ℕ) : 0 ≤ sunFour m Ψ Ω i := by
  simp only [sunFour,sunTotal,sunWeight,←add_mul]
  apply mul_nonneg _ (Complex.zero_le_real.mpr (by positivity))
  by_cases h : primeTo m i.1.val
  · have hi := i.1.property.ne_zero
    simp only [ampP,ppWeight,ite_eq_left h,sunLiftOne hi,sunLiftProd _ _ hi,one_pow,
      ←add_mul,mul_pow]
    have hp := mul_nonneg (sunPlus (sunLiftTwo hΨ hi h) (i.2+1))
      (sunPlus (sunLiftTwo hΩ hi h) (i.2+1))
    apply mul_nonneg _ (sunLog_nonneg _)
    convert hp using 1
    ring
  · simp [ampP,ppWeight,h]


theorem sunQuad_ne (m : ℕ) (Ψ Ω : IFI E →* Circle) (hs : s.re < 1/8) :
    sunQuad m Ψ Ω s ≠ 0 := by
  have h (Φ : IFI E →* Circle) := sunScaled_ne m Φ le_rfl hs
  exact mul_ne_zero (mul_ne_zero (h 1) (h Ψ)) (mul_ne_zero (h Ω) (h (Ψ*Ω)))

theorem sunQuad_an (m : ℕ) (Ψ Ω : IFI E →* Circle) :
    AnalyticAt ℂ (sunQuad m Ψ Ω) 0 := by
  have ht : IsOpen {z:ℂ|z.re < 1/8} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hd : DifferentiableOn ℂ (sunQuad m Ψ Ω) {z:ℂ|z.re < 1/8} := by
    intro z hz
    have h (Φ : IFI E →* Circle) :=
      sunScaled_diff m Φ (sunShift_right (d:=1) le_rfl (s:=z) hz)
    exact (((h 1).mul (h Ψ)).mul ((h Ω).mul (h (Ψ*Ω)))).differentiableWithinAt
  exact hd.analyticOnNhd ht _ (by change (0:ℂ).re < 1/8; norm_num)

theorem sunQuad_laplace (m : ℕ) (Ψ Ω : IFI E →* Circle) (s : ℂ) (hs : s.re < 1/8) :
    HasSum (fun i => sunFour m Ψ Ω i * Complex.exp ((sunRate 1 i:ℂ)*s))
      (logDeriv (sunQuad m Ψ Ω) s) := by
  have h (Φ : IFI E →* Circle) := sunScaled_diff m Φ (sunShift_right (d:=1) le_rfl hs)
  have hn (Φ : IFI E →* Circle) := sunScaled_ne m Φ le_rfl hs
  rw [sunQuad,logDeriv_mul (f:=sunProduct m Ψ) (g:=sunScaled m Ω 1 * sunScaled m (Ψ*Ω) 1) s
    (mul_ne_zero (hn 1) (hn Ψ)) (mul_ne_zero (hn Ω) (hn (Ψ*Ω)))
    ((h 1).mul (h Ψ)) ((h Ω).mul (h (Ψ*Ω))),logDeriv_mul _ (hn Ω) (hn (Ψ*Ω))
    (h Ω) (h (Ψ*Ω))]
  simp only [sunFour,add_mul]
  exact (sunProduct_laplace m Ψ s hs).add
    ((sunScaled_laplace m Ω le_rfl s hs).add (sunScaled_laplace m (Ψ*Ω) le_rfl s hs))

theorem sunQuad_log (hΨ : IsNormType m (Ψ^2) 0) (hΩ : IsNormType m (Ω^2) 0)
    (n : ℕ) : 0 ≤ iteratedDeriv n (logDeriv (sunQuad m Ψ Ω)) 0 := by
  have ht := sunMoments (sunFour m Ψ Ω) (sunRate 1) (sunRate_nonneg le_rfl) _
    (sunQuad_laplace m Ψ Ω) n 0 (by norm_num)
  simp only [mul_zero,Complex.exp_zero,mul_one] at ht
  rw [←ht.tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg (sunFour_nonneg hΨ hΩ i)
    (pow_nonneg (Complex.zero_le_real.mpr (sunRate_nonneg le_rfl i)) _)

theorem sunQuad_jet (hΨ : IsNormType m (Ψ^2) 0) (hΩ : IsNormType m (Ω^2) 0)
    (n : ℕ) : 0 ≤ sunJet (sunQuad m Ψ Ω) n := by
  have hf := sunQuad_an m Ψ Ω
  have hn := sunQuad_ne m Ψ Ω (s:=0) (by norm_num)
  exact (sunJet_compare hf hn hf hn (fun j => ⟨sunQuad_log hΨ hΩ j,le_rfl⟩) n).1






end DotsKai

end

end

-- KaiSunAffine
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open scoped ComplexOrder
open DotsSiegel
variable {Ω : IFI E →* Circle}

def sunAff (z : ℂ) := (1/8)*(2-z)
def sunAffArg (z : ℂ) := sunShift 1 (sunAff z)

theorem sunAff_deriv (z : ℂ) : HasDerivAt sunAff (-(1/8)) z := by
  unfold sunAff
  simpa only [mul_neg,mul_one] using ((hasDerivAt_id' z).const_sub 2).const_mul (1/8:ℂ)

@[simp] theorem sunAff_two : sunAff 2 = 0 := by norm_num [sunAff]

theorem sunAff_iter {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (g ∘ sunAff) 2 = (-(1/8))^n * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto sunAff (𝓝 2) (𝓝 0) := by
      simpa only [sunAff_two] using (sunAff_deriv 2).continuousAt.tendsto
    have he : deriv (g ∘ sunAff) =ᶠ[𝓝 2] fun z => (-(1/8)) * (deriv g ∘ sunAff) z := by
      filter_upwards [ht.eventually hg.eventually_analyticAt] with z hz
      rw [(hz.differentiableAt.hasDerivAt.comp z (sunAff_deriv z)).deriv,
        Function.comp_apply,mul_comm]
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field,ih hg.deriv,pow_succ]
    ring

def sunGerm (m : ℕ) (Ψ Ω : IFI E →* Circle) (z : ℂ) :=
  (sunQuad m Ψ Ω ∘ sunAff) z / sunQuad m Ψ Ω 0

theorem sunGerm_an (m : ℕ) (Ψ Ω : IFI E →* Circle) :
    AnalyticAt ℂ (sunGerm m Ψ Ω) 2 := by
  have h : AnalyticAt ℂ (sunQuad m Ψ Ω) (sunAff 2) := by
    rw [sunAff_two]; exact sunQuad_an m Ψ Ω
  have hf : AnalyticAt ℂ sunAff 2 := 
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
  unfold sunGerm
  simp only [div_eq_mul_inv]
  exact ((h.comp hf).mul (analyticAt_const (v := (sunQuad m Ψ Ω 0)⁻¹)))

theorem sunGerm_pos (hΨ : IsNormType m (Ψ^2) 0) (hΩ : IsNormType m (Ω^2) 0)
    (n : ℕ) : (if n=0 then 1 else 0) ≤ (c (sunGerm m Ψ Ω) n).re := by
  have hh := sunQuad_ne m Ψ Ω (s:=0) (by norm_num)
  by_cases hn : n = 0
  · simp [hn,c,sunGerm,hh]
  rw [ite_eq_right hn]
  have ht : c (sunGerm m Ψ Ω) n = ((1/8:ℂ)^n * sunJet (sunQuad m Ψ Ω) n) / n.factorial := by
    unfold sunGerm
    rw [c,sunJet,iteratedDeriv_div_const,sunAff_iter (sunQuad_an _ _ _)]
    rw [← mul_div_assoc,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,mul_div_assoc]
  have hp : 0 ≤ c (sunGerm m Ψ Ω) n := by
    rw [ht]
    apply div_nonneg (mul_nonneg (pow_nonneg (div_nonneg zero_le_one (by exact_mod_cast (show (0:ℕ) ≤ 8 by decide))) _) (sunQuad_jet hΨ hΩ _))
    exact_mod_cast Nat.zero_le _
  exact (Complex.le_def.mp hp).1

theorem sunGerm_sign {G : ℂ → ℂ} (hΨ : IsNormType m (Ψ^2) 0)
    (hΩ : IsNormType m (Ω^2) 0)
    (he : ∀ z : ℂ, 1 < z.re → G z = (z-1)*sunGerm m Ψ Ω z) (n : ℕ) :
    (if n=0 then 1 else 0) - (c (dslope G 1) n).re ≤ ‖G 1‖ := by
  have heq : dslope G 1 =ᶠ[𝓝 (2:ℂ)] fun z => sunGerm m Ψ Ω z - G 1 * (z-1)⁻¹ := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1:ℝ)<(2:ℂ).re by norm_num))] with s hs
    have h : 1 < s.re := hs
    have h' : s-1 ≠ 0 := sub_ne_zero.mpr (fun e => by subst s; simp at h)
    have hv := sub_smul_dslope G 1 s
    rw [smul_eq_mul,he s h] at hv
    apply mul_left_cancel₀ h'
    rw [hv,mul_sub,←mul_assoc,mul_comm (s-1) (G 1),mul_assoc, mul_inv_cancel₀ h', mul_one]
  rw [DotsSiegel.c_sub _ _ (sunGerm_an m Ψ Ω) heq,Complex.sub_re]
  linarith [sunGerm_pos hΨ hΩ n,Complex.re_le_norm (G 1)]





end DotsKai

end

end

-- KaiSunFrame
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

variable {T : Finset (Ideal (𝓞 E))} {Ω : IFI E →* Circle} {χ' : MulChar (Fibre E m) ℂ}

theorem sunAffArg_eq (z : ℂ) : sunAffArg z = 1+(z-1)/8 := by
  simp only [sunAffArg,sunShift,Complex.ofReal_one,sunAff]
  ring

theorem sunAffArg_re (z : ℂ) : (sunAffArg z).re = 1+(z.re-1)/8 := by
  rw [sunAffArg_eq]
  simp

theorem sunAffArg_analytic : Differentiable ℂ sunAffArg := by
  rw [show sunAffArg = fun z => 1+(z-1)/8 from funext sunAffArg_eq]
  fun_prop

theorem sunAffArg_bounds {z : ℂ} (hz : z ∈ Metric.ball (2:ℂ) 4) :
    sunAffArg z ∈ sunCore ∧ 9/16 ≤ (sunAffArg z).re ∧ sunLevel 0 (sunAffArg z) ≤ 3 := by
  have hh : ‖z-2‖ < 4 := mem_ball_iff_norm.mp hz
  have hn := Complex.abs_re_le_norm (z-2)
  rw [Complex.sub_re,show (2:ℂ).re=2 by norm_num,abs_le] at hn
  have hm : ‖sunAffArg z‖ ≤ 2 := by
    rw [sunAffArg_eq,show 1+(z-1)/8=(z-2)/8+(9/8:ℂ) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_div,norm_div]
    norm_num
    linarith
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [sunAffArg_re]; linarith
  · rw [sunAffArg_re]; linarith
  · rw [sunAffArg_re]; linarith
  · rw [sunLevel,abs_zero]; linarith

theorem sunAffArg_inner {a : ℝ} {z : ℂ} (hz : z ∈ Metric.sphere (2:ℂ) a) :
    1+(1-a)/8 ≤ (sunAffArg z).re := by
  have h := neg_le_abs (z-2).re |>.trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,show (2:ℂ).re=2 by norm_num,mem_sphere_iff_norm.mp hz] at h
  rw [sunAffArg_re]; linarith

theorem sunAffArg_point (x : ℝ) : sunAffArg (1-8*(1-x):ℝ) = x := by
  rw [sunAffArg_eq]
  push_cast
  ring

/-- The very same family of four completions as in the normalized right-hand germ.
Only the principal factor contributes a factor s−1. -/
def sunJoint (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (m : ℕ) (Ψ Ω : IFI E →* Circle) (z : ℂ) :=
  (8 / sunQuad m Ψ Ω 0) *
    ((sunComplete σ τ P T m 1 0 (sunAffArg z) * sunComplete σ τ P T m Ψ 0 (sunAffArg z)) *
    (sunComplete σ τ P T m Ω 0 (sunAffArg z) * sunComplete σ τ P T m (Ψ*Ω) 0 (sunAffArg z)))

theorem SunCover.frame_an (hT : SunCover σ τ T) (hp : PlacePair σ τ)
    (hu : Period σ τ u P) (hm : 0 < m) (Ψ Ω : IFI E →* Circle) :
    sunHolomorphicFour (sunJoint σ τ P T m Ψ Ω) := by
  have h (Φ : IFI E →* Circle) : sunHolomorphicFour (sunComplete σ τ P T m Φ 0 ∘ sunAffArg) :=
    (hT.regular_complete hp hu hm Φ 0).comp sunAffArg_analytic.differentiableOn
      (fun _ hz => sunCore_inside (sunAffArg_bounds hz).1)
  exact (differentiableOn_const (8 / sunQuad m Ψ Ω 0)).mul (((h 1).mul (h Ψ)).mul ((h Ω).mul (h (Ψ*Ω))))

theorem HasRayType.real_mul (hΨ : HasRayType σ τ m Ψ χ 0)
    (hΩ : HasRayType σ τ m Ω χ' 0) : HasRayType σ τ m (Ψ*Ω) (χ*χ') 0 := by
  intro a ha
  rw [MonoidHom.mul_apply,Circle.coe_mul,hΨ a ha,hΩ a ha,MulChar.mul_apply,
    zero_mul,wave_zero]
  ring

theorem SunCover.frame_eq (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hΩ : HasRayType σ τ m Ω χ' 0)
    (h₁ : ¬IsNormType m Ψ 0) (h₂ : ¬IsNormType m Ω 0)
    (h₃ : ¬IsNormType m (Ψ*Ω) 0)
    (z : ℂ) (hz : 1 < z.re) :
    sunJoint σ τ P T m Ψ Ω z = (z-1)*sunGerm m Ψ Ω z := by
  have hs : 1 < (sunAffArg z).re := by rw [sunAffArg_re]; linarith
  have hh : sunAffArg z - 1 = (z-1)/8 := by rw [sunAffArg_eq]; ring
  rw [sunJoint, hT.right hE hp hu hm (sunPrincipal σ τ m) hs,
    hT.right hE hp hu hm hΨ hs, hT.right hE hp hu hm hΩ hs,
    hT.right hE hp hu hm (hΨ.real_mul hΩ) hs]
  simp only [sunFactor,ite_eq_left (sunNormOne m E),ite_eq_right h₁,ite_eq_right h₂,
    ite_eq_right h₃,hh]
  change _ = (z-1) * ((HL m 1 (sunAffArg z)*HL m Ψ (sunAffArg z) *
    (HL m Ω (sunAffArg z)*HL m (Ψ*Ω) (sunAffArg z))) / sunQuad m Ψ Ω 0)
  ring

theorem sunJoint_zeroL {z : ℂ} (h : sunComplete σ τ P T m Ψ 0 (sunAffArg z) = 0) :
    sunJoint σ τ P T m Ψ Ω z = 0 := by simp [sunJoint,h]

theorem sunJoint_zeroR {z : ℂ} (h : sunComplete σ τ P T m Ω 0 (sunAffArg z) = 0) :
    sunJoint σ τ P T m Ψ Ω z = 0 := by simp [sunJoint,h]






end DotsKai

end

end

-- KaiSunPrice
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

variable {T : Finset (Ideal (𝓞 E))} {Ω : IFI E →* Circle} {χ' : MulChar (Fibre E m) ℂ}
open G5.AstraHecke

def sunTune (E : Type) [Field E] [NumberField E] :=
  8 * (Real.exp (baseMass E (9/8)))^4
def sunSmall (E : Type) [Field E] [NumberField E] (a : ℝ) :=
  2 * (baseMass E (1+(1-a)/8))^4 * sunTune E
def sunLarge (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :=
  (sunConstant σ τ P T * 3^3)^4 * sunTune E

theorem sunTune_nn (E : Type) [Field E] [NumberField E] : 0 ≤ sunTune E := by
  unfold sunTune; positivity
theorem sunLarge_nn (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) :
    0 ≤ sunLarge σ τ P T := by unfold sunLarge sunTune; positivity
theorem sunSmall_nn (E : Type) [Field E] [NumberField E] (a : ℝ) :
    0 ≤ sunSmall E a := by unfold sunSmall sunTune; positivity

theorem sunUpper {b : ℝ} (hb : 1 < b) (hs : b ≤ s.re)
    (m : ℕ) (Ψ : IFI E →* Circle) :
    ‖HL m Ψ s‖ ≤ baseMass E b := by
  rw [HL_eq_Astra]
  have h := hb.trans_le hs
  refine (L_upper (G5.AstraHecke.twist_bound (modI E m) Ψ) h).trans
    ((ideal_converges E h).tsum_le_tsum ?_ (ideal_converges E hb))
  intro I
  by_cases hn : Ideal.absNorm I = 0
  · rw [hn,Nat.cast_zero,Real.zero_rpow (neg_ne_zero.mpr (show s.re ≠ 0 by linarith)),
      Real.zero_rpow (neg_ne_zero.mpr (show b ≠ 0 by linarith))]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Nat.pos_of_ne_zero hn : 1≤Ideal.absNorm I)) (neg_le_neg hs)

theorem sunTune_cap (m : ℕ) (Ψ Ω : IFI E →* Circle) :
    ‖8 / sunQuad m Ψ Ω 0‖ ≤ sunTune E := by
  let D := Real.exp (baseMass E (9/8))
  have h (Φ : IFI E →* Circle) : ‖sunScaled m Φ 1 0‖⁻¹ ≤ D := by
    have hh : 1 < (sunShift 1 0).re := by rw [sunShift_re]; norm_num
    change ‖HL m Φ (sunShift 1 0)‖⁻¹ ≤ D
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (HL_ne m Φ hh)), HL_eq_Astra]
    have ht := L_lower (G5.AstraHecke.twist_bound (modI E m) Φ) hh
    rw [show (sunShift 1 0).re = 9/8 by rw [sunShift_re]; norm_num] at ht
    exact ht
  have hd : 0 ≤ D := (Real.exp_pos _).le
  have hh (Φ Ξ : IFI E →* Circle) : ‖sunScaled m Φ 1 0 * sunScaled m Ξ 1 0‖⁻¹ ≤ D^2 := by
    rw [norm_mul,mul_inv,pow_two]
    exact mul_le_mul (h Φ) (h Ξ) (by positivity) hd
  rw [norm_div,div_eq_mul_inv,show ‖(8:ℂ)‖ = 8 by norm_num]
  unfold sunTune
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖(sunScaled m (1 : IFI E →* Circle) 1 0 * sunScaled m Ψ 1 0) *
    (sunScaled m Ω 1 0 * sunScaled m (Ψ*Ω) 1 0)‖⁻¹ ≤ D^4
  rw [norm_mul,mul_inv,show D^4=(D^2)*(D^2) by ring]
  exact mul_le_mul (hh 1 Ψ) (hh Ω (Ψ*Ω)) (by positivity) (by positivity)

theorem SunCover.small_cap (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hΩ : HasRayType σ τ m Ω χ' 0)
    (h₁ : ¬ IsNormType m Ψ 0) (h₂ : ¬ IsNormType m Ω 0)
    (h₃ : ¬ IsNormType m (Ψ*Ω) 0)
    {a : ℝ} (ha : a < 1) (z : ℂ) (hz : z ∈ Metric.sphere (2:ℂ) a) :
    ‖sunJoint σ τ P T m Ψ Ω z‖ ≤ sunSmall E a := by
  have hr : 1+(1-a)/8 ≤ (sunAffArg z).re := sunAffArg_inner hz
  have hz' : 1 < z.re := by rw [sunAffArg_re] at hr; linarith
  have hk : ‖z-1‖ ≤ 2 := by
    have ht := norm_add_le (z-2) 1
    rw [mem_sphere_iff_norm.mp hz, norm_one, show z-2+1=z-1 by ring] at ht
    linarith
  let D := baseMass E (1+(1-a)/8)
  have h (Φ : IFI E →* Circle) : ‖HL m Φ (sunAffArg z)‖ ≤ D := sunUpper (by linarith) hr _ _
  have hn := (norm_nonneg _).trans (h Ψ)
  have hb (Φ Ξ : IFI E →* Circle) :
      ‖HL m Φ (sunAffArg z) * HL m Ξ (sunAffArg z)‖ ≤ D^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul (h Φ) (h Ξ) (norm_nonneg _) hn
  have h₄ : ‖sunQuad m Ψ Ω (sunAff z)‖ ≤ D^4 := by
    change ‖(HL m 1 (sunAffArg z)*HL m Ψ (sunAffArg z)) *
      (HL m Ω (sunAffArg z)*HL m (Ψ*Ω) (sunAffArg z))‖ ≤ D^4
    rw [norm_mul,show D^4=D^2*D^2 by ring]
    exact mul_le_mul (hb 1 Ψ) (hb Ω (Ψ*Ω)) (norm_nonneg _) (sq_nonneg _)
  have ht : ‖sunQuad m Ψ Ω 0‖⁻¹ ≤ sunTune E := by
    have hh := sunTune_cap m Ψ Ω
    rw [norm_div,div_eq_mul_inv,show ‖(8:ℂ)‖ = 8 by norm_num] at hh
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans hh
  rw [hT.frame_eq hE hp hu hm hΨ hΩ h₁ h₂ h₃ z hz',sunGerm,Function.comp_apply,
    norm_mul,norm_div,div_eq_mul_inv,sunSmall,mul_assoc]
  exact mul_le_mul hk (mul_le_mul h₄ ht (by positivity) (by positivity))
    (by positivity) (by norm_num)

theorem SunCover.large_cap (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hΩ : HasRayType σ τ m Ω χ' 0)
    (z : ℂ) (hz : z ∈ Metric.sphere (2:ℂ) 3) :
    ‖sunJoint σ τ P T m Ψ Ω z‖ ≤ sunLarge σ τ P T * (m:ℝ)^8 := by
  obtain ⟨hc,he,hn⟩ := sunAffArg_bounds (z:=z) (mem_ball_iff_norm.mpr
    ((mem_sphere_iff_norm.mp hz).trans_lt (by norm_num)))
  let D := sunConstant σ τ P T * (m:ℝ)^2 * 3^3
  let F (Φ : IFI E →* Circle) := sunComplete σ τ P T m Φ 0 (sunAffArg z)
  have h {Φ : IFI E →* Circle} {ξ : MulChar (Fibre E m) ℂ}
      (hΦ : HasRayType σ τ m Φ ξ 0) : ‖F Φ‖ ≤ D := by
    refine (hT.complete_bd hE hp hu hm hΦ hc he).trans ?_
    have hh := sunConstant_nn σ τ P T
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (sunLevel_ge _ _)) hn 3) (by positivity)
  have hd : 0 ≤ D := (norm_nonneg _).trans (h hΨ)
  have hi := h (sunPrincipal σ τ m)
  have h₄ : ‖(F 1 * F Ψ) * (F Ω * F (Ψ*Ω))‖ ≤ D^4 := by
    rw [norm_mul,norm_mul,norm_mul,show D^4=(D*D)*(D*D) by ring]
    exact mul_le_mul (mul_le_mul hi (h hΨ) (norm_nonneg _) hd)
      (mul_le_mul (h hΩ) (h (hΨ.real_mul hΩ)) (norm_nonneg _) hd) (by positivity) (by positivity)
  rw [sunJoint,norm_mul]
  refine (mul_le_mul (sunTune_cap m Ψ Ω) h₄ (norm_nonneg _) (sunTune_nn E)).trans_eq ?_
  unfold sunLarge D
  ring





end DotsKai

end

end

-- KaiSunImpose
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

variable {T : Finset (Ideal (𝓞 E))} {Ω : IFI E →* Circle} {k : ℕ}

theorem HasRayType.impose (hh : HasRayType σ τ m Ψ χ r) (k : ℕ) :
    ∃ χ' : MulChar (Fibre E (m*k)) ℂ, HasRayType σ τ (m*k) Ψ χ' r := by
  have hm : modI E (m*k) ≤ modI E m := by
    rw [modI,modI,gen,gen,Nat.cast_mul,←Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mul_le_left
  let ρ : Fibre E (m*k) →+* Fibre E m := Ideal.Quotient.factor hm
  let g := χ.toUnitHom.comp (Units.map ρ.toMonoidHom)
  refine ⟨MulChar.ofUnitHom g,?_⟩
  intro a ha
  have ha' : admissibleElt σ τ m a := ⟨ha.1,ha.2.1,ha.2.2.map ρ⟩
  have ht : MulChar.ofUnitHom g (redO E (m*k) a) = χ (redO E m a) := by
    change MulChar.ofUnitHom g (redO E (m*k) a) = χ (ρ (redO E (m*k) a))
    obtain ⟨w,hw⟩ := ha.2.2
    rw [←hw,MulChar.ofUnitHom_coe]
    exact MulChar.coe_toUnitHom χ (Units.map ρ.toMonoidHom w)
  rw [ht]
  exact hh a ha'

theorem IsNormType.impose (hh : IsNormType m Ψ 0) (k : ℕ) :
    IsNormType (m*k) Ψ 0 := fun I hi hp => hh I hi ((sunBoth _ _ _).mp hp).1

theorem sunGood_eq (hΨ : IsNormType m (Ψ^2) 0) (h₀ : IsNormType m (Ψ*Ω) 0) :
    HL m Ψ = HL m Ω := by
  funext z
  apply tsum_congr
  intro I
  by_cases hI : I = 0
  · rw [hI,wgt_zero,wgt_zero]
  rw [wgt,wgt,fm,fm]
  by_cases hm : primeTo m I
  · have hp := sunLiftTwo hΨ hI hm
    have hh := h₀ I hI hm
    rw [sunLiftProd _ _ hI,zero_mul,wave_zero] at hh
    have ht : lifted Ψ I = lifted Ω I := by
      apply mul_left_cancel₀ (show lifted Ψ I ≠ 0 from fun h =>
        zero_ne_one (by simpa only [h,zero_mul] using hh))
      exact (pow_two _).symm.trans (hp.trans hh.symm)
    rw [ite_eq_left hm,ite_eq_left hm,ht]
  · rw [ite_eq_right hm,ite_eq_right hm]

theorem SunCover.impose_raw (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m) (hk : 0 < k)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hn : ¬IsNormType m Ψ 0)
    (hs : s ∈ sunStrip) :
    sunComplete σ τ P T (m*k) Ψ 0 s =
      sunFactor (m*k) Ψ s * sunProductAt m Ψ (sunBad E hk) s *
      sunComplete σ τ P T m Ψ 0 s := by
  obtain ⟨χ',hh⟩ := hΨ.impose k
  have hd : Differentiable ℂ (sunFactor (m*k) Ψ) := by
    by_cases h : IsNormType (m*k) Ψ 0
    · rw [show sunFactor (m*k) Ψ = fun z => z-1 from funext fun _ => ite_eq_left h]
      fun_prop
    rw [show sunFactor (m*k) Ψ = fun _ => 1 from funext fun _ => ite_eq_right h]
    fun_prop
  have hr := ((hd.mul (sunProductAt_diff m Ψ (sunBad E hk))).differentiableOn (s:=sunStrip)).mul
    (hT.regular_complete hp hu hm Ψ 0)
  refine sunIdentity (hT.regular_complete hp hu (mul_pos hm hk) Ψ 0) hr ?_ hs
  intro z hz
  rw [Pi.mul_apply,Pi.mul_apply,hT.right hE hp hu (mul_pos hm hk) hh hz,
    hT.right hE hp hu hm hΨ hz, sunRemove m hk Ψ hz, show sunFactor m Ψ z = 1 from ite_eq_right hn]
  ring

/-- No conductor theory needed: if restriction to the good ideals for
the larger modulus were principal, the completed principal function
would vanish at 1. -/
theorem SunCover.impose_not (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m) (hk : 0 < k)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hn : ¬IsNormType m Ψ 0) :
    ¬ IsNormType (m*k) Ψ 0 := by
  intro h
  obtain ⟨χ',hh⟩ := hΨ.impose k
  have h1 : (1:ℂ) ∈ sunStrip := by norm_num [sunStrip]
  obtain ⟨ε,hε,hz⟩ := hT.pilot hE hp hu
  apply hz _ (mul_pos hm hk) 1 h1 (by simpa using hε)
  rw [←hT.principal_eq hE hp hu (mul_pos hm hk) hh h h1,
    hT.impose_raw hE hp hu hm hk hΨ hn h1,sunFactor,ite_eq_left h, sub_self,zero_mul,zero_mul]

theorem SunCover.impose_zero (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m) (hk : 0 < k)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hn : ¬IsNormType m Ψ 0)
    (hs : s ∈ sunStrip) :
    sunComplete σ τ P T (m*k) Ψ 0 s = 0 ↔ sunComplete σ τ P T m Ψ 0 s = 0 := by
  have hh := hT.impose_not hE hp hu hm hk hΨ hn
  rw [hT.impose_raw hE hp hu hm hk hΨ hn hs,sunFactor,ite_eq_right hh,one_mul,
    mul_eq_zero,or_iff_right (sunProductAt_ne _ _ _ hs.1)]






end DotsKai

end

end

-- KaiSunJoint
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open DotsSiegel
variable {T : Finset (Ideal (𝓞 E))} {Ω : IFI E →* Circle} {χ' : MulChar (Fibre E m) ℂ}
variable {x y : ℝ}

def sunBack (x : ℝ) := 1-8*(1-x)
def sunRadius (r : ℝ) := (r-1)/8
def sunPairCost (k : ℕ) := 8*((↑(k+1:ℕ):ℝ)⁻¹)

/-- Choose the radius and constant *before* the two individual characters
and the common modulus. Neither class is assumed primitive. -/
def sunSeparated (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E)))
    (k : ℕ) (r C : ℝ) : Prop :=
  ∀ {m : ℕ} {Ψ Ω : IFI E →* Circle} {χ χ' : MulChar (Fibre E m) ℂ},
    0 < m → HasRayType σ τ m Ψ χ 0 → HasRayType σ τ m Ω χ' 0 →
    ¬IsNormType m Ψ 0 → ¬IsNormType m Ω 0 → ¬IsNormType m (Ψ*Ω) 0 →
    ∀ z ∈ Metric.sphere (2:ℂ) (r^2), ‖dslope (sunJoint σ τ P T m Ψ Ω) 1 z‖ ≤
      C*(m:ℝ)^(sunPairCost k)

theorem SunCover.separated (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (k : ℕ) :
    ∃ r C : ℝ, 1 < r ∧ r^2 < 4 ∧ 0 < C ∧ sunSeparated σ τ P T k r C := by
  obtain ⟨a,r,ha,ha',hr,hr4,hk⟩ := sunBlend_radii k
  let L := ((sunSmall E a)^k * sunLarge σ τ P T)^((↑(k+1:ℕ):ℝ)⁻¹) * (1-r⁻¹)⁻¹
  refine ⟨r, |2*L/(r^2-1)|+1, hr,hr4,by positivity,?_⟩
  intro m Ψ Ω χ χ' hm hΨ hΩ h₁ h₂ h₃ z hz
  have ht : ∀ v ∈ Metric.closedBall (2:ℂ) (r^2),
      ‖sunJoint σ τ P T m Ψ Ω v‖ ≤ L * (m:ℝ)^(sunPairCost k) :=
    sunBlend (hT.frame_an hp hu hm Ψ Ω) ha ha' hr hr4 hk (sunSmall_nn E a)
      (sunLarge_nn σ τ P T) (Nat.cast_nonneg m)
      (hT.small_cap hE hp hu hm hΨ hΩ h₁ h₂ h₃ ha')
      (hT.large_cap hE hp hu hm hΨ hΩ)
  refine (derivative_border hr ht z hz).trans ?_
  rw [←mul_assoc,←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

/-- Gap between the second zero and 1 in terms of the first character
and its zero, when the product character is nonprincipal. -/
theorem SunCover.paired (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P)
    {k : ℕ} {C : ℝ} (hr : 1 < r) (hr4 : r^2 < 4) (hC : 0 < C)
    (hU : sunSeparated σ τ P T k r C)
    (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hΩ : HasRayType σ τ m Ω χ' 0)
    (h₁ : ¬IsNormType m Ψ 0) (h₂ : ¬IsNormType m Ω 0) (h₃ : ¬IsNormType m (Ψ*Ω) 0)
    (hs : IsNormType m (Ψ^2) 0) (ht : IsNormType m (Ω^2) 0)
    (hx : x < 1) (hx' : 1-x < sunRadius r)
    (hy : y < 1) (hy' : 1-y < sunRadius r)
    (hax : sunComplete σ τ P T m Ψ 0 x = 0)
    (hby : sunComplete σ τ P T m Ω 0 y = 0) :
    1 ≤ (8*(1-y)) * ((C*(m:ℝ)^(sunPairCost k)) * expense r (sunBack x))^2 := by
  have hr2 : r < 2 := by nlinarith
  unfold sunRadius at hx' hy'
  rw [show 8*(1-y) = 1-sunBack y by unfold sunBack;ring]
  refine sunPair_gap (M:=C*(m:ℝ)^(sunPairCost k)) (x:=sunBack x) (y:=sunBack y)
    (hT.frame_an hp hu hm Ψ Ω) hr4 (by positivity)
    (by unfold sunBack; linarith : sunBack x < 1)
    (by unfold sunBack; linarith) (by unfold sunBack; linarith)
    (by unfold sunBack; linarith) (by unfold sunBack; linarith)
    (sunJoint_zeroL ?_) (sunJoint_zeroR ?_) (hU hm hΨ hΩ h₁ h₂ h₃)
    (sunGerm_sign hs ht (hT.frame_eq hE hp hu hm hΨ hΩ h₁ h₂ h₃))
  · rw [sunBack,sunAffArg_point]; exact hax
  · rw [sunBack,sunAffArg_point]; exact hby



end DotsKai

end

end

-- KaiSunAnchor
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open DotsSiegel
variable {T : Finset (Ideal (𝓞 E))} {Ω : IFI E →* Circle}
variable {χ' : MulChar (Fibre E m) ℂ} {k : ℕ} {C : ℝ}

structure SunExc (σ τ : E →+* ℂ) (P : ℝ) (T : Finset (Ideal (𝓞 E))) where
  m : ℕ
  hm : 0 < m
  Ψ : IFI E →* Circle
  χ : MulChar (Fibre E m) ℂ
  ray : HasRayType σ τ m Ψ χ 0
  np : ¬IsNormType m Ψ 0
  sq : IsNormType m (Ψ^2) 0
  x : ℝ
  left : 0 < x
  right : x < 1
  root : sunComplete σ τ P T m Ψ 0 x = 0

theorem SunExc.mem (a : SunExc σ τ P T) : (a.x:ℂ) ∈ sunStrip := by
  change 0 < a.x ∧ a.x < 2
  exact ⟨a.left,lt_trans a.right (by norm_num)⟩

theorem SunCover.same_on (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ 0) (hΩ : HasRayType σ τ m Ω χ' 0)
    (hn : ¬IsNormType m Ψ 0) (hn' : ¬IsNormType m Ω 0)
    (hs : IsNormType m (Ψ^2) 0) (h₀ : IsNormType m (Ψ*Ω) 0) :
    Set.EqOn (sunComplete σ τ P T m Ψ 0) (sunComplete σ τ P T m Ω 0) sunStrip := by
  refine sunIdentity (hT.regular_complete hp hu hm Ψ 0) (hT.regular_complete hp hu hm Ω 0) ?_
  intro z hz
  rw [hT.right hE hp hu hm hΨ hz,hT.right hE hp hu hm hΩ hz,
    sunFactor,sunFactor,ite_eq_right hn,ite_eq_right hn',sunGood_eq hs h₀]

theorem SunCover.same_gap (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (a : SunExc σ τ P T) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : SunExc σ τ P T,
      IsNormType (a.m*z.m) (a.Ψ*z.Ψ) 0 → b ≤ 1-z.x := by
  have ht := hT.one_ne hE hp hu a.hm a.ray a.sq
  have hc := (hT.regular_complete hp hu a.hm a.Ψ 0).continuousOn.continuousAt
    (sunStrip_open.mem_nhds (show (1:ℂ) ∈ sunStrip by norm_num [sunStrip]))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_ne ht)
  refine ⟨ε,hε,?_⟩
  intro z hj
  have h₁ := hT.impose_not hE hp hu a.hm z.hm a.ray a.np
  have h₂ := hT.impose_not hE hp hu z.hm a.hm z.ray z.np
  have hΩ := z.ray.impose a.m
  have hz := (hT.impose_zero hE hp hu z.hm a.hm z.ray z.np z.mem).mpr z.root
  rw [Nat.mul_comm z.m a.m] at h₂ hΩ hz
  obtain ⟨ψ,hψ⟩ := a.ray.impose z.m
  obtain ⟨ω,hω⟩ := hΩ
  have he := hT.same_on hE hp hu (mul_pos a.hm z.hm) hψ hω h₁ h₂
    (a.sq.impose z.m) hj z.mem
  have hz' := (hT.impose_zero hE hp hu a.hm z.hm a.ray a.np z.mem).mp (he.trans hz)
  by_contra! hx
  refine h ?_ hz'
  rw [dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr z.right),neg_sub]
  exact hx

theorem SunCover.distinct_gap (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hr : 1 < r) (hr4 : r^2 < 4)
    (hC : 0 < C) (hU : sunSeparated σ τ P T k r C)
    (a z : SunExc σ τ P T) (ha : 1-a.x < sunRadius r)
    (hz : 1-z.x < sunRadius r) (hj : ¬IsNormType (a.m*z.m) (a.Ψ*z.Ψ) 0) :
    1 ≤ (8*(1-z.x))*((C*((a.m*z.m:ℕ):ℝ)^(sunPairCost k))*expense r (sunBack a.x))^2 := by
  have h₁ := hT.impose_not hE hp hu a.hm z.hm a.ray a.np
  have h₂ := hT.impose_not hE hp hu z.hm a.hm z.ray z.np
  have hΩ := z.ray.impose a.m
  have hs := z.sq.impose a.m
  have hΩz := (hT.impose_zero hE hp hu z.hm a.hm z.ray z.np z.mem).mpr z.root
  rw [Nat.mul_comm z.m a.m] at h₂ hΩ hs hΩz
  obtain ⟨ψ,hψ⟩ := a.ray.impose z.m
  obtain ⟨ω,hω⟩ := hΩ
  exact hT.paired hE hp hu hr hr4 hC hU (mul_pos a.hm z.hm) hψ hω h₁ h₂ hj
    (a.sq.impose z.m) hs a.right ha z.right hz
    ((hT.impose_zero hE hp hu a.hm z.hm a.ray a.np a.mem).mpr a.root) hΩz




end DotsKai

end

end

-- KaiSunSiegel
section

open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset AstraMean.Lattice
noncomputable section
namespace DotsKai
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}


open DotsSiegel
variable {T : Finset (Ideal (𝓞 E))}

theorem sunCost_small {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 2*sunPairCost k ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16/ε)
  refine ⟨k,?_⟩
  have h : 16 < (k:ℝ)*ε := (div_lt_iff₀ he).mp hk
  rw [sunPairCost,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- A fixed anchor exceptional zero, if one exists, is chosen only after
the field, period, and power saving are fixed. The constant is ineffective. -/
theorem SunCover.exc_gap (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : SunExc σ τ P T, b*(z.m:ℝ)^(-ε) ≤ 1-z.x := by
  obtain ⟨k,hk⟩ := sunCost_small he
  obtain ⟨r,C,hr,hr4,hC,hU⟩ := hT.separated hE hp hu k
  have hη : 0 < sunRadius r := by unfold sunRadius; linarith
  have hq (z : SunExc σ τ P T) : 1 ≤ (z.m:ℝ) := by exact_mod_cast (show 1 ≤ z.m from z.hm)
  have hpow (z : SunExc σ τ P T) : (z.m:ℝ)^(-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hq z) (neg_nonpos.mpr he.le)
  by_cases hx : ∃ a : SunExc σ τ P T, 1-a.x < sunRadius r
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨d,hd,heq⟩ := hT.same_gap hE hp hu a
    let L := 8*(C*(a.m:ℝ)^(sunPairCost k)*expense r (sunBack a.x))^2
    have hEx : 0 < expense r (sunBack a.x) :=
      expense_pos (by unfold sunBack; linarith [a.right])
        (by unfold sunBack; unfold sunRadius at ha; linarith)
    have ham : 0 < (a.m:ℝ) := lt_of_lt_of_le zero_lt_one (hq a)
    have hL : 0 < L := by unfold L; positivity
    let b := min (sunRadius r) (min d L⁻¹)
    have hb : 0 < b := by unfold b; positivity
    refine ⟨b,hb,?_⟩
    intro z
    by_contra! hbad
    have hw : 1-z.x < b := hbad.trans_le (mul_le_of_le_one_right hb.le (hpow z))
    have hz : 1-z.x < sunRadius r := hw.trans_le (min_le_left _ _)
    have ht : ¬IsNormType (a.m*z.m) (a.Ψ*z.Ψ) 0 := by
      intro h
      exact hw.not_ge ((min_le_of_right_le (min_le_left _ _)).trans (heq z h))
    have h := hT.distinct_gap hE hp hu hr hr4 hC hU a z ha hz ht
    have hq' : 0 < (z.m:ℝ) := lt_of_lt_of_le zero_lt_one (hq z)
    have hc : (z.m:ℝ)^(-ε) ≤ (z.m:ℝ)^(-(2*sunPairCost k)) :=
      Real.rpow_le_rpow_of_exponent_le (hq z) (neg_le_neg hk)
    have hB : b ≤ L⁻¹ := min_le_of_right_le (min_le_right _ _)
    have h' : 1-z.x < L⁻¹*(z.m:ℝ)^(-(2*sunPairCost k)) :=
      hbad.trans_le (mul_le_mul hB hc (by positivity) (by positivity))
    rw [Real.rpow_neg hq'.le,←mul_inv,←one_div,lt_div_iff₀ (by positivity)] at h'
    apply h'.not_ge
    refine h.trans_eq ?_
    unfold L
    rw [Nat.cast_mul,Real.mul_rpow ham.le hq'.le,
      show 2*sunPairCost k = sunPairCost k+sunPairCost k by ring,Real.rpow_add hq']
    ring
  push Not at hx
  exact ⟨_,hη,fun z => (mul_le_of_le_one_right hη.le (hpow z)).trans (hx z)⟩

/-- Uniform in the actual ideal character and its modulus. The strip has
the smaller of a log-height width and an ineffective power of the modulus. -/
theorem SunCover.siegel_strip (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (ε : ℝ) (he : 0 < ε) :
    ∃ b c : ℝ, 0 < b ∧ b ≤ sunWidth σ τ P T ∧ 0 < c ∧
      ∀ {m : ℕ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ}
        {r d : ℝ} {s : ℂ}, 0 < m → HasRayType σ τ m Ψ χ r →
        (m:ℝ) ≤ d → 3+2*|r|+2*|s.im| ≤ d →
        1-(b/Real.log d)/8 ≤ s.re → 1-c*(m:ℝ)^(-ε) ≤ s.re →
        sunComplete σ τ P T m Ψ r s ≠ 0 := by
  obtain ⟨b,hb,hb',hf⟩ := hT.strip hE hp hu
  obtain ⟨c,hc,hg⟩ := hT.exc_gap hE hp hu ε he
  refine ⟨b,c/2,hb,hb',half_pos hc,?_⟩
  intro m Ψ χ r d s hm hΨ hm' hd hs hs' hz
  obtain ⟨hn,hq,_,hr,hi,hx⟩ := hf hm hΨ hm' hd hs hz
  subst r
  have hd2 : 2 ≤ d := by linarith [abs_nonneg (0:ℝ),abs_nonneg s.im]
  have hl := Real.log_pos (show 1<d by linarith)
  have hmax := (div_le_div_of_nonneg_right hb' hl.le).trans (sunWidth_le σ τ P T hd2).2.1
  have hz' : sunComplete σ τ P T m Ψ 0 s.re = 0 := by
    rw [show (s.re:ℂ) = s from Complex.ext rfl hi.symm]
    exact hz
  have h : c*(m:ℝ)^(-ε) ≤ 1-s.re :=
    hg ⟨m,hm,Ψ,χ,hΨ,hn,hq,s.re,by linarith,hx,hz'⟩
  have hp' : 0 < c*(m:ℝ)^(-ε) := by positivity
  linarith




end DotsKai

end

end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
