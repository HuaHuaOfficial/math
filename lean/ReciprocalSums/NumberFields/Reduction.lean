import ReciprocalSums.NumberFields.Inputs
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

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

abbrev Fibre (E : Type) [Field E] [NumberField E] (p : ℕ) := 𝓞 E ⧸ gen (p:𝓞 E)

def castFibre (E : Type) [Field E] [NumberField E] (p : ℕ) :
    ZMod p →+* Fibre E p :=
  ZMod.castHom (m:=ringChar (Fibre E p)) (ringChar.dvd (by
    rw [← map_natCast (Ideal.Quotient.mk (gen (p:𝓞 E))), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))) _

def descend (β : 𝓞 E) (p : ℕ) (z : ZMod p × ZMod p) : Fibre E p :=
  castFibre E p z.1 + castFibre E p z.2 * Ideal.Quotient.mk _ β

theorem descend_val (β : 𝓞 E) (p : ℕ) [NeZero p] (z : ZMod p × ZMod p) :
    descend β p z = Ideal.Quotient.mk _ (lift β (z.1.val,z.2.val)) := by
  simp only [lift,zsmul_eq_mul,Int.cast_natCast,mul_one,map_add,map_mul,map_natCast]
  unfold descend
  conv_rhs =>
    rw [← map_natCast (castFibre E p), ← map_natCast (castFibre E p),ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]

theorem fibre_card (hE : Module.finrank ℚ E = 2) (p : ℕ) :
    Nat.card (Fibre E p) = p^2 := by
  rw [Fibre,← Ideal.absNorm_eq_natCard,rational_norm hE]

theorem descend_bijective (hE : Module.finrank ℚ E = 2)
    (ho : 0 < orient e β) [hn : NeZero p] (hc : p.Coprime (orient e β).natAbs) :
    Function.Bijective (descend β p) := by
  let _ : Finite (Fibre E p) := Nat.card_pos_iff.mp
    (show 0 < Nat.card (Fibre E p) by rw [fibre_card hE]; exact pow_pos (NeZero.pos p) _) |>.2
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro u v huv
    rw [descend_val,descend_val,Ideal.Quotient.eq] at huv
    simpa only [red,ZMod.natCast_zmod_val,Prod.mk.eta] using mod_of_lift ho hc huv
  · rw [fibre_card hE,Nat.card_prod,Nat.card_zmod,pow_two]

def conjPair (K : ℕ) (z : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (z.1+(15-K)*z.2,-z.2)

theorem descend_prod [Fact p.Prime] (hβ : rootEq K β) (z : ZMod p × ZMod p) :
    descend β p z * descend β p (conjPair K z) =
      castFibre E p (-ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) z) := by
  let π := Ideal.Quotient.mk (gen (p:𝓞 E))
  have hb : π β ^ 2 + ((K:Fibre E p) - 15)*π β + K = 0 := by
    have h := congrArg π hβ
    simpa only [map_add,map_mul,map_pow,map_sub,map_natCast,map_zero,map_ofNat] using h
  simp only [descend,conjPair,ReciprocalSums.Arithmetic.Local.Q,map_neg,map_sub,map_ofNat,map_natCast,map_add,map_pow,map_mul]
  unfold π at hb
  linear_combination -(castFibre E p z.2)^2 * hb

theorem descend_unit (hE : Module.finrank ℚ E = 2)
    (ho : 0 < orient e β) (hβ : rootEq K β) [hp : Fact p.Prime]
    (hc : p.Coprime (orient e β).natAbs) (z : ZMod p × ZMod p) :
    IsUnit (descend β p z) ↔ ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) z ≠ 0 := by
  have hinj := (descend_bijective hE ho hc).1
  have h0 : descend β p (0,0) = 0 := by simp [descend]
  constructor
  · intro h hz
    have hr := descend_prod hβ z
    rw [hz,neg_zero,map_zero,← mul_zero (descend β p z)] at hr
    have he := hinj ((h.mul_left_cancel hr).trans h0.symm)
    have hy : z.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd he)
    have hx : z.1 = 0 := by simpa [conjPair,hy] using congrArg Prod.fst he
    have hu : descend β p (0,0) = descend β p (1,0) := by
      have hh := h.mul_left_cancel (b:=(0:Fibre E p)) (c:=1) (by
        rw [mul_zero,mul_one]
        simp [descend,hx,hy])
      simpa [descend] using hh
    exact zero_ne_one (congrArg Prod.fst (hinj hu) : (0:ZMod p) = 1)
  · intro h
    have hu := (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h)).map (castFibre E p)
    rw [← descend_prod hβ z] at hu
    exact (IsUnit.mul_iff.mp hu).1

end ReciprocalSums.PrimesInNumberFields
