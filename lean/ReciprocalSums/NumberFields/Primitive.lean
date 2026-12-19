import ReciprocalSums.NumberFields.Mod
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

def Large (N : ℕ) (s : ι → Nat.Primes) : Prop :=
  ∀ i, ¬(s i).val∣N ∧ 19 ≤ (s i).val

theorem fixed_coprime (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β) (hs : Large N s) :
    (fixedMod L C e β*C).Coprime (modulus s) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  have hp := (s i).property
  have h := hs i
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rw [hp.dvd_mul, fixed_support hl ho hβ hp]
  rintro ((hpN|ht)|hC)
  · exact h.1 hpN
  · exact h.2.not_gt ht
  · exact h.1 (hl.constants _ hp (dvd_mul_of_dvd_right hC _))

theorem seed_shift (hs : Seed K N L C a b x₀ y₀)
    (hx : x ≡ x₀ [MOD fixedMod L C e β*C]) (hy : y ≡ y₀ [MOD fixedMod L C e β*C]) :
    Seed K N L C a b x y := by
  have hd : L*C∣fixedMod L C e β*C :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  refine ⟨(hx.of_dvd hd).trans hs.1,(hy.of_dvd hd).trans hs.2.1,?_⟩
  intro p hp ht hn
  have hd' : p∣fixedMod L C e β*C := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_factorial.mpr (by omega)) _) _) _
  have he : red p (x,y) = red p (x₀,y₀) :=
    Prod.ext ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.of_dvd hd'))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hy.of_dvd hd'))
  rw [he]
  exact hs.2.2 p hp ht hn

theorem F_of_normUnit {p : ℕ} [hp : Fact p.Prime] {W : ℤ}
    (hw : F K x y = (C:ℤ)*W)
    (hu : ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) (red p (x,y)) ≠ 0) : ¬p∣W.natAbs := by
  intro hd
  have hv : (W:ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)
  have ew := congrArg (fun a : ℤ => (a:ZMod p)) hw
  unfold F at ew
  push_cast at ew
  apply hu
  unfold ReciprocalSums.Arithmetic.Local.Q red
  dsimp only
  rw [hv,mul_zero] at ew
  linear_combination ew

theorem prim_of_seed (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β) (hs : Seed K N L C a b x y)
    (hi : Function.Injective s)
    (hr : red (modulus s) (x,y) ∈ mainSet s hi K (fun _ => Finset.univ)) :
    gen (lift β (x,y)) ⊔ gen (↑(fixedMod L C e β*modulus s):𝓞 E)*anchor β a b C =
      anchor β a b C := by
  obtain ⟨-,-,-,-,W,hW,hunit⟩ := hl.data x y (hs.1.of_dvd (dvd_mul_right _ _))
    (hs.2.1.of_dvd (dvd_mul_right _ _))
  have hsmall : W.natAbs.Coprime (fixedMod L C e β) := by
    apply Nat.coprime_of_dvd
    intro p hp hn hd
    rcases (fixed_support hl ho hβ hp).mp hd with hN|ht
    · exact hunit p hp hN (Int.natCast_dvd.mpr hn)
    · by_cases hN : p∣N
      · exact hunit p hp hN (Int.natCast_dvd.mpr hn)
      let _ : Fact p.Prime := ⟨hp⟩
      apply F_of_normUnit (p:=p) hW _ hn
      intro hz
      exact hs.2.2 p hp ht hN (mem_filter.mpr ⟨mem_univ _,Or.inl hz⟩)
  have hbig : W.natAbs.Coprime (modulus s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    have hr' := (ReciprocalSums.ChineseRemainder.membership (fun i => (s i).val) (coprime s hi)
      (fun i => ReciprocalSums.Arithmetic.Local.lineBad (K:ZMod (s i).val) univ) (x,y)).mp hr i
    exact ((s i).property.coprime_iff_not_dvd.mpr
      (F_of_normUnit (p:=(s i).val) hW (mem_filter.mp hr').2.1)).symm
  obtain ⟨I,hI⟩ := anchor_divides β (hs.1.symm.of_dvd (dvd_mul_left _ _))
    (hs.2.1.symm.of_dvd (dvd_mul_left _ _))
  have hn := lift_gen ho hβ x y
  rw [hI,map_mul,anchor_norm hE hl ho hβ,hW,Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hc := (hsmall.mul_right hbig)
  rw [← Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl.c0) hn] at hc
  have hi' : I ⊔ gen (↑(fixedMod L C e β * modulus s):𝓞 E) = ⊤ := by
    have h₀ : gen (Ideal.absNorm I:𝓞 E) ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem I)
    exact top_unique (((Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc.cast).ge.trans
      (sup_le_sup_right h₀ _))
  rw [hI,mul_comm (gen _),← Ideal.mul_sup,hi',Ideal.mul_top]

end ReciprocalSums.PrimesInNumberFields
