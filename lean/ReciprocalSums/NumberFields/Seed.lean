import ReciprocalSums.NumberFields.Index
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
local instance primeData (r : Nat.Primes) : Fact r.val.Prime := ⟨r.property⟩

/-- A fixed primitive residue, also avoiding the finitely many primes
    below the uniform Euler cut that were not already in the old support. -/
def Seed (K N L C a b x y : ℕ) : Prop :=
  x ≡ a [MOD L*C] ∧ y ≡ b [MOD L*C] ∧
    ∀ p : ℕ, ∀ hp : p.Prime, p<19 → ¬p∣N →
      let _ : Fact p.Prime := ⟨hp⟩
      red p (x,y) ∉ ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) univ

theorem pick_local (hl : RawLocal K N L A B C a b) [hp : Fact p.Prime]
    (hd : ¬p∣N) : ∃ z, z ∉ ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) univ := by
  by_contra! h
  have he : ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) univ = univ := by
    ext z
    simp only [mem_univ,h]
  have hh := (safe hl hd univ).2.2
  have hp' := hp.out.pos
  rw [semiDensity,he,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,← sq,
    div_self (by positivity)] at hh
  linarith

theorem prod_points {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : ι → Nat.Primes) (hi : Function.Injective s)
    (hc : (L*C).Coprime (modulus s))
    (v : ∀ i, ZMod (s i).val × ZMod (s i).val) (a b : ℕ) :
    ∃ x y : ℕ, x ≡ a [MOD L*C] ∧ y ≡ b [MOD L*C] ∧
      ∀ i, red (s i).val (x,y) = v i := by
  let z := (plane (fun i => (s i).val) (coprime s hi)).symm v
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hc a z.1.val
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hc b z.2.val
  have hz : red (modulus s) (x,y) = z :=
    Prod.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mpr hx').trans (ZMod.natCast_zmod_val _))
      (((ZMod.natCast_eq_natCast_iff _ _ _).mpr hy').trans (ZMod.natCast_zmod_val _))
  refine ⟨x,y,hx,hy,fun i => ?_⟩
  rw [← plane_red (fun i => (s i).val) (coprime s hi) (x,y) i, hz]
  exact congrFun (Equiv.apply_symm_apply _ v) i

theorem seed_exists (hl : RawLocal K N L A B C a b) :
    ∃ x y, Seed K N L C a b x y := by
  let T := (range 19).filter (fun p => p.Prime ∧ ¬p∣N)
  have hp (p : ℕ) (h : p ∈ T) := (mem_filter.mp h).2.1
  let s := index T hp
  have hd (i : T) : ¬(s i).val∣N := (mem_filter.mp i.property).2.2
  have hc : (L*C).Coprime (modulus s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    apply Nat.Coprime.symm
    apply (s i).property.coprime_iff_not_dvd.mpr
    intro h
    rcases (s i).property.dvd_mul.mp h with hL|hC
    · exact hd i ((hl.primes _ (s i).property).mpr hL)
    · exact hd i (hl.constants _ (s i).property (dvd_mul_of_dvd_right hC _))
  choose v hv using (fun i : T => pick_local hl (hd i))
  obtain ⟨x,y,hx,hy,hxy⟩ := prod_points s (index_inj T hp) hc v a b
  refine ⟨x,y,hx,hy,fun p hp hpl hpn => ?_⟩
  let i : T := ⟨p,mem_filter.mpr ⟨mem_range.mpr hpl,hp,hpn⟩⟩
  have hh := hv i
  rw [← hxy] at hh
  exact hh

def fixedMod (L C : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :=
  (L*C*(18 : ℕ).factorial)*(orient e β).natAbs

theorem fixed_support (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β) (hp : p.Prime) :
    p∣fixedMod L C e β ↔ (p∣N ∨ p<19) := by
  rw [fixedMod,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_factorial]
  constructor
  · rintro (((hL|hC)|h)|h)
    · exact Or.inl ((hl.primes _ hp).mpr hL)
    · exact Or.inl (hl.constants _ hp (dvd_mul_of_dvd_right hC _))
    · exact Or.inr (by omega)
    · exact Or.inl (index_old hl ho hβ hp h)
  · rintro (h|h)
    · exact Or.inl (Or.inl (Or.inl ((hl.primes _ hp).mp h)))
    · exact Or.inl (Or.inr (by omega))

end ReciprocalSums.PrimesInNumberFields
