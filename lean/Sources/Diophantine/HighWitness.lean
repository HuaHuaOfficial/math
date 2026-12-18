import DotsIntegralClass

/-! CP269a. A fixed nonzero integral two-variable value survives
every sufficiently high dyadic character, simultaneously in every
injective height chart. No primitivity at the origin is needed.
Apply horizontal division to every power of the other variable. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    (h₂ : (2:O) ∈ maximalIdeal O)

theorem character_nonzero {B : Sheet O} (hb : B≠0) :
    ∃ N : ℕ, ∀ n≥N, bounded _ (tame (specialize h₂ n) B)≠0 := by
  by_contra! hz
  have he (k : ℕ) : (C X : Sheet O)^k∣B := by
    apply integral_division h₂
    · simpa only [map_pow,constantCoeff_C,map_X] using
        pow_ne_zero k (X_ne_zero (R:=ResidueField O))
    · apply high_of_characters h₂
      intro N
      obtain ⟨n,hn,hh⟩ := hz N
      exact ⟨n,hn,hh.symm ▸ dvd_zero _⟩
  apply hb
  apply (swapVars O).injective
  rw [map_zero]
  have hs : swapVars O (C X)=X := by
    rw [←swap_X]
    exact flip_flip (X:Sheet O)
  apply PowerSeries.ext
  intro i
  have hd := map_dvd (swapVars O) (he (i+1))
  rw [map_pow,hs] at hd
  rw [map_zero]
  exact X_pow_dvd_iff.mp hd i (Nat.lt_succ_self i)

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.character_nonzero
/-! CP269b. A geometric input at a single arithmetic height rules
out boundary classes at *all* sufficiently high injective heights.
The two probes are fixed commutator shears of the actual model;
there is a third evaluation precisely when the class is nontrivial. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Horizontal TateImage IsLocalRing Matrix
open Switch Switch.Cone
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsDomain R] [ValuationRing R]
    {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]


variable {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}
    {ξ : ArithmeticFiber n →+* R} {L : Matrix (Fin 2) A R}
    {P : Matrix A N R} {W C : Matrix N A R} {o : Datum N R}
    {T : Matrix B N R}

variable [∀ i, Fintype (J i)] {a : I → ℕ} {z : ∀ i, (Δ i).π.ker → Geom m}
    {q : A → R} {ε : R} {D : Matrix N N R}

attribute [local instance] compact_sheet na_sheet


open G5.AstraShear

structure Probes (U : Axes (Geom m)) (χ : Quad ℚ) where
  x : cutGroup χ
  y : cutGroup χ
  xc : x∈(commutator (cutGroup χ)).topologicalClosure
  yc : y∈(commutator (cutGroup χ)).topologicalClosure
  xu : overCut U χ x=upper
  yl : overCut U χ y=lower

theorem probes_exist (base : Base m U χ τ) : Nonempty (Probes U χ) := by
  obtain ⟨x,hx,hX⟩ := base.full _ upper_test.1 upper_test.2
  obtain ⟨y,hy,hY⟩ := base.full _ lower_test.1 lower_test.2
  exact ⟨x,y,hx,hy,hX,hY⟩

variable (r : Probes U χ)
def offsets (r : Probes U χ) {T : Type*} (w : (I → cutGroup χ) → Fin 2 → T) : Fin 2 → T :=
  ![w (fun _ => r.y) 1,w (fun _ => r.x) 0]

def delta (r : Probes U χ) (u : Ultrafilter I) (Δ : ∀ i, Distribution χ (J i))
    (a : I → ℕ) (z : ∀ i, (Δ i).π.ker → Geom m) (d : ∀ i, J i → S)
    (x : I → cutGroup χ) : V S :=
  let w := transfer u Δ U a z d
  let v := offsets r w
  (4:S) • w x - (FiniteModel.action u (stage U Δ d) x *ᵥ v - v)

omit [IsDomain R] [ValuationRing R] in
theorem delta_value (x : I → cutGroup χ) (j : Fin 2) :
    ringHeight ξ (delta r u Δ a z d x j) =
      let w := chosen u Δ U a z d (ringHeight ξ)
      let v := offsets r w
      ((4:R) • w x - ((FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ) *ᵥ v-v)) j := by
  simp only [delta,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,map_ofNat,
    mulVec,dotProduct,Fin.sum_univ_two,map_add,Matrix.map_apply,chosen]
  fin_cases j <;> rfl

omit [IsDomain R] [ValuationRing R] [∀ i, Fintype (J i)] in
theorem probe_formula (h : Compatible u d) (v : V R) :
    offsets r (fun x => (FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ) *ᵥ v-v)=
      (4:R) • v := by
  funext j
  fin_cases j <;> simp [offsets,constant_action h r.x r.xc,constant_action h r.y r.yc,
    r.xu,r.yl,upper,lower,map_ofNat]

omit [IsDomain R] [ValuationRing R] in
theorem essential_iff (h : Compatible u d) :
    Essential u Δ U a z d ξ ↔ ∃ x j, ringHeight ξ (delta r u Δ a z d x j)≠0 := by
  let w := chosen u Δ U a z d (ringHeight ξ)
  let ρ := fun x => (FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ)
  constructor
  · intro he
    by_contra! hz
    have ht : IsUnit (4:R) := by
      convert (two_unit ξ).pow 2 using 1
      norm_num
    obtain ⟨k,hk⟩ := isUnit_iff_exists_inv'.mp ht
    apply he
    refine ⟨k • offsets r w,fun x => ?_⟩
    have hd : (4:R) • w x - (ρ x *ᵥ offsets r w - offsets r w)=0 := by
      funext j
      exact (delta_value r x j).symm.trans (hz x j)
    have h' := congrArg (k • ·) (sub_eq_zero.mp hd)
    rw [smul_smul,hk,one_smul,smul_sub,←mulVec_smul] at h'
    exact h'
  · rintro ⟨x,j,hx⟩ ⟨v,hv⟩
    apply hx
    rw [delta_value]
    have hh : w=fun g => ρ g *ᵥ v-v := funext hv
    change ((4:R) • w x - (ρ x *ᵥ offsets r w - offsets r w)) j=0
    have h₀ : offsets r w=(4:R) • v := by rw [hh]; exact probe_formula r h v
    rw [h₀,hh]
    rw [mulVec_smul,smul_sub,sub_self,Pi.zero_apply]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.essential_iff
/-! CP269c. The order of quantifiers is uniform in the character
level n, then its height-one prime. This is one test on the same
integral family, not a sequence of assumed residual classes. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Horizontal TateImage IsLocalRing Matrix
open Switch Switch.Cone
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsDomain R] [ValuationRing R]
    {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]


variable {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}
    {ξ : ArithmeticFiber n →+* R} {L : Matrix (Fin 2) A R}
    {P : Matrix A N R} {W C : Matrix N A R} {o : Datum N R}
    {T : Matrix B N R}

variable [∀ i, Fintype (J i)] {a : I → ℕ} {z : ∀ i, (Δ i).π.ker → Geom m}
    {q : A → R} {ε : R} {D : Matrix N N R}

attribute [local instance] compact_sheet na_sheet


def InitialDefect (r : Probes U χ) (u : Ultrafilter I) (Δ : ∀ i, Distribution χ (J i))
    (a : I → ℕ) (z : ∀ i, (Δ i).π.ker → Geom m) (d : ∀ i, J i → S) : Prop :=
  ∃ x j, delta r u Δ a z d x j ≠ 0

omit [IsDomain R] [ValuationRing R] in
theorem Essential.witness (r : Probes U χ) (h : Compatible u d) (he : Essential u Δ U a z d ξ) :
    InitialDefect r u Δ a z d := by
  obtain ⟨x,j,hj⟩ := (essential_iff r h).mp he
  exact ⟨x,j,fun hz => hj (by rw [hz,map_zero])⟩

theorem InitialDefect.high {r : Probes U χ} (h : Compatible u d)
    (he : InitialDefect r u Δ a z d) :
    ∃ N : ℕ, ∀ n≥N, ∀ (R : Type*) [CommRing R] (ξ : ArithmeticFiber n →+* R),
      Function.Injective ξ → Essential u Δ U a z d ξ := by
  obtain ⟨x,j,hj⟩ := he
  obtain ⟨N,hN⟩ := character_nonzero (two_mem two_adic_irreducible) hj
  refine ⟨N,fun n hn R _ ξ hξ => (essential_iff r h).mpr ⟨x,j,?_⟩⟩
  exact mt (map_eq_zero_iff ξ hξ).mp (hN n hn)

theorem InitialDefect.at_primes {r : Probes U χ} (h : Compatible u d)
    (he : InitialDefect r u Δ a z d) :
    ∃ N : ℕ, ∀ n≥N, ∀ (P : Ideal (ArithmeticFiber n)) [P.IsPrime],
      Essential u Δ U a z d (algebraMap (ArithmeticFiber n) (Localization.AtPrime P)) := by
  obtain ⟨N,hN⟩ := he.high h
  refine ⟨N,fun n hn P _ => hN n hn _ _ ?_⟩
  have hd := (fiber_arithmetic two_adic_irreducible n).1
  exact IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.Essential.witness
#print axioms DotsCurve.Derivative.Distribution.InitialDefect.high
#print axioms DotsCurve.Derivative.Distribution.InitialDefect.at_primes