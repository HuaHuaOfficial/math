import ReciprocalSums.ResidualRepresentations.Strict

/-!
# The tame strict direction at precision nine

All strict classes below are the genuine geometric classes over a single
chosen companion, on the actual maximal signed character. The index 8
retains coefficients 0,...,8. The conclusion on a matrix is only for a
compatible finite model. No construction of the complete Selmer complex or
comparison of its two determinant lines is being assumed as a theorem here.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Nine
open PowerSeries Matrix ReciprocalSums.TameSymbols
open scoped Classical

section Algebra
variable {J : Type*} [Fintype J] [DecidableEq J]
  {A : Matrix J J PS}

/-- The only finite-jet property used on a two-term differential. -/
def Test (A : Matrix J J PS) : Prop :=
  ∀ x : J → PS, (∀ i, X^9 ∣ (A *ᵥ x) i) → ∀ i, X ∣ x i

theorem Test.control (h : Test A) (d : ℕ) (x : J → PS)
    (hx : ∀ i, X^d ∣ (A *ᵥ x) i) : ∀ i, X^d ∣ X^8 * x i := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    by_cases hd : d + 1 ≤ 8
    · exact fun i => dvd_mul_of_dvd_left (pow_dvd_pow X hd) _
    choose y hy using (h x
      (fun i => (pow_dvd_pow X (by omega : 9 ≤ d+1)).trans (hx i)))
    have hxy : x = (X : PS) • y := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      exact hy i
    have ht (i) : X^d ∣ (A *ᵥ y) i := by
      obtain ⟨t,ht⟩ := hx i
      refine ⟨t,mul_left_cancel₀ (X_ne_zero (R:=ZMod 2)) ?_⟩
      rw [hxy, mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ' X d, mul_assoc] at ht
      exact ht
    intro i
    rw [hy i, pow_succ' X d, mul_left_comm _ X]
    exact mul_dvd_mul_left _ (ih y ht i)

theorem Test.nonzero (h : Test A) : A.det ≠ 0 := by
  intro hd
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hx
  funext i
  apply mul_left_cancel₀ (pow_ne_zero 8 (X_ne_zero (R:=ZMod 2)))
  rw [Pi.zero_apply, mul_zero]
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  exact X_pow_dvd_iff.mp (h.control (j+1) x (by simp [hz]) i) j (by omega)

/-- A bounded denominator inverse, without diagonalization. -/
theorem Test.solve (h : Test A) (v : J → PS) :
    ∃ w : J → PS, A *ᵥ w = (X:PS)^8 • v := by
  let x := A.adjugate *ᵥ v
  have he : A *ᵥ x = A.det • v := by
    rw [show x = A.adjugate *ᵥ v from rfl, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec]
  let d := A.det.order.toNat
  have h₀ : X^d ∣ A.det := X_pow_order_dvd
  have h₁ : A.det ∣ X^d := by
    obtain ⟨t,ht⟩ := isUnit_iff_dvd_one.mp (isUnit_divided_by_X_pow_order h.nonzero)
    refine ⟨t,?_⟩
    calc
      X^d = X^d * 1 := (mul_one _).symm
      _ = X^d * (divXPowOrder A.det * t) := by rw [← ht]
      _ = A.det * t := by dsimp [d];rw [←mul_assoc, X_pow_order_mul_divXPowOrder]
  have h₂ (i) : X^d ∣ (A *ᵥ x) i := by
    rw [he, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left h₀ _
  have h₃ (i) : A.det ∣ X^8 * x i := h₁.trans (h.control d x h₂ i)
  choose w hw using h₃
  have hw' : (X:PS)^8 • x = A.det • w := funext hw
  refine ⟨w,?_⟩
  have hh := congrArg (A *ᵥ ·) hw'
  rw [mulVec_smul, mulVec_smul, he, smul_comm] at hh
  funext i
  exact mul_left_cancel₀ h.nonzero (congrFun hh.symm i)

theorem Test.dvd (h : Test A) : A.det ∣ X^(8*Fintype.card J) := by
  choose w hw using fun j => h.solve ((1 : Matrix J J PS).col j)
  let B : Matrix J J PS := Matrix.of (fun i j => w j i)
  have he : A * B = (X:PS)^8 • (1 : Matrix J J PS) := by
    apply Matrix.ext
    intro i j
    exact congrFun (hw j) i
  refine ⟨B.det,?_⟩
  rw [← det_mul, he, det_smul, det_one, mul_one, pow_mul]

theorem Test.detect (h : Test A) :
    ∃ j ≤ 8*Fintype.card J, coeff j A.det ≠ 0 := by
  by_contra! hh
  let d := 8*Fintype.card J
  have hx : X^(d+1) ∣ A.det :=
    X_pow_dvd_iff.mpr (fun i hi => hh i (Nat.lt_succ_iff.mp hi))
  have h₀ := X_pow_dvd_iff.mp (hx.trans h.dvd) d (Nat.lt_succ_self _)
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa only [d, coeff_X_pow_self] using h₀)

end Algebra

section Bridge
open IsLocalRing ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]}
  {J : Type} [Fintype J] [DecidableEq J]
  {A B : Matrix J J PS}

/-- Two requirements on the finite comparison: a vector in the kernel
mod u^9 reads out as a genuine strict cycle at that precision; if its
reduction represents the zero class, it vanishes mod u. No assumption on
the determinant, no surjectivity, and no inverse limit in this test. -/
def Reads (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (A : Matrix J J PS) : Prop :=
  ∃ f : (J → PS) → Terms m D,
    (∀ x, (∀ i, X^9 ∣ (A *ᵥ x) i) → f x ∈ cycles m D P I F 8) ∧
    (∀ x, (∀ i, X ∣ (A *ᵥ x) i) → f x ∈ boundaries m D P 0 → ∀ i, X ∣ x i)

omit [DecidableEq J] in
theorem Reads.test (h : Reads m D P I F A)
    (ht : trim (m:=m) (D:=D) (P:=P) (I:=I) (F:=F) (show 0 ≤ 8 by decide) = 0) :
    Test A := by
  obtain ⟨f,hf,hi⟩ := h
  intro x hx
  let y : cycles m D P I F 8 := ⟨f x,hf x hx⟩
  have he : QuotientAddGroup.mk (trimCycles (show 0 ≤ 8 by decide) y) =
      (0 : StrictH1 m D P I F 0) := by
    change trim (show 0 ≤ 8 by decide) (QuotientAddGroup.mk y : StrictH1 m D P I F 8) = 0
    rw [ht]
    rfl
  rw [QuotientAddGroup.eq_zero_iff] at he
  exact hi x (fun i => (dvd_pow_self X (by decide : (9:ℕ) ≠ 0)).trans (hx i)) he

def Agree (A B : Matrix J J PS) : Prop := ∀ i j, X^9 ∣ A i j - B i j

omit [DecidableEq J] in
theorem Test.of_agree (ha : Test A) (hb : Agree A B) : Test B := by
  intro x hx
  apply ha
  intro i
  have hv : X^9 ∣ ((A - B) *ᵥ x) i := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (hb i j) _
  rw [sub_mulVec, Pi.sub_apply] at hv
  simpa only [sub_add_cancel] using dvd_add hv (hx i)

abbrev Sheet := PowerSeries (PowerSeries ℤ_[2])

def residual : Sheet →+* PS :=
  (PowerSeries.map (PadicInt.toZMod (p:=2))).comp constantCoeff

/-- The exact edge used by ReciprocalSums.EllipticCurves.Center.Diagram.from_squares.
Only 9 coefficients of the individual entries are matched, even when
the first nonzero determinant coefficient has index larger than eight. -/
theorem det_edge (L : Matrix J J Sheet) (h : Test (L.map residual)) :
    ∃ j ≤ 8*Fintype.card J,
      coeff j (PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)) ≠ 0 := by
  obtain ⟨j,hj,hn⟩ := h.detect
  refine ⟨j,hj,?_⟩
  change coeff j (residual.mapMatrix L).det ≠ 0 at hn
  rw [← RingHom.map_det] at hn
  change coeff j (PowerSeries.map (PadicInt.toZMod (p:=2)) (constantCoeff L.det)) ≠ 0 at hn
  rw [coeff_map, ne_eq, ←RingHom.mem_ker, PadicInt.ker_toZMod] at hn
  rwa [coeff_map, ne_eq, residue_eq_zero_iff]

end Bridge

section Arithmetic
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.Primary
open ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.EllipticCurves Filter NumberField Ideal
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open scoped Topology
variable {k d : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem precision {r : ℕ} (hr : r.Prime) (hc : r ≡ 1 [MOD (2^4)]) :
    8 < 2^height r := by
  have hr' := hr.one_lt
  have h₄ : 4 ≤ height r := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (show r-1 ≠ 0 by omega)).mp
    change r % 16 = 1 at hc
    norm_num
    omega
  exact lt_of_lt_of_le (by decide : 8 < (2:ℕ)^4) (Nat.pow_le_pow_right (by decide) h₄)

def Extraction (K : IntermediateField ℚ AA) (m : ℚ) (r : ℕ) (S : Finset ℕ)
    (ρ : Γ K →* K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height r)) : Prop :=
  ∀ (D : K), D ≠ 0 → ∀ (F : K →+* ℚ_[2]) (n : ℕ)
      (A : Matrix (Fin n) (Fin n) PS) (L : Matrix (Fin n) (Fin n) Sheet),
    Reads (m:K) D (series (ψ.comp ρ)) (outside ρ r S) F A →
    Agree A (L.map residual) →
      (L.map residual).det ∣ X^(8*n) ∧
      (∃ j ≤ 8*n, coeff j
        (PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff L.det)) ≠ 0) ∧
      PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff L.det) ≠ 0

theorem extract {K : IntermediateField ℚ AA} {r : ℕ} {ρ : Γ K →* K.fixingSubgroup}
    {ψ : K.fixingSubgroup →* Digit (height r)}
    (hr : 8 < 2^height r) (hc : StrictControl m ρ r S (ψ.comp ρ)) :
    Extraction K m r S ρ ψ := by
  intro D hD F n A L hm hL
  have h := (hm.test ((hc D hD F 8 hr).2 0 (by decide))).of_agree hL
  obtain ⟨j,hj,hn⟩ := det_edge L h
  refine ⟨by simpa only [Fintype.card_fin] using h.dvd,
    ⟨j,by simpa only [Fintype.card_fin] using hj,hn⟩,?_⟩
  intro hz
  exact hn (by rw [hz,map_zero])

/-- The sequence and the character for a compatible model are not free:
the very same Frob, prime, Galois transport, dyadic and tame variables
used in the residual arithmetic theorem are retained. -/
def Family (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ - 1).det ≠ 0 ∧
    ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧ Extraction K m (p i) S ρ ψ

set_option maxHeartbeats 1200000 in
theorem sample (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    let B := S ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Family s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,_,hv,_,ht⟩ := sample_strict s T hS
  refine ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,?_⟩
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let S₀ := S ∪ divisors (m.den*m.num.natAbs)
  have hV : ∃ θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic, Visible K.fixingSubgroup S₀ θ := by
    rw [show K.fixingSubgroup = cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact hv
  obtain ⟨θ,hθ⟩ := hV
  obtain ⟨u,ρ,he,hρ,hbij,hfamily⟩ := ht
  obtain ⟨δ,ω,hδ,hω,_,α,p,g,τ,v,hα,hN,hp,hp',hn,hf,hg,hJ,_,_,_,hmat⟩ := hM
  have hdet : (J_matrix s τ.val - 1).det ≠ 0 := by
    rw [hmat.2.2.1]
    exact sub_ne_zero.mpr hmat.2.1.symm
  refine ⟨θ,u,ρ,δ,ω,α,p,g,τ.val,hθ,he,hρ,hbij,hδ,hω,hα,hN,hp',hn,hp,hg,hJ,hdet,?_⟩
  filter_upwards [hf,hn 4] with i hi hi'
  obtain ⟨hr,f,x,hx⟩ := hi
  obtain ⟨a,ψ,ha,hψ,hmax,_,hpair,_,hctl⟩ := hfamily δ ω α hδ hω (p i) (g i) f x hx
  exact ⟨hr,f,x,a,ψ,hx,ha,hψ,hmax,hpair θ hθ,hctl,extract (precision hr.out hi') hctl⟩

end Arithmetic
end ReciprocalSums.DescentCohomology.Nine
