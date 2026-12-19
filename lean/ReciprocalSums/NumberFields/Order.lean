import ReciprocalSums.NumberFields.End
import ReciprocalSums.PrimeEstimates.PrimeField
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

/-! Actual quadratic order in the original units.  β is the negative of a
    root θ of T² − (K−15)T + K.  No assumption of monogeneity. -/

def rootEq {R : Type*} [CommRing R] (K : ℕ) (β : R) : Prop :=
  β^2 + ((K:R)-15)*β + K = 0

def orient (e : ZBasis (𝓞 E)) (β : 𝓞 E) : ℤ :=
  det (coord e 1) (coord e β)

theorem rat_ban (hK : 32 ≤ K) (h4 : 4 ∣ K) (hβ : rootEq K β)
    {m n : ℤ} (hm : m ≠ 0) (he : m • β = n • (1:𝓞 E)) : False := by
  have hme : (m:𝓞 E) * β = n := by simpa only [zsmul_eq_mul,mul_one] using he
  have eq : n^2 + ((K:ℤ)-15)*n*m + K*m^2 = 0 := by
    have ei : (n:𝓞 E)^2 + ((K:𝓞 E)-15)*n*m + K*(m:𝓞 E)^2 = 0 := by
      rw [← hme]
      unfold rootEq at hβ
      linear_combination (m:𝓞 E)^2*hβ
    exact_mod_cast ei
  have eq' : (n:ℚ)^2 + ((K:ℚ)-15)*n*m + K*(m:ℚ)^2 = 0 := by exact_mod_cast eq
  refine norm_discriminant_rat K (by exact_mod_cast hK) (by exact_mod_cast h4)
    ⟨(2*(n:ℚ)+((K:ℚ)-15)*m)/m, ?_⟩
  push_cast
  field_simp
  linear_combination -4 * eq'

theorem orient_ne (e : ZBasis (𝓞 E)) (hK : 32 ≤ K)
    (h4 : 4 ∣ K) (hβ : rootEq K β) : orient e β ≠ 0 := by
  intro hd
  unfold orient det at hd
  by_cases h : (coord e 1).1 = 0
  · have he : (coord e 1).2 ≠ 0 := by
      intro hz
      have h0 : coord e 1 = coord e 0 := by rw [coord_zero]; exact Prod.ext h hz
      exact one_ne_zero (coord_injective e h0)
    apply rat_ban hK h4 hβ (n:=(coord e β).2) he
    apply coord_injective e
    rw [coord_smul,coord_smul]
    exact Prod.ext (show (coord e 1).2*(coord e β).1 =
      (coord e β).2*(coord e 1).1 by linear_combination -hd)
      (mul_comm _ _)
  · apply rat_ban hK h4 hβ (n:=(coord e β).1) h
    apply coord_injective e
    rw [coord_smul,coord_smul]
    exact Prod.ext (mul_comm _ _) (show (coord e 1).1*(coord e β).2 =
      (coord e β).1*(coord e 1).2 by linear_combination hd)

theorem orient_pos (e : ZBasis (𝓞 E)) (hK : 32 ≤ K)
    (h4 : 4 ∣ K) (hβ : rootEq K β) :
    ∃ γ : 𝓞 E, rootEq K γ ∧ 0 < orient e γ := by
  rcases lt_or_gt_of_ne (orient_ne e hK h4 hβ) with h|h
  · refine ⟨(((15:ℤ)-K) • (1:𝓞 E)) - β,?_,?_⟩
    · unfold rootEq at *
      rw [zsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
      linear_combination hβ
    · rw [orient,coord_sub,coord_smul]
      change 0 < (coord e 1).1 * ((15-(K:ℤ))*(coord e 1).2-(coord e β).2) -
        (coord e 1).2 * ((15-(K:ℤ))*(coord e 1).1-(coord e β).1)
      unfold orient det at h
      linarith
  · exact ⟨_,hβ,h⟩

open Polynomial in
theorem integral_beta {R : Type*} [CommRing R] (β : R) (hβ : rootEq K β) :
    IsIntegral ℤ β := by
  let Q : Polynomial ℤ := Polynomial.X^2 + (Polynomial.C ((K:ℤ)-15)*Polynomial.X + Polynomial.C (K:ℤ))
  have hQ : Q.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_le_of_natDegree_le (n:=1) ?_) (by norm_num)
    apply natDegree_add_le _ _ |>.trans
    exact max_le (natDegree_mul_le_of_le
      (m:=0) (n:=1) (by simp only [natDegree_C,le_rfl]) (by simp)) (by simp)
  refine ⟨Q,hQ,?_⟩
  simp only [Q,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,eval₂_mul]
  simp only [map_sub,map_natCast,map_ofNat]
  unfold rootEq at hβ
  linear_combination hβ

open Polynomial in
theorem order_exists (K : ℕ) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    ∃ (E : Type) (_e : Field E) (_n : NumberField E) (e : ZBasis (𝓞 E)),
       Module.finrank ℚ E = 2 ∧ ∃ β : 𝓞 E, rootEq K β ∧ 0 < orient e β := by
  let Q := primeFieldPoly K
  let _inst : Fact (Irreducible Q) := ⟨primeFieldIrreducible K (by exact_mod_cast hK)
    (by exact_mod_cast h4)⟩
  let F := AdjoinRoot Q
  have hE : Module.finrank ℚ F = 2 := primeFieldFinrank K
  let e : ZBasis (𝓞 F) := ringBasis hE
  refine ⟨F,inferInstance,inferInstance,e,hE,?_⟩
  have hb : rootEq K (-AdjoinRoot.root Q) := by
    have he := AdjoinRoot.eval₂_root Q
    change eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) (primeFieldPoly K) = 0 at he
    rw [primeFieldPoly,eval₂_add,eval₂_pow,eval₂_X,eval₂_add,
      eval₂_mul,eval₂_C,eval₂_X,eval₂_C] at he
    simp only [map_neg,map_sub,map_ofNat,Int.cast_natCast,map_natCast] at he
    unfold rootEq
    linear_combination he
  let β : 𝓞 F := ⟨-AdjoinRoot.root Q,integral_beta _ hb⟩
  apply orient_pos e hK h4 (β:=β)
  unfold rootEq
  apply NumberField.RingOfIntegers.ext
  push_cast
  exact hb


/-! Quadratic norm of the actual integral point and extraction of its old ideal.
    We never choose a prime factor above an old rational prime. -/

def lift (β : 𝓞 E) (w : ℕ × ℕ) : 𝓞 E := (w.1:ℤ) • (1:𝓞 E) + (w.2:ℤ) • β

theorem det_product (e : ZBasis (𝓞 E)) (x y z : 𝓞 E) :
    det (coord e (x*y)) (coord e (x*z)) =
      Algebra.norm ℤ x * det (coord e y) (coord e z) := by
  rw [row_product,row_product e x z,← row_norm e]
  unfold det dot
  ring

theorem lift_norm (ho : 0 < orient e β) (hβ : rootEq K β) (x y : ℕ) :
    Algebra.norm ℤ (lift β (x,y)) = -F K x y := by
  have h : lift β (x,y)*β =
      (-(K:ℤ)*y) • (1:𝓞 E) + ((x:ℤ)-((K:ℤ)-15)*y) • β := by
    simp only [lift,zsmul_eq_mul,mul_one,Int.cast_mul,Int.cast_neg,Int.cast_sub,
      Int.cast_natCast,Int.cast_ofNat]
    unfold rootEq at hβ
    linear_combination (y:𝓞 E)*hβ
  have hd := det_product e (lift β (x,y)) 1 β
  rw [mul_one,h] at hd
  apply mul_right_cancel₀ ho.ne'
  rw [orient,← hd]
  simp only [lift,coord_add,coord_smul,det,F,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

theorem lift_gen (ho : 0 < orient e β) (hβ : rootEq K β) (x y : ℕ) :
    Ideal.absNorm (gen (lift β (x,y))) = (F K x y).natAbs := by
  rw [gen,Ideal.absNorm_span_singleton,lift_norm ho hβ,Int.natAbs_neg]

theorem rational_norm (hE : Module.finrank ℚ E = 2) (n : ℕ) :
    Ideal.absNorm (gen (n:𝓞 E)) = n^2 := by
  rw [gen,Ideal.absNorm_span_singleton,← map_natCast (algebraMap ℤ (𝓞 E)),
    Algebra.norm_algebraMap,NumberField.RingOfIntegers.rank,hE,Int.natAbs_pow,Int.natAbs_natCast]

def cut (I : Ideal (𝓞 E)) (C : ℕ) : Ideal (𝓞 E) := I ⊔ gen (C:𝓞 E)

theorem old_norm (hE : Module.finrank ℚ E = 2) {I : Ideal (𝓞 E)} {W : ℕ}
    (hn : Ideal.absNorm I = C*W) (hcw : C.Coprime W) :
    Ideal.absNorm (cut I C) = C := by
  have hb (j : ℕ) : Ideal.absNorm (cut I j) ∣ j^2 := by
    rw [← rational_norm hE]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hIJ : cut I C * cut I W ≤ I := by
    have hcwI : gen (C:𝓞 E)*gen (W:𝓞 E) ≤ I := by
      rw [gen,gen,Ideal.span_singleton_mul_span_singleton,← Nat.cast_mul,← hn]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem I)
    rw [cut,cut,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hcwI)
  have hd : Ideal.absNorm (cut I C) ∣ C*W :=
    hn ▸ Ideal.absNorm_dvd_absNorm_of_le (show I ≤ cut I C from le_sup_left)
  have he := Ideal.absNorm_dvd_absNorm_of_le hIJ
  rw [hn,map_mul] at he
  exact Nat.dvd_antisymm
    ((Nat.Coprime.of_dvd_left (hb C) (hcw.pow_left _)).dvd_of_dvd_mul_right hd)
    ((Nat.Coprime.of_dvd_right (hb W) (hcw.pow_right _)).dvd_of_dvd_mul_right
      ((dvd_mul_right C W).trans he))


def anchor (β : 𝓞 E) (a b C : ℕ) : Ideal (𝓞 E) :=
  cut (gen (lift β (a,b))) C

theorem anchor_norm (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ho : 0 < orient e β) (hβ : rootEq K β) :
    Ideal.absNorm (anchor β a b C) = C := by
  obtain ⟨-,-,-,-,W,hW,hunit⟩ := hl.data a b (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have h : Ideal.absNorm (gen (lift β (a,b))) = C * W.natAbs := by
    rw [lift_gen ho hβ,hW,Int.natAbs_mul,Int.natAbs_natCast]
  apply old_norm hE h
  apply Nat.coprime_of_dvd
  intro p hp hC hd
  exact hunit p hp (hl.constants p hp (dvd_mul_of_dvd_right hC _)) (Int.natCast_dvd.mpr hd)

theorem anchor_divides (β : 𝓞 E) (hx : a ≡ x [MOD C]) (hy : b ≡ y [MOD C]) :
    anchor β a b C ∣ gen (lift β (x,y)) := by
  obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp hx
  obtain ⟨n,hn⟩ := Nat.modEq_iff_dvd.mp hy
  rw [Ideal.dvd_iff_le,gen]
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have hbase : lift β (a,b) ∈ anchor β a b C :=
    (show gen (lift β (a,b)) ≤ anchor β a b C from le_sup_left)
      (Ideal.subset_span (Set.mem_singleton _))
  have hd : lift β (x,y) - lift β (a,b) ∈ gen (C:𝓞 E) := by
    rw [gen,Ideal.mem_span_singleton]
    refine ⟨(m:𝓞 E)+(n:𝓞 E)*β,?_⟩
    have hm' : (x:𝓞 E) - a = C*m := by exact_mod_cast hm
    have hn' : (y:𝓞 E) - b = C*n := by exact_mod_cast hn
    simp only [lift,zsmul_eq_mul,Int.cast_natCast,mul_one]
    linear_combination hm' + β * hn'
  exact (sub_add_cancel (lift β (x,y)) (lift β (a,b))) ▸ Ideal.add_mem _
    ((show gen (C:𝓞 E) ≤ anchor β a b C from le_sup_right) hd) hbase

end ReciprocalSums.PrimesInNumberFields
