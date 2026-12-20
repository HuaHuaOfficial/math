import Conjectures.Erdos.ProgressionsPort.G0026
import Conjectures.Erdos.ProgressionsPort.G0027

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.RowShiftTopSymbol
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

noncomputable def integerSiteValue {K V : Type*} [Fintype K] [AddCommGroup V]
    (site : K → ℤ) (tuple : K → V) : V := ∑ k, site k • tuple k

noncomputable def rowShiftedTuple {h : ℕ} {K X V : Type*} [AddCommGroup V]
    (base : K → V) (rows : Fin h → K → ℤ) (shift : X → V)
    (x : Fin h → X) (k : K) : V := base k + ∑ i, rows i k • shift (x i)

theorem rowShiftedSite_eq {h : ℕ} {K X V : Type*} [Fintype K] [AddCommGroup V]
    (site : K → ℤ) (base : K → V) (rows : Fin h → K → ℤ) (shift : X → V)
    (x : Fin h → X) :
    integerSiteValue site (rowShiftedTuple base rows shift x) =
      shiftedBoxSite (integerSiteValue site base) (fun i => ∑ k, rows i k * site k) shift x := by
  unfold integerSiteValue rowShiftedTuple shiftedBoxSite
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul, mul_comm]

theorem row_shifted_site_phase_cauchySchwarz {h : ℕ} {S K X V : Type*}
    [Fintype S] [Fintype K] [Fintype X] [Nonempty X] [AddCommGroup V] (hh : 0 < h)
    (site : S → K → ℤ) (base : K → V) (rows : Fin h → K → ℤ) (shift : X → V)
    (hzero : ∀ s, ∃ i, (∑ k, rows i k * site s k) = 0)
    (phase : (K → V) → ℝ) (test : S → V → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character (phase (rowShiftedTuple base rows shift x) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u, 𝔼 v, character ((additiveBoxDifference h
        (fun x (_ : Unit) => phase (rowShiftedTuple base rows shift x)) u v () : ℝ) : CircleFourier.Circle)‖ := by
  simpa only [rowShiftedSite_eq] using shifted_site_phase_cauchySchwarz hh
    (fun s => integerSiteValue (site s) base) (fun s i => ∑ k, rows i k * site s k)
    shift hzero (fun x => phase (rowShiftedTuple base rows shift x)) test htest

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem vector_shift_difference_eq_topSymbol {I : Type*} {n : ℕ}
    (base : I → ℝ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n)
    (u v : Fin n → I → ℝ) :
    additiveBoxDifference n
      (fun (w : Fin n → I → ℝ) (_ : Unit) => eval (fun k => base k + ∑ i, w i k) P) u v () =
      polynomialTopSymbol n P (fun i k => u i k - v i k) := by
  let f : Fin n → ℝ → I → ℝ := fun i t k => v i k + (u i k - v i k) * t
  have hu : (fun i => f i 1) = u := by
    funext i k
    dsimp [f]
    ring
  have hv : (fun i => f i 0) = v := by
    funext i k
    dsimp [f]
    ring
  have he := additiveBoxDifference_map n f
    (fun (w : Fin n → I → ℝ) (_ : Unit) => eval (fun k => base k + ∑ i, w i k) P)
    (fun _ => 1) (fun _ => 0) ()
  rw [hu, hv] at he
  rw [← he]
  have hfun :
      (fun (t : Fin n → ℝ) (_ : Unit) => eval (fun k => base k + ∑ i, f i (t i) k) P) =
      (fun (t : Fin n → ℝ) (_ : Unit) => eval (fun k => (base k + ∑ i, v i k) +
        ∑ i, (u i k - v i k) * t i) P) := by
    funext t z
    apply congrArg (fun point : I → ℝ => eval point P)
    funext k
    simp only [f, Finset.sum_add_distrib]
    ring
  rw [hfun]
  simpa only [sub_zero, Finset.prod_const_one, mul_one] using
    affineShift_difference_eq_topSymbol (fun k => base k + ∑ i, v i k)
      (fun i k => u i k - v i k) P hP (fun _ => 1) (fun _ => 0)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem row_shift_difference_eq_topSymbol {K J X : Type*} {h : ℕ}
    (base : K → J → ℝ) (rows : Fin h → K → ℤ) (shift : X → J → ℝ)
    (P : MvPolynomial (K × J) ℝ) (hP : P.totalDegree ≤ h) (u v : Fin h → X) :
    additiveBoxDifference h
      (fun x (_ : Unit) => eval (fun z => rowShiftedTuple base rows shift x z.1 z.2) P) u v () =
      polynomialTopSymbol h P
        (fun i z => (rows i z.1 : ℝ) * (shift (u i) z.2 - shift (v i) z.2)) := by
  let f : Fin h → X → (K × J) → ℝ := fun i x z => (rows i z.1 : ℝ) * shift x z.2
  have he :
      (fun x (_ : Unit) => eval (fun z => rowShiftedTuple base rows shift x z.1 z.2) P) =
      (fun x (_ : Unit) => eval (fun z => base z.1 z.2 + ∑ i, f i (x i) z) P) := by
    funext x t
    apply congrArg (fun point : (K × J) → ℝ => eval point P)
    funext z
    simp only [rowShiftedTuple, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, f]
    simp only [zsmul_eq_mul]
  rw [he]
  have hm := additiveBoxDifference_map h f
    (fun (w : Fin h → (K × J) → ℝ) (_ : Unit) => eval (fun z => base z.1 z.2 + ∑ i, w i z) P)
    u v ()
  exact hm.trans (by simpa only [f, mul_sub] using
    (vector_shift_difference_eq_topSymbol
      (fun z => base z.1 z.2) P hP (fun i => f i (u i)) (fun i => f i (v i))))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorWeightedDegreeTools
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

variable {σ τ ι R : Type*} [CommRing R]

theorem polynomialHom_preserves_weightedDegree (v : σ → ℕ) (w : τ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, F (X i) ∈ weightedSupportLE w (v i))
    {p : MvPolynomial σ R} {n : ℕ} (hp : p ∈ weightedSupportLE v n) :
    F p ∈ weightedSupportLE w n := by
  rw [MvPolynomial.aeval_unique F]
  exact weightedSupportLE_aeval v w _ hF hp

noncomputable def coordinateShearHom (i : τ) (f : σ → τ) (Q : MvPolynomial σ R) :
    MvPolynomial τ R →ₐ[R] MvPolynomial τ R := by
  classical
  exact aeval (Function.update X i (X i + rename f Q))

theorem coordinateShearHom_X [DecidableEq τ] (i : τ) (f : σ → τ) (Q : MvPolynomial σ R) (j : τ) :
    coordinateShearHom i f Q (X j) =
      Function.update (X : τ → MvPolynomial τ R) i (X i + rename f Q) j := by
  classical
  by_cases h : j = i
  · subst j
    simp only [coordinateShearHom, MvPolynomial.aeval_X, Function.update_self]
  · simp [coordinateShearHom, Function.update, h]

theorem coordinateShearHom_rename (i : τ) (f : σ → τ) (Q : MvPolynomial σ R)
    (g : ι → τ) (hg : ∀ j, g j ≠ i) (P : MvPolynomial ι R) :
    coordinateShearHom i f Q (rename g P) = rename g P := by
  classical
  rw [coordinateShearHom, MvPolynomial.aeval_rename]
  have he : (Function.update (X : τ → MvPolynomial τ R) i (X i + rename f Q)) ∘ g = X ∘ g := by
    funext j
    exact Function.update_of_ne (hg j) _ _
  rw [he, ← MvPolynomial.rename_eq_aeval]

theorem coordinateShearHom_comp_neg (i : τ) (f : σ → τ) (hf : ∀ j, f j ≠ i)
    (Q : MvPolynomial σ R) :
    (coordinateShearHom i f Q).comp (coordinateShearHom i f (-Q)) = AlgHom.id R _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro j
  change coordinateShearHom i f Q (coordinateShearHom i f (-Q) (X j)) = X j
  rw [coordinateShearHom_X]
  by_cases h : j = i
  · subst j
    rw [Function.update_self, map_add, coordinateShearHom_X, Function.update_self,
      coordinateShearHom_rename i f Q f hf, map_neg]
    exact add_neg_cancel_right (X i) (rename f Q)
  · rw [Function.update_of_ne h, coordinateShearHom_X, Function.update_of_ne h]

noncomputable def coordinateShearEquiv (i : τ) (f : σ → τ) (hf : ∀ j, f j ≠ i)
    (Q : MvPolynomial σ R) : MvPolynomial τ R ≃ₐ[R] MvPolynomial τ R :=
  AlgEquiv.ofAlgHom (coordinateShearHom i f Q) (coordinateShearHom i f (-Q))
    (coordinateShearHom_comp_neg i f hf Q)
    (by simpa only [neg_neg] using coordinateShearHom_comp_neg i f hf (-Q))

theorem coordinateShearEquiv_apply (i : τ) (f : σ → τ) (hf : ∀ j, f j ≠ i)
    (Q : MvPolynomial σ R) (P : MvPolynomial τ R) :
    coordinateShearEquiv i f hf Q P = coordinateShearHom i f Q P := rfl

theorem coordinateShearEquiv_symm_apply (i : τ) (f : σ → τ) (hf : ∀ j, f j ≠ i)
    (Q : MvPolynomial σ R) (P : MvPolynomial τ R) :
    (coordinateShearEquiv i f hf Q).symm P = coordinateShearHom i f (-Q) P := rfl

theorem coordinateShearHom_degree (w : τ → ℕ) (i : τ) (f : σ → τ)
    (Q : MvPolynomial σ R) (hQ : rename f Q ∈ weightedSupportLE w (w i))
    {P : MvPolynomial τ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    coordinateShearHom i f Q P ∈ weightedSupportLE w n := by
  classical
  apply polynomialHom_preserves_weightedDegree w w _ _ hP
  intro j
  rw [coordinateShearHom_X]
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact (weightedSupportLE w (w i)).add_mem (weightedSupportLE_X w i) hQ
  · rw [Function.update_of_ne h]
    exact weightedSupportLE_X w j

end Erdos3


namespace Erdos3

open MvPolynomial

variable {R : Type*} [CommRing R] {d : ℕ}

theorem earlierSlot_ne_self (i : Fin d) (j : Fin i.val) : earlierSlot i j ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have hj := j.isLt
  change j.val = i.val at hv
  omega

theorem exists_triangularPolynomialEquiv_prefix (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i)) (n : ℕ) :
    n ≤ d → ∃ E : MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R,
      (∀ i, E (X i) = if i.val < n then X i + rename (earlierSlot i) (Q i) else X i) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E p ∈ weightedSupportLE w m) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E.symm p ∈ weightedSupportLE w m) := by
  classical
  induction n with
  | zero =>
      intro _
      refine ⟨AlgEquiv.refl, ?_, ?_, ?_⟩
      · intro i
        rw [ite_eq_right (Nat.not_lt_zero _)]
        rfl
      · intro m p hp
        exact hp
      · intro m p hp
        exact hp
  | succ n ih =>
      intro hn
      obtain ⟨E, hE, hEdeg, hEinv⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin d := ⟨n, Nat.lt_of_succ_le hn⟩
      let H := coordinateShearEquiv k (earlierSlot k) (earlierSlot_ne_self k) (Q k)
      have hHself : H (X k) = X k + rename (earlierSlot k) (Q k) := by
        change coordinateShearHom k (earlierSlot k) (Q k) (X k) = _
        rw [coordinateShearHom_X, Function.update_self]
      have hHfix (i : Fin d) (hi : i ≠ k) : H (X i) = X i := by
        change coordinateShearHom k (earlierSlot k) (Q k) (X i) = _
        rw [coordinateShearHom_X, Function.update_of_ne hi]
      refine ⟨E.trans H, ?_, ?_, ?_⟩
      · intro i
        rw [AlgEquiv.trans_apply, hE i]
        by_cases hik : i = k
        · subst i
          rw [ite_eq_right (by change ¬ n < n; omega),
            ite_eq_left (by change n < n + 1; omega)]
          exact hHself
        · by_cases hi : i.val < n
          · have hfix : H (rename (earlierSlot i) (Q i)) = rename (earlierSlot i) (Q i) := by
              change coordinateShearHom k (earlierSlot k) (Q k) (rename (earlierSlot i) (Q i)) = _
              apply coordinateShearHom_rename
              intro j hj
              have hv := congrArg Fin.val hj
              have hji := j.isLt
              change j.val = n at hv
              omega
            rw [ite_eq_left hi, ite_eq_left (by omega), map_add, hHfix i hik, hfix]
          · have hne : i.val ≠ n := by
              intro he
              exact hik (Fin.ext he)
            rw [ite_eq_right hi, ite_eq_right (by omega), hHfix i hik]
      · intro m p hp
        change coordinateShearHom k (earlierSlot k) (Q k) (E p) ∈ weightedSupportLE w m
        exact coordinateShearHom_degree w k (earlierSlot k) (Q k) (hQ k) (hEdeg m p hp)
      · intro m p hp
        change E.symm (H.symm p) ∈ weightedSupportLE w m
        apply hEinv
        change coordinateShearHom k (earlierSlot k) (-Q k) p ∈ weightedSupportLE w m
        apply coordinateShearHom_degree w k (earlierSlot k) (-Q k) _ hp
        simpa only [map_neg] using (weightedSupportLE w (w k)).neg_mem (hQ k)

theorem exists_triangularPolynomialEquiv (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i)) :
    ∃ E : MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R,
      (∀ i, E (X i) = X i + rename (earlierSlot i) (Q i)) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E p ∈ weightedSupportLE w m) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E.symm p ∈ weightedSupportLE w m) := by
  obtain ⟨E, hE, hd, hi⟩ := exists_triangularPolynomialEquiv_prefix w Q hQ d le_rfl
  refine ⟨E, ?_, hd, hi⟩
  intro i
  simpa only [ite_eq_left i.isLt] using hE i

noncomputable def triangularPolynomialEquiv (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i)) :
    MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R :=
  Classical.choose (exists_triangularPolynomialEquiv w Q hQ)

theorem triangularPolynomialEquiv_X (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i)) (i : Fin d) :
    triangularPolynomialEquiv w Q hQ (X i) = X i + rename (earlierSlot i) (Q i) :=
  (Classical.choose_spec (exists_triangularPolynomialEquiv w Q hQ)).1 i

theorem triangularPolynomialEquiv_degree (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i))
    {m : ℕ} {p : MvPolynomial (Fin d) R} (hp : p ∈ weightedSupportLE w m) :
    triangularPolynomialEquiv w Q hQ p ∈ weightedSupportLE w m :=
  (Classical.choose_spec (exists_triangularPolynomialEquiv w Q hQ)).2.1 m p hp

theorem triangularPolynomialEquiv_inverse_degree (w : Fin d → ℕ)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) R)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i))
    {m : ℕ} {p : MvPolynomial (Fin d) R} (hp : p ∈ weightedSupportLE w m) :
    (triangularPolynomialEquiv w Q hQ).symm p ∈ weightedSupportLE w m :=
  (Classical.choose_spec (exists_triangularPolynomialEquiv w Q hQ)).2.2 m p hp

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_lt_succ {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLT w (d + 1) :=
  fun _ ha => Nat.lt_succ_iff.mpr (hp ha)

theorem weightedSupportLT_map (v : σ → ℕ) (w : τ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, F (X i) ∈ weightedSupportLE w (v i))
    {p : MvPolynomial σ R} {n : ℕ} (hp : p ∈ weightedSupportLT v n) :
    F p ∈ weightedSupportLT w n := by
  cases n with
  | zero =>
      rw [weightedSupportLT_zero_eq hp, map_zero]
      exact Submodule.zero_mem _
  | succ n =>
      exact weightedSupportLE_lt_succ (polynomialHom_preserves_weightedDegree v w F hF
        (weightedSupportLT_succ_le hp))

theorem weightedComparison_mul (w : τ → ℕ)
    (F G : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (p q : MvPolynomial σ R) (d e : ℕ)
    (hGp : G p ∈ weightedSupportLE w d) (hFq : F q ∈ weightedSupportLE w e)
    (hdp : F p - G p ∈ weightedSupportLT w d)
    (hdq : F q - G q ∈ weightedSupportLT w e) :
    F (p * q) - G (p * q) ∈ weightedSupportLT w (d + e) := by
  rw [map_mul, map_mul,
    show F p * F q - G p * G q = (F p - G p) * F q + G p * (F q - G q) by ring]
  exact (weightedSupportLT w (d + e)).add_mem (weightedSupportLT_mul_LE hdp hFq)
    (weightedSupportLE_mul_LT hGp hdq)

theorem weightedComparison_monomial_one (v : σ → ℕ) (w : τ → ℕ)
    (F G : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, F (X i) ∈ weightedSupportLE w (v i))
    (hG : ∀ i, G (X i) ∈ weightedSupportLE w (v i))
    (hD : ∀ i, F (X i) - G (X i) ∈ weightedSupportLT w (v i)) (a : σ →₀ ℕ) :
    F (monomial a 1) - G (monomial a 1) ∈ weightedSupportLT w (Finsupp.weight v a) := by
  classical
  have hsingle (i : σ) (n : ℕ) :
      F (monomial (Finsupp.single i n) 1) - G (monomial (Finsupp.single i n) 1) ∈
        weightedSupportLT w (n * v i) := by
    induction n with
    | zero =>
        simp only [Finsupp.single_zero, zero_mul]
        change F 1 - G 1 ∈ _
        rw [map_one, map_one, sub_self]
        exact Submodule.zero_mem _
    | succ n ih =>
        have hp := weightedSupportLE_monomial v (Finsupp.single i n) (1 : R)
        simp only [Finsupp.weight_single, smul_eq_mul] at hp
        have hh := weightedComparison_mul w F G (monomial (Finsupp.single i n) 1)
          (X i) (n * v i) (v i) (polynomialHom_preserves_weightedDegree v w G hG hp)
          (hF i) ih (hD i)
        simpa only [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, Nat.succ_mul]
          using hh
  induction a using Finsupp.induction with
  | zero =>
      change F 1 - G 1 ∈ weightedSupportLT w 0
      rw [map_one, map_one, sub_self]
      exact Submodule.zero_mem _
  | @single_add i n a hi hn ih =>
      have hp := weightedSupportLE_monomial v (Finsupp.single i n) (1 : R)
      have hq := weightedSupportLE_monomial v a (1 : R)
      have hh := weightedComparison_mul w F G (monomial (Finsupp.single i n) 1)
        (monomial a 1) (Finsupp.weight v (Finsupp.single i n)) (Finsupp.weight v a)
        (polynomialHom_preserves_weightedDegree v w G hG hp)
        (polynomialHom_preserves_weightedDegree v w F hF hq)
        (by simpa only [Finsupp.weight_single, smul_eq_mul] using hsingle i n) ih
      simpa only [monomial_mul_monomial, one_mul, map_add] using hh

theorem weightedComparison_monomial (v : σ → ℕ) (w : τ → ℕ)
    (F G : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, F (X i) ∈ weightedSupportLE w (v i))
    (hG : ∀ i, G (X i) ∈ weightedSupportLE w (v i))
    (hD : ∀ i, F (X i) - G (X i) ∈ weightedSupportLT w (v i)) (a : σ →₀ ℕ) (r : R) :
    F (monomial a r) - G (monomial a r) ∈ weightedSupportLT w (Finsupp.weight v a) := by
  have hFc : F (C r) = C r := F.commutes r
  have hGc : G (C r) = C r := G.commutes r
  have hm : C r * monomial a (1 : R) = monomial a r := by
    change monomial 0 r * monomial a 1 = monomial a r
    rw [monomial_mul_monomial, zero_add, mul_one]
  rw [← hm, map_mul, map_mul, hFc, hGc, ← mul_sub]
  simpa only [zero_add] using weightedSupportLE_mul_LT (weightedSupportLE_C w 0 r)
    (weightedComparison_monomial_one v w F G hF hG hD a)

theorem weightedComparison_difference (v : σ → ℕ) (w : τ → ℕ)
    (F G : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, F (X i) ∈ weightedSupportLE w (v i))
    (hG : ∀ i, G (X i) ∈ weightedSupportLE w (v i))
    (hD : ∀ i, F (X i) - G (X i) ∈ weightedSupportLT w (v i))
    {p : MvPolynomial σ R} {n : ℕ} (hp : p ∈ weightedSupportLE v n) :
    F p - G p ∈ weightedSupportLT w n := by
  classical
  change (F.toLinearMap - G.toLinearMap : MvPolynomial σ R →ₗ[R] MvPolynomial τ R) p ∈
    weightedSupportLT w n
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLT w n).sum_mem
  intro a ha
  exact weightedSupportLT_mono (hp ha)
    (weightedComparison_monomial v w F G hF hG hD a (p.coeff a))

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem totalDegree_le_of_positive_weightedSupport (w : σ → ℕ) (hw : ∀ i, 1 ≤ w i)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) : P.totalDegree ≤ n := by
  apply (mem_weightedSupportLE_one_iff P n).mp
  intro α hα
  have hweight : Finsupp.weight (1 : σ → ℕ) α ≤ Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (α i) (hw i))
  exact hweight.trans (hP hα)

theorem coordinateShearHom_mass (i : τ) (f : σ → τ) (Q : MvPolynomial σ ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hQ : realPolynomialMass (rename f Q) ≤ M)
    {P : MvPolynomial τ ℝ} {n : ℕ} (hP : P.totalDegree ≤ n) :
    realPolynomialMass (coordinateShearHom i f Q P) ≤ realPolynomialMass P * (1 + M) ^ n := by
  classical
  apply realPolynomialMass_substitution_le P _ (by linarith) _ hP
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact (realPolynomialMass_add_le _ _).trans (by simpa only [realPolynomialMass_X] using add_le_add (le_refl (1 : ℝ)) hQ)
  · rw [Function.update_of_ne hj, realPolynomialMass_X]
    linarith

theorem coordinateShearEquiv_inverse_mass (i : τ) (f : σ → τ) (hf : ∀ j, f j ≠ i)
    (Q : MvPolynomial σ ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : realPolynomialMass (rename f Q) ≤ M)
    {P : MvPolynomial τ ℝ} {n : ℕ} (hP : P.totalDegree ≤ n) :
    realPolynomialMass ((coordinateShearEquiv i f hf Q).symm P) ≤
      realPolynomialMass P * (1 + M) ^ n := by
  exact coordinateShearHom_mass i f (-Q) hM (by simpa only [map_neg, realPolynomialMass_neg] using hQ) hP

end Erdos3


namespace Erdos3

open MvPolynomial

variable {d : ℕ}

theorem exists_triangularPolynomialEquiv_prefix_mass (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) ℝ)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i))
    {M : ℝ} (hM : 0 ≤ M) (hQM : ∀ i, realPolynomialMass (rename (earlierSlot i) (Q i)) ≤ M) (n : ℕ) :
    n ≤ d → ∃ E : MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ,
      (∀ i, E (X i) = if i.val < n then X i + rename (earlierSlot i) (Q i) else X i) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E p ∈ weightedSupportLE w m) ∧
      (∀ m p, p ∈ weightedSupportLE w m → E.symm p ∈ weightedSupportLE w m) ∧
      (∀ m p, p ∈ weightedSupportLE w m →
        realPolynomialMass (E.symm p) ≤ realPolynomialMass p * (1 + M) ^ (m * n)) := by
  classical
  induction n with
  | zero =>
      intro _
      refine ⟨AlgEquiv.refl, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [ite_eq_right (Nat.not_lt_zero _)]
        rfl
      · intro m p hp
        exact hp
      · intro m p hp
        exact hp
      · intro m p hp
        change realPolynomialMass p ≤ realPolynomialMass p * (1 + M) ^ (m * 0)
        simp only [Nat.mul_zero, pow_zero, mul_one, le_refl]
  | succ n ih =>
      intro hn
      obtain ⟨E, hE, hEdeg, hEinv, hEmass⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin d := ⟨n, Nat.lt_of_succ_le hn⟩
      let H := coordinateShearEquiv k (earlierSlot k) (earlierSlot_ne_self k) (Q k)
      have hHself : H (X k) = X k + rename (earlierSlot k) (Q k) := by
        change coordinateShearHom k (earlierSlot k) (Q k) (X k) = _
        rw [coordinateShearHom_X, Function.update_self]
      have hHfix (i : Fin d) (hi : i ≠ k) : H (X i) = X i := by
        change coordinateShearHom k (earlierSlot k) (Q k) (X i) = _
        rw [coordinateShearHom_X, Function.update_of_ne hi]
      refine ⟨E.trans H, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [AlgEquiv.trans_apply, hE i]
        by_cases hik : i = k
        · subst i
          rw [ite_eq_right (by change ¬ n < n; omega),
            ite_eq_left (by change n < n + 1; omega)]
          exact hHself
        · by_cases hi : i.val < n
          · have hfix : H (rename (earlierSlot i) (Q i)) = rename (earlierSlot i) (Q i) := by
              change coordinateShearHom k (earlierSlot k) (Q k) (rename (earlierSlot i) (Q i)) = _
              apply coordinateShearHom_rename
              intro j hj
              have hv := congrArg Fin.val hj
              have hji := j.isLt
              change j.val = n at hv
              omega
            rw [ite_eq_left hi, ite_eq_left (by omega), map_add, hHfix i hik, hfix]
          · have hne : i.val ≠ n := by
              intro he
              exact hik (Fin.ext he)
            rw [ite_eq_right hi, ite_eq_right (by omega), hHfix i hik]
      · intro m p hp
        change coordinateShearHom k (earlierSlot k) (Q k) (E p) ∈ weightedSupportLE w m
        exact coordinateShearHom_degree w k (earlierSlot k) (Q k) (hQ k) (hEdeg m p hp)
      · intro m p hp
        change E.symm (H.symm p) ∈ weightedSupportLE w m
        apply hEinv
        change coordinateShearHom k (earlierSlot k) (-Q k) p ∈ weightedSupportLE w m
        apply coordinateShearHom_degree w k (earlierSlot k) (-Q k) _ hp
        simpa only [map_neg] using (weightedSupportLE w (w k)).neg_mem (hQ k)
      · intro m p hp
        have hHp : H.symm p ∈ weightedSupportLE w m := by
          change coordinateShearHom k (earlierSlot k) (-Q k) p ∈ weightedSupportLE w m
          apply coordinateShearHom_degree w k (earlierSlot k) (-Q k) _ hp
          simpa only [map_neg] using (weightedSupportLE w (w k)).neg_mem (hQ k)
        have hHm : realPolynomialMass (H.symm p) ≤ realPolynomialMass p * (1 + M) ^ m :=
          coordinateShearEquiv_inverse_mass k (earlierSlot k) (earlierSlot_ne_self k) (Q k)
            hM (hQM k) (totalDegree_le_of_positive_weightedSupport w hw hp)
        change realPolynomialMass (E.symm (H.symm p)) ≤ realPolynomialMass p * (1 + M) ^ (m * (n + 1))
        calc
          _ ≤ realPolynomialMass (H.symm p) * (1 + M) ^ (m * n) := hEmass m (H.symm p) hHp
          _ ≤ (realPolynomialMass p * (1 + M) ^ m) * (1 + M) ^ (m * n) :=
            mul_le_mul_of_nonneg_right hHm (pow_nonneg (by linarith) _)
          _ = realPolynomialMass p * (1 + M) ^ (m * (n + 1)) := by
            rw [mul_assoc, ← pow_add, show m + m * n = m * (n + 1) by ring]

theorem triangularPolynomialEquiv_inverse_mass (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (Q : (i : Fin d) → MvPolynomial (Fin i.val) ℝ)
    (hQ : ∀ i, rename (earlierSlot i) (Q i) ∈ weightedSupportLE w (w i))
    {M : ℝ} (hM : 0 ≤ M) (hQM : ∀ i, realPolynomialMass (rename (earlierSlot i) (Q i)) ≤ M)
    {n : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ weightedSupportLE w n) :
    realPolynomialMass ((triangularPolynomialEquiv w Q hQ).symm P) ≤
      realPolynomialMass P * (1 + M) ^ (n * d) := by
  obtain ⟨E, hE, _, _, hmass⟩ :=
    exists_triangularPolynomialEquiv_prefix_mass w hw Q hQ hM hQM d le_rfl
  have he : E.toAlgHom = (triangularPolynomialEquiv w Q hQ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (X i) = triangularPolynomialEquiv w Q hQ (X i)
    rw [hE, triangularPolynomialEquiv_X, ite_eq_left i.isLt]
  have heq : E = triangularPolynomialEquiv w Q hQ :=
    AlgEquiv.ext (fun P => DFunLike.congr_fun he P)
  rw [← heq]
  exact hmass n P hP

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

theorem weightedSupportLE_totalDegree_le_of_pos {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {P : MvPolynomial σ R} {d : ℕ}
    (hP : P ∈ weightedSupportLE w d) : P.totalDegree ≤ d := by
  exact totalDegree_le_of_positive_weightedSupport w hw hP

theorem weightedSupportLE_of_map_injective (φ : R →+* S)
    (hφ : Function.Injective φ) {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ R} (hP : map φ P ∈ weightedSupportLE w d) :
    P ∈ weightedSupportLE w d := by
  intro α hα
  apply hP
  change α ∈ (map φ P).support
  change α ∈ P.support at hα
  rwa [support_map_of_injective P hφ]

theorem weightedSupportLE_map_iff_of_injective (w : σ → ℕ) (φ : R →+* S)
    (hφ : Function.Injective φ) (P : MvPolynomial σ R) (d : ℕ) :
    map φ P ∈ weightedSupportLE w d ↔ P ∈ weightedSupportLE w d := by
  constructor
  · exact weightedSupportLE_of_map_injective φ hφ
  · intro hP α hα
    exact hP (support_map_subset φ P hα)

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CRTPolynomialChargeBound
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

theorem polynomialTranslate_add_apply {I R : Type*} [CommRing R]
    (u v : I → R) (P : MvPolynomial I R) :
    polynomialTranslate u (polynomialTranslate v P) = polynomialTranslate (u + v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, hP, polynomialTranslate_X, map_add, polynomialTranslate_C, Pi.add_apply]
    rw [add_assoc]

theorem polynomialTranslate_zero_apply {I R : Type*} [CommRing R] (P : MvPolynomial I R) :
    polynomialTranslate (fun _ => 0) P = P := by
  simp [polynomialTranslate]

noncomputable def polynomialDifference {I R : Type*} [CommRing R] (u : I → R) :
    MvPolynomial I R →ₗ[R] MvPolynomial I R :=
  (polynomialTranslate u).toLinearMap - LinearMap.id

theorem polynomialDifference_apply {I R : Type*} [CommRing R]
    (u : I → R) (P : MvPolynomial I R) :
    polynomialDifference u P = polynomialTranslate u P - P := rfl

theorem polynomialDifference_commute {I R : Type*} [CommRing R]
    (u v : I → R) (P : MvPolynomial I R) :
    polynomialDifference u (polynomialDifference v P) =
      polynomialDifference v (polynomialDifference u P) := by
  simp only [polynomialDifference_apply, map_sub, polynomialTranslate_add_apply]
  rw [add_comm u v]
  abel

theorem polynomialDifference_degree {I R : Type*} [CommRing R]
    (u : I → R) (P : MvPolynomial I R) {d : ℕ} (hP : P.totalDegree ≤ d + 1) :
    (polynomialDifference u P).totalDegree ≤ d := by
  have hd := polynomialTranslate_sub_mem_weightedSupportLT u (1 : I → ℕ)
    (fun _ => by simp) ((mem_weightedSupportLE_one_iff P (d + 1)).mpr hP)
  apply (mem_weightedSupportLE_one_iff _ d).mp
  intro a ha
  have hlt : Finsupp.weight (1 : I → ℕ) a < d + 1 := hd ha
  change Finsupp.weight (1 : I → ℕ) a ≤ d
  omega

theorem polynomialDifference_eval {I R : Type*} [CommRing R]
    (u x : I → R) (P : MvPolynomial I R) :
    eval x (polynomialDifference u P) = eval (x + u) P - eval x P := by
  rw [polynomialDifference_apply, map_sub]
  change aeval x (polynomialTranslate u P) - eval x P = _
  rw [polynomialTranslate, comp_aeval_apply]
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
  rfl

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem degree_le_one_eq_constant_add_row {I R : Type*} [Fintype I] [CommRing R]
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + rowPolynomial (polynomialLinearRow P) := by
  have he : P = C (P.coeff 0) + homogeneousComponent 1 P := by
    have hd : P.totalDegree = 0 ∨ P.totalDegree = 1 := by omega
    rcases hd with hd | hd
    · rw [homogeneousComponent_eq_zero 1 P (by omega), add_zero]
      exact totalDegree_eq_zero_iff_eq_C.mp hd
    · simpa [hd, Finset.sum_range_succ] using (sum_homogeneousComponent P).symm
  have hr : polynomialLinearRow (homogeneousComponent 1 P) = polynomialLinearRow P := by
    funext i
    simp only [polynomialLinearRow, coeff_homogeneousComponent, Finsupp.degree_single, ite_true]
  exact he.trans (congrArg (fun Q => C (P.coeff 0) + Q)
    ((homogeneous_eq_rowPolynomial _ (homogeneousComponent_isHomogeneous 1 P)).trans
      (congrArg rowPolynomial hr)))

theorem polynomialDifference_C {I R : Type*} [CommRing R] (u : I → R) (c : R) :
    polynomialDifference u (C c) = 0 := by
  rw [polynomialDifference_apply, polynomialTranslate_C, sub_self]

theorem polynomialDifference_row {I R : Type*} [Fintype I] [CommRing R]
    (u a : I → R) :
    polynomialDifference u (rowPolynomial a) = C (∑ i, a i * u i) := by
  simp only [polynomialDifference_apply, rowPolynomial, map_sum, map_mul,
    polynomialTranslate_C, polynomialTranslate_X, mul_add,
    add_sub_cancel_left]

theorem polynomialDifference_affine {I R : Type*} [Fintype I] [CommRing R]
    (u : I → R) (P : MvPolynomial I R) (hP : P.totalDegree ≤ 1) :
    polynomialDifference u P = C (∑ i, polynomialLinearRow P i * u i) := by
  conv_lhs => rw [degree_le_one_eq_constant_add_row P hP]
  rw [map_add, polynomialDifference_C, zero_add, polynomialDifference_row]

theorem polynomialDifference_direction_add {I R : Type*} [Fintype I] [CommRing R]
    (u v : I → R) (P : MvPolynomial I R) (hP : P.totalDegree ≤ 1) :
    polynomialDifference (u + v) P = polynomialDifference u P + polynomialDifference v P := by
  simp only [polynomialDifference_affine _ P hP, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, map_add]

theorem polynomialDifference_direction_smul {I R : Type*} [Fintype I] [CommRing R]
    (c : R) (u : I → R) (P : MvPolynomial I R) (hP : P.totalDegree ≤ 1) :
    polynomialDifference (c • u) P = c • polynomialDifference u P := by
  rw [polynomialDifference_affine _ P hP, polynomialDifference_affine _ P hP,
    smul_eq_C_mul, ← map_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Erdos3


namespace Erdos3

noncomputable def polynomialIterDifference {I R : Type*} [CommRing R] :
    (n : ℕ) → MvPolynomial I R → (Fin n → I → R) → MvPolynomial I R
  | 0, P, _ => P
  | n + 1, P, u => polynomialIterDifference n (polynomialDifference (u 0) P) (Fin.tail u)

theorem polynomialIterDifference_add {I R : Type*} [CommRing R] (n : ℕ)
    (P Q : MvPolynomial I R) (u : Fin n → I → R) :
    polynomialIterDifference n (P + Q) u =
      polynomialIterDifference n P u + polynomialIterDifference n Q u := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih =>
    simp only [polynomialIterDifference, map_add]
    exact ih _ _ _

theorem polynomialIterDifference_smul {I R : Type*} [CommRing R] (n : ℕ)
    (c : R) (P : MvPolynomial I R) (u : Fin n → I → R) :
    polynomialIterDifference n (c • P) u = c • polynomialIterDifference n P u := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    simp only [polynomialIterDifference, map_smul]
    exact ih _ _

theorem polynomialIterDifference_commute {I R : Type*} [CommRing R] (n : ℕ)
    (v : I → R) (P : MvPolynomial I R) (u : Fin n → I → R) :
    polynomialIterDifference n (polynomialDifference v P) u =
      polynomialDifference v (polynomialIterDifference n P u) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    simp only [polynomialIterDifference]
    rw [polynomialDifference_commute, ih]

theorem polynomialIterDifference_degree {I R : Type*} [CommRing R] (n d : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + d) (u : Fin n → I → R) :
    (polynomialIterDifference n P u).totalDegree ≤ d := by
  induction n generalizing P d with
  | zero => simpa only [polynomialIterDifference, zero_add] using hP
  | succ n ih =>
    exact ih d _ (polynomialDifference_degree (u 0) P (by omega)) (Fin.tail u)


open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [CommRing R] [Fintype R]

theorem polynomial_phase_difference_mean_sq_le (P : MvPolynomial I R)
    (χ : AddChar R ℂ) :
    ‖𝔼 x : I → R, χ (eval x P)‖ ^ 2 ≤
      𝔼 u : I → R, ‖𝔼 x : I → R, χ (eval x (polynomialDifference u P))‖ := by
  let f : (I → R) → ℂ := fun x => χ (eval x P)
  have hpoint (u x : I → R) : χ (eval x (polynomialDifference u P)) =
      star (multiplicativeDerivative f u x) := by
    rw [polynomialDifference_eval, addChar_sub_star]
    simp only [multiplicativeDerivative, star_mul, star_star, f]
  have hmean (u : I → R) :
      ‖𝔼 x, χ (eval x (polynomialDifference u P))‖ =
      ‖𝔼 x, multiplicativeDerivative f u x‖ := by
    simp only [hpoint, expect_star, norm_star]
  simp_rw [hmean]
  calc
    _ = ‖gowersMoment 1 f‖ := by
      rw [gowersMoment_one, norm_mul, norm_star, pow_two]
    _ ≤ 𝔼 u : I → R, ‖𝔼 x : I → R, multiplicativeDerivative f u x‖ :=
      RCLike.norm_expect_le (K := ℂ)

theorem polynomial_phase_iterDifference_bound (n : ℕ) (P : MvPolynomial I R)
    (χ : AddChar R ℂ) :
    ‖𝔼 x : I → R, χ (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → R,
        ‖𝔼 x : I → R, χ (eval x (polynomialIterDifference n P u))‖ := by
  induction n generalizing P with
  | zero => simp [polynomialIterDifference]
  | succ n ih =>
    calc
      _ = (‖𝔼 x : I → R, χ (eval x P)‖ ^ 2) ^ (2 ^ n) := by
        rw [← pow_mul, pow_succ]; congr 1; omega
      _ ≤ (𝔼 u : I → R,
          ‖𝔼 x : I → R, χ (eval x (polynomialDifference u P))‖) ^ (2 ^ n) :=
        pow_le_pow_left₀ (sq_nonneg _) (polynomial_phase_difference_mean_sq_le P χ) _
      _ ≤ 𝔼 u : I → R,
          ‖𝔼 x : I → R, χ (eval x (polynomialDifference u P))‖ ^ (2 ^ n) :=
        expect_pow_two_pow_le n _ (fun _ => norm_nonneg _)
      _ ≤ 𝔼 u : I → R, 𝔼 v : Fin n → I → R,
          ‖𝔼 x : I → R, χ (eval x (polynomialIterDifference n
            (polynomialDifference u P) v))‖ :=
        Finset.expect_le_expect (fun u _ => ih (polynomialDifference u P))
      _ = _ := by rw [expect_fin_cons]; rfl

theorem affine_polynomial_phase_mean_zero (P : MvPolynomial I R)
    (hP : P.totalDegree ≤ 1) (χ : AddChar R ℂ) (hχ : Function.Injective χ)
    (hrow : polynomialLinearRow P ≠ 0) :
    (𝔼 x : I → R, χ (eval x P)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, polynomialLinearRow P i ≠ 0 := by
    by_contra! h
    exact hrow (funext h)
  let u : I → R := Pi.single i 1
  have hlin : (∑ j, polynomialLinearRow P j * u j) = polynomialLinearRow P i := by
    simp [u, Pi.single_apply]
  have heval (x : I → R) : eval (x + u) P = eval x P + polynomialLinearRow P i := by
    have h := congrArg (eval x) (polynomialDifference_affine u P hP)
    rw [polynomialDifference_eval, eval_C, hlin] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  have hshift := expect_translate (fun x : I → R => χ (eval x P)) u
  have hmul : (𝔼 x : I → R, χ (eval x P)) * χ (polynomialLinearRow P i) =
      (𝔼 x : I → R, χ (eval x P)) := by
    conv_rhs => rw [← hshift]
    simp_rw [add_comm u, heval, χ.map_add_eq_mul]
    exact Finset.expect_mul _ _ _
  have hne : χ (polynomialLinearRow P i) ≠ 1 := by
    intro h
    exact hi (hχ (h.trans χ.map_zero_eq_one.symm))
  have hz : (𝔼 x : I → R, χ (eval x P)) * (χ (polynomialLinearRow P i) - 1) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

theorem norm_affine_polynomial_phase_mean (P : MvPolynomial I R)
    (hP : P.totalDegree ≤ 1) (χ : AddChar R ℂ) (hχ : Function.Injective χ) :
    ‖𝔼 x : I → R, χ (eval x P)‖ =
      if polynomialLinearRow P = 0 then (1 : ℝ) else 0 := by
  split_ifs with hrow
  · have hp : P = C (P.coeff 0) := by
      rw [degree_le_one_eq_constant_add_row P hP, hrow]
      simp [rowPolynomial]
    conv_lhs => rw [hp]
    simp only [eval_C, Fintype.expect_const, χ.norm_apply]
  · rw [affine_polynomial_phase_mean_zero P hP χ hχ hrow, norm_zero]

theorem polynomial_phase_bias_le_linearRow_probability (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + 1)
    (χ : AddChar R ℂ) (hχ : Function.Injective χ) :
    ‖𝔼 x : I → R, χ (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → R,
        if polynomialLinearRow (polynomialIterDifference n P u) = 0 then (1 : ℝ) else 0 := by
  have h := polynomial_phase_iterDifference_bound n P χ
  simpa only [norm_affine_polynomial_phase_mean _
    (polynomialIterDifference_degree n 1 P hP _) χ hχ] using h

omit [Fintype I] [Fintype R] in

theorem totalDegree_sub_top_component_le (n : ℕ) (P : MvPolynomial I R)
    (hP : P.totalDegree ≤ n + 1) :
    (P - homogeneousComponent (n + 1) P).totalDegree ≤ n := by
  apply (mem_weightedSupportLE_one_iff _ n).mp
  intro a ha
  have hcoeff : (P - homogeneousComponent (n + 1) P).coeff a ≠ 0 :=
    Finsupp.mem_support_iff.mp ha
  rw [coeff_sub, coeff_homogeneousComponent] at hcoeff
  have hne : a.degree ≠ n + 1 := by
    intro h
    exact hcoeff (by simp [h])
  have haP : a ∈ P.support := by
    apply mem_support_iff.mpr
    simpa only [ite_eq_right hne, sub_zero] using hcoeff
  have hbound := (mem_weightedSupportLE_one_iff P (n + 1)).mpr hP haP
  change Finsupp.weight (fun _ : I => 1) a ≤ n + 1 at hbound
  change Finsupp.weight (fun _ : I => 1) a ≤ n
  rw [← Finsupp.degree_eq_weight_one] at hbound ⊢
  omega

omit [Fintype I] [Fintype R] in

theorem polynomialIterDifference_linearRow_top_component (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + 1)
    (u : Fin n → I → R) :
    polynomialLinearRow (polynomialIterDifference n P u) =
      polynomialLinearRow (polynomialIterDifference n (homogeneousComponent (n + 1) P) u) := by
  let Q := P - homogeneousComponent (n + 1) P
  have hQ : Q.totalDegree ≤ n := totalDegree_sub_top_component_le n P hP
  have hdiff : (polynomialIterDifference n Q u).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (polynomialIterDifference_degree n 0 Q (by simpa using hQ) u)
  have hconst := totalDegree_eq_zero_iff_eq_C.mp hdiff
  have hrowQ : polynomialLinearRow (polynomialIterDifference n Q u) = 0 := by
    funext i
    dsimp [polynomialLinearRow]
    rw [hconst, coeff_C]
    have hz : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have hi := congrArg (fun a : I →₀ ℕ => a i) h
      simp at hi
    simp only [ite_eq_right hz]
  have hsplit : P = homogeneousComponent (n + 1) P + Q := by dsimp [Q]; abel
  conv_lhs => rw [hsplit, polynomialIterDifference_add]
  funext i
  simp only [polynomialLinearRow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hi := congrFun hrowQ i
  change (polynomialIterDifference n Q u).coeff (Finsupp.single i 1) = 0 at hi
  rw [hi, add_zero]

theorem polynomial_phase_bias_le_top_linearRow_probability (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + 1)
    (χ : AddChar R ℂ) (hχ : Function.Injective χ) :
    ‖𝔼 x : I → R, χ (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → R,
        if polynomialLinearRow
          (polynomialIterDifference n (homogeneousComponent (n + 1) P) u) = 0
        then (1 : ℝ) else 0 := by
  have h := polynomial_phase_bias_le_linearRow_probability n P hP χ hχ
  simpa only [polynomialIterDifference_linearRow_top_component n P hP] using h

theorem zmod_polynomial_phase_bias_le_linearRow_probability (N : ℕ) [NeZero N]
    (n : ℕ) (P : MvPolynomial I (ZMod N)) (hP : P.totalDegree ≤ n + 1) :
    ‖𝔼 x : I → ZMod N, ZMod.stdAddChar (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → ZMod N,
        if polynomialLinearRow (polynomialIterDifference n P u) = 0 then (1 : ℝ) else 0 :=
  by
    convert polynomial_phase_bias_le_linearRow_probability n P hP
      ZMod.stdAddChar ZMod.injective_stdAddChar using 1
    apply Finset.expect_congr rfl
    intro u _
    split_ifs <;> rfl

theorem zmod_polynomial_phase_decay_of_top_rank (N : ℕ) [NeZero N]
    (n : ℕ) (P : MvPolynomial I (ZMod N)) (hP : P.totalDegree ≤ n + 1)
    (p C B : ℝ) (hp : 0 < p)
    (hrank : (𝔼 u : Fin n → I → ZMod N,
      if polynomialLinearRow
        (polynomialIterDifference n (homogeneousComponent (n + 1) P) u) = 0
      then (1 : ℝ) else 0) ≤ p ^ (-C * B)) :
    ‖𝔼 x : I → ZMod N, ZMod.stdAddChar (eval x P)‖ ≤
      p ^ (-C * B / (2 ^ n : ℕ)) := by
  have h := polynomial_phase_bias_le_top_linearRow_probability n P hP
    ZMod.stdAddChar ZMod.injective_stdAddChar
  have hbound : ‖𝔼 x : I → ZMod N, ZMod.stdAddChar (eval x P)‖ ^ (2 ^ n) ≤
      p ^ (-C * B) := by
    apply h.trans
    convert hrank using 1; first
    | rfl
    | (apply Finset.expect_congr rfl; intro u _; split_ifs <;> rfl)
  apply le_of_pow_le_pow_left₀ (by positivity : (2 ^ n : ℕ) ≠ 0)
    (Real.rpow_nonneg hp.le _)
  calc
    _ ≤ p ^ (-C * B) := hbound
    _ = (p ^ (-C * B / (2 ^ n : ℕ))) ^ (2 ^ n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      congr 1
      have hn : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      exact (div_mul_cancel₀ _ hn).symm

end Erdos3


namespace Erdos3

open scoped Classical

theorem polynomialIterDifference_update_add {I R : Type*} [Fintype I] [CommRing R] (n : ℕ) :
    ∀ (P : MvPolynomial I R), P.totalDegree ≤ n →
      ∀ (u : Fin n → I → R) (j : Fin n) (a b : I → R),
        polynomialIterDifference n P (Function.update u j (a + b)) =
          polynomialIterDifference n P (Function.update u j a) +
            polynomialIterDifference n P (Function.update u j b) := by
  induction n with
  | zero => intro P hP u j; exact Fin.elim0 j
  | succ n ih =>
    intro P hP u j a b
    cases j using Fin.cases with
    | zero =>
      simp only [polynomialIterDifference, Function.update_self, Fin.tail_update_zero,
        polynomialIterDifference_commute]
      exact polynomialDifference_direction_add a b _
        (polynomialIterDifference_degree n 1 P hP (Fin.tail u))
    | succ j =>
      simp only [polynomialIterDifference, Fin.tail_update_succ,
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]
      exact ih _ (polynomialDifference_degree (u 0) P hP) (Fin.tail u) j a b

theorem polynomialIterDifference_update_smul {I R : Type*} [Fintype I] [CommRing R] (n : ℕ) :
    ∀ (P : MvPolynomial I R), P.totalDegree ≤ n →
      ∀ (u : Fin n → I → R) (j : Fin n) (c : R) (a : I → R),
        polynomialIterDifference n P (Function.update u j (c • a)) =
          c • polynomialIterDifference n P (Function.update u j a) := by
  induction n with
  | zero => intro P hP u j; exact Fin.elim0 j
  | succ n ih =>
    intro P hP u j c a
    cases j using Fin.cases with
    | zero =>
      simp only [polynomialIterDifference, Function.update_self, Fin.tail_update_zero,
        polynomialIterDifference_commute]
      exact polynomialDifference_direction_smul c a _
        (polynomialIterDifference_degree n 1 P hP (Fin.tail u))
    | succ j =>
      simp only [polynomialIterDifference, Fin.tail_update_succ,
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]
      exact ih _ (polynomialDifference_degree (u 0) P hP) (Fin.tail u) j c a

noncomputable def polynomialIterDifferenceMultilinear {I R : Type*} [Fintype I] [CommRing R]
    (n : ℕ) (P : MvPolynomial I R) (hP : P.totalDegree ≤ n) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => I → R) (MvPolynomial I R) :=
  MultilinearMap.mk' (polynomialIterDifference n P)
    (polynomialIterDifference_update_add n P hP) (polynomialIterDifference_update_smul n P hP)

theorem polynomialIterDifferenceMultilinear_apply {I R : Type*} [Fintype I] [CommRing R]
    (n : ℕ) (P : MvPolynomial I R) (hP : P.totalDegree ≤ n) (u : Fin n → I → R) :
    polynomialIterDifferenceMultilinear n P hP u = polynomialIterDifference n P u := rfl

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [CommRing R]

noncomputable def polynomialCommonScale (c : R) :
    MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  aeval (fun i => C c * X i)

theorem polynomialCommonScale_monomial (c r : R) (a : I →₀ ℕ) :
    polynomialCommonScale c (monomial a r) =
      C (c ^ a.degree) * monomial a r := by
  rw [polynomialCommonScale, aeval_monomial]
  simp only [algebraMap_eq, Finsupp.prod,
    mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, monomial_eq, Finsupp.degree_apply]
  ring

theorem polynomialCommonScale_homogeneous (c : R) (d : ℕ)
    (P : MvPolynomial I R) (hP : P.IsHomogeneous d) :
    polynomialCommonScale c P = C (c ^ d) * P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [polynomialCommonScale_monomial]
  have hd : a.degree = d := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (mem_support_iff.mp ha)
  rw [hd]

theorem polynomialCommonScale_homogeneousComponent (c : R) (d : ℕ)
    (P : MvPolynomial I R) :
    homogeneousComponent d (polynomialCommonScale c P) =
      C (c ^ d) * homogeneousComponent d P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum, map_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [polynomialCommonScale_monomial, homogeneousComponent_C_mul]
  rw [homogeneousComponent_of_mem (isHomogeneous_monomial (P.coeff a) rfl)]
  by_cases hd : d = a.degree
  · simp only [hd, ite_true]
  · simp only [ite_eq_right hd, mul_zero]

theorem polynomialTranslate_top_component (r : I → R) (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + 1) :
    homogeneousComponent (n + 1) (polynomialTranslate r P) =
      homogeneousComponent (n + 1) P := by
  have hd := polynomialDifference_degree r P hP
  have hz := homogeneousComponent_eq_zero (n + 1) (polynomialDifference r P) (by omega)
  rw [polynomialDifference_apply, map_sub] at hz
  exact sub_eq_zero.mp hz

noncomputable def polynomialAffineClass (r : I → R) (c : R) :
    MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  (polynomialCommonScale c).comp (polynomialTranslate r)

theorem polynomialAffineClass_eval (r x : I → R) (c : R) (P : MvPolynomial I R) :
    eval x (polynomialAffineClass r c P) = eval (fun i => r i + c * x i) P := by
  change aeval x (polynomialCommonScale c (polynomialTranslate r P)) = _
  rw [polynomialCommonScale, comp_aeval_apply, polynomialTranslate, comp_aeval_apply]
  simp only [map_mul, map_add, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  change eval (fun i => c * x i + r i) P = eval (fun i => r i + c * x i) P
  exact congrArg (fun y : I → R => eval y P) (funext (fun i => add_comm _ _))

theorem polynomialAffineClass_apply (r : I → R) (c : R) (P : MvPolynomial I R) :
    polynomialAffineClass r c P = aeval (fun i => C c * X i + C (r i)) P := by
  change polynomialCommonScale c (polynomialTranslate r P) = _
  rw [polynomialTranslate, polynomialCommonScale, comp_aeval_apply]
  simp only [map_add, aeval_X, aeval_C, algebraMap_eq]

theorem polynomialAffineClass_degree (r : I → R) (c : R) (d : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ d) :
    (polynomialAffineClass r c P).totalDegree ≤ d := by
  rw [polynomialAffineClass_apply]
  apply (mem_weightedSupportLE_one_iff _ d).mp
  apply weightedSupportLE_aeval (1 : I → ℕ) (1 : I → ℕ) _ _
    ((mem_weightedSupportLE_one_iff P d).mpr hP)
  intro i
  apply (weightedSupportLE (1 : I → ℕ) 1).add_mem
  · exact weightedSupportLE_mul (weightedSupportLE_C _ 0 c) (weightedSupportLE_X _ i)
  · exact weightedSupportLE_C _ 1 (r i)

theorem polynomialAffineClass_mul_eq_constant (r : I → R) (c a : R)
    (hac : a * c = 0) (P : MvPolynomial I R) :
    C a * polynomialAffineClass r c P = C (a * eval r P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [polynomialAffineClass, polynomialCommonScale, polynomialTranslate]
  | add P Q hP hQ =>
    simp only [map_add, mul_add, hP, hQ]
  | mul_X P i hP =>
    have hX : polynomialAffineClass r c (X i) = C c * X i + C (r i) := by
      simp [polynomialAffineClass_apply]
    have heval : eval r (P * X i) = eval r P * r i := by simp
    rw [map_mul, hX, heval]
    calc
      _ = (C a * C c) * (polynomialAffineClass r c P * X i) +
          (C a * polynomialAffineClass r c P) * C (r i) := by ring
      _ = C (a * eval r P) * C (r i) := by
        rw [← map_mul, hac, map_zero, zero_mul, zero_add, hP]
      _ = _ := by rw [← map_mul, mul_assoc]

theorem polynomialAffineClass_top_component (r : I → R) (c : R) (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n + 1) :
    homogeneousComponent (n + 1) (polynomialAffineClass r c P) =
      C (c ^ (n + 1)) * homogeneousComponent (n + 1) P := by
  change homogeneousComponent (n + 1) (polynomialCommonScale c (polynomialTranslate r P)) = _
  rw [polynomialCommonScale_homogeneousComponent, polynomialTranslate_top_component r n P hP]

theorem polynomialAffineClass_phase_bias_bound [Fintype I] [Fintype R]
    (r : I → R) (c : R) (n : ℕ) (P : MvPolynomial I R)
    (hP : P.totalDegree ≤ n + 1) (χ : AddChar R ℂ) (hχ : Function.Injective χ) :
    ‖𝔼 x : I → R, χ (eval (fun i => r i + c * x i) P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → R,
        if polynomialLinearRow
          (polynomialIterDifference n (C (c ^ (n + 1)) * homogeneousComponent (n + 1) P) u) = 0
        then (1 : ℝ) else 0 := by
  have h := polynomial_phase_bias_le_top_linearRow_probability n
    (polynomialAffineClass r c P) (polynomialAffineClass_degree r c (n + 1) P hP) χ hχ
  simpa only [polynomialAffineClass_eval, polynomialAffineClass_top_component r c n P hP] using h

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem polynomialIterDifference_eval {I R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial I R) (u : Fin n → I → R) (base : I → R) :
    eval base (polynomialIterDifference n P u) =
      additiveBoxDifference n
        (fun (w : Fin n → I → R) (_ : Unit) => eval (fun j => base j + ∑ i, w i j) P)
        u (fun _ => 0) () := by
  induction n generalizing P with
  | zero => simp [polynomialIterDifference, additiveBoxDifference]
  | succ n ih =>
    simp only [polynomialIterDifference, additiveBoxDifference]
    rw [ih]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_add]
    apply congrArg (fun F : (Fin n → I → R) → Unit → R =>
      additiveBoxDifference n F (Fin.tail u) (fun _ => 0) ())
    funext w t
    rw [polynomialDifference_eval]
    apply congrArg (fun value : R => value - eval (fun j => base j + ∑ i, w i j) P)
    apply congrArg (fun point : I → R => eval point P)
    funext j
    simp only [Pi.add_apply]
    ring

theorem polynomialIterDifference_topSymbol {I : Type*} (n : ℕ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n)
    (u : Fin n → I → ℝ) (base : I → ℝ) :
    eval base (polynomialIterDifference n P u) = polynomialTopSymbol n P u := by
  rw [polynomialIterDifference_eval]
  simpa only [Pi.zero_apply, sub_zero] using
    vector_shift_difference_eq_topSymbol base P hP u (fun _ => 0)

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {I R S : Type*} [CommRing R] [CommRing S]

theorem polynomialTranslate_map_coefficients (φ : R →+* S) (u : I → R)
    (P : MvPolynomial I R) :
    map φ (polynomialTranslate u P) =
      polynomialTranslate (fun i => φ (u i)) (map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, map_X, polynomialTranslate_X, map_add, map_C, hP]

theorem polynomialDifference_map_coefficients (φ : R →+* S) (u : I → R)
    (P : MvPolynomial I R) :
    map φ (polynomialDifference u P) =
      polynomialDifference (fun i => φ (u i)) (map φ P) := by
  simp only [polynomialDifference_apply, map_sub, polynomialTranslate_map_coefficients]

theorem polynomialIterDifference_map_coefficients (φ : R →+* S) (n : ℕ)
    (u : Fin n → I → R) (P : MvPolynomial I R) :
    map φ (polynomialIterDifference n P u) =
      polynomialIterDifference n (map φ P) (fun j i => φ (u j i)) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    simp only [polynomialIterDifference, ih, polynomialDifference_map_coefficients]
    rfl

theorem polynomialIterDifference_C_mul (c : R) (n : ℕ)
    (u : Fin n → I → R) (P : MvPolynomial I R) :
    polynomialIterDifference n (C c * P) u = C c * polynomialIterDifference n P u := by
  simpa only [smul_eq_C_mul] using polynomialIterDifference_smul n c P u

theorem zmod_mul_denominator_eq_zero_iff (M d : ℕ) [NeZero M] [NeZero d]
    (x : ZMod (M * d)) :
    (d : ZMod (M * d)) * x = 0 ↔
      ZMod.castHom (dvd_mul_right M d) (ZMod M) x = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  rw [mul_comm M d, Nat.mul_dvd_mul_iff_left (NeZero.pos d)]

theorem polynomialIterDifference_scaled_row_reduction (M d : ℕ) [NeZero M] [NeZero d]
    (n : ℕ) (H : MvPolynomial I (ZMod (M * d))) (u : Fin n → I → ZMod (M * d)) :
    polynomialLinearRow (polynomialIterDifference n (C (d : ZMod (M * d)) * H) u) = 0 ↔
      polynomialLinearRow (polynomialIterDifference n
        (map (ZMod.castHom (dvd_mul_right M d) (ZMod M)) H)
        (fun j i => ZMod.castHom (dvd_mul_right M d) (ZMod M) (u j i))) = 0 := by
  rw [polynomialIterDifference_C_mul, ← polynomialIterDifference_map_coefficients]
  simp only [funext_iff, polynomialLinearRow, coeff_C_mul, coeff_map, Pi.zero_apply,
    zmod_mul_denominator_eq_zero_iff]

theorem polynomialIterDifference_scaled_row_probability [Fintype I]
    (M d : ℕ) [NeZero M] [NeZero d] (n : ℕ)
    (H : MvPolynomial I (ZMod (M * d))) :
    (𝔼 u : Fin n → I → ZMod (M * d),
      if polynomialLinearRow (polynomialIterDifference n (C (d : ZMod (M * d)) * H) u) = 0
      then (1 : ℝ) else 0) =
    𝔼 u : Fin n → I → ZMod M,
      if polynomialLinearRow (polynomialIterDifference n
        (map (ZMod.castHom (dvd_mul_right M d) (ZMod M)) H) u) = 0
      then (1 : ℝ) else 0 := by
  calc
    _ = 𝔼 u : Fin n → I → ZMod (M * d),
        if polynomialLinearRow (polynomialIterDifference n
          (map (ZMod.castHom (dvd_mul_right M d) (ZMod M)) H)
          (fun j i => ZMod.castHom (dvd_mul_right M d) (ZMod M) (u j i))) = 0
        then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro u _
      have hevent := polynomialIterDifference_scaled_row_reduction M d n H u
      simp only [hevent]
    _ = _ := expect_mul_modulus_reduction (I := I) n M d
      (fun v => if polynomialLinearRow (polynomialIterDifference n
        (map (ZMod.castHom (dvd_mul_right M d) (ZMod M)) H) v) = 0
        then (1 : ℝ) else 0)

theorem zmod_polynomial_phase_bias_reduced_denominator [Fintype I]
    (M d : ℕ) [NeZero M] [NeZero d] (n : ℕ)
    (P H : MvPolynomial I (ZMod (M * d))) (hP : P.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = C (d : ZMod (M * d)) * H) :
    ‖𝔼 x : I → ZMod (M * d), ZMod.stdAddChar (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → ZMod M,
        if polynomialLinearRow (polynomialIterDifference n
          (map (ZMod.castHom (dvd_mul_right M d) (ZMod M)) H) u) = 0
        then (1 : ℝ) else 0 := by
  have h := polynomial_phase_bias_le_top_linearRow_probability n P hP
    ZMod.stdAddChar ZMod.injective_stdAddChar
  rw [htop] at h
  apply h.trans_eq
  convert polynomialIterDifference_scaled_row_probability M d n H using 1
  apply Finset.expect_congr rfl
  intro u _
  split_ifs <;> rfl

theorem zmod_polynomial_phase_bias_reduced_denominator_of_mul [Fintype I]
    (N M d : ℕ) [NeZero N] [NeZero M] [NeZero d] (hN : N = M * d) (n : ℕ)
    (P H : MvPolynomial I (ZMod N)) (hP : P.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = C (d : ZMod N) * H) :
    ‖𝔼 x : I → ZMod N, ZMod.stdAddChar (eval x P)‖ ^ (2 ^ n) ≤
      𝔼 u : Fin n → I → ZMod M,
        if polynomialLinearRow (polynomialIterDifference n
          (map (ZMod.castHom (show M ∣ N from ⟨d, hN⟩) (ZMod M)) H) u) = 0
        then (1 : ℝ) else 0 := by
  subst N
  exact zmod_polynomial_phase_bias_reduced_denominator M d n P H hP htop

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [CommRing R]

theorem tagged_affine_phase_degree {s : ℕ} (h : Fin s)
    (F : Fin s → MvPolynomial I R) (hF : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (a : Fin s → R) (r : I → R) (c : R)
    (hkill : ∀ j, h < j → a j * c = 0) :
    (∑ j, C (a j) * polynomialAffineClass r c (F j)).totalDegree ≤ h.val + 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  by_cases hj : h < j
  · rw [polynomialAffineClass_mul_eq_constant r c (a j) (hkill j hj), totalDegree_C]
    exact Nat.zero_le _
  · have hjh : j.val ≤ h.val := by simpa using le_of_not_gt hj
    have hd := totalDegree_mul (C (a j)) (polynomialAffineClass r c (F j))
    rw [totalDegree_C, zero_add] at hd
    exact hd.trans ((polynomialAffineClass_degree r c (j.val + 1) (F j) (hF j)).trans
      (Nat.add_le_add_right hjh 1))

theorem tagged_affine_phase_top_component {s : ℕ} (h : Fin s)
    (F : Fin s → MvPolynomial I R) (hF : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (a : Fin s → R) (r : I → R) (c : R)
    (hkill : ∀ j, h < j → a j * c = 0) :
    homogeneousComponent (h.val + 1) (∑ j, C (a j) * polynomialAffineClass r c (F j)) =
      C (a h * c ^ (h.val + 1)) * homogeneousComponent (h.val + 1) (F h) := by
  rw [map_sum, Finset.sum_eq_single h]
  · rw [homogeneousComponent_C_mul, polynomialAffineClass_top_component r c h.val (F h) (hF h),
      ← mul_assoc, ← map_mul]
  · intro j _ hj
    by_cases hjh : h < j
    · rw [polynomialAffineClass_mul_eq_constant r c (a j) (hkill j hjh)]
      exact homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega)
    · have hjh' : j.val < h.val := by
        have hle : j ≤ h := le_of_not_gt hjh
        exact_mod_cast (show j < h from lt_of_le_of_ne hle hj)
      apply homogeneousComponent_eq_zero
      have hd := totalDegree_mul (C (a j)) (polynomialAffineClass r c (F j))
      rw [totalDegree_C, zero_add] at hd
      exact (hd.trans (polynomialAffineClass_degree r c (j.val + 1) (F j) (hF j))).trans_lt
        (Nat.add_lt_add_right hjh' 1)
  · simp

theorem zmod_tagged_affine_phase_bias_reduced_denominator [Fintype I]
    (M d : ℕ) [NeZero M] [NeZero d] {s : ℕ} (h : Fin s)
    (F : Fin s → MvPolynomial I (ZMod (M * d)))
    (hF : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (a : Fin s → ZMod (M * d)) (r : I → ZMod (M * d)) (c b : ZMod (M * d))
    (hkill : ∀ j, h < j → a j * c = 0)
    (hdenom : a h * c ^ (h.val + 1) = (d : ZMod (M * d)) * b) :
    ‖𝔼 x : I → ZMod (M * d),
      ZMod.stdAddChar (∑ j, a j * eval (fun i => r i + c * x i) (F j))‖ ^ (2 ^ h.val) ≤
      𝔼 u : Fin h.val → I → ZMod M,
        if polynomialLinearRow (polynomialIterDifference h.val
          (map (ZMod.castHom (dvd_mul_right M d) (ZMod M))
            (C b * homogeneousComponent (h.val + 1) (F h))) u) = 0
        then (1 : ℝ) else 0 := by
  have htop : homogeneousComponent (h.val + 1)
      (∑ j, C (a j) * polynomialAffineClass r c (F j)) =
      C (d : ZMod (M * d)) * (C b * homogeneousComponent (h.val + 1) (F h)) := by
    rw [tagged_affine_phase_top_component h F hF a r c hkill, hdenom, map_mul, mul_assoc]
  have hbound := zmod_polynomial_phase_bias_reduced_denominator M d h.val
    (∑ j, C (a j) * polynomialAffineClass r c (F j))
    (C b * homogeneousComponent (h.val + 1) (F h))
    (tagged_affine_phase_degree h F hF a r c hkill) htop
  simpa only [map_sum, map_mul, eval_C, polynomialAffineClass_eval] using hbound

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

private theorem pow_tag_killed {R : Type*} [CommRing R]
    (p ell : R) (A a k : ℕ) (ha : a ≤ A) (hk : a ≤ k) (hzero : p ^ A = 0) :
    (p ^ (A - a) * ell) * p ^ k = 0 := by
  have hAk : A ≤ A - a + k := by omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hAk
  have hpow : p ^ (A - a + k) = 0 := by rw [ht, pow_add, hzero, zero_mul]
  calc
    _ = p ^ (A - a + k) * ell := by rw [pow_add]; ring
    _ = 0 := by rw [hpow, zero_mul]

private theorem pow_tag_top_factor {R : Type*} [CommRing R]
    (p ell : R) (A a k h B : ℕ) (ha : a ≤ A)
    (hB : B = a - h * k) (hBp : 0 < B) :
    (p ^ (A - a) * ell) * (p ^ k) ^ h = p ^ (A - B) * ell := by
  have hka : h * k < a := Nat.sub_pos_iff_lt.mp (hB ▸ hBp)
  have he : A - a + k * h = A - B := by rw [Nat.mul_comm k h]; omega
  calc
    _ = p ^ (A - a + k * h) * ell := by rw [pow_add, pow_mul]; ring
    _ = _ := by rw [he]

theorem zmod_primePower_tag_factors (p A B k : ℕ) [NeZero p]
    (hBA : B ≤ A) {s : ℕ} (h : Fin s) (depth : Fin s → ℕ)
    (hdepth : ∀ j, depth j ≤ A) (hB : B = depth h - (h.val + 1) * k) (hBp : 0 < B)
    (hhigher : ∀ j, h < j → depth j ≤ k)
    (ell : Fin s → ZMod (p ^ B * p ^ (A - B))) :
    (∀ j, h < j →
      (((p : ZMod (p ^ B * p ^ (A - B))) ^ (A - depth j) * ell j) *
        (p : ZMod (p ^ B * p ^ (A - B))) ^ k = 0)) ∧
    (((p : ZMod (p ^ B * p ^ (A - B))) ^ (A - depth h) * ell h) *
      ((p : ZMod (p ^ B * p ^ (A - B))) ^ k) ^ (h.val + 1) =
      (p ^ (A - B) : ℕ) * ell h) := by
  have hzero : (p : ZMod (p ^ B * p ^ (A - B))) ^ A = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    have he : p ^ B * p ^ (A - B) = p ^ A := by
      rw [← pow_add, Nat.add_sub_of_le hBA]
    rw [he]
  constructor
  · intro j hj
    exact pow_tag_killed _ _ A (depth j) k (hdepth j) (hhigher j hj) hzero
  · simpa only [Nat.cast_pow] using
      pow_tag_top_factor (p : ZMod (p ^ B * p ^ (A - B))) (ell h)
        A (depth h) k (h.val + 1) B (hdepth h) hB hBp

theorem zmod_primePower_tagged_affine_phase_bias {Index : Type*} [Fintype Index]
    (p A B k : ℕ) [NeZero p] (hBA : B ≤ A) {s : ℕ} (h : Fin s)
    (depth : Fin s → ℕ) (hdepth : ∀ j, depth j ≤ A)
    (hB : B = depth h - (h.val + 1) * k) (hBp : 0 < B)
    (hhigher : ∀ j, h < j → depth j ≤ k)
    (F : Fin s → MvPolynomial Index (ZMod (p ^ B * p ^ (A - B))))
    (hF : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (ell : Fin s → ZMod (p ^ B * p ^ (A - B)))
    (r : Index → ZMod (p ^ B * p ^ (A - B))) :
    ‖𝔼 x : Index → ZMod (p ^ B * p ^ (A - B)),
      ZMod.stdAddChar (∑ j, (p : ZMod (p ^ B * p ^ (A - B))) ^ (A - depth j) * ell j *
        eval (fun i => r i + (p : ZMod (p ^ B * p ^ (A - B))) ^ k * x i) (F j))‖ ^
          (2 ^ h.val) ≤
      𝔼 u : Fin h.val → Index → ZMod (p ^ B),
        if polynomialLinearRow (polynomialIterDifference h.val
          (map (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ (A - B))) (ZMod (p ^ B)))
            (C (ell h) * homogeneousComponent (h.val + 1) (F h))) u) = 0
        then (1 : ℝ) else 0 := by
  obtain ⟨hkill, hdenom⟩ := zmod_primePower_tag_factors p A B k hBA h depth hdepth hB hBp hhigher ell
  exact zmod_tagged_affine_phase_bias_reduced_denominator (p ^ B) (p ^ (A - B)) h F hF
    (fun j => (p : ZMod (p ^ B * p ^ (A - B))) ^ (A - depth j) * ell j) r
    ((p : ZMod (p ^ B * p ^ (A - B))) ^ k) (ell h) hkill hdenom

theorem zmod_primePower_tagged_affine_phase_bias_at_modulus {Index : Type*} [Fintype Index]
    (p A B k : ℕ) [NeZero p] (hBA : B ≤ A) {s : ℕ} (h : Fin s)
    (depth : Fin s → ℕ) (hdepth : ∀ j, depth j ≤ A)
    (hB : B = depth h - (h.val + 1) * k) (hBp : 0 < B)
    (hhigher : ∀ j, h < j → depth j ≤ k)
    (F : Fin s → MvPolynomial Index (ZMod (p ^ A)))
    (hF : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (ell : Fin s → ZMod (p ^ A)) (r : Index → ZMod (p ^ A)) :
    ‖𝔼 x : Index → ZMod (p ^ A),
      ZMod.stdAddChar (∑ j, (p : ZMod (p ^ A)) ^ (A - depth j) * ell j *
        eval (fun i => r i + (p : ZMod (p ^ A)) ^ k * x i) (F j))‖ ^ (2 ^ h.val) ≤
      𝔼 u : Fin h.val → Index → ZMod (p ^ B),
        if polynomialLinearRow (polynomialIterDifference h.val
          (map (ZMod.castHom (Nat.pow_dvd_pow p hBA) (ZMod (p ^ B)))
            (C (ell h) * homogeneousComponent (h.val + 1) (F h))) u) = 0
        then (1 : ℝ) else 0 := by
  let c : ZMod (p ^ A) := (p : ZMod (p ^ A)) ^ k
  let a : Fin s → ZMod (p ^ A) := fun j => (p : ZMod (p ^ A)) ^ (A - depth j) * ell j
  have hzero : (p : ZMod (p ^ A)) ^ A = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ A)
  have hkill : ∀ j, h < j → a j * c = 0 := by
    intro j hj
    exact pow_tag_killed _ _ A (depth j) k (hdepth j) (hhigher j hj) hzero
  have hdenom : a h * c ^ (h.val + 1) = (p ^ (A - B) : ℕ) * ell h := by
    simpa only [Nat.cast_pow] using
      pow_tag_top_factor (p : ZMod (p ^ A)) (ell h) A (depth h) k (h.val + 1) B
        (hdepth h) hB hBp
  have htop : homogeneousComponent (h.val + 1)
      (∑ j, C (a j) * polynomialAffineClass r c (F j)) =
      C (p ^ (A - B) : ZMod (p ^ A)) *
        (C (ell h) * homogeneousComponent (h.val + 1) (F h)) := by
    rw [tagged_affine_phase_top_component h F hF a r c hkill, hdenom,
      Nat.cast_pow, map_mul, mul_assoc]
  have hN : p ^ A = p ^ B * p ^ (A - B) := by
    rw [← pow_add, Nat.add_sub_of_le hBA]
  have hbound := zmod_polynomial_phase_bias_reduced_denominator_of_mul
    (p ^ A) (p ^ B) (p ^ (A - B)) hN h.val
    (∑ j, C (a j) * polynomialAffineClass r c (F j))
    (C (ell h) * homogeneousComponent (h.val + 1) (F h))
    (tagged_affine_phase_degree h F hF a r c hkill) (by simpa only [Nat.cast_pow] using htop)
  simpa only [map_sum, map_mul, eval_C, polynomialAffineClass_eval, a, c] using hbound

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

noncomputable def modularRankDecayExponent (s : ℕ) (C : ℝ) : ℝ :=
  C / ((2 ^ s * s.factorial : ℕ) : ℝ) / (2 ^ s : ℕ)

def modularRankChargeFactor (s : ℕ) : ℕ := 4 * s * (2 ^ s * s.factorial)

noncomputable def primePowerHomogeneousRankProbability
    {V J : Type*} [Fintype V] [Fintype J]
    (p A B n : ℕ) [NeZero p] (hBA : B ≤ A)
    (F : J → MvPolynomial V (ZMod (p ^ A))) (row : J → ZMod (p ^ B)) : ℝ :=
  𝔼 u : Fin n → V → ZMod (p ^ B),
    if polynomialLinearRow (polynomialIterDifference n
      (polynomialCharacterRow row (fun i =>
        map (ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B)))
          (homogeneousComponent (n + 1) (F i)))) u) = 0 then 1 else 0

private theorem norm_le_rpow_div_two_pow (n : ℕ) (z : ℂ) (p t : ℝ) (hp : 0 < p)
    (hbound : ‖z‖ ^ (2 ^ n) ≤ p ^ t) :
    ‖z‖ ≤ p ^ (t / (2 ^ n : ℕ)) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2 ^ n : ℕ) ≠ 0)
    (Real.rpow_nonneg hp.le _)
  calc
    _ ≤ p ^ t := hbound
    _ = (p ^ (t / (2 ^ n : ℕ))) ^ (2 ^ n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      congr 1
      have hn : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      exact (div_mul_cancel₀ _ hn).symm

theorem primePower_row_phase_decay_large
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A a b e : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (F : ∀ j, J j → MvPolynomial V (ZMod (p ^ A)))
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ) (_ : b < B) (hBA : B ≤ A) (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      primePowerHomogeneousRankProbability p A B j.val hBA (F j) row ≤
        (p : ℝ) ^ (-C * B))
    (depth : Fin s → ℕ) (hdepth : ∀ j, depth j ≤ A)
    (hmax : ∀ j, depth j ≤ a) (hattained : ∃ j, depth j = a)
    (coeff : ∀ j, J j → ZMod (p ^ A))
    (hunit : ∀ j, 0 < depth j → ∀ {B : ℕ} (hB : B ≤ depth j),
      ∃ i, IsUnit (ZMod.castHom (pow_dvd_pow p (hB.trans (hdepth j)))
        (ZMod (p ^ B)) (coeff j i)))
    (hlarge : modularRankChargeFactor s * (b + e) < a)
    (r : V → ZMod (p ^ A)) :
    ‖𝔼 x : V → ZMod (p ^ A),
      ZMod.stdAddChar (∑ j, (p : ZMod (p ^ A)) ^ (A - depth j) *
        ∑ i, coeff j i * eval (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j i))‖ ≤
      (p : ℝ) ^ (-modularRankDecayExponent s C * a) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  obtain ⟨h, k, B, hek, hhigher, hB, hbB, hBa, hnumeric⟩ :=
    exists_modular_uncharged_decay_parameters hs depth a b e hmax hattained hlarge p C hpR hC
  have hBh : B ≤ depth h := hB ▸ Nat.sub_le _ _
  have hBA : B ≤ A := hBh.trans (hdepth h)
  have hBp : 0 < B := (Nat.zero_le b).trans_lt hbB
  let Fs (j : Fin s) : MvPolynomial V (ZMod (p ^ A)) := polynomialCharacterRow (coeff j) (F j)
  have hFs : ∀ j, (Fs j).totalDegree ≤ j.val + 1 := by
    intro j
    exact polynomialCharacterRow_totalDegree_le _ _ (hF j)
  let f : (V → ZMod (p ^ A)) → ℂ := fun t =>
    ZMod.stdAddChar (∑ j, (p : ZMod (p ^ A)) ^ (A - depth j) * ∑ i, coeff j i * eval t (F j i))
  have hclasses (t : V → ZMod (p ^ A)) :
      ‖𝔼 x : V → ZMod (p ^ A), f (fun v => t v + (p : ZMod (p ^ A)) ^ k * x v)‖ ≤
        (p : ℝ) ^ (-C * B / (2 ^ h.val : ℕ)) := by
    have hphase := zmod_primePower_tagged_affine_phase_bias_at_modulus p A B k hBA h
      depth hdepth hB hBp hhigher Fs hFs (fun _ => 1) t
    have hr := hrank B hbB hBA h
      (fun i => ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B)) (coeff h i))
      (hunit h (hBp.trans_le hBh) hBh)
    have hprob : (𝔼 u : Fin h.val → V → ZMod (p ^ B),
        if polynomialLinearRow (polynomialIterDifference h.val
          (map (ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B)))
            (homogeneousComponent (h.val + 1) (Fs h))) u) = 0 then (1 : ℝ) else 0) ≤
          (p : ℝ) ^ (-C * B) := by
      simpa only [primePowerHomogeneousRankProbability, Fs,
        polynomialCharacterRow_homogeneousComponent, polynomialCharacterRow_map] using hr
    have hbias : ‖𝔼 x : V → ZMod (p ^ A),
        f (fun v => t v + (p : ZMod (p ^ A)) ^ k * x v)‖ ^ (2 ^ h.val) ≤
          (p : ℝ) ^ (-C * B) := by
      apply le_trans ?_ hprob
      simpa only [mul_one, map_one, one_mul, f, Fs, polynomialCharacterRow_eval] using hphase
    exact norm_le_rpow_div_two_pow h.val _ p (-C * B) (by exact_mod_cast hp.pos) hbias
  have hcoarse := norm_scalar_affine_class_mean_le
    ((p : ZMod (p ^ A)) ^ e) ((p : ZMod (p ^ A)) ^ (k - e)) r f
    ((p : ℝ) ^ (-C * B / (2 ^ h.val : ℕ))) (by
      simpa only [← pow_add, Nat.add_sub_of_le hek] using hclasses)
  exact hcoarse.trans hnumeric

theorem primePower_polynomial_character_decay
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A a b e : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (F : ∀ j, J j → MvPolynomial V (ZMod (p ^ A)))
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ) (_ : b < B) (hBA : B ≤ A) (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      primePowerHomogeneousRankProbability p A B j.val hBA (F j) row ≤
        (p : ℝ) ^ (-C * B))
    (χ : AddChar (∀ j, J j → ZMod (p ^ A)) ℂ) (horder : orderOf χ = p ^ a)
    (r : V → ZMod (p ^ A)) :
    ‖𝔼 x : V → ZMod (p ^ A),
      χ (fun j i => eval (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j i))‖ ≤
      (p : ℝ) ^ (modularRankDecayExponent s C * modularRankChargeFactor s * (b + e)) *
        (p : ℝ) ^ (-modularRankDecayExponent s C * a) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hP : 0 ≤ modularRankDecayExponent s C := by
    dsimp [modularRankDecayExponent]
    positivity
  have hnorm : ‖𝔼 x : V → ZMod (p ^ A),
      χ (fun j i => eval (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j i))‖ ≤ 1 := by
    calc
      _ ≤ 𝔼 x : V → ZMod (p ^ A),
          ‖χ (fun j i => eval (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j i))‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ = 1 := by simp only [χ.norm_apply, Fintype.expect_const]
  apply modular_local_decay_budget hpR hP (by positivity) (by positivity) hnorm
  intro hlargeR
  have hlarge : modularRankChargeFactor s * (b + e) < a := by
    exact_mod_cast hlargeR
  let : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨depth, hdepth, coeff, hcoord, hunit, hphase⟩ :=
    exists_primePower_tagged_ambient_rows hp χ
  obtain ⟨hmax, hattained⟩ := primePower_character_tag_depth_max hp χ depth hcoord horder
  have h := primePower_row_phase_decay_large hs p A a b e hp C hC F hF hrank
    depth hdepth hmax hattained coeff hunit hlarge r
  simpa only [hphase, Nat.cast_pow] using h

theorem primePower_polynomial_image_characteristic_decay
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A b e : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (F : ∀ j, J j → MvPolynomial V (ZMod (p ^ A)))
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ) (_ : b < B) (hBA : B ≤ A) (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      primePowerHomogeneousRankProbability p A B j.val hBA (F j) row ≤
        (p : ℝ) ^ (-C * B))
    (r : V → ZMod (p ^ A)) (χ : AddChar (∀ j, J j → ZMod (p ^ A)) ℂ) :
    ‖finiteImageCharacteristic (FiniteProbabilityWeights.uniform (V → ZMod (p ^ A)))
      (fun x j i => eval (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j i)) χ‖ ≤
      ((p ^ (b + e) : ℕ) : ℝ) ^ (modularRankDecayExponent s C * modularRankChargeFactor s) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent s C) := by
  have hkill : χ ^ (p ^ A) = 1 := by
    ext x
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow]
    have hz : (p ^ A) • x = 0 := by
      ext j i
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [hz, AddChar.map_zero_eq_one, AddChar.one_apply]
  obtain ⟨a, _, horder⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hkill)
  have h := primePower_polynomial_character_decay hs p A a b e hp C hC F hF hrank χ horder r
  rw [finiteImageCharacteristic, FiniteProbabilityWeights.uniform_complexMean]
  apply h.trans_eq
  rw [horder, Nat.cast_pow, Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ p),
    ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ p)]
  congr 1 <;> congr 1 <;> push_cast <;> ring

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem totalDegree_map_le {V R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : MvPolynomial V R) : (map φ F).totalDegree ≤ F.totalDegree := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  exact le_totalDegree (support_map_subset φ F hm)

noncomputable def integerPolynomialRankProbability
    {V J : Type*} [Fintype V] [Fintype J]
    (p B n : ℕ) [NeZero p]
    (F : J → MvPolynomial V ℤ) (row : J → ZMod (p ^ B)) : ℝ :=
  𝔼 u : Fin n → V → ZMod (p ^ B),
    if polynomialLinearRow (polynomialIterDifference n
      (polynomialCharacterRow row (fun i =>
        map (Int.castRingHom (ZMod (p ^ B)))
          (homogeneousComponent (n + 1) (F i)))) u) = 0 then 1 else 0

theorem map_integerPolynomial_homogeneousComponent
    {V : Type*} (p A B d : ℕ) [NeZero p] (hBA : B ≤ A)
    (F : MvPolynomial V ℤ) :
    map (ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B)))
      (homogeneousComponent d (map (Int.castRingHom (ZMod (p ^ A))) F)) =
      map (Int.castRingHom (ZMod (p ^ B))) (homogeneousComponent d F) := by
  have hcomp : (ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B))).comp
      (Int.castRingHom (ZMod (p ^ A))) = Int.castRingHom (ZMod (p ^ B)) :=
    RingHom.eq_intCast' _
  rw [← map_homogeneousComponent, MvPolynomial.map_map, hcomp]

theorem primePowerHomogeneousRankProbability_integerPolynomial
    {V J : Type*} [Fintype V] [Fintype J]
    (p A B n : ℕ) [NeZero p] (hBA : B ≤ A)
    (F : J → MvPolynomial V ℤ) (row : J → ZMod (p ^ B)) :
    primePowerHomogeneousRankProbability p A B n hBA
      (fun i => map (Int.castRingHom (ZMod (p ^ A))) (F i)) row =
      integerPolynomialRankProbability p B n F row := by
  unfold primePowerHomogeneousRankProbability integerPolynomialRankProbability
  have hF : (fun i => map (ZMod.castHom (pow_dvd_pow p hBA) (ZMod (p ^ B)))
      (homogeneousComponent (n + 1) (map (Int.castRingHom (ZMod (p ^ A))) (F i)))) =
      (fun i => map (Int.castRingHom (ZMod (p ^ B)))
        (homogeneousComponent (n + 1) (F i))) := by
    funext i
    exact map_integerPolynomial_homogeneousComponent p A B (n + 1) hBA (F i)
  rw [hF]

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem primePower_crt_coprime {L : Type*} (p A : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) :
    Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)) := by
  intro l k hlk
  exact Nat.coprime_pow_primes (A l) (A k) (hp l) (hp k) (hinj.ne hlk)

theorem crt_integer_polynomial_characteristic_decay
    {L V : Type*} [Fintype L] [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A b e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (C : ℝ) (hC : 0 ≤ C)
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (l : L) (B : ℕ) (_ : b l < B) (_hBA : B ≤ A l) (j : Fin s)
      (row : J j → ZMod (p l ^ B)), (∃ i, IsUnit (row i)) →
      integerPolynomialRankProbability (p l) B j.val (F j) row ≤
        (p l : ℝ) ^ (-C * B))
    (r : ∀ l, V → ZMod (p l ^ A l))
    (χ : AddChar (∀ j, J j → ZMod (∏ l, p l ^ A l)) ℂ) :
    ‖finiteImageCharacteristic
      (FiniteProbabilityWeights.pi (fun l => FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l))))
      (fun x j i => eval₂ (Int.castRingHom (ZMod (∏ l, p l ^ A l)))
        (crtInput (fun l => p l ^ A l) (primePower_crt_coprime p A hp hinj)
          (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v)) (F j i)) χ‖ ≤
      (∏ l, ((p l ^ (b l + e l) : ℕ) : ℝ)) ^
        (modularRankDecayExponent s C * modularRankChargeFactor s) *
          (orderOf χ : ℝ) ^ (-modularRankDecayExponent s C) := by
  let q : L → ℕ := fun l => p l ^ A l
  let : ∀ l, NeZero (q l) := fun l => inferInstanceAs (NeZero (p l ^ A l))
  let : NeZero (∏ l, q l) := ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => NeZero.ne (q l))⟩
  let hq := primePower_crt_coprime p A hp hinj
  let E := taggedOutputCRTEquiv J q hq
  let law := fun l => FiniteProbabilityWeights.uniform (V → ZMod (q l))
  let Y : ∀ l, (V → ZMod (q l)) → (∀ j, J j → ZMod (q l)) :=
    fun l x j i => eval₂ (Int.castRingHom (ZMod (q l)))
      (fun v => r l v + (p l : ZMod (q l)) ^ e l * x v) (F j i)
  let cap : L → ℝ := fun l => ((p l ^ (b l + e l) : ℕ) : ℝ)
  have hkill : ∀ l (z : ∀ j, J j → ZMod (q l)), q l • z = 0 := by
    intro l z
    ext j i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have hlocal (l : L) (ψ : AddChar (∀ j, J j → ZMod (q l)) ℂ) :
      ‖finiteImageCharacteristic (law l) (Y l) ψ‖ ≤
        cap l ^ (modularRankDecayExponent s C * modularRankChargeFactor s) *
          (orderOf ψ : ℝ) ^ (-modularRankDecayExponent s C) := by
    have hFl : ∀ j i, (map (Int.castRingHom (ZMod (p l ^ A l))) (F j i)).totalDegree ≤
        j.val + 1 := by
      intro j i
      apply le_trans _ (hF j i)
      exact Finset.sup_mono (support_map_subset _ _)
    have h := primePower_polynomial_image_characteristic_decay hs (p l) (A l) (b l) (e l)
      (hp l) C hC (fun j i => map (Int.castRingHom (ZMod (p l ^ A l))) (F j i))
      hFl (by
        intro B hbB hBA j row hunit
        rw [primePowerHomogeneousRankProbability_integerPolynomial]
        exact hrank l B hbB hBA j row hunit) (r l) ψ
    simpa only [eval_map, law, Y, cap, q] using h
  have hglobal := finiteImageCharacteristic_crt_decay E law Y q hkill hq cap
    (modularRankDecayExponent s C * modularRankChargeFactor s)
    (modularRankDecayExponent s C) (fun l => Nat.cast_nonneg _) hlocal χ
  have houtput : (fun x : ∀ l, V → ZMod (q l) => E.symm (fun l => Y l (x l))) =
      (fun x j i => eval₂ (Int.castRingHom (ZMod (∏ l, p l ^ A l)))
        (crtInput (fun l => p l ^ A l) hq
          (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v)) (F j i)) := by
    funext x
    exact taggedOutputCRTEquiv_symm_integerPolynomial_eval J q hq F
      (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v)
  rw [houtput] at hglobal
  exact hglobal

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [Fintype V]

noncomputable def crtPrimePowerPolynomialLaw (p A : L → ℕ) [∀ l, NeZero (p l)] :
    FiniteProbabilityWeights (∀ l, V → ZMod (p l ^ A l)) :=
  FiniteProbabilityWeights.pi (fun l => FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))

noncomputable def crtPrimePowerPolynomialMap {s : ℕ} {J : Fin s → Type*}
    (p A e : L → ℕ) (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : ∀ j, J j → MvPolynomial V ℤ) (r : ∀ l, V → ZMod (p l ^ A l))
    (x : ∀ l, V → ZMod (p l ^ A l)) (j : Fin s) (i : J j) : ZMod (∏ l, p l ^ A l) :=
  eval₂ (Int.castRingHom (ZMod (∏ l, p l ^ A l)))
    (crtInput (fun l => p l ^ A l) hq
      (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v)) (F j i)

noncomputable def crtPolynomialCharge (p b e : L → ℕ) (s : ℕ) (C : ℝ) : ℝ :=
  (∏ l, ((p l ^ (b l + e l) : ℕ) : ℝ)) ^
    (modularRankDecayExponent s C * modularRankChargeFactor s)

theorem crt_integer_polynomial_density_order_bounds
    {s : ℕ} (hs : 0 < s) {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A b e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (l : L) (B : ℕ), b l < B → B ≤ A l → ∀ (j : Fin s)
      (row : J j → ZMod (p l ^ B)), (∃ i, IsUnit (row i)) →
      integerPolynomialRankProbability (p l) B j.val (F j) row ≤ (p l : ℝ) ^ (-C * B))
    (r : ∀ l, V → ZMod (p l ^ A l)) (T : ℕ) (hT : 0 < T) :
    letI : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    let law := crtPrimePowerPolynomialLaw (V := V) p A
    let Y := crtPrimePowerPolynomialMap p A e (primePower_crt_coprime p A hp hinj) F r
    let cap := crtPolynomialCharge p b e s C
    let S := Finset.univ.filter
      (fun χ : AddChar (∀ j, J j → ZMod (∏ l, p l ^ A l)) ℂ => orderOf χ ≤ T)
    (∀ z, (Fintype.card (∀ j, J j → ZMod (∏ l, p l ^ A l)) : ℝ) *
      finiteImageMass law Y z ≤ 1 + cap) ∧
    S.card ≤ T ^ (Fintype.card (Sigma J) + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic law Y χ‖) ≤
      (T : ℝ) ^ (Fintype.card (Sigma J) + 1) ∧
    ∀ z, ‖(Fintype.card (∀ j, J j → ZMod (∏ l, p l ^ A l)) : ℂ) * finiteImageMass law Y z -
      ∑ χ ∈ S, finiteImageCharacteristic law Y χ * star (χ z)‖ ≤ cap / T := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  dsimp only
  have hcap : 0 ≤ crtPolynomialCharge p b e s C :=
    Real.rpow_nonneg (Finset.prod_nonneg (fun l _ => Nat.cast_nonneg _)) _
  have hdecay (χ : AddChar (∀ j, J j → ZMod (∏ l, p l ^ A l)) ℂ) :=
    crt_integer_polynomial_characteristic_decay hs p A b e hp hinj C hC F hF hrank r χ
  have h := taggedZModImage_order_bounds J (∏ l, p l ^ A l)
    (crtPrimePowerPolynomialLaw (V := V) p A)
    (crtPrimePowerPolynomialMap p A e (primePower_crt_coprime p A hp hinj) F r)
    hcap hP hdecay T hT
  dsimp only at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card] using h.1
  · exact h.2.1
  · exact h.2.2.1
  · simpa only [← Nat.card_eq_fintype_card] using h.2.2.2

end Erdos3


namespace Erdos3
open scoped BigOperators Classical

theorem largestTestedBadDepth_not_bad {Ω : Type*} (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω) {a : ℕ}
    (ha : largestTestedBadDepth A bad p x < a) (hA : a ≤ A p) : ¬ bad p a x := by
  intro hbad
  have hmem : a ∈ (Finset.Icc 1 (A p)).filter (fun a => bad p a x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hA⟩, hbad⟩
  exact (not_le_of_gt ha) (Finset.le_sup (f := id) hmem)

theorem crtPolynomialCharge_le_of_bad_product {L : Type*} [Fintype L]
    (p b e : L → ℕ) (s : ℕ) {C : ℝ} (hC : 0 ≤ C) {R : ℕ}
    (hbad : (∏ l, p l ^ b l) ≤ R) :
    crtPolynomialCharge p b e s C ≤
      ((R * ∏ l, p l ^ e l : ℕ) : ℝ) ^
        (modularRankDecayExponent s C * modularRankChargeFactor s) := by
  have hP : 0 ≤ modularRankDecayExponent s C := by
    unfold modularRankDecayExponent
    positivity
  unfold crtPolynomialCharge
  apply Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) ?_
    (mul_nonneg hP (Nat.cast_nonneg _))
  rw [← Nat.cast_prod]
  exact_mod_cast (show (∏ l, p l ^ (b l + e l)) ≤ R * ∏ l, p l ^ e l from by
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib]
    exact Nat.mul_le_mul_right _ hbad)

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTranslationActionCompatibility
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

variable {σ : Type*}

noncomputable def integerCoefficientPolynomials (σ : Type*) : Subalgebra ℤ (MvPolynomial σ ℚ) :=
  (MvPolynomial.mapAlgHom (Int.castRingHom ℚ).toIntAlgHom).range

theorem mem_integerCoefficientPolynomials (P : MvPolynomial σ ℚ) :
    P ∈ integerCoefficientPolynomials σ ↔ ∃ Q : MvPolynomial σ ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) Q = P := Iff.rfl

theorem mem_integerCoefficientPolynomials_iff (P : MvPolynomial σ ℚ) :
    P ∈ integerCoefficientPolynomials σ ↔ ∀ a, ∃ z : ℤ, P.coeff a = (z : ℚ) := by
  change P ∈ (MvPolynomial.mapAlgHom (Int.castRingHom ℚ).toIntAlgHom).range.toSubmodule ↔ _
  rw [MvPolynomial.range_mapAlgHom, MvPolynomial.mem_coeffsIn]
  constructor
  · intro h a
    obtain ⟨z, hz⟩ := h a
    exact ⟨z, hz.symm⟩
  · intro h a
    obtain ⟨z, hz⟩ := h a
    exact ⟨z, hz.symm⟩

theorem integerCoefficientPolynomials_X (i : σ) :
    (X i : MvPolynomial σ ℚ) ∈ integerCoefficientPolynomials σ :=
  ⟨X i, MvPolynomial.map_X _ _⟩

theorem integerCoefficientPolynomials_C (z : ℤ) :
    (C (z : ℚ) : MvPolynomial σ ℚ) ∈ integerCoefficientPolynomials σ :=
  ⟨C z, MvPolynomial.map_C _ _⟩

theorem integerCoefficientPolynomials_rat_smul {c : ℚ} (hc : ∃ z : ℤ, c = (z : ℚ))
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    c • P ∈ integerCoefficientPolynomials σ := by
  obtain ⟨z, rfl⟩ := hc
  apply (mem_integerCoefficientPolynomials_iff _).mpr
  intro a
  obtain ⟨v, hv⟩ := (mem_integerCoefficientPolynomials_iff P).mp hP a
  refine ⟨z * v, ?_⟩
  simp [hv]

theorem integerPolynomialHom_preserves
    (F : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ)
    (hF : ∀ i, F (X i) ∈ integerCoefficientPolynomials σ)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    F P ∈ integerCoefficientPolynomials σ := by
  obtain ⟨Q, rfl⟩ := (mem_integerCoefficientPolynomials P).mp hP
  clear hP
  induction Q using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.map_C]
    change F (C (z : ℚ)) ∈ integerCoefficientPolynomials σ
    rw [show F (C (z : ℚ)) = C (z : ℚ) from F.commutes _]
    exact integerCoefficientPolynomials_C z
  | add P Q hP hQ =>
    simpa only [map_add] using (integerCoefficientPolynomials σ).add_mem hP hQ
  | mul_X P i hP =>
    simpa only [map_mul, MvPolynomial.map_X] using
      (integerCoefficientPolynomials σ).mul_mem hP (hF i)

theorem integerPolynomialDerivation_preserves
    (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (hD : ∀ i, D (X i) ∈ integerCoefficientPolynomials σ)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    D P ∈ integerCoefficientPolynomials σ := by
  obtain ⟨Q, rfl⟩ := (mem_integerCoefficientPolynomials P).mp hP
  clear hP
  induction Q using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.map_C, MvPolynomial.derivation_C]
    exact (integerCoefficientPolynomials σ).zero_mem
  | add P Q hP hQ =>
    simpa only [map_add] using (integerCoefficientPolynomials σ).add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.map_X, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (integerCoefficientPolynomials σ).add_mem
      ((integerCoefficientPolynomials σ).mul_mem ⟨P, rfl⟩ (hD i))
      ((integerCoefficientPolynomials σ).mul_mem (integerCoefficientPolynomials_X i) hP)

theorem integerPolynomialDerivation_pow
    (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (hD : ∀ i, D (X i) ∈ integerCoefficientPolynomials σ)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) (k : ℕ) :
    (D.toLinearMap ^ k) P ∈ integerCoefficientPolynomials σ := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact integerPolynomialDerivation_preserves D hD ih

end Erdos3


namespace Erdos3.PolynomialTranslationGroupOver

open MvPolynomial
variable {R σ : Type*} [CommRing R]

noncomputable def actionHom (g : PolynomialTranslationGroupOver R σ) :
    MvPolynomial (σ ⊕ Unit) R →ₐ[R] MvPolynomial (σ ⊕ Unit) R :=
  aeval (Sum.elim (fun i => X (Sum.inl i) + C (g.base i))
    (fun u => X (Sum.inr u) + rename Sum.inl (polynomialTranslate g.base g.polynomial)))

@[simp] theorem actionHom_X_inl (g : PolynomialTranslationGroupOver R σ) (i : σ) :
    actionHom g (X (Sum.inl i)) = X (Sum.inl i) + C (g.base i) := by simp [actionHom]

@[simp] theorem actionHom_X_inr (g : PolynomialTranslationGroupOver R σ) (u : Unit) :
    actionHom g (X (Sum.inr u)) =
      X (Sum.inr u) + rename Sum.inl (polynomialTranslate g.base g.polynomial) := by simp [actionHom]

@[simp] theorem actionHom_C (g : PolynomialTranslationGroupOver R σ) (r : R) :
    actionHom g (C r) = C r := by simp [actionHom]

theorem actionHom_rename (g : PolynomialTranslationGroupOver R σ) (P : MvPolynomial σ R) :
    actionHom g (rename Sum.inl P) = rename Sum.inl (polynomialTranslate g.base P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP => simp only [map_mul,rename_X,actionHom_X_inl,hP,polynomialTranslate_X,
      map_add,rename_C]

@[simp] theorem actionHom_one (P : MvPolynomial (σ ⊕ Unit) R) : actionHom 1 P = P := by
  have hh : actionHom (1 : PolynomialTranslationGroupOver R σ) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp
  exact DFunLike.congr_fun hh P

theorem actionHom_mul (g h : PolynomialTranslationGroupOver R σ)
    (P : MvPolynomial (σ ⊕ Unit) R) :
    actionHom (g*h) P = actionHom g (actionHom h P) := by
  have hh : actionHom (g*h) = (actionHom g).comp (actionHom h) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i => simp [Pi.add_apply, add_assoc]
    | inr u =>
      simp only [actionHom_X_inr,base_mul,polynomial_mul,map_add,polynomialTranslate_comp_ring,
        AlgHom.comp_apply,actionHom_rename]
      rw [show g.base + h.base + -h.base = g.base by abel]
      abel
  exact DFunLike.congr_fun hh P

noncomputable def action (g : PolynomialTranslationGroupOver R σ) :
    MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R :=
  { actionHom g with
    invFun := actionHom g⁻¹
    left_inv := fun P => by
      change actionHom g⁻¹ (actionHom g P) = P
      rw [← actionHom_mul, inv_mul_cancel, actionHom_one]
    right_inv := fun P => by
      change actionHom g (actionHom g⁻¹ P) = P
      rw [← actionHom_mul, mul_inv_cancel, actionHom_one] }

noncomputable def actionMonoidHom : PolynomialTranslationGroupOver R σ →*
    (MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R) where
  toFun := action
  map_one' := by apply AlgEquiv.ext; intro P; exact actionHom_one P
  map_mul' g h := by apply AlgEquiv.ext; intro P; exact actionHom_mul g h P

theorem actionMonoidHom_injective : Function.Injective (actionMonoidHom (R := R) (σ := σ)) := by
  intro g h heq
  have hb : g.base = h.base := by
    funext i
    have hh := congrArg (fun f : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R]
      MvPolynomial (σ ⊕ Unit) R => f (X (Sum.inl i))) heq
    change actionHom g (X (Sum.inl i)) = actionHom h (X (Sum.inl i)) at hh
    rw [actionHom_X_inl,actionHom_X_inl] at hh
    exact MvPolynomial.C_injective (σ ⊕ Unit) R (add_left_cancel hh)
  apply PolynomialTranslationGroupOver.ext hb
  have hh := congrArg (fun f : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R]
    MvPolynomial (σ ⊕ Unit) R => f (X (Sum.inr ()))) heq
  change actionHom g (X (Sum.inr ())) = actionHom h (X (Sum.inr ())) at hh
  rw [actionHom_X_inr,actionHom_X_inr] at hh
  have hp := MvPolynomial.rename_injective Sum.inl Sum.inl_injective (add_left_cancel hh)
  have hp' := congrArg (polynomialTranslate (-g.base)) hp
  simpa only [hb, polynomialTranslate_comp_ring, neg_add_cancel, polynomialTranslate_zero_ring] using hp'

end Erdos3.PolynomialTranslationGroupOver


namespace Erdos3

open MvPolynomial

variable {B R S : Type*} [CommRing R] [CommRing S]

theorem polynomialTranslate_map_ring (φ : R →+* S) (h : B → R)
    (P : MvPolynomial B R) :
    MvPolynomial.map φ (polynomialTranslate h P) =
      polynomialTranslate (fun i => φ (h i)) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, polynomialTranslate_X, map_add, map_X, map_C]

namespace PolynomialTranslationGroupOver

noncomputable def map (φ : R →+* S) :
    PolynomialTranslationGroupOver R B →* PolynomialTranslationGroupOver S B where
  toFun g := ⟨fun i => φ (g.base i), MvPolynomial.map φ g.polynomial⟩
  map_one' := by ext <;> simp
  map_mul' g h := by
    apply PolynomialTranslationGroupOver.ext
    · ext i; simp
    · simp only [polynomial_mul, map_add, polynomialTranslate_map_ring]
      congr 1
      congr 1
      exact congrArg polynomialTranslate (funext (fun i => map_neg φ (h.base i)))

@[simp] theorem map_base (φ : R →+* S) (g : PolynomialTranslationGroupOver R B) (i : B) :
    (PolynomialTranslationGroupOver.map φ g).base i = φ (g.base i) := rfl

@[simp] theorem map_polynomial (φ : R →+* S) (g : PolynomialTranslationGroupOver R B) :
    (PolynomialTranslationGroupOver.map φ g).polynomial = MvPolynomial.map φ g.polynomial := rfl

end PolynomialTranslationGroupOver

end Erdos3


namespace Erdos3.PolynomialTranslationGroupOver

open MvPolynomial
variable {σ R : Type*} [CommRing R]

noncomputable def actionElement (x : σ → R) (Q : MvPolynomial σ R) :
    PolynomialTranslationGroupOver R σ := ⟨x, polynomialTranslate (-x) Q⟩

@[simp] theorem actionElement_X_inl (x : σ → R) (Q : MvPolynomial σ R) (i : σ) :
    actionMonoidHom (actionElement x Q) (X (Sum.inl i)) = X (Sum.inl i) + C (x i) :=
  actionHom_X_inl _ i

@[simp] theorem actionElement_X_inr (x : σ → R) (Q : MvPolynomial σ R) (u : Unit) :
    actionMonoidHom (actionElement x Q) (X (Sum.inr u)) = X (Sum.inr u) + rename Sum.inl Q := by
  change actionHom (actionElement x Q) (X (Sum.inr u)) = _
  rw [actionHom_X_inr]
  change X (Sum.inr u) + rename Sum.inl (polynomialTranslate x (polynomialTranslate (-x) Q)) = _
  rw [polynomialTranslate_comp_ring, add_neg_cancel, polynomialTranslate_zero_ring]

theorem action_eq_of_shape
    (f : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R)
    (x : σ → R) (Q : MvPolynomial σ R)
    (hbase : ∀ i, f (X (Sum.inl i)) = X (Sum.inl i) + C (x i))
    (hextra : f (X (Sum.inr ())) = X (Sum.inr ()) + rename Sum.inl Q) :
    actionMonoidHom (actionElement x Q) = f := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i => exact (actionElement_X_inl x Q i).trans (hbase i).symm
  | inr u => cases u; exact (actionElement_X_inr x Q ()).trans hextra.symm

theorem existsUnique_action_of_shape
    (f : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R)
    (x : σ → R) (Q : MvPolynomial σ R)
    (hbase : ∀ i, f (X (Sum.inl i)) = X (Sum.inl i) + C (x i))
    (hextra : f (X (Sum.inr ())) = X (Sum.inr ()) + rename Sum.inl Q) :
    ∃! g : PolynomialTranslationGroupOver R σ, actionMonoidHom g = f := by
  refine ⟨actionElement x Q, action_eq_of_shape f x Q hbase hextra, ?_⟩
  intro g hg
  exact actionMonoidHom_injective (hg.trans (action_eq_of_shape f x Q hbase hextra).symm)

end Erdos3.PolynomialTranslationGroupOver


namespace Erdos3

open MvPolynomial
variable {σ R : Type*} [CommRing R]

theorem eval_polynomialTranslate_ring (z h : σ → R) (P : MvPolynomial σ R) :
    eval z (polynomialTranslate h P) = eval (z+h) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,Pi.add_apply]

namespace PolynomialTranslationGroupOver

theorem action_inverse_X_inl_eval (g : PolynomialTranslationGroupOver R σ)
    (β : σ → R) (y : R) (i : σ) :
    eval (Sum.elim β (fun _ : Unit => y))
      ((actionMonoidHom g).symm (X (Sum.inl i))) = β i - g.base i := by
  have he : (actionMonoidHom g).symm = actionMonoidHom g⁻¹ := (map_inv actionMonoidHom g).symm
  rw [he]
  change eval _ (actionHom g⁻¹ (X (Sum.inl i))) = _
  rw [actionHom_X_inl]
  simp [sub_eq_add_neg]

theorem action_inverse_X_inr_eval (g : PolynomialTranslationGroupOver R σ)
    (β : σ → R) (y : R) :
    eval (Sum.elim β (fun _ : Unit => y))
      ((actionMonoidHom g).symm (X (Sum.inr ()))) = y - eval β g.polynomial := by
  have he : (actionMonoidHom g).symm = actionMonoidHom g⁻¹ := (map_inv actionMonoidHom g).symm
  rw [he]
  change eval _ (actionHom g⁻¹ (X (Sum.inr ()))) = _
  rw [actionHom_X_inr]
  simp only [base_inv,polynomial_inv,map_neg,polynomialTranslate_comp_ring,
    neg_add_cancel,polynomialTranslate_zero_ring]
  simp [MvPolynomial.eval_rename,sub_eq_add_neg]

theorem phase_argument_eq_inverse_point
    (g : PolynomialTranslationGroupOver R σ) (D₀ : MvPolynomial σ R) (β : σ → R) :
    eval β g.polynomial + eval (β - g.base) D₀ =
      eval (fun i => eval (Sum.elim β (fun _ : Unit => (0:R)))
        ((actionMonoidHom g).symm (X (Sum.inl i)))) D₀ -
      eval (Sum.elim β (fun _ : Unit => (0:R)))
        ((actionMonoidHom g).symm (X (Sum.inr ()))) := by
  simp only [action_inverse_X_inl_eval,action_inverse_X_inr_eval,zero_sub,sub_neg_eq_add]
  exact add_comm _ _

end PolynomialTranslationGroupOver
end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ τ : Type*}

theorem integerCoefficientPolynomials_C_iff (c : ℚ) :
    (C c : MvPolynomial σ ℚ) ∈ integerCoefficientPolynomials σ ↔
      ∃ z : ℤ, c = (z : ℚ) := by
  constructor
  · intro hc
    simpa using
      (mem_integerCoefficientPolynomials_iff (C c)).mp hc 0
  · rintro ⟨z, rfl⟩
    exact integerCoefficientPolynomials_C z

theorem integerCoefficientPolynomials_rename (f : σ → τ)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    rename f P ∈ integerCoefficientPolynomials τ := by
  obtain ⟨Q, rfl⟩ := (mem_integerCoefficientPolynomials P).mp hP
  exact ⟨rename f Q, MvPolynomial.map_rename _ _ _⟩

theorem integerCoefficientPolynomials_rename_iff (f : σ → τ)
    (hf : Function.Injective f) (P : MvPolynomial σ ℚ) :
    rename f P ∈ integerCoefficientPolynomials τ ↔
      P ∈ integerCoefficientPolynomials σ := by
  constructor
  · intro hP
    apply (mem_integerCoefficientPolynomials_iff P).mpr
    intro a
    simpa only [MvPolynomial.coeff_rename_mapDomain f hf] using
      (mem_integerCoefficientPolynomials_iff (rename f P)).mp hP (a.mapDomain f)
  · exact integerCoefficientPolynomials_rename f

theorem integerCoefficientPolynomials_translate (b : σ → ℚ)
    (hb : ∀ i, ∃ z : ℤ, b i = (z : ℚ))
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    polynomialTranslate b P ∈ integerCoefficientPolynomials σ := by
  apply integerPolynomialHom_preserves (polynomialTranslate b) _ hP
  intro i
  rw [polynomialTranslate_X]
  exact (integerCoefficientPolynomials σ).add_mem
    (integerCoefficientPolynomials_X i)
    ((integerCoefficientPolynomials_C_iff (b i)).mpr (hb i))

theorem integerCoefficientPolynomials_translate_iff (b : σ → ℚ)
    (hb : ∀ i, ∃ z : ℤ, b i = (z : ℚ)) (P : MvPolynomial σ ℚ) :
    polynomialTranslate b P ∈ integerCoefficientPolynomials σ ↔
      P ∈ integerCoefficientPolynomials σ := by
  constructor
  · intro hP
    have hneg : ∀ i, ∃ z : ℤ, (-b) i = (z : ℚ) := by
      intro i
      obtain ⟨z, hz⟩ := hb i
      exact ⟨-z, by simp [hz]⟩
    have h := integerCoefficientPolynomials_translate (-b) hneg hP
    simpa only [polynomialTranslate_comp_ring, neg_add_cancel,
      polynomialTranslate_zero_ring] using h
  · exact integerCoefficientPolynomials_translate b hb

end Erdos3


namespace Erdos3.PolynomialTranslationGroupOver

open MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S]

theorem map_actionHom (φ : R →+* S) (g : PolynomialTranslationGroupOver R σ)
    (P : MvPolynomial (σ ⊕ Unit) R) :
    MvPolynomial.map φ (actionHom g P) =
      actionHom (PolynomialTranslationGroupOver.map φ g) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP =>
      simp only [map_mul,hP,MvPolynomial.map_X]
      congr 1
      cases i with
      | inl i => simp
      | inr u =>
          simp only [actionHom_X_inr,map_add,map_X,MvPolynomial.map_rename,
            polynomialTranslate_map_ring,map_polynomial]
          rfl

noncomputable def rationalEquiv : PolynomialTranslationGroup σ ≃* PolynomialTranslationGroupOver ℚ σ where
  toFun g := ⟨g.base,g.polynomial⟩
  invFun g := ⟨g.base,g.polynomial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem rationalEquiv_action (g : PolynomialTranslationGroup σ) :
    actionMonoidHom (rationalEquiv g) = PolynomialTranslationGroup.actionMonoidHom g := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> rfl

end Erdos3.PolynomialTranslationGroupOver

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoefficientNormalization
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

variable {σ : Type*}

noncomputable def roundedIntegerPolynomial (P : MvPolynomial σ ℝ) : MvPolynomial σ ℤ :=
  .ofCoeff ((AddMonoidAlgebra.coeff P).mapRange round round_zero)

@[simp] theorem roundedIntegerPolynomial_coeff (P : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    (roundedIntegerPolynomial P).coeff a = round (P.coeff a) := rfl

theorem roundedIntegerPolynomial_real_degree (P : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (hP : P ∈ weightedSupportLE w d) :
    MvPolynomial.map (Int.castRingHom ℝ) (roundedIntegerPolynomial P) ∈ weightedSupportLE w d := by
  intro a ha
  apply hP
  change a ∈ (MvPolynomial.map (Int.castRingHom ℝ) (roundedIntegerPolynomial P)).support at ha
  change a ∈ P.support
  rw [MvPolynomial.mem_support_iff] at ha ⊢
  intro hp
  apply ha
  change (round (P.coeff a) : ℝ) = 0
  rw [hp, round_zero, Int.cast_zero]

theorem roundedIntegerPolynomial_remainder_bound (P : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    |(P - MvPolynomial.map (Int.castRingHom ℝ) (roundedIntegerPolynomial P)).coeff a| ≤ 1 / 2 := by
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, roundedIntegerPolynomial_coeff]
  exact abs_sub_round (P.coeff a)

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} {d : ℕ}

def slotPolynomialInput (t : σ → R) (b : Fin d → R) (i : Fin d) : σ ⊕ Fin i.val → R :=
  Sum.elim t (fun j => b (earlierSlot i j))

theorem slotPolynomialInput_update (t : σ → R) (b : Fin d → R) (i : Fin d) (c : R) :
    slotPolynomialInput t (Function.update b i c) i = slotPolynomialInput t b i := by
  funext v
  cases v with
  | inl a => rfl
  | inr j =>
      apply Function.update_of_ne
      intro h
      have hv := congrArg Fin.val h
      have hj := j.isLt
      simp only [earlierSlot] at hv
      omega

noncomputable def slotAddShearEquiv [AddCommGroup R] (i : Fin d)
    (f : (Fin d → R) → R) (hf : ∀ b c, f (Function.update b i c) = f b) :
    (Fin d → R) ≃ (Fin d → R) where
  toFun b := Function.update b i (b i + f b)
  invFun b := Function.update b i (b i - f b)
  left_inv b := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self, hf, add_sub_cancel_right]
    · simp only [Function.update_of_ne h]
  right_inv b := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self, hf, sub_add_cancel]
    · simp only [Function.update_of_ne h]

noncomputable def polynomialSlotShear [CommRing R] (t : σ → R) (i : Fin d)
    (Q : MvPolynomial (σ ⊕ Fin i.val) R) : (Fin d → R) ≃ (Fin d → R) :=
  slotAddShearEquiv i (fun b => MvPolynomial.eval (slotPolynomialInput t b i) Q)
    (fun b c => by rw [slotPolynomialInput_update])

theorem polynomialSlotShear_apply [CommRing R] (t : σ → R) (i : Fin d)
    (Q : MvPolynomial (σ ⊕ Fin i.val) R) (b : Fin d → R) :
    polynomialSlotShear t i Q b =
      Function.update b i (b i + MvPolynomial.eval (slotPolynomialInput t b i) Q) := rfl

theorem polynomialSlotShear_cast (t : σ → ℤ) (i : Fin d)
    (Q : MvPolynomial (σ ⊕ Fin i.val) ℤ) (b : Fin d → ℤ) :
    (fun j => (polynomialSlotShear t i Q b j : ℝ)) =
      polynomialSlotShear (fun a => (t a : ℝ)) i (MvPolynomial.map (Int.castRingHom ℝ) Q)
        (fun j => (b j : ℝ)) := by
  have hi : (fun a => ((slotPolynomialInput t b i a : ℤ) : ℝ)) =
      slotPolynomialInput (fun a => (t a : ℝ)) (fun j => (b j : ℝ)) i := by
    funext a
    cases a <;> rfl
  have heval := MvPolynomial.map_eval (Int.castRingHom ℝ) (slotPolynomialInput t b i) Q
  change ((MvPolynomial.eval (slotPolynomialInput t b i) Q : ℤ) : ℝ) = _ at heval
  simp only [Function.comp_def, Int.coe_castRingHom] at heval
  rw [hi] at heval
  funext j
  rw [polynomialSlotShear_apply, polynomialSlotShear_apply]
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, Int.cast_add]
    rw [heval]
  · simp only [Function.update_of_ne h]

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem finsupp_weight_add_function (v w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (v + w) a = Finsupp.weight v a + Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]

theorem weightedSupportLE_of_weight_le {v w : σ → ℕ} (hvw : ∀ i, v i ≤ w i)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    p ∈ weightedSupportLE v d := by
  intro a ha
  change Finsupp.weight v a ≤ d
  apply le_trans _ (hp ha)
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (a i) (hvw i))

theorem weightedTopPart_preserves_degree (v w : σ → ℕ) (n : ℕ)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    weightedHomogeneousComponent v n p ∈ weightedSupportLE w d := by
  intro a ha
  change a ∈ (weightedHomogeneousComponent v n p).support at ha
  rw [support_weightedHomogeneousComponent] at ha
  exact hp (Finset.mem_filter.mp ha).1

theorem weightedTopPart_remainder_lt (w : σ → ℕ)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    p - weightedHomogeneousComponent w d p ∈ weightedSupportLT w d := by
  intro a ha
  change a ∈ (p - weightedHomogeneousComponent w d p).support at ha
  have hc := MvPolynomial.mem_support_iff.mp ha
  rw [MvPolynomial.coeff_sub, coeff_weightedHomogeneousComponent] at hc
  by_cases he : Finsupp.weight w a = d
  · exact (hc (by rw [ite_eq_left he, sub_self])).elim
  · have hpa : p.coeff a ≠ 0 := by simpa only [ite_eq_right he, sub_zero] using hc
    have hle : Finsupp.weight w a ≤ d := hp (MvPolynomial.mem_support_iff.mpr hpa)
    change Finsupp.weight w a < d
    omega

def patchSlotWeight {d : ℕ} (w : Fin d → ℕ) (i : Fin d) : σ ⊕ Fin i.val → ℕ :=
  Sum.elim (fun _ => 0) (fun j => w (earlierSlot i j))

def patchParameterWeight {d : ℕ} (i : Fin d) : σ ⊕ Fin i.val → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

theorem patchVariableWeight_split {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    patchVariableWeight (σ := σ) w i = patchSlotWeight w i + patchParameterWeight i := by
  funext a
  cases a <;> simp [patchVariableWeight, patchSlotWeight, patchParameterWeight]

namespace PolynomialSlots

variable {d : ℕ} {w : Fin d → ℕ}

noncomputable def topPart (A : PolynomialSlots σ d w) : PolynomialSlots σ d w where
  center i := weightedHomogeneousComponent (patchSlotWeight w i) (w i) (A.center i)
  degree i := weightedTopPart_preserves_degree _ _ _ (A.degree i)

theorem topPart_homogeneous (A : PolynomialSlots σ d w) (i : Fin d) :
    ((A.topPart).center i).IsWeightedHomogeneous (patchSlotWeight w i) (w i) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem sub_topPart_lower (A : PolynomialSlots σ d w) (i : Fin d) :
    A.center i - A.topPart.center i ∈ weightedSupportLT (patchSlotWeight w i) (w i) := by
  apply weightedTopPart_remainder_lt
  apply weightedSupportLE_of_weight_le _ (A.degree i)
  intro a
  cases a <;> simp [patchSlotWeight, patchVariableWeight]

theorem topPart_parameter_exponent_zero (A : PolynomialSlots σ d w) (i : Fin d)
    (a : (σ ⊕ Fin i.val) →₀ ℕ) (ha : (A.topPart.center i).coeff a ≠ 0) (j : σ) :
    a (Sum.inl j) = 0 := by
  have hs : a ∈ (weightedHomogeneousComponent (patchSlotWeight w i) (w i)
      (A.center i)).support := MvPolynomial.mem_support_iff.mpr ha
  rw [support_weightedHomogeneousComponent] at hs
  obtain ⟨hA, htop⟩ := Finset.mem_filter.mp hs
  have hdegree : Finsupp.weight (patchVariableWeight w i) a ≤ w i := A.degree i hA
  rw [patchVariableWeight_split, finsupp_weight_add_function, htop] at hdegree
  have hzero : Finsupp.weight (patchParameterWeight i) a = 0 := by omega
  have hle := Finsupp.le_weight (patchParameterWeight (σ := σ) i)
    (s := Sum.inl j) (by decide : (1 : ℕ) ≠ 0) a
  rw [hzero] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem topPart_slots_independent (A : PolynomialSlots σ d w) (t u : σ → ℝ) :
    A.topPart.slots t = A.topPart.slots u := by
  apply TriangularSlots.ext
  intro b i
  change aeval (Sum.elim t (fun j => b (earlierSlot i j))) (A.topPart.center i) =
    aeval (Sum.elim u (fun j => b (earlierSlot i j))) (A.topPart.center i)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro v a hv ha
  cases v with
  | inl j => exact ((Finsupp.mem_support_iff.mp hv)
      (A.topPart_parameter_exponent_zero i a ha j)).elim
  | inr j => rfl

theorem topPart_coeff_bound (A : PolynomialSlots σ d w)
    (hA : ∀ i a, |(A.center i).coeff a| ≤ 1 / 2) (i : Fin d) (a) :
    |(A.topPart.center i).coeff a| ≤ 1 / 2 := by
  change |(weightedHomogeneousComponent (patchSlotWeight w i) (w i)
    (A.center i)).coeff a| ≤ 1 / 2
  rw [coeff_weightedHomogeneousComponent]
  split_ifs
  · exact hA i a
  · norm_num

end PolynomialSlots

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ : Type*} {d : ℕ}

noncomputable def slotPrefixLift (k i : Fin d) (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) :
    MvPolynomial (σ ⊕ Fin i.val) ℝ :=
  aeval (PolynomialSlots.placementSubstitution id i k) R

theorem slotPrefixLift_degree (w : Fin d → ℕ) (k i : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k)) :
    slotPrefixLift k i R ∈ weightedSupportLE (patchVariableWeight w i) (w k) :=
  weightedSupportLE_aeval _ _ _
    (PolynomialSlots.placementSubstitution_degree id (fun _ => rfl) i k) hR

theorem slotPrefixLift_eval (k i : Fin d) (hki : k.val ≤ i.val)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) (t : σ → ℝ) (b : Fin d → ℝ) :
    aeval (slotPolynomialInput t b i) (slotPrefixLift k i R) =
      aeval (slotPolynomialInput t b k) R := by
  rw [slotPrefixLift, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f => aeval f R)
  funext v
  cases v with
  | inl a => simp only [PolynomialSlots.placementSubstitution, Sum.elim_inl,
      aeval_X, slotPolynomialInput]
  | inr j =>
      have hj : (id (earlierSlot k j)).val < i.val := lt_of_lt_of_le j.isLt hki
      simp only [PolynomialSlots.placementSubstitution, Sum.elim_inr, dite_eq_left hj,
        aeval_X, slotPolynomialInput]
      rfl

theorem slotPrefixLift_self (k : Fin d) (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) :
    slotPrefixLift k k R = R := by
  have hsub : PolynomialSlots.placementSubstitution (σ := σ) id k k = X := by
    funext v
    cases v with
    | inl a => rfl
    | inr j =>
        have hj : (id (earlierSlot k j)).val < k.val := j.isLt
        simp only [PolynomialSlots.placementSubstitution, Sum.elim_inr, dite_eq_left hj]
        rfl
  rw [slotPrefixLift, hsub, MvPolynomial.aeval_X_left_apply]

noncomputable def slotShearSubstitution (k : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a)) (fun j =>
    X (Sum.inr j) + if earlierSlot i j = k then slotPrefixLift k i R else 0)

theorem slotShearSubstitution_degree (w : Fin d → ℕ) (k : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k))
    (i : Fin d) (v : σ ⊕ Fin i.val) :
    slotShearSubstitution k R i v ∈
      weightedSupportLE (patchVariableWeight w i) (patchVariableWeight w i v) := by
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
      change X (Sum.inr j) + (if earlierSlot i j = k then slotPrefixLift k i R else 0) ∈
        weightedSupportLE (patchVariableWeight w i) (w (earlierSlot i j))
      apply (weightedSupportLE _ _).add_mem (weightedSupportLE_X _ (Sum.inr j))
      by_cases h : earlierSlot i j = k
      · rw [ite_eq_left h]
        simpa only [patchVariableWeight, Sum.elim_inr, h] using slotPrefixLift_degree w k i R hR
      · rw [ite_eq_right h]
        exact Submodule.zero_mem _

theorem slotShearSubstitution_before (k i : Fin d) (hik : i.val ≤ k.val)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) : slotShearSubstitution k R i = X := by
  funext v
  cases v with
  | inl a => rfl
  | inr j =>
      have h : earlierSlot i j ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        have hj := j.isLt
        simp only [earlierSlot] at hv
        omega
      simp only [slotShearSubstitution, Sum.elim_inr, ite_eq_right h, add_zero]

theorem slotShearSubstitution_eval (k i : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ) (t : σ → ℝ) (b : Fin d → ℝ)
    (v : σ ⊕ Fin i.val) :
    aeval (slotPolynomialInput t b i) (slotShearSubstitution k R i v) =
      slotPolynomialInput t (polynomialSlotShear t k R b) i v := by
  cases v with
  | inl a => simp only [slotShearSubstitution, Sum.elim_inl, aeval_X, slotPolynomialInput]
  | inr j =>
      by_cases h : earlierSlot i j = k
      · have hki : k.val ≤ i.val := by
          have hj : (earlierSlot i j).val < i.val := j.isLt
          rw [h] at hj
          exact hj.le
        change aeval (slotPolynomialInput t b i)
          (X (Sum.inr j) + if earlierSlot i j = k then slotPrefixLift k i R else 0) = _
        rw [ite_eq_left h, map_add, aeval_X, slotPrefixLift_eval k i hki]
        simp only [slotPolynomialInput, Sum.elim_inr, polynomialSlotShear_apply,
          h, Function.update_self, MvPolynomial.aeval_eq_eval]
      · simp only [slotShearSubstitution, Sum.elim_inr, ite_eq_right h, add_zero,
          aeval_X, slotPolynomialInput, polynomialSlotShear_apply, Function.update_of_ne h]

end Erdos3


namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def shear (A : PolynomialSlots σ d w) (k : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k)) :
    PolynomialSlots σ d w where
  center i := aeval (slotShearSubstitution k R i) (A.center i) -
    if i = k then slotPrefixLift k i R else 0
  degree i := by
    apply (weightedSupportLE _ _).sub_mem
    · exact weightedSupportLE_aeval _ _ _ (slotShearSubstitution_degree w k R hR i)
        (A.degree i)
    · by_cases h : i = k
      · subst i
        rw [ite_eq_left rfl]
        exact slotPrefixLift_degree w k k R hR
      · rw [ite_eq_right h]
        exact Submodule.zero_mem _

theorem shear_center_before (A : PolynomialSlots σ d w) (k i : Fin d)
    (hik : i.val < k.val) (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k)) :
    (A.shear k R hR).center i = A.center i := by
  have hne : i ≠ k := by intro h; subst i; exact (lt_irrefl _ hik)
  change aeval (slotShearSubstitution k R i) (A.center i) -
    (if i = k then slotPrefixLift k i R else 0) = _
  rw [slotShearSubstitution_before k i hik.le, MvPolynomial.aeval_X_left_apply,
    ite_eq_right hne, sub_zero]

theorem shear_center_self (A : PolynomialSlots σ d w) (k : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k)) :
    (A.shear k R hR).center k = A.center k - R := by
  change aeval (slotShearSubstitution k R k) (A.center k) -
    (if k = k then slotPrefixLift k k R else 0) = _
  rw [slotShearSubstitution_before k k le_rfl, MvPolynomial.aeval_X_left_apply,
    ite_eq_left rfl, slotPrefixLift_self]

theorem shear_center_eval (A : PolynomialSlots σ d w) (k : Fin d)
    (R : MvPolynomial (σ ⊕ Fin k.val) ℝ)
    (hR : R ∈ weightedSupportLE (patchVariableWeight w k) (w k))
    (t : σ → ℝ) (b : Fin d → ℝ) (i : Fin d) :
    ((A.shear k R hR).slots t).center b i =
      (A.slots t).center (polynomialSlotShear t k R b) i -
        if i = k then MvPolynomial.eval (slotPolynomialInput t b k) R else 0 := by
  change aeval (slotPolynomialInput t b i)
      (aeval (slotShearSubstitution k R i) (A.center i) -
        if i = k then slotPrefixLift k i R else 0) = _
  rw [map_sub, MvPolynomial.comp_aeval_apply]
  have he : (fun v => aeval (slotPolynomialInput t b i) (slotShearSubstitution k R i v)) =
      slotPolynomialInput t (polynomialSlotShear t k R b) i :=
    funext (slotShearSubstitution_eval k i R t b)
  rw [he]
  congr 1
  by_cases h : i = k
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl, slotPrefixLift_self, MvPolynomial.aeval_eq_eval]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem shear_integer_residual (A : PolynomialSlots σ d w) (k : Fin d)
    (Q : MvPolynomial (σ ⊕ Fin k.val) ℤ)
    (hQ : MvPolynomial.map (Int.castRingHom ℝ) Q ∈
      weightedSupportLE (patchVariableWeight w k) (w k))
    (t : σ → ℤ) (b : Fin d → ℤ) :
    ((A.shear k (MvPolynomial.map (Int.castRingHom ℝ) Q) hQ).slots
      (fun a => (t a : ℝ))).residual b =
    (A.slots (fun a => (t a : ℝ))).residual (polynomialSlotShear t k Q b) := by
  funext i
  change (b i : ℝ) - _ = (polynomialSlotShear t k Q b i : ℝ) - _
  rw [shear_center_eval]
  have he := polynomialSlotShear_cast t k Q b
  rw [← he]
  have hi := congrFun he i
  rw [polynomialSlotShear_apply (R := ℝ)] at hi
  by_cases h : i = k
  · subst i
    simp only [Function.update_self, ite_true] at hi ⊢
    linarith
  · simp only [Function.update_of_ne h, ite_eq_right h, sub_zero] at hi ⊢
    rw [hi]

end PolynomialSlots

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] {d : ℕ}

noncomputable def slotPolynomialLift (i : Fin d) (P : MvPolynomial (σ ⊕ Fin i.val) R) :
    MvPolynomial (σ ⊕ Fin d) R := rename (Sum.map id (earlierSlot i)) P

theorem slotPolynomialLift_degree (v : σ → ℕ) (w : Fin d → ℕ) (i : Fin d)
    {P : MvPolynomial (σ ⊕ Fin i.val) R} {n : ℕ}
    (hP : P ∈ weightedSupportLE (Sum.elim v (fun j => w (earlierSlot i j))) n) :
    slotPolynomialLift i P ∈ weightedSupportLE (Sum.elim v w) n := by
  apply polynomialHom_preserves_weightedDegree _ _ (rename (Sum.map id (earlierSlot i))) _ hP
  intro a
  rw [rename_X]
  cases a with
  | inl j => exact weightedSupportLE_X (Sum.elim v w) (Sum.inl j)
  | inr j => exact weightedSupportLE_X (Sum.elim v w) (Sum.inr (earlierSlot i j))

theorem slotPolynomialLift_lower (v : σ → ℕ) (w : Fin d → ℕ) (i : Fin d)
    {P : MvPolynomial (σ ⊕ Fin i.val) R} {n : ℕ}
    (hP : P ∈ weightedSupportLT (Sum.elim v (fun j => w (earlierSlot i j))) n) :
    slotPolynomialLift i P ∈ weightedSupportLT (Sum.elim v w) n := by
  apply weightedSupportLT_map _ _ (rename (Sum.map id (earlierSlot i))) _ hP
  intro a
  rw [rename_X]
  cases a with
  | inl j => exact weightedSupportLE_X (Sum.elim v w) (Sum.inl j)
  | inr j => exact weightedSupportLE_X (Sum.elim v w) (Sum.inr (earlierSlot i j))

theorem slotPolynomialLift_eval (i : Fin d) (P : MvPolynomial (σ ⊕ Fin i.val) R)
    (t : σ → R) (b : Fin d → R) :
    aeval (Sum.elim t b) (slotPolynomialLift i P) = aeval (slotPolynomialInput t b i) P := by
  rw [slotPolynomialLift, MvPolynomial.aeval_rename]
  apply congrArg (fun f => aeval f P)
  funext a
  cases a <;> rfl

namespace PolynomialSlots

variable {w : Fin d → ℕ}

noncomputable def specializeCenter (A : PolynomialSlots σ d w) (t : σ → ℝ) (i : Fin d) :
    MvPolynomial (Fin i.val) ℝ := aeval (Sum.elim (fun a => C (t a)) X) (A.center i)

theorem specializeCenter_degree (A : PolynomialSlots σ d w) (t : σ → ℝ) (i : Fin d) :
    A.specializeCenter t i ∈ weightedSupportLE (fun j => w (earlierSlot i j)) (w i) := by
  apply weightedSupportLE_aeval _ _ _ _ (A.degree i)
  intro a
  cases a with
  | inl j => exact weightedSupportLE_C _ 1 (t j)
  | inr j => exact weightedSupportLE_X _ j

theorem specializeCenter_full_degree (A : PolynomialSlots σ d w) (t : σ → ℝ) (i : Fin d) :
    rename (earlierSlot i) (A.specializeCenter t i) ∈ weightedSupportLE w (w i) := by
  apply polynomialHom_preserves_weightedDegree _ _ (rename (earlierSlot i)) _
    (A.specializeCenter_degree t i)
  intro j
  rw [rename_X]
  exact weightedSupportLE_X w (earlierSlot i j)

theorem topPart_aeval_independent {S : Type*} [CommRing S] [Algebra ℝ S]
    (A : PolynomialSlots σ d w) (i : Fin d) (t u : σ → S) (b : Fin i.val → S) :
    aeval (Sum.elim t b) (A.topPart.center i) =
      aeval (Sum.elim u b) (A.topPart.center i) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro v a hv ha
  cases v with
  | inl j => exact ((Finsupp.mem_support_iff.mp hv)
      (A.topPart_parameter_exponent_zero i a ha j)).elim
  | inr j => rfl

theorem topPart_lift_specialize (A : PolynomialSlots σ d w) (i : Fin d) :
    slotPolynomialLift i (A.topPart.center i) =
      rename Sum.inr (rename (earlierSlot i) (A.topPart.specializeCenter 0 i)) := by
  let b : Fin i.val → MvPolynomial (σ ⊕ Fin d) ℝ := fun j => X (Sum.inr (earlierSlot i j))
  have hcomp : (rename (R := ℝ) (Sum.inr : Fin d → σ ⊕ Fin d)).comp
      ((rename (earlierSlot i)).comp (aeval (Sum.elim (fun _ : σ => (0 : MvPolynomial (Fin i.val) ℝ)) X))) =
      aeval (Sum.elim (fun _ : σ => (0 : MvPolynomial (σ ⊕ Fin d) ℝ)) b) := by
    apply MvPolynomial.algHom_ext
    intro a
    cases a <;> simp [b]
  have he := congrArg (fun F : MvPolynomial (σ ⊕ Fin i.val) ℝ →ₐ[ℝ]
      MvPolynomial (σ ⊕ Fin d) ℝ => F (A.topPart.center i)) hcomp
  simp only [AlgHom.comp_apply] at he
  have hs : A.topPart.specializeCenter 0 i =
      aeval (Sum.elim (fun _ : σ => (0 : MvPolynomial (Fin i.val) ℝ)) X) (A.topPart.center i) := by
    simp only [specializeCenter, Pi.zero_apply, map_zero]
  rw [hs, he, slotPolynomialLift, MvPolynomial.rename_eq_aeval]
  have hinput : (X : σ ⊕ Fin d → MvPolynomial (σ ⊕ Fin d) ℝ) ∘
      Sum.map id (earlierSlot i) = Sum.elim (fun a => X (Sum.inl a)) b := by
    funext a
    cases a <;> rfl
  rw [hinput]
  exact A.topPart_aeval_independent i _ _ b

end PolynomialSlots

end Erdos3


namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem exists_coefficient_normalized_prefix (A : PolynomialSlots σ d w) (n : ℕ) :
    n ≤ d → ∃ B : PolynomialSlots σ d w,
      (∀ i : Fin d, i.val < n → ∀ a, |(B.center i).coeff a| ≤ 1 / 2) ∧
      ∀ t : σ → ℤ, ∃ e : (Fin d → ℤ) ≃ (Fin d → ℤ),
        ∀ b, (B.slots (fun a => (t a : ℝ))).residual b =
          (A.slots (fun a => (t a : ℝ))).residual (e b) := by
  induction n with
  | zero =>
      intro _
      refine ⟨A, ?_, ?_⟩
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro t
        exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ n ih =>
      intro hn
      obtain ⟨B, hB, hBA⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin d := ⟨n, Nat.lt_of_succ_le hn⟩
      let Q := roundedIntegerPolynomial (B.center k)
      have hQ : MvPolynomial.map (Int.castRingHom ℝ) Q ∈
          weightedSupportLE (patchVariableWeight w k) (w k) :=
        roundedIntegerPolynomial_real_degree (B.center k) _ _ (B.degree k)
      refine ⟨B.shear k (MvPolynomial.map (Int.castRingHom ℝ) Q) hQ, ?_, ?_⟩
      · intro i hi a
        by_cases hik : i = k
        · subst i
          rw [shear_center_self]
          exact roundedIntegerPolynomial_remainder_bound (B.center k) a
        · have hine : i.val ≠ n := by
            intro he
            apply hik
            exact Fin.ext he
          have hil : i.val < n := by omega
          rw [shear_center_before B k i hil]
          exact hB i hil a
      · intro t
        obtain ⟨e, he⟩ := hBA t
        refine ⟨(polynomialSlotShear t k Q).trans e, ?_⟩
        intro b
        rw [shear_integer_residual]
        exact he _

theorem exists_coefficient_normalized (A : PolynomialSlots σ d w) :
    ∃ B : PolynomialSlots σ d w,
      (∀ i a, |(B.center i).coeff a| ≤ 1 / 2) ∧
      ∀ t : σ → ℤ, ∃ e : (Fin d → ℤ) ≃ (Fin d → ℤ),
        ∀ b, (B.slots (fun a => (t a : ℝ))).residual b =
          (A.slots (fun a => (t a : ℝ))).residual (e b) := by
  obtain ⟨B, hB, hBA⟩ := A.exists_coefficient_normalized_prefix d le_rfl
  exact ⟨B, fun i => hB i i.isLt, hBA⟩

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

theorem exists_coefficient_normalized (A : PolynomialPatch σ s d) :
    ∃ B : PolynomialPatch σ s d, B.weight = A.weight ∧ B.kernel = A.kernel ∧
      (∀ i a, |(B.form.center i).coeff a| ≤ 1 / 2) ∧
      ∀ t : σ → ℤ, B.value (fun a => (t a : ℝ)) = A.value (fun a => (t a : ℝ)) := by
  obtain ⟨B, hB, hBA⟩ := A.form.exists_coefficient_normalized
  refine ⟨{ A with form := B }, rfl, rfl, hB, ?_⟩
  intro t
  obtain ⟨e, he⟩ := hBA t
  change (∑' b, A.kernel.value ((B.slots (fun a => (t a : ℝ))).residual b)) = _
  simp_rw [he]
  exact e.tsum_eq (fun b => A.kernel.value ((A.form.slots (fun a => (t a : ℝ))).residual b))

end PolynomialPatch

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationPhaseQuotient
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial Module

variable {σ R : Type*} [CommRing R]

theorem weightedSupportLE_moduleFinite [Finite σ] (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (n : ℕ) : Module.Finite R (weightedSupportLE (R := R) w n) := by
  let : Fintype {a : σ →₀ ℕ | Finsupp.weight w a ≤ n} :=
    (Finsupp.finite_of_nat_weight_le w (fun i => (hw i).ne') n).fintype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ n})

theorem exponentSum_le_positive_weight (w : σ → ℕ) (hw : ∀ i, 0 < w i) (a : σ →₀ ℕ) :
    a.sum (fun _ n => n) ≤ Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_right (a i) (hw i))

theorem weightedSupportLE_finrank_le {K : Type*} [Field K] [Fintype σ]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    finrank K (weightedSupportLE (R := K) w n) ≤ (Fintype.card σ + 1) ^ n := by
  classical
  let hs := Finsupp.finite_of_nat_weight_le w (fun i => (hw i).ne') n
  let : Fintype {a : σ →₀ ℕ | Finsupp.weight w a ≤ n} := hs.fintype
  have hcard := boundedExponentSet_card_le hs.toFinset n (fun a ha =>
    (exponentSum_le_positive_weight w hw a).trans (hs.mem_toFinset.mp ha))
  change finrank K (MvPolynomial.restrictSupport K
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ n}) ≤ _
  rw [finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ n})]
  simpa only [Set.Finite.card_toFinset] using hcard

end Erdos3


namespace Erdos3

open MvPolynomial

variable {B U : Type*}

noncomputable def translationPhaseArgument (D₀ : MvPolynomial B ℝ)
    (g : PolynomialTranslationGroupOver ℝ B) (β : B → ℝ) : ℝ :=
  eval β g.polynomial + eval (β - g.base) D₀

theorem translationPhaseArgument_mul (D₀ : MvPolynomial B ℝ)
    (g γ : PolynomialTranslationGroupOver ℝ B) (β : B → ℝ) :
    translationPhaseArgument D₀ (g * γ) (β + γ.base) =
      translationPhaseArgument D₀ g β + eval (β + γ.base) γ.polynomial := by
  simp only [translationPhaseArgument, PolynomialTranslationGroupOver.polynomial_mul,
    PolynomialTranslationGroupOver.base_mul, map_add, polynomialTranslate_eval_ring]
  have h₁ : (fun i => (β + γ.base) i + (-γ.base) i) = β := by ext i; simp
  have h₂ : β + γ.base - (g.base + γ.base) = β - g.base := by abel
  rw [h₁, h₂]
  ring

theorem eval_integer_polynomial_real (Q : MvPolynomial B ℤ) (β : B → ℤ) :
    eval (fun i => (β i : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q) =
      (eval β Q : ℝ) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
  | mul_X p i hp => simp only [map_mul, map_X, eval_X, hp, Int.cast_mul]

theorem translationPhaseArgument_integer_character
    (χ : AddChar ℝ ℂ) (hχ : ∀ z : ℤ, χ (z : ℝ) = 1)
    (D₀ : MvPolynomial B ℝ) (g : PolynomialTranslationGroupOver ℝ B)
    (z β : B → ℤ) (Q : MvPolynomial B ℤ) :
    χ (translationPhaseArgument D₀
      (g * ⟨fun i => (z i : ℝ), MvPolynomial.map (Int.castRingHom ℝ) Q⟩)
      (fun i => ((β i + z i : ℤ) : ℝ))) =
        χ (translationPhaseArgument D₀ g (fun i => (β i : ℝ))) := by
  have hβ : (fun i => ((β i + z i : ℤ) : ℝ)) =
      (fun i => (β i : ℝ)) + (fun i => (z i : ℝ)) := by ext i; simp
  rw [hβ, translationPhaseArgument_mul, χ.map_add_eq_mul]
  have hQ : eval ((fun i => (β i : ℝ)) + (fun i => (z i : ℝ)))
      (MvPolynomial.map (Int.castRingHom ℝ) Q) = (eval (β + z) Q : ℝ) := by
    change eval (fun i => (β i : ℝ) + (z i : ℝ)) _ = _
    simpa only [Pi.add_apply, Int.cast_add] using eval_integer_polynomial_real Q (β + z)
  rw [hQ, hχ, mul_one]

theorem translationPhaseArgument_majorSymbol
    (D : MvPolynomial (U ⊕ B) ℝ) (D₀ : MvPolynomial B ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (β : B → ℝ) :
    translationPhaseArgument D₀ (algebraicMajorSymbol D D₀ A u) β =
      eval (Sum.elim u β) D := by
  simp only [translationPhaseArgument, algebraicMajorSymbol, map_sub,
    polynomialTranslate_eval_ring, specializeMajorParameters_eval]
  have he : (fun i => β i + -eval u (A i)) = β - (fun i => eval u (A i)) := by
    ext i; simp [sub_eq_add_neg]
  rw [he]
  exact sub_add_cancel _ _

theorem translationPhaseArgument_fourier_integer
    (D₀ : MvPolynomial B ℝ) (g : PolynomialTranslationGroupOver ℝ B)
    (z β : B → ℤ) (Q : MvPolynomial B ℤ) :
    (Real.fourierChar (translationPhaseArgument D₀
      (g * ⟨fun i => (z i : ℝ), MvPolynomial.map (Int.castRingHom ℝ) Q⟩)
      (fun i => ((β i + z i : ℤ) : ℝ))) : ℂ) =
        (Real.fourierChar (translationPhaseArgument D₀ g (fun i => (β i : ℝ))) : ℂ) := by
  apply translationPhaseArgument_integer_character
    (Circle.coeHom.compAddChar Real.fourierChar) ?_
  intro z
  change (Circle.exp (2 * Real.pi * (z : ℝ)) : ℂ) = 1
  rw [mul_comm (2 * Real.pi), Circle.exp_intCast_mul]
  simp

noncomputable def translationPhaseFunction (D₀ : MvPolynomial B ℝ)
    (g : PolynomialTranslationGroupOver ℝ B) : ℂ :=
  Real.fourierChar (translationPhaseArgument D₀ g (fun i => (⌊g.base i + 1 / 2⌋ : ℝ)))

theorem translationPhaseFunction_integer_lattice
    (D₀ : MvPolynomial B ℝ) (g : PolynomialTranslationGroupOver ℝ B)
    (z : B → ℤ) (Q : MvPolynomial B ℤ) :
    translationPhaseFunction D₀
      (g * ⟨fun i => (z i : ℝ), MvPolynomial.map (Int.castRingHom ℝ) Q⟩) =
        translationPhaseFunction D₀ g := by
  unfold translationPhaseFunction
  have hfloor (i : B) : ⌊(g.base i + (z i : ℝ)) + 1 / 2⌋ =
      ⌊g.base i + 1 / 2⌋ + z i := by
    rw [show g.base i + (z i : ℝ) + 1 / 2 = (g.base i + 1 / 2) + z i by ring,
      Int.floor_add_intCast]
  simp only [PolynomialTranslationGroupOver.base_mul, Pi.add_apply, hfloor]
  exact translationPhaseArgument_fourier_integer D₀ g z (fun i => ⌊g.base i + 1 / 2⌋) Q

theorem translationPhaseFunction_norm (D₀ : MvPolynomial B ℝ)
    (g : PolynomialTranslationGroupOver ℝ B) : ‖translationPhaseFunction D₀ g‖ = 1 := by
  exact Circle.norm_coe _

theorem translationPhaseFunction_central
    (D₀ : MvPolynomial B ℝ) (g : PolynomialTranslationGroupOver ℝ B) (a : ℝ) :
    translationPhaseFunction D₀ (g * ⟨0, C a⟩) =
      translationPhaseFunction D₀ g * (Real.fourierChar a : ℂ) := by
  unfold translationPhaseFunction
  have hb : (g * (⟨0, C a⟩ : PolynomialTranslationGroupOver ℝ B)).base = g.base := by
    simp
  rw [hb]
  have ha := translationPhaseArgument_mul D₀ g
    (⟨0, C a⟩ : PolynomialTranslationGroupOver ℝ B) (fun i => (⌊g.base i + 1 / 2⌋ : ℝ))
  simp only [add_zero, eval_C] at ha
  rw [ha, Real.fourierChar.map_add_eq_mul]
  rfl

theorem translationPhaseFunction_on_chart
    (D₀ : MvPolynomial B ℝ) (g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℤ) (hβ : ∀ i, |g.base i - (β i : ℝ)| < 1 / 2) :
    translationPhaseFunction D₀ g =
      (Real.fourierChar (translationPhaseArgument D₀ g (fun i => (β i : ℝ))) : ℂ) := by
  have hf (i : B) : ⌊g.base i + 1 / 2⌋ = β i := by
    apply Int.floor_eq_iff.mpr
    have hi := (abs_lt.mp (hβ i))
    constructor <;> linarith
  simp only [translationPhaseFunction, hf]

theorem translationPhaseFunction_polynomial_input
    (D D₀ : MvPolynomial B ℝ) (x : B → ℝ) (β : B → ℤ)
    (hβ : ∀ i, |x i - (β i : ℝ)| < 1 / 2) :
    translationPhaseFunction D₀
      (⟨x, D - polynomialTranslate (-x) D₀⟩ : PolynomialTranslationGroupOver ℝ B) =
        (Real.fourierChar (eval (fun i => (β i : ℝ)) D) : ℂ) := by
  rw [translationPhaseFunction_on_chart D₀ _ β hβ]
  congr 2
  simp only [translationPhaseArgument, map_sub, polynomialTranslate_eval_ring]
  have he : (fun i => (β i : ℝ) + (-x) i) = (fun i => (β i : ℝ)) - x := by
    ext i
    simp [sub_eq_add_neg]
  rw [he, sub_add_cancel]

end Erdos3


namespace Erdos3

open MvPolynomial

variable {U X : Type*}

theorem real_grid_polynomial_residue_difference (R : MvPolynomial U ℝ)
    (q : ℕ) (hq : 0 < q) (hR : realPolynomialCoefficientGrid q R)
    (r v : U → ℤ) :
    ∃ k : ℤ,
      eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) R -
        eval (fun i => (r i : ℝ)) R = (k : ℝ) := by
  obtain ⟨S, hS⟩ := (realPolynomialCoefficientGrid_iff q R).mp hR
  have heval (y : U → ℤ) : (eval y S : ℝ) =
      (q : ℝ) * eval (fun i => (y i : ℝ)) R := by
    rw [← eval_integer_polynomial_real, hS, map_mul, eval_C]
  obtain ⟨k, hk⟩ := integer_polynomial_sub_dvd S
    (fun i => r i + (q : ℤ) * v i) r (q : ℤ) (fun i => by
      exact ⟨v i, by ring⟩)
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')
  calc
    (q : ℝ) * (eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) R -
        eval (fun i => (r i : ℝ)) R) =
        ((eval (fun i => r i + (q : ℤ) * v i) S - eval r S : ℤ) : ℝ) := by
      rw [Int.cast_sub, heval, heval, mul_sub]
    _ = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk

theorem real_fourierChar_add_integer (t : ℝ) (k : ℤ) :
    (Real.fourierChar (t + (k : ℝ)) : ℂ) = (Real.fourierChar t : ℂ) := by
  rw [Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
  have hk : (Real.fourierChar (k : ℝ) : ℂ) = 1 := by
    change (Circle.exp (2 * Real.pi * (k : ℝ)) : ℂ) = 1
    rw [mul_comm (2 * Real.pi), Circle.exp_intCast_mul]
    simp
  rw [hk, mul_one]

theorem real_fourierChar_sub_star (a b : ℝ) :
    (Real.fourierChar (a - b) : ℂ) =
      (Real.fourierChar a : ℂ) * star (Real.fourierChar b : ℂ) := by
  rw [Real.fourierChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj]
  rfl

noncomputable def residueAffinePolynomial (q : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) : MvPolynomial U ℝ :=
  eval₂Hom C (fun i => C (r i : ℝ) + C (q : ℝ) * MvPolynomial.X i) P

theorem residueAffinePolynomial_eval (q : ℕ) (r v : U → ℤ)
    (P : MvPolynomial U ℝ) :
    eval (fun i => (v i : ℝ)) (residueAffinePolynomial q r P) =
      eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [residueAffinePolynomial]
  | add P Q hP hQ => simpa only [residueAffinePolynomial, map_add] using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [residueAffinePolynomial, map_mul, eval₂Hom_X', map_add, eval_C,
      eval_X, Int.cast_add, Int.cast_mul, Int.cast_natCast] at *
    rw [hP]

theorem residueAffinePolynomial_totalDegree_le (q : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) (n : ℕ) (hP : P.totalDegree ≤ n) :
    (residueAffinePolynomial q r P).totalDegree ≤ n := by
  have hf (i : U) : (C (r i : ℝ) + C (q : ℝ) * MvPolynomial.X i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp only [totalDegree_C]; omega
    · exact (totalDegree_mul _ _).trans (by
        simp only [totalDegree_C, totalDegree_X, Nat.zero_add, le_refl])
  simpa only [residueAffinePolynomial, Nat.mul_one] using
    polynomial_substitution_totalDegree_le P _ hf hP

noncomputable def localMajorLowerPhase (n q : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) : MvPolynomial U ℝ :=
  residueAffinePolynomial q r (P - homogeneousComponent (n + 1) P)

theorem localMajorLowerPhase_totalDegree_le (n q : ℕ) (r : U → ℤ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1) :
    (localMajorLowerPhase n q r P).totalDegree ≤ n :=
  residueAffinePolynomial_totalDegree_le q r _ n (totalDegree_sub_top_component_le n P hP)

theorem localMajorLowerPhase_cancellation (n q : ℕ) (hq : 0 < q)
    (r v : U → ℤ) (P E R : MvPolynomial U ℝ)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R) :
    (Real.fourierChar (eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) P) : ℂ) *
        star (Real.fourierChar (eval (fun i => (v i : ℝ))
          (localMajorLowerPhase n q r P)) : ℂ) =
      (Real.fourierChar
        (eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) E +
          eval (fun i => (r i : ℝ)) R) : ℂ) := by
  rw [show localMajorLowerPhase n q r P =
    residueAffinePolynomial q r (P - homogeneousComponent (n + 1) P) from rfl,
    residueAffinePolynomial_eval, map_sub, htop, map_add]
  rw [← real_fourierChar_sub_star]
  rw [sub_sub_cancel]
  obtain ⟨k, hk⟩ := real_grid_polynomial_residue_difference R q hq hR r v
  have hr : eval (fun i => ((r i + (q : ℤ) * v i : ℤ) : ℝ)) R =
      eval (fun i => (r i : ℝ)) R + (k : ℝ) := by linarith
  rw [hr, ← add_assoc, real_fourierChar_add_integer]

theorem localMajorPhaseCorrelation [Fintype X]
    (p : FiniteProbabilityWeights X) (v : X → U → ℤ)
    (n q : ℕ) (hq : 0 < q) (r : U → ℤ)
    (P E R : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R) (a ε : ℝ)
    (hslow : ∀ x, 0 < p.weight x →
      |eval (fun i => ((r i + (q : ℤ) * v x i : ℤ) : ℝ)) E - a| ≤ ε) :
    (localMajorLowerPhase n q r P).totalDegree ≤ n ∧
    1 - 2 * Real.pi * ε ≤ ‖p.complexMean (fun x =>
      (Real.fourierChar (eval (fun i => ((r i + (q : ℤ) * v x i : ℤ) : ℝ)) P) : ℂ) *
        star (Real.fourierChar (eval (fun i => (v x i : ℝ))
          (localMajorLowerPhase n q r P)) : ℂ))‖ := by
  refine ⟨localMajorLowerPhase_totalDegree_le n q r P hP, ?_⟩
  let f : X → ℂ := fun x =>
    (Real.fourierChar (eval (fun i => ((r i + (q : ℤ) * v x i : ℤ) : ℝ)) P) : ℂ) *
      star (Real.fourierChar (eval (fun i => (v x i : ℝ))
        (localMajorLowerPhase n q r P)) : ℂ)
  let c : ℂ := Real.fourierChar (a + eval (fun i => (r i : ℝ)) R)
  have hpoint (x : X) (hx : p.weight x ≠ 0) : ‖f x - c‖ ≤ 2 * Real.pi * ε := by
    dsimp only [f, c]
    rw [localMajorLowerPhase_cancellation n q hq r (v x) P E R htop hR]
    refine (real_fourierChar_norm_sub_le _ _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact mul_le_mul_of_nonneg_left (hslow x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)))
      (by positivity)
  have havg := p.norm_complexMean_sub_le f (fun _ => c) (fun _ => 2 * Real.pi * ε) hpoint
  rw [p.complexMean_const, p.mean_const] at havg
  have hc : ‖c‖ = 1 := Circle.norm_coe _
  have hnorm := norm_le_norm_add_norm_sub (p.complexMean f) c
  rw [hc] at hnorm
  change 1 - 2 * Real.pi * ε ≤ ‖p.complexMean f‖
  linarith

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ : Type*}

noncomputable def floorIntegerPolynomial (D : MvPolynomial σ ℝ) : MvPolynomial σ ℤ :=
  .ofCoeff ((AddMonoidAlgebra.coeff D).mapRange Int.floor Int.floor_zero)

@[simp] theorem floorIntegerPolynomial_coeff (D : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    (floorIntegerPolynomial D).coeff a = ⌊D.coeff a⌋ := rfl

noncomputable def fractionalCoefficientPolynomial (D : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  D - MvPolynomial.map (Int.castRingHom ℝ) (floorIntegerPolynomial D)

@[simp] theorem fractionalCoefficientPolynomial_coeff (D : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    (fractionalCoefficientPolynomial D).coeff a = Int.fract (D.coeff a) := by
  simp only [fractionalCoefficientPolynomial, coeff_sub, coeff_map,
    floorIntegerPolynomial_coeff, Int.fract]
  rfl

theorem fractionalCoefficientPolynomial_bounds (D : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    0 ≤ (fractionalCoefficientPolynomial D).coeff a ∧
      (fractionalCoefficientPolynomial D).coeff a < 1 := by
  rw [fractionalCoefficientPolynomial_coeff]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem floorIntegerPolynomial_isWeightedHomogeneous (D : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (hD : D.IsWeightedHomogeneous w d) :
    (floorIntegerPolynomial D).IsWeightedHomogeneous w d := by
  intro a ha
  apply hD
  intro hzero
  apply ha
  simp only [floorIntegerPolynomial_coeff, hzero, Int.floor_zero]

theorem fractionalCoefficientPolynomial_isWeightedHomogeneous (D : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (hD : D.IsWeightedHomogeneous w d) :
    (fractionalCoefficientPolynomial D).IsWeightedHomogeneous w d := by
  intro a ha
  apply hD
  intro hzero
  apply ha
  simp only [fractionalCoefficientPolynomial_coeff, hzero, Int.fract_zero]

theorem fractionalCoefficientPolynomial_mass_le_card (D : MvPolynomial σ ℝ) :
    realPolynomialMass (fractionalCoefficientPolynomial D) ≤
      ((fractionalCoefficientPolynomial D).support.card : ℝ) := by
  classical
  calc
    _ ≤ ∑ _a ∈ (fractionalCoefficientPolynomial D).support, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_of_nonneg (fractionalCoefficientPolynomial_bounds D a).1]
      exact (fractionalCoefficientPolynomial_bounds D a).2.le
    _ = _ := by simp

theorem fractionalCoefficientPolynomial_mass_le [Fintype σ] (D : MvPolynomial σ ℝ)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (hD : D.IsWeightedHomogeneous w d) :
    realPolynomialMass (fractionalCoefficientPolynomial D) ≤
      ((Fintype.card σ : ℝ) + 1) ^ d := by
  refine (fractionalCoefficientPolynomial_mass_le_card D).trans ?_
  have hcard := boundedExponentSet_card_le (fractionalCoefficientPolynomial D).support d
    (fun a ha => (exponentSum_le_positive_weight w hw a).trans
      (le_of_eq (fractionalCoefficientPolynomial_isWeightedHomogeneous D w d hD
        (mem_support_iff.mp ha))))
  exact_mod_cast hcard

theorem floorIntegerPolynomial_add_fractionalCoefficientPolynomial (D : MvPolynomial σ ℝ) :
    MvPolynomial.map (Int.castRingHom ℝ) (floorIntegerPolynomial D) +
      fractionalCoefficientPolynomial D = D := by
  exact add_sub_cancel _ _

theorem fractionalCoefficientPolynomial_fourierChar (D : MvPolynomial σ ℝ) (z : σ → ℤ) :
    Real.fourierChar (eval (fun i => (z i : ℝ)) (fractionalCoefficientPolynomial D)) =
      Real.fourierChar (eval (fun i => (z i : ℝ)) D) := by
  have h := congrArg (fun P => Real.fourierChar (eval (fun i => (z i : ℝ)) P))
    (floorIntegerPolynomial_add_fractionalCoefficientPolynomial D)
  have hz : Real.fourierChar ((eval z (floorIntegerPolynomial D) : ℤ) : ℝ) = 1 := by
    apply Subtype.ext
    change (Circle.exp (2 * Real.pi * ((eval z (floorIntegerPolynomial D) : ℤ) : ℝ)) : ℂ) = 1
    rw [mul_comm (2 * Real.pi), Circle.exp_intCast_mul]
    simp
  simpa only [map_add, eval_integer_polynomial_real, Real.fourierChar.map_add_eq_mul,
    hz, one_mul] using h

theorem fractionalCoefficientPolynomial_integer_substitution (D : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial τ ℤ) :
    aeval (fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i)) D =
      MvPolynomial.map (Int.castRingHom ℝ)
        (eval₂ C f (floorIntegerPolynomial D)) +
      aeval (fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i))
        (fractionalCoefficientPolynomial D) := by
  conv_lhs => rw [← floorIntegerPolynomial_add_fractionalCoefficientPolynomial D]
  rw [map_add]
  congr 1
  exact (map_eval₂ (Int.castRingHom ℝ) f (floorIntegerPolynomial D)).symm

theorem fractionalCoefficientPolynomial_integer_leading_component (D : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial τ ℤ) (v : τ → ℕ) (n : ℕ) :
    weightedHomogeneousComponent v n
        (aeval (fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i)) D) =
      MvPolynomial.map (Int.castRingHom ℝ)
        (weightedHomogeneousComponent v n (eval₂ C f (floorIntegerPolynomial D))) +
      weightedHomogeneousComponent v n
        (aeval (fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i))
          (fractionalCoefficientPolynomial D)) := by
  classical
  rw [fractionalCoefficientPolynomial_integer_substitution, map_add]
  congr 1
  ext a
  simp only [coeff_weightedHomogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem exists_major_polynomial_coefficient_reduction [Fintype σ]
    (D : MvPolynomial σ ℝ) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (hD : D.IsWeightedHomogeneous w d) :
    ∃ (I : MvPolynomial σ ℤ) (Dred : MvPolynomial σ ℝ),
      I.IsWeightedHomogeneous w d ∧ Dred.IsWeightedHomogeneous w d ∧
      D = MvPolynomial.map (Int.castRingHom ℝ) I + Dred ∧
      (∀ a, 0 ≤ Dred.coeff a ∧ Dred.coeff a < 1) ∧
      realPolynomialMass Dred ≤ ((Fintype.card σ : ℝ) + 1) ^ d ∧
      ∀ z : σ → ℤ, Real.fourierChar (eval (fun i => (z i : ℝ)) Dred) =
        Real.fourierChar (eval (fun i => (z i : ℝ)) D) :=
  ⟨floorIntegerPolynomial D, fractionalCoefficientPolynomial D,
    floorIntegerPolynomial_isWeightedHomogeneous D w d hD,
    fractionalCoefficientPolynomial_isWeightedHomogeneous D w d hD,
    (floorIntegerPolynomial_add_fractionalCoefficientPolynomial D).symm,
    fractionalCoefficientPolynomial_bounds D,
    fractionalCoefficientPolynomial_mass_le D w hw d hD,
    fractionalCoefficientPolynomial_fourierChar D⟩

end Erdos3


namespace Erdos3

open MvPolynomial

variable {B : Type*}

theorem translationPhaseArgument_left_increment
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B) (β : B → ℝ) :
    translationPhaseArgument D₀ (z * g) β - translationPhaseArgument D₀ g β =
      eval (β - g.base) z.polynomial +
        (eval (β - g.base - z.base) D₀ - eval (β - g.base) D₀) := by
  simp only [translationPhaseArgument, PolynomialTranslationGroupOver.polynomial_mul,
    PolynomialTranslationGroupOver.base_mul, map_add, polynomialTranslate_eval_ring]
  have h₁ : (fun i => β i + (-g.base) i) = β - g.base := by ext i; simp [sub_eq_add_neg]
  have h₂ : β - (z.base + g.base) = β - g.base - z.base := by abel
  rw [h₁, h₂]
  ring

theorem translationPhaseArgument_left_increment_bound [Fintype B]
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε) (hmass : realPolynomialMass z.polynomial ≤ ε) :
    |translationPhaseArgument D₀ (z * g) β - translationPhaseArgument D₀ g β| ≤
      (1 + realPolynomialMass D₀ * Fintype.card B * d) * ε := by
  rw [translationPhaseArgument_left_increment]
  have hp : |eval (β - g.base) z.polynomial| ≤ ε := by
    have h := abs_aeval_le_mass_box z.polynomial (β - g.base) (B := 1)
      le_rfl hres (n := z.polynomial.totalDegree) le_rfl
    simpa only [MvPolynomial.aeval_eq_eval, one_pow, mul_one] using h.trans (by simpa only [MvPolynomial.aeval_eq_eval, one_pow, mul_one] using hmass)
  have hd : |eval (β - g.base - z.base) D₀ - eval (β - g.base) D₀| ≤
      realPolynomialMass D₀ * Fintype.card B * d * ε := by
    have hdiff (i : B) : |(β - g.base - z.base) i - (β - g.base) i| ≤ ε := by
      change |β i - g.base i - z.base i - (β i - g.base i)| ≤ ε
      rw [show β i - g.base i - z.base i - (β i - g.base i) = -z.base i by ring, abs_neg]
      exact hbase i
    have h := abs_aeval_sub_aeval_mass_box_bound D₀
      (β - g.base - z.base) (β - g.base) (B := 1) le_rfl hε hnew hres hdiff hdegree
    simpa only [MvPolynomial.aeval_eq_eval, one_pow, mul_one] using h
  calc
    _ ≤ |eval (β - g.base) z.polynomial| +
      |eval (β - g.base - z.base) D₀ - eval (β - g.base) D₀| := abs_add_le _ _
    _ ≤ ε + realPolynomialMass D₀ * Fintype.card B * d * ε := add_le_add hp hd
    _ = _ := by ring

end Erdos3


namespace Erdos3

open MvPolynomial

variable {B : Type*}

noncomputable def integerPolynomialTranslationSubgroup :
    Subgroup (PolynomialTranslationGroupOver ℝ B) :=
  (PolynomialTranslationGroupOver.map (B := B) (Int.castRingHom ℝ)).range

theorem translationPhaseFunction_integerSubgroup
    (D₀ : MvPolynomial B ℝ) (g γ : PolynomialTranslationGroupOver ℝ B)
    (hγ : γ ∈ integerPolynomialTranslationSubgroup) :
    translationPhaseFunction D₀ (g * γ) = translationPhaseFunction D₀ g := by
  obtain ⟨γ, rfl⟩ := hγ
  exact translationPhaseFunction_integer_lattice D₀ g γ.base γ.polynomial

noncomputable def translationQuotientPhase (D₀ : MvPolynomial B ℝ) :
    (PolynomialTranslationGroupOver ℝ B ⧸ integerPolynomialTranslationSubgroup) → ℂ :=
  Quotient.lift (translationPhaseFunction D₀) (fun g h hgh => by
    have hi := translationPhaseFunction_integerSubgroup D₀ g (g⁻¹ * h)
      (QuotientGroup.leftRel_apply.mp hgh)
    simpa only [mul_inv_cancel_left] using hi.symm)

@[simp] theorem translationQuotientPhase_mk (D₀ : MvPolynomial B ℝ)
    (g : PolynomialTranslationGroupOver ℝ B) :
    translationQuotientPhase D₀ (QuotientGroup.mk g) = translationPhaseFunction D₀ g := rfl

theorem translationQuotientPhase_norm (D₀ : MvPolynomial B ℝ)
    (g : PolynomialTranslationGroupOver ℝ B ⧸ integerPolynomialTranslationSubgroup) :
    ‖translationQuotientPhase D₀ g‖ = 1 := by
  refine Quotient.inductionOn g ?_
  exact translationPhaseFunction_norm D₀

theorem translationPhaseFunction_cover
    (Γ : Subgroup (PolynomialTranslationGroupOver ℝ B))
    (hΓ : Γ ≤ integerPolynomialTranslationSubgroup)
    (D₀ : MvPolynomial B ℝ) (g γ : PolynomialTranslationGroupOver ℝ B)
    (hγ : γ ∈ Γ) : translationPhaseFunction D₀ (g * γ) = translationPhaseFunction D₀ g :=
  translationPhaseFunction_integerSubgroup D₀ g γ (hΓ hγ)

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedAxisScaling
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {U B : Type*} [Fintype B]

noncomputable def translationDirectionalDerivative (b : B → MvPolynomial U ℝ) :
    MvPolynomial (U ⊕ B) ℝ →ₗ[ℝ] MvPolynomial (U ⊕ B) ℝ :=
  ∑ i, (LinearMap.mulLeft ℝ (rename Sum.inl (b i))).comp (pderiv (Sum.inr i)).toLinearMap

theorem translationDirectionalDerivative_apply (b : B → MvPolynomial U ℝ)
    (P : MvPolynomial (U ⊕ B) ℝ) :
    translationDirectionalDerivative b P =
      ∑ i, rename Sum.inl (b i) * pderiv (Sum.inr i) P := by
  simp [translationDirectionalDerivative]

noncomputable def translationDirectionalSeries (d : ℕ) (b : B → MvPolynomial U ℝ)
    (P : MvPolynomial (U ⊕ B) ℝ) : MvPolynomial (U ⊕ B) ℝ :=
  ∑ i ∈ Finset.range d, ((-1 : ℝ) ^ i / ((i + 1).factorial : ℝ)) •
    ((translationDirectionalDerivative b) ^ i) P

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {U B : Type*} [Fintype B]

omit [Fintype B] in
theorem degreeOf_rename_inl_inr (P : MvPolynomial U ℝ) (i : B) :
    (rename (Sum.inl : U → U ⊕ B) P).degreeOf (Sum.inr i) = 0 := by
  classical
  by_contra h
  obtain ⟨j, _, hj⟩ := mem_vars_rename (Sum.inl : U → U ⊕ B) P
    (mem_vars_iff_degreeOf_ne_zero.mpr h)
  cases hj

theorem translationDirectionalDerivative_degreeOf_le
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    (d : ℕ) (hP : ∀ j, P.degreeOf (Sum.inr j) ≤ d) (j : B) :
    (translationDirectionalDerivative b P).degreeOf (Sum.inr j) ≤ d := by
  classical
  rw [translationDirectionalDerivative_apply]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro i _
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_rename_inl_inr, zero_add]
  exact mvPolynomial_pderiv_degreeOf_le P (Sum.inr i) (Sum.inr j) (hP j)

theorem translationDirectionalDerivative_pow_degreeOf_le
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    (d : ℕ) (hP : ∀ j, P.degreeOf (Sum.inr j) ≤ d) (k : ℕ) (j : B) :
    (((translationDirectionalDerivative b) ^ k) P).degreeOf (Sum.inr j) ≤ d := by
  induction k generalizing j with
  | zero => simpa using hP j
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact translationDirectionalDerivative_degreeOf_le b _ d ih j

theorem realPolynomialMass_translationDirectionalDerivative
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    (d : ℕ) (hP : ∀ j, P.degreeOf (Sum.inr j) ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, realPolynomialMass (b i) ≤ M) :
    realPolynomialMass (translationDirectionalDerivative b P) ≤
      ((Fintype.card B : ℝ) * d * M) * realPolynomialMass P := by
  classical
  rw [translationDirectionalDerivative_apply]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : B, M * ((d : ℝ) * realPolynomialMass P) := by
      apply Finset.sum_le_sum
      intro i _
      exact (realPolynomialMass_mul_le _ _).trans
        (mul_le_mul ((realPolynomialMass_rename_le _ _).trans (hb i))
          (realPolynomialMass_pderiv_degreeOf P (Sum.inr i) (hP i))
          (realPolynomialMass_nonneg _) hM)
    _ = _ := by simp; ring

theorem realPolynomialMass_translationDirectionalDerivative_pow
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    (d : ℕ) (hP : ∀ j, P.degreeOf (Sum.inr j) ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, realPolynomialMass (b i) ≤ M) (k : ℕ) :
    realPolynomialMass (((translationDirectionalDerivative b) ^ k) P) ≤
      ((Fintype.card B : ℝ) * d * M) ^ k * realPolynomialMass P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    apply (realPolynomialMass_translationDirectionalDerivative b _ d
      (translationDirectionalDerivative_pow_degreeOf_le b P d hP k) hM hb).trans
    calc
      _ ≤ ((Fintype.card B : ℝ) * d * M) *
          (((Fintype.card B : ℝ) * d * M) ^ k * realPolynomialMass P) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ']; ring

theorem translationDirectionalSeries_coefficient_abs_le_one (i : ℕ) :
    |(-1 : ℝ) ^ i / ((i + 1).factorial : ℝ)| ≤ 1 := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))

theorem realPolynomialMass_translationDirectionalSeries
    (d : ℕ) (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : ∀ j, P.degreeOf (Sum.inr j) ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, realPolynomialMass (b i) ≤ M)
    (hmass : realPolynomialMass P ≤ M) :
    realPolynomialMass (translationDirectionalSeries d b P) ≤
      ((d : ℝ) + 1) * M * (1 + (Fintype.card B : ℝ) * d * M) ^ d := by
  classical
  let A : ℝ := (Fintype.card B : ℝ) * d * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range d) :
      realPolynomialMass (((-1 : ℝ) ^ i / ((i + 1).factorial : ℝ)) •
        ((translationDirectionalDerivative b) ^ i) P) ≤ M * (1 + A) ^ d := by
    rw [realPolynomialMass_smul]
    calc
      _ ≤ 1 * (A ^ i * realPolynomialMass P) :=
        mul_le_mul (translationDirectionalSeries_coefficient_abs_le_one i)
          (realPolynomialMass_translationDirectionalDerivative_pow b P d hP hM hb i)
          (realPolynomialMass_nonneg _) (by norm_num)
      _ ≤ A ^ i * M := by simpa using mul_le_mul_of_nonneg_left hmass (pow_nonneg hA i)
      _ ≤ (1 + A) ^ d * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact (pow_le_pow_left₀ hA (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hi).le)
      _ = _ := mul_comm _ _
  unfold translationDirectionalSeries
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range d, M * (1 + A) ^ d := Finset.sum_le_sum hterm
    _ = (d : ℝ) * (M * (1 + A) ^ d) := by simp
    _ ≤ ((d : ℝ) + 1) * (M * (1 + A) ^ d) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by dsimp [A]; ring

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem isWeightedHomogeneous_aeval_monomial (v : σ → ℕ) (w : τ → ℕ)
    (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (v i)) (a : σ →₀ ℕ) (r : R) :
    (aeval f (monomial a r)).IsWeightedHomogeneous w (Finsupp.weight v a) := by
  classical
  rw [aeval_monomial]
  have hprod := IsWeightedHomogeneous.prod a.support (fun i => f i ^ a i)
    (fun i => a i * v i) (fun i _ => by simpa using (hf i).pow (a i))
  have hweight : (∑ i ∈ a.support, a i * v i) = Finsupp.weight v a := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [MvPolynomial.algebraMap_eq, Finsupp.prod] using hprod.C_mul r

theorem isWeightedHomogeneous_algHom (v : σ → ℕ) (w : τ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (hF : ∀ i, (F (X i)).IsWeightedHomogeneous w (v i))
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsWeightedHomogeneous v n) :
    (F p).IsWeightedHomogeneous w n := by
  classical
  rw [MvPolynomial.aeval_unique F]
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  have hweight : Finsupp.weight v a = n := hp (mem_support_iff.mp ha)
  rw [← hweight]
  exact isWeightedHomogeneous_aeval_monomial v w (fun i => F (X i)) hF a _

theorem weightedHomogeneousComponent_eq_of_sub_lower (w : σ → ℕ)
    {p q : MvPolynomial σ R} {n : ℕ}
    (hpq : p - q ∈ weightedSupportLT w n) (hq : q.IsWeightedHomogeneous w n) :
    weightedHomogeneousComponent w n p = q := by
  have hzero : weightedHomogeneousComponent w n (p - q) = 0 := by
    apply MvPolynomial.ext
    intro a
    rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with ha
    · by_contra hc
      have hlt := hpq (mem_support_iff.mpr hc)
      change Finsupp.weight w a < n at hlt
      omega
    · rfl
  rw [map_sub, hq.weightedHomogeneousComponent_same, sub_eq_zero] at hzero
  exact hzero

theorem aeval_isWeightedHomogeneous (v : σ → ℕ) (w : τ → ℕ)
    (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (v i))
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsWeightedHomogeneous v n) :
    (aeval f p).IsWeightedHomogeneous w n := by
  apply isWeightedHomogeneous_algHom v w (aeval f) _ hp
  intro i
  simpa only [aeval_X] using hf i

theorem aeval_weightedHomogeneousComponent (v : σ → ℕ) (w : τ → ℕ)
    (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (v i))
    (n : ℕ) (p : MvPolynomial σ R) :
    aeval f (weightedHomogeneousComponent v n p) =
      weightedHomogeneousComponent w n (aeval f p) := by
  classical
  rw [← p.support_sum_monomial_coeff]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  have hm := isWeightedHomogeneous_monomial v α (p.coeff α) rfl
  have hfα := isWeightedHomogeneous_aeval_monomial v w f hf α (p.coeff α)
  by_cases h : n = Finsupp.weight v α
  · rw [h, hm.weightedHomogeneousComponent_same, hfα.weightedHomogeneousComponent_same]
  · rw [hm.weightedHomogeneousComponent_ne n h, map_zero,
      hfα.weightedHomogeneousComponent_ne n h]

end Erdos3


namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem isWeightedHomogeneous_mul_pderiv {σ R : Type*} [CommRing R]
    (w : σ → ℕ) (i : σ) {Q P : MvPolynomial σ R} {d : ℕ}
    (hQ : Q.IsWeightedHomogeneous w (w i)) (hP : P.IsWeightedHomogeneous w d) :
    (Q * pderiv i P).IsWeightedHomogeneous w d := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  apply (weightedHomogeneousSubmodule R w d).sum_mem
  intro a ha
  change (Q * pderiv i (monomial a (P.coeff a))).IsWeightedHomogeneous w d
  rw [pderiv_monomial]
  by_cases hi : a i = 0
  · simp only [hi, Nat.cast_zero, mul_zero, monomial_zero]
    exact (weightedHomogeneousSubmodule R w d).zero_mem
  · have hweight := Finsupp.weight_sub_single_add (w := w) hi
    rw [hP (MvPolynomial.mem_support_iff.mp ha)] at hweight
    have hm := hQ.mul (isWeightedHomogeneous_monomial w
      (a - Finsupp.single i 1) (P.coeff a * (a i : R)) rfl)
    simpa only [Nat.add_comm (w i), hweight] using hm

variable {U B : Type*} [Fintype B]

theorem translationDirectionalDerivative_isWeightedHomogeneous
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, (b i).IsWeightedHomogeneous v (w i))
    {P : MvPolynomial (U ⊕ B) ℝ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous (Sum.elim v w) d) :
    (translationDirectionalDerivative b P).IsWeightedHomogeneous (Sum.elim v w) d := by
  classical
  rw [translationDirectionalDerivative_apply]
  apply (weightedHomogeneousSubmodule ℝ (Sum.elim v w) d).sum_mem
  intro i _
  apply isWeightedHomogeneous_mul_pderiv (Sum.elim v w) (Sum.inr i) _ hP
  rw [rename_eq_aeval]
  exact aeval_isWeightedHomogeneous v (Sum.elim v w) (X ∘ Sum.inl)
    (fun j => isWeightedHomogeneous_X ℝ (Sum.elim v w) (Sum.inl j)) (hb i)

theorem translationDirectionalDerivative_pow_isWeightedHomogeneous
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, (b i).IsWeightedHomogeneous v (w i))
    {P : MvPolynomial (U ⊕ B) ℝ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous (Sum.elim v w) d) (n : ℕ) :
    (((translationDirectionalDerivative b) ^ n) P).IsWeightedHomogeneous
      (Sum.elim v w) d := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact translationDirectionalDerivative_isWeightedHomogeneous v w b hb ih

theorem translationDirectionalSeries_isWeightedHomogeneous
    (v : U → ℕ) (w : B → ℕ) (N : ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, (b i).IsWeightedHomogeneous v (w i))
    {P : MvPolynomial (U ⊕ B) ℝ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous (Sum.elim v w) d) :
    (translationDirectionalSeries N b P).IsWeightedHomogeneous (Sum.elim v w) d := by
  classical
  apply (weightedHomogeneousSubmodule ℝ (Sum.elim v w) d).sum_mem
  intro i _
  exact (weightedHomogeneousSubmodule ℝ (Sum.elim v w) d).smul_mem _
    (translationDirectionalDerivative_pow_isWeightedHomogeneous v w b hb hP i)

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem scaleMvPolynomialAxes_weightedHomogeneousComponent
    (w : σ → ℕ) (T : σ → ℝ) (d : ℕ) (P : MvPolynomial σ ℝ) :
    weightedHomogeneousComponent w d (scaleMvPolynomialAxes T P) =
      scaleMvPolynomialAxes T (weightedHomogeneousComponent w d P) := by
  classical
  ext α
  simp only [coeff_weightedHomogeneousComponent, scaleMvPolynomialAxes_coeff]
  split_ifs <;> simp

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearAffineExponential
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialDerivationDrop (w : σ → ℕ) (k : ℕ) :
    Submodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) where
  carrier := {D | ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k}
  zero_mem' := by
    intro i
    exact Submodule.zero_mem _
  add_mem' := by
    intro D E hD hE i
    exact (weightedSupportDrop w (w i) k).add_mem (hD i) (hE i)
  smul_mem' := by
    intro c D hD i
    exact (weightedSupportDrop w (w i) k).smul_mem c (hD i)

theorem polynomialDerivationDrop_antitone (w : σ → ℕ) :
    Antitone (polynomialDerivationDrop (R := R) w) := by
  intro a b hab D hD i
  exact weightedSupportDrop_antitone hab (hD i)

theorem polynomialDerivationDrop_bracket (w : σ → ℕ) (a b : ℕ)
    {D E : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : D ∈ polynomialDerivationDrop w a) (hE : E ∈ polynomialDerivationDrop w b) :
    ⁅D, E⁆ ∈ polynomialDerivationDrop w (a + b) :=
  weightedDerivation_bracket w D E a b hD hE

noncomputable def polynomialLoweringLieAlgebra (w : σ → ℕ) :
    LieSubalgebra R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :=
  { polynomialDerivationDrop w 1 with
    lie_mem' := fun hD hE => polynomialDerivationDrop_antitone w (by decide : 1 ≤ 1 + 1)
      (polynomialDerivationDrop_bracket w 1 1 hD hE) }

abbrev PolynomialShearLieAlgebra (w : σ → ℕ) (R : Type*) [CommRing R] :=
  ↥(polynomialLoweringLieAlgebra (R := R) w)

noncomputable def polynomialShearLayer (w : σ → ℕ) (k : ℕ) :
    Submodule R (PolynomialShearLieAlgebra w R) :=
  (polynomialDerivationDrop w k).comap (polynomialLoweringLieAlgebra w).incl.toLinearMap

theorem mem_polynomialShearLayer (w : σ → ℕ) (k : ℕ) (D : PolynomialShearLieAlgebra w R) :
    D ∈ polynomialShearLayer (R := R) w k ↔
      ∀ i, D.val (X i) ∈ weightedSupportDrop w (w i) k := Iff.rfl

theorem polynomialShearLayer_antitone (w : σ → ℕ) :
    Antitone (polynomialShearLayer (R := R) w) := by
  intro a b hab D hD
  exact polynomialDerivationDrop_antitone w hab hD

theorem polynomialShearLayer_one (w : σ → ℕ) :
    polynomialShearLayer (R := R) w 1 = ⊤ := by
  apply top_unique
  intro D _
  exact D.property

theorem polynomialShearLayer_bracket (w : σ → ℕ) (a b : ℕ)
    {D E : PolynomialShearLieAlgebra w R}
    (hD : D ∈ polynomialShearLayer (R := R) w a)
    (hE : E ∈ polynomialShearLayer (R := R) w b) :
    ⁅D, E⁆ ∈ polynomialShearLayer (R := R) w (a + b) :=
  polynomialDerivationDrop_bracket w a b hD hE

theorem polynomialShearLayer_terminal (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    polynomialShearLayer (R := R) w (s + 1) = ⊥ := by
  apply bot_unique
  intro D hD
  change D = 0
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  change D.val (X i) = 0
  exact weightedSupportDrop_eq_zero (Nat.lt_succ_of_le (hw i)) (hD i)

noncomputable def polynomialShearFiltration (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    NilpotentLieFiltration (PolynomialShearLieAlgebra w ℚ) s where
  layer := polynomialShearLayer w
  antitone := polynomialShearLayer_antitone w
  one_eq_top := polynomialShearLayer_one w
  lie_mem := polynomialShearLayer_bracket w _ _
  terminal := polynomialShearLayer_terminal w s hw

theorem polynomialShear_lowerCentralSeries_eq_bot (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    LieModule.lowerCentralSeries ℚ (PolynomialShearLieAlgebra w ℚ)
      (PolynomialShearLieAlgebra w ℚ) s = ⊥ :=
  (polynomialShearFiltration w s hw).lowerCentralSeries_eq_bot

theorem polynomialShear_group_nilpotencyClass_le (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Group.nilpotencyClass (polynomialShearFiltration w s hw).Group ≤ s :=
  (polynomialShearFiltration w s hw).nilpotencyClass_le

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {σ R : Type*} [CommRing R]

abbrev PolynomialShearIndex (w : σ → ℕ) :=
  Σ i : σ, {a : σ →₀ ℕ // Finsupp.weight w a + 1 ≤ w i}

noncomputable def polynomialShearCoordinates (w : σ → ℕ) :
    PolynomialShearLieAlgebra w R ≃ₗ[R] (i : σ) → weightedSupportDrop (R := R) w (w i) 1 where
  toFun D i := ⟨D.val (X i), D.property i⟩
  invFun f := ⟨MvPolynomial.mkDerivation R (fun i => (f i : MvPolynomial σ R)), by
    intro i
    rw [MvPolynomial.mkDerivation_X]
    exact (f i).property⟩
  left_inv D := by
    apply Subtype.ext
    apply MvPolynomial.derivation_ext
    intro i
    exact MvPolynomial.mkDerivation_X _ _ _
  right_inv f := by
    funext i
    apply Subtype.ext
    exact MvPolynomial.mkDerivation_X _ _ _
  map_add' D E := by
    funext i
    apply Subtype.ext
    rfl
  map_smul' c D := by
    funext i
    apply Subtype.ext
    rfl

theorem polynomialShearCoordinates_apply (w : σ → ℕ) (D : PolynomialShearLieAlgebra w R) (i : σ) :
    (polynomialShearCoordinates (R := R) w D i : MvPolynomial σ R) = D.val (X i) := rfl

noncomputable def polynomialShearBasis [Fintype σ] (w : σ → ℕ) :
    Basis (PolynomialShearIndex w) R (PolynomialShearLieAlgebra w R) :=
  (Pi.basis (fun i => MvPolynomial.basisRestrictSupport R
    {a : σ →₀ ℕ | Finsupp.weight w a + 1 ≤ w i})).map (polynomialShearCoordinates w).symm

theorem polynomialShearBasis_repr [Fintype σ] (w : σ → ℕ)
    (D : PolynomialShearLieAlgebra w R) (a : PolynomialShearIndex w) :
    (polynomialShearBasis (R := R) w).repr D a = (D.val (X a.1)).coeff a.2.val := rfl

noncomputable def polynomialShearMonomial (w : σ → ℕ) (a : PolynomialShearIndex w) :
    PolynomialShearLieAlgebra w R := by
  classical
  refine ⟨MvPolynomial.mkDerivation R (Pi.single a.1 (monomial a.2.val 1)), ?_⟩
  intro i
  rw [MvPolynomial.mkDerivation_X]
  by_cases h : i = a.1
  · subst i
    rw [Pi.single_eq_same]
    exact (MvPolynomial.monomial_mem_restrictSupport R).mpr (Or.inl a.2.property)
  · rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

theorem polynomialShearMonomial_X [DecidableEq σ] (w : σ → ℕ) (a : PolynomialShearIndex w) (i : σ) :
    (polynomialShearMonomial (R := R) w a).val (X i) =
      if i = a.1 then monomial a.2.val 1 else 0 := by
  classical
  rw [polynomialShearMonomial, MvPolynomial.mkDerivation_X]
  by_cases h : i = a.1
  · subst i
    simp only [Pi.single_eq_same, ite_true]
  · simp [h]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialShearBoundedCoordinates (w : σ → ℕ) (s : ℕ)
    (hw : ∀ i, w i ≤ s) :
    PolynomialShearLieAlgebra w R →ₗ[R] (σ → weightedSupportLE (R := R) w s) where
  toFun D i := ⟨D.val (X i), weightedSupportLE_mono (hw i)
    (weightedSupportDrop_le (D.property i))⟩
  map_add' D E := by
    funext i
    apply Subtype.ext
    rfl
  map_smul' c D := by
    funext i
    apply Subtype.ext
    rfl

theorem polynomialShearBoundedCoordinates_injective (w : σ → ℕ) (s : ℕ)
    (hw : ∀ i, w i ≤ s) :
    Function.Injective (polynomialShearBoundedCoordinates (R := R) w s hw) := by
  intro D E h
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  exact congrArg (fun f : σ → weightedSupportLE (R := R) w s => (f i : MvPolynomial σ R)) h

theorem polynomialShear_moduleFinite {K : Type*} [Field K] [Fintype σ]
    (w : σ → ℕ) (hwpos : ∀ i, 0 < w i) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Module.Finite K (PolynomialShearLieAlgebra w K) := by
  let : Module.Finite K (weightedSupportLE (R := K) w s) := weightedSupportLE_moduleFinite w hwpos s
  exact Module.Finite.of_injective (polynomialShearBoundedCoordinates w s hw)
    (polynomialShearBoundedCoordinates_injective w s hw)

theorem polynomialShear_finrank_le {K : Type*} [Field K] [Fintype σ]
    (w : σ → ℕ) (hwpos : ∀ i, 0 < w i) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    finrank K (PolynomialShearLieAlgebra w K) ≤ Fintype.card σ * (Fintype.card σ + 1) ^ s := by
  let : Module.Finite K (weightedSupportLE (R := K) w s) := weightedSupportLE_moduleFinite w hwpos s
  calc
    _ ≤ finrank K (σ → weightedSupportLE (R := K) w s) :=
      LinearMap.finrank_le_finrank_of_injective
        (polynomialShearBoundedCoordinates_injective (R := K) w s hw)
    _ = ∑ _i : σ, finrank K (weightedSupportLE (R := K) w s) := Module.finrank_pi_fintype K
    _ = Fintype.card σ * finrank K (weightedSupportLE (R := K) w s) := by simp
    _ ≤ Fintype.card σ * (Fintype.card σ + 1) ^ s :=
      Nat.mul_le_mul_left _ (weightedSupportLE_finrank_le (K := K) w hwpos s)

theorem polynomialShear_finrank_fin {K : Type*} [Field K] {d : ℕ}
    (w : Fin d → ℕ) (hwpos : ∀ i, 0 < w i) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    finrank K (PolynomialShearLieAlgebra w K) ≤ d * (d + 1) ^ s := by
  simpa only [Fintype.card_fin] using polynomialShear_finrank_le (K := K) w hwpos s hw

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} [Fintype σ] {w : σ → ℕ}

theorem polynomialShear_X_mass_of_coordinates (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {s : ℕ} (hw : ∀ i, w i ≤ s)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : ∀ a, |(polynomialShearBasis (R := ℝ) w).repr D a| ≤ δ) (i : σ) :
    realPolynomialMass (D.val (X i)) ≤ ((s + 1) * (Fintype.card σ + 1) ^ s : ℕ) * δ := by
  classical
  have hdegree : (D.val (X i)).totalDegree ≤ s :=
    totalDegree_le_of_positive_weightedSupport w hpos
      (weightedSupportLE_mono (hw i) (weightedSupportDrop_le (D.property i)))
  calc
    _ ≤ ∑ _a ∈ (D.val (X i)).support, δ := by
      apply Finset.sum_le_sum
      intro a ha
      exact hD ⟨i, a, D.property i ha⟩
    _ = ((D.val (X i)).support.card : ℝ) * δ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_support_card_le _ hdegree) hδ

omit [Fintype σ] in
theorem polynomialShear_pow_degree (D : PolynomialShearLieAlgebra w ℝ)
    {P : MvPolynomial σ ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) (k : ℕ) :
    (D.val.toLinearMap ^ k) P ∈ weightedSupportLE w n := by
  have h := weightedDerivation_pow w D.val 1 D.property
    (show P ∈ weightedSupportDrop w n 0 by rwa [weightedSupportDrop_zero]) k
  exact weightedSupportDrop_le h

theorem polynomialShear_pow_mass (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ i, realPolynomialMass (D.val (X i)) ≤ M)
    {P : MvPolynomial σ ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) (k : ℕ) :
    realPolynomialMass ((D.val.toLinearMap ^ k) P) ≤
      (Fintype.card σ * M * n) ^ k * realPolynomialMass P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hdegree := totalDegree_le_of_positive_weightedSupport w hpos
        (polynomialShear_pow_degree D hP k)
      apply (realPolynomialMass_derivation D.val hM hD hdegree).trans
      calc
        _ ≤ (Fintype.card σ * M * n) *
            ((Fintype.card σ * M * n) ^ k * realPolynomialMass P) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ']; ring

theorem polynomialShear_pow_mass_of_coordinates (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {s : ℕ} (hw : ∀ i, w i ≤ s)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : ∀ a, |(polynomialShearBasis (R := ℝ) w).repr D a| ≤ δ)
    {P : MvPolynomial σ ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) (k : ℕ) :
    realPolynomialMass ((D.val.toLinearMap ^ k) P) ≤
      (Fintype.card σ * (((s + 1) * (Fintype.card σ + 1) ^ s : ℕ) * δ) * n) ^ k *
        realPolynomialMass P :=
  polynomialShear_pow_mass D hpos (by positivity)
    (polynomialShear_X_mass_of_coordinates D hpos hw hδ hD) hP k

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

noncomputable def polynomialShearEnd (D : PolynomialShearLieAlgebra w R) (n : ℕ) :
    Module.End R (weightedSupportLE (R := R) w n) where
  toFun P := ⟨D.val P, weightedSupportDrop_le
    (weightedDerivation_apply_le w D.val 1 D.property P.property)⟩
  map_add' P Q := by
    apply Subtype.ext
    exact D.val.map_add P Q
  map_smul' c P := by
    apply Subtype.ext
    exact D.val.map_smul c P

theorem polynomialShearEnd_apply_coe (D : PolynomialShearLieAlgebra w R) (n : ℕ)
    (P : weightedSupportLE (R := R) w n) :
    (polynomialShearEnd D n P : MvPolynomial σ R) = D.val P := rfl

noncomputable def polynomialShearAction (w : σ → ℕ) (n : ℕ) :
    PolynomialShearLieAlgebra w R →ₗ⁅R⁆ Module.End R (weightedSupportLE (R := R) w n) where
  toLinearMap :=
    { toFun := fun D => polynomialShearEnd D n
      map_add' := by
        intro D E
        apply LinearMap.ext
        intro P
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c D
        apply LinearMap.ext
        intro P
        apply Subtype.ext
        rfl }
  map_lie' := by
    intro D E
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    rfl

theorem polynomialShearEnd_pow_coe (D : PolynomialShearLieAlgebra w R) (n k : ℕ)
    (P : weightedSupportLE (R := R) w n) :
    ((polynomialShearEnd D n ^ k) P : MvPolynomial σ R) =
      (D.val.toLinearMap ^ k) (P : MvPolynomial σ R) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl

theorem polynomialShearEnd_pow_eq_zero (D : PolynomialShearLieAlgebra w R) (n : ℕ) :
    polynomialShearEnd D n ^ (n + 1) = 0 := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  change ((polynomialShearEnd D n ^ (n + 1)) P : MvPolynomial σ R) = 0
  rw [polynomialShearEnd_pow_coe]
  exact weightedDerivation_pow_eq_zero w D.val D.property P.property

theorem polynomialShearEnd_isNilpotent (D : PolynomialShearLieAlgebra w R) (n : ℕ) :
    IsNilpotent (polynomialShearEnd D n) := ⟨n + 1, polynomialShearEnd_pow_eq_zero D n⟩

theorem polynomialShearAction_injective (w : σ → ℕ) (n : ℕ) (hw : ∀ i, w i ≤ n) :
    Function.Injective (polynomialShearAction (R := R) w n) := by
  intro D E h
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  exact congrArg (fun F : Module.End R (weightedSupportLE (R := R) w n) =>
    (F ⟨X i, weightedSupportLE_mono (hw i) (weightedSupportLE_X w i)⟩ : MvPolynomial σ R)) h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {σ R : Type*} [CommRing R] [Fintype σ]

theorem polynomialShearMonomial_repr (w : σ → ℕ) (a : PolynomialShearIndex w) :
    (polynomialShearBasis (R := R) w).repr (polynomialShearMonomial (R := R) w a) =
      Finsupp.single a 1 := by
  classical
  ext b
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  rw [polynomialShearBasis_repr, polynomialShearMonomial_X]
  by_cases hij : j = i
  · subst j
    by_cases hab : a = b
    · subst b
      simp
    · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp [hab, hval]
  · simp [hij]

theorem polynomialShearBasis_eq_monomial (w : σ → ℕ) (a : PolynomialShearIndex w) :
    polynomialShearBasis (R := R) w a = polynomialShearMonomial w a := by
  apply (polynomialShearBasis (R := R) w).repr.injective
  rw [Basis.repr_self, polynomialShearMonomial_repr]

noncomputable def polynomialShearDeficit (w : σ → ℕ) (a : PolynomialShearIndex w) : ℕ :=
  w a.1 - Finsupp.weight w a.2.val

omit [Fintype σ] in
theorem polynomialShearDeficit_pos (w : σ → ℕ) (a : PolynomialShearIndex w) :
    0 < polynomialShearDeficit w a := by
  have h := a.2.property
  unfold polynomialShearDeficit
  omega

theorem polynomialShearBasis_mem_layer (w : σ → ℕ) (a : PolynomialShearIndex w) (r : ℕ)
    (hr : r ≤ polynomialShearDeficit w a) :
    polynomialShearBasis (R := R) w a ∈ polynomialShearLayer (R := R) w r := by
  classical
  rw [polynomialShearBasis_eq_monomial]
  intro i
  change (polynomialShearMonomial (R := R) w a).val (X i) ∈ weightedSupportDrop w (w i) r
  rw [polynomialShearMonomial_X]
  by_cases hi : i = a.1
  · subst i
    rw [ite_eq_left rfl]
    apply (MvPolynomial.monomial_mem_restrictSupport R).mpr
    left
    change Finsupp.weight w a.2.val + r ≤ w a.1
    have h := a.2.property
    unfold polynomialShearDeficit at hr
    omega
  · rw [ite_eq_right hi]
    exact Submodule.zero_mem _

theorem polynomialShearLayer_span (w : σ → ℕ) (r : ℕ) :
    polynomialShearLayer (R := R) w r =
      Submodule.span R (polynomialShearBasis (R := R) w '' {a | r ≤ polynomialShearDeficit w a}) := by
  classical
  apply le_antisymm
  · intro D hD
    apply (polynomialShearBasis (R := R) w).mem_span_image.mpr
    intro a ha
    have hc : (D.val (X a.1)).coeff a.2.val ≠ 0 := by
      simpa only [polynomialShearBasis_repr] using Finsupp.mem_support_iff.mp ha
    have h : Finsupp.weight w a.2.val + r ≤ w a.1 :=
      hD a.1 (MvPolynomial.mem_support_iff.mpr hc)
    change r ≤ w a.1 - Finsupp.weight w a.2.val
    omega
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact polynomialShearBasis_mem_layer w a r ha

@[instance_reducible]
noncomputable def polynomialShearIndexFintype (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Fintype (PolynomialShearIndex w) := by
  classical
  have hfinite (i : σ) : {a : σ →₀ ℕ | Finsupp.weight w a + 1 ≤ w i}.Finite :=
    (Finsupp.finite_of_nat_weight_le w (fun j => (hw j).ne') (w i)).subset
      (fun a ha => (Nat.le_add_right (Finsupp.weight w a) 1).trans ha)
  letI (i : σ) : Fintype {a : σ →₀ ℕ // Finsupp.weight w a + 1 ≤ w i} := (hfinite i).fintype
  exact inferInstance

omit [Fintype σ] in
theorem polynomialShearDeficit_le (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)
    (a : PolynomialShearIndex w) : polynomialShearDeficit w a ≤ s :=
  (Nat.sub_le _ _).trans (hw a.1)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ}

noncomputable def polynomialShearExpOn (D : PolynomialShearLieAlgebra w R) (n : ℕ) :
    Module.End R (weightedSupportLE (R := R) w n) :=
  IsNilpotent.exp (polynomialShearEnd D n)

theorem polynomialShearExpOn_sum (D : PolynomialShearLieAlgebra w R) (n : ℕ)
    (P : weightedSupportLE (R := R) w n) :
    (polynomialShearExpOn D n P : MvPolynomial σ R) =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ)⁻¹ •
        (D.val.toLinearMap ^ k) (P : MvPolynomial σ R) := by
  simp [polynomialShearExpOn, IsNilpotent.exp_eq_sum (a := polynomialShearEnd D n) (polynomialShearEnd_pow_eq_zero D n),
    polynomialShearEnd_pow_coe]

theorem polynomialShearExpOn_mono (D : PolynomialShearLieAlgebra w R)
    {m n : ℕ} (hmn : m ≤ n) (P : weightedSupportLE (R := R) w m) :
    (polynomialShearExpOn D n ⟨P.val, weightedSupportLE_mono hmn P.property⟩ :
      MvPolynomial σ R) = (polynomialShearExpOn D m P : MvPolynomial σ R) := by
  let inc : weightedSupportLE (R := R) w m →ₗ[R] weightedSupportLE (R := R) w n :=
    Submodule.inclusion (fun _ h => weightedSupportLE_mono hmn h)
  have hc : polynomialShearEnd D n ∘ₗ inc = inc ∘ₗ polynomialShearEnd D m := by
    ext Q
    rfl
  have h := Module.End.commute_exp_left_of_commute (polynomialShearEnd_isNilpotent D m)
    (polynomialShearEnd_isNilpotent D n) hc
  exact congrArg Subtype.val (LinearMap.congr_fun h P)

noncomputable def weightedPolynomialMul (w : σ → ℕ) (m n : ℕ) :
    weightedSupportLE (R := R) w m →ₗ[R]
      weightedSupportLE (R := R) w n →ₗ[R] weightedSupportLE (R := R) w (m + n) where
  toFun P :=
    { toFun := fun Q => ⟨P.val * Q.val, weightedSupportLE_mul P.property Q.property⟩
      map_add' := fun Q T => Subtype.ext (mul_add P.val Q.val T.val)
      map_smul' := fun c Q => Subtype.ext (mul_smul_comm c P.val Q.val) }
  map_add' P Q := by
    apply LinearMap.ext
    intro T
    exact Subtype.ext (add_mul P.val Q.val T.val)
  map_smul' c P := by
    apply LinearMap.ext
    intro Q
    exact Subtype.ext (smul_mul_assoc c P.val Q.val)

theorem polynomialShearExpOn_mul (D : PolynomialShearLieAlgebra w R) (m n : ℕ)
    (P : weightedSupportLE (R := R) w m) (Q : weightedSupportLE (R := R) w n) :
    (polynomialShearExpOn D (m + n) (weightedPolynomialMul w m n P Q) : MvPolynomial σ R) =
      (polynomialShearExpOn D m P : MvPolynomial σ R) *
        (polynomialShearExpOn D n Q : MvPolynomial σ R) := by
  have h := nilpotentExp_bilinear (weightedPolynomialMul (R := R) w m n)
    (polynomialShearEnd D m) (polynomialShearEnd D n) (polynomialShearEnd D (m + n))
    (polynomialShearEnd_isNilpotent D m) (polynomialShearEnd_isNilpotent D n)
    (polynomialShearEnd_isNilpotent D (m + n))
    (fun x y => Subtype.ext (by
      change D.val (x.val * y.val) = D.val x.val * y.val + x.val * D.val y.val
      rw [D.val.leibniz, smul_eq_mul, smul_eq_mul]
      ring)) P Q
  exact congrArg Subtype.val h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module
open scoped BigOperators Classical

variable {σ R : Type*} [CommRing R] [Fintype σ]

theorem polynomialShearBasis_coordinate_eval (w : σ → ℕ)
    [Fintype (PolynomialShearIndex w)] (D : PolynomialShearLieAlgebra w R) (i : σ) :
    D.val (X i) = ∑ a : PolynomialShearIndex w,
      if a.1 = i then C ((polynomialShearBasis (R := R) w).repr D a) * monomial a.2.val 1
      else 0 := by
  classical
  let ev : PolynomialShearLieAlgebra w R →ₗ[R] MvPolynomial σ R :=
    { toFun := fun E => E.val (X i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  calc
    D.val (X i) = ev (∑ a, (polynomialShearBasis (R := R) w).repr D a •
        polynomialShearBasis (R := R) w a) :=
      congrArg ev ((polynomialShearBasis (R := R) w).sum_repr D).symm
    _ = ∑ a, (polynomialShearBasis (R := R) w).repr D a •
        (polynomialShearBasis (R := R) w a).val (X i) := by
      rw [map_sum]
      simp only [map_smul]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [polynomialShearBasis_eq_monomial, polynomialShearMonomial_X]
      by_cases h : a.1 = i
      · simp [h, smul_eq_C_mul]
      · simp [h, Ne.symm h]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ}

noncomputable def polynomialShearExp (D : PolynomialShearLieAlgebra w R)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  polynomialShearExpOn D (P.weightedTotalDegree w)
    ⟨P, (mem_weightedSupportLE_iff w _ P).mpr le_rfl⟩

theorem polynomialShearExp_eq_on (D : PolynomialShearLieAlgebra w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearExp D P = (polynomialShearExpOn D n ⟨P, hP⟩ : MvPolynomial σ R) :=
  (polynomialShearExpOn_mono D ((mem_weightedSupportLE_iff w n P).mp hP)
    ⟨P, (mem_weightedSupportLE_iff w _ P).mpr le_rfl⟩).symm

theorem polynomialShearExp_eq_sum (D : PolynomialShearLieAlgebra w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearExp D P = ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℚ)⁻¹ • (D.val.toLinearMap ^ k) P := by
  rw [polynomialShearExp_eq_on D hP]
  exact polynomialShearExpOn_sum D n ⟨P, hP⟩

theorem polynomialShearExp_degree (D : PolynomialShearLieAlgebra w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearExp D P ∈ weightedSupportLE w n := by
  rw [polynomialShearExp_eq_on D hP]
  exact (polynomialShearExpOn D n ⟨P, hP⟩).property

theorem polynomialShearExp_add (D : PolynomialShearLieAlgebra w R)
    (P Q : MvPolynomial σ R) :
    polynomialShearExp D (P + Q) = polynomialShearExp D P + polynomialShearExp D Q := by
  let n := P.weightedTotalDegree w + Q.weightedTotalDegree w
  have hp : P ∈ weightedSupportLE w n :=
    (mem_weightedSupportLE_iff w n P).mpr (Nat.le_add_right _ _)
  have hq : Q ∈ weightedSupportLE w n :=
    (mem_weightedSupportLE_iff w n Q).mpr (Nat.le_add_left _ _)
  rw [polynomialShearExp_eq_on D ((weightedSupportLE w n).add_mem hp hq),
    polynomialShearExp_eq_on D hp, polynomialShearExp_eq_on D hq]
  exact congrArg Subtype.val ((polynomialShearExpOn D n).map_add ⟨P, hp⟩ ⟨Q, hq⟩)

theorem polynomialShearExp_smul (D : PolynomialShearLieAlgebra w R)
    (c : R) (P : MvPolynomial σ R) :
    polynomialShearExp D (c • P) = c • polynomialShearExp D P := by
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  rw [polynomialShearExp_eq_on D ((weightedSupportLE w _).smul_mem c hp),
    polynomialShearExp_eq_on D hp]
  exact congrArg Subtype.val ((polynomialShearExpOn D _).map_smul c ⟨P, hp⟩)

theorem polynomialShearExp_mul (D : PolynomialShearLieAlgebra w R)
    (P Q : MvPolynomial σ R) :
    polynomialShearExp D (P * Q) = polynomialShearExp D P * polynomialShearExp D Q := by
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  have hq : Q ∈ weightedSupportLE w (Q.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ Q).mpr le_rfl
  rw [polynomialShearExp_eq_on D (weightedSupportLE_mul hp hq),
    polynomialShearExp_eq_on D hp, polynomialShearExp_eq_on D hq]
  exact polynomialShearExpOn_mul D _ _ ⟨P, hp⟩ ⟨Q, hq⟩

theorem polynomialShearExp_C (D : PolynomialShearLieAlgebra w R) (c : R) :
    polynomialShearExp D (C c) = C c := by
  rw [polynomialShearExp_eq_sum D (weightedSupportLE_C w 0 c)]
  simp

noncomputable def polynomialShearExpHom (D : PolynomialShearLieAlgebra w R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R where
  toFun := polynomialShearExp D
  map_one' := by simpa using polynomialShearExp_C D 1
  map_zero' := by simpa using polynomialShearExp_C D 0
  map_add' := polynomialShearExp_add D
  map_mul' := polynomialShearExp_mul D
  commutes' := polynomialShearExp_C D

theorem polynomialShearExp_sub_lower (D : PolynomialShearLieAlgebra w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearExp D P - P ∈ weightedSupportLT w n := by
  rw [polynomialShearExp_eq_sum D hP, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Module.End.one_apply,
    one_smul, add_sub_cancel_right]
  apply (weightedSupportLT w n).sum_mem
  intro k hk
  have h := weightedDerivation_pow w D.val 1 D.property
    (show P ∈ weightedSupportDrop w n 0 by rwa [weightedSupportDrop_zero]) (k + 1)
  simp only [Nat.mul_one, Nat.zero_add] at h
  have hlow : (D.val.toLinearMap ^ (k + 1)) P ∈ weightedSupportLT w n := by
    rw [← weightedSupportDrop_one]
    exact weightedSupportDrop_antitone (Nat.le_add_left 1 k) h
  exact (weightedSupportLT (R := R) w n).restrictScalars ℚ |>.smul_mem _ hlow

noncomputable def polynomialShearExpAut (D : PolynomialShearLieAlgebra w R) :
    WeightedLoweringAut w R :=
  WeightedLoweringAut.ofHom w (polynomialShearExpHom D)
    (fun i => polynomialShearExp_sub_lower D (weightedSupportLE_X w i))

theorem polynomialShearExpAut_apply (D : PolynomialShearLieAlgebra w R)
    (P : MvPolynomial σ R) : (polynomialShearExpAut D).val P = polynomialShearExp D P := rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ}

theorem polynomialShearExp_eq_add_of_sq_eq_zero (D : PolynomialShearLieAlgebra w R)
    {P : MvPolynomial σ R} (hP : (D.val.toLinearMap ^ 2) P = 0) :
    polynomialShearExp D P = P + D.val P := by
  let n := max (P.weightedTotalDegree w) 1
  have hdeg : P ∈ weightedSupportLE w n :=
    (mem_weightedSupportLE_iff w n P).mpr (le_max_left _ _)
  have htwo : 2 ≤ n + 1 := Nat.succ_le_succ (le_max_right _ _)
  rw [polynomialShearExp_eq_sum D hdeg]
  have hsum :
      (∑ k ∈ Finset.range 2, (k.factorial : ℚ)⁻¹ • (D.val.toLinearMap ^ k) P) =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ)⁻¹ • (D.val.toLinearMap ^ k) P := by
    apply Finset.sum_subset (Finset.range_mono htwo)
    intro k _ hk
    have hk2 : 2 ≤ k := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hk)
    rw [Module.End.pow_map_zero_of_le hk2 hP, smul_zero]
  rw [← hsum]
  simp [Finset.sum_range_succ]

theorem polynomialShearExp_X_of_derivation_eq_C (D : PolynomialShearLieAlgebra w R)
    (i : σ) (b : R) (hD : D.val (X i) = C b) :
    polynomialShearExp D (X i) = X i + C b := by
  have hsq : (D.val.toLinearMap ^ 2) (X i) = 0 := by
    change D.val (D.val (X i)) = 0
    rw [hD, MvPolynomial.derivation_C]
  rw [polynomialShearExp_eq_add_of_sq_eq_zero D hsq, hD]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerWeightedLoweringGroup
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} {w : σ → ℕ}

theorem integerWeightedLowering_preimage (e : WeightedLoweringAut w ℚ)
    (he : ∀ i, e.val (X i) ∈ integerCoefficientPolynomials σ)
    {P : MvPolynomial σ ℚ} {n : ℕ} (hP : P ∈ integerCoefficientPolynomials σ)
    (hdegree : P ∈ weightedSupportLE w n) :
    ∃ Q, Q ∈ integerCoefficientPolynomials σ ∧ Q ∈ weightedSupportLE w n ∧ e.val Q = P := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, hP, hdegree, ?_⟩
    exact sub_eq_zero.mp (weightedSupportLT_zero_eq (e.difference_lower hdegree))
  | succ n ih =>
    have hI : e.val P - P ∈ integerCoefficientPolynomials σ :=
      (integerCoefficientPolynomials σ).sub_mem (integerPolynomialHom_preserves e.val.toAlgHom he hP) hP
    have hD : e.val P - P ∈ weightedSupportLE w n :=
      weightedSupportLT_succ_le (e.difference_lower hdegree)
    obtain ⟨Q, hQI, hQD, hQ⟩ := ih hI hD
    refine ⟨P - Q, (integerCoefficientPolynomials σ).sub_mem hP hQI,
      (weightedSupportLE w (n + 1)).sub_mem hdegree (weightedSupportLE_mono (Nat.le_succ n) hQD), ?_⟩
    rw [map_sub, hQ]
    abel

theorem integerWeightedLowering_inverse_preserves (e : WeightedLoweringAut w ℚ)
    (he : ∀ i, e.val (X i) ∈ integerCoefficientPolynomials σ)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    e.val.symm P ∈ integerCoefficientPolynomials σ := by
  obtain ⟨Q, hQI, _, hQ⟩ := integerWeightedLowering_preimage e he hP
    ((mem_weightedSupportLE_iff w _ P).mpr le_rfl)
  have hEQ : e.val.symm P = Q := by
    apply e.val.injective
    rw [e.val.apply_symm_apply, hQ]
  rw [hEQ]
  exact hQI

noncomputable def integerWeightedLoweringSubgroup (w : σ → ℕ) : Subgroup (WeightedLoweringAut w ℚ) where
  carrier := {e | ∀ i, e.val (X i) ∈ integerCoefficientPolynomials σ}
  one_mem' := fun i => integerCoefficientPolynomials_X i
  mul_mem' := by
    intro e f he hf i
    exact integerPolynomialHom_preserves e.val.toAlgHom he (hf i)
  inv_mem' := by
    intro e he i
    exact integerWeightedLowering_inverse_preserves e he (integerCoefficientPolynomials_X i)

theorem integerWeightedLowering_preserves (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) :
    e.val P ∈ integerCoefficientPolynomials σ :=
  integerPolynomialHom_preserves e.val.toAlgHom he hP

theorem integerWeightedLowering_difference_pow (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w)
    {P : MvPolynomial σ ℚ} (hP : P ∈ integerCoefficientPolynomials σ) (k : ℕ) :
    (polynomialHomDifference e.val.toAlgHom ^ k) P ∈ integerCoefficientPolynomials σ := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (integerCoefficientPolynomials σ).sub_mem (integerWeightedLowering_preserves e he ih) ih

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedLoweringAction
noncomputable section
namespace OAI

section

namespace Erdos3.WeightedLoweringAut

open MvPolynomial

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

noncomputable def degreeAction (e : WeightedLoweringAut w R) (n : ℕ) :
    weightedSupportLE (R := R) w n ≃ₗ[R] weightedSupportLE (R := R) w n where
  toFun p := ⟨e.val p, e.preserves_degree p.property⟩
  invFun p := ⟨e.val.symm p, (e⁻¹).preserves_degree p.property⟩
  left_inv p := Subtype.ext (e.val.symm_apply_apply p)
  right_inv p := Subtype.ext (e.val.apply_symm_apply p)
  map_add' p q := Subtype.ext (map_add e.val (p : MvPolynomial σ R) (q : MvPolynomial σ R))
  map_smul' c p := Subtype.ext (map_smul e.val c (p : MvPolynomial σ R))

theorem degreeAction_apply_coe (e : WeightedLoweringAut w R) (n : ℕ)
    (p : weightedSupportLE (R := R) w n) :
    (e.degreeAction n p : MvPolynomial σ R) = e.val p := rfl

noncomputable def degreeActionHom (n : ℕ) :
    WeightedLoweringAut w R →*
      (weightedSupportLE (R := R) w n ≃ₗ[R] weightedSupportLE (R := R) w n) where
  toFun e := e.degreeAction n
  map_one' := by
    apply LinearEquiv.ext
    intro p
    rfl
  map_mul' e f := by
    apply LinearEquiv.ext
    intro p
    rfl

theorem degreeAction_difference_pow_coe (e : WeightedLoweringAut w R) (n k : ℕ)
    (p : weightedSupportLE (R := R) w n) :
    ((((e.degreeAction n).toLinearMap - 1) ^ k) p : MvPolynomial σ R) =
      (polynomialHomDifference e.val.toAlgHom ^ k) (p : MvPolynomial σ R) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl

theorem degreeAction_difference_pow_zero (e : WeightedLoweringAut w R) (n : ℕ) :
    ((e.degreeAction n).toLinearMap - 1) ^ (n + 1) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change ((((e.degreeAction n).toLinearMap - 1) ^ (n + 1)) p : MvPolynomial σ R) = 0
  rw [degreeAction_difference_pow_coe]
  exact polynomialHomDifference_pow_eq_zero w e.val.toAlgHom e.property p.property

theorem degreeAction_difference_nilpotent (e : WeightedLoweringAut w R) (n : ℕ) :
    IsNilpotent ((e.degreeAction n).toLinearMap - 1) :=
  ⟨n + 1, e.degreeAction_difference_pow_zero n⟩

theorem degreeActionHom_injective (n : ℕ) (hw : ∀ i, w i ≤ n) :
    Function.Injective (degreeActionHom (w := w) (R := R) n) := by
  intro e f h
  have he : e.val.toAlgHom = f.val.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi := congrArg (fun L : weightedSupportLE (R := R) w n ≃ₗ[R]
        weightedSupportLE (R := R) w n =>
      (L ⟨X i, weightedSupportLE_mono (hw i) (weightedSupportLE_X w i)⟩ :
        MvPolynomial σ R)) h
    exact hi
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  exact congrArg (fun F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R => F p) he

end Erdos3.WeightedLoweringAut

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSymbolicShearWeightedDegree
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ τ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem parameterSubstitution_slot_homogeneous
    (f : σ → MvPolynomial τ ℝ) (i : Fin d) (v : σ ⊕ Fin i.val) :
    (parameterSubstitution f i v).IsWeightedHomogeneous
      (patchSlotWeight w i) (patchSlotWeight w i v) := by
  cases v with
  | inl a =>
    apply aeval_isWeightedHomogeneous (fun _ : τ => 0) (patchSlotWeight w i)
    · intro b
      exact isWeightedHomogeneous_X ℝ _ (Sum.inl b)
    · intro α _
      simp [Finsupp.weight_apply, Finsupp.sum, patchSlotWeight]
  | inr j => exact isWeightedHomogeneous_X ℝ _ (Sum.inr j)

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def residualCoordinate (A : PolynomialSlots σ d w) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin d) ℝ := X (Sum.inr i) - slotPolynomialLift i (A.center i)

noncomputable def residualHom (A : PolynomialSlots σ d w) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ Fin d) ℝ := aeval A.residualCoordinate

theorem residualHom_X (A : PolynomialSlots σ d w) (i : Fin d) :
    A.residualHom (X i) = A.residualCoordinate i := by
  simp only [residualHom, aeval_X]

theorem residualCoordinate_degree (A : PolynomialSlots σ d w) (i : Fin d) :
    A.residualCoordinate i ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) (w i) :=
  (weightedSupportLE _ _).sub_mem (weightedSupportLE_X _ (Sum.inr i))
    (slotPolynomialLift_degree (fun _ => 1) w i (A.degree i))

theorem residualCoordinate_slot_degree (A : PolynomialSlots σ d w) (i : Fin d) :
    A.residualCoordinate i ∈ weightedSupportLE (Sum.elim (fun _ : σ => 0) w) (w i) := by
  apply weightedSupportLE_of_weight_le _ (A.residualCoordinate_degree i)
  intro a
  cases a <;> simp

theorem residualCoordinate_sub_topPart_lower (A : PolynomialSlots σ d w) (i : Fin d) :
    A.residualCoordinate i - A.topPart.residualCoordinate i ∈
      weightedSupportLT (Sum.elim (fun _ : σ => 0) w) (w i) := by
  have he : A.residualCoordinate i - A.topPart.residualCoordinate i =
      -slotPolynomialLift i (A.center i - A.topPart.center i) := by
    simp only [residualCoordinate, slotPolynomialLift, map_sub]
    abel
  rw [he]
  exact (weightedSupportLT _ _).neg_mem
    (slotPolynomialLift_lower (fun _ => 0) w i (A.sub_topPart_lower i))

theorem residualHom_sub_topPart_lower (A : PolynomialSlots σ d w)
    {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ weightedSupportLE w n) :
    A.residualHom p - A.topPart.residualHom p ∈
      weightedSupportLT (Sum.elim (fun _ : σ => 0) w) n := by
  apply weightedComparison_difference w _ A.residualHom A.topPart.residualHom _ _ _ hp
  · intro i
    rw [residualHom_X]
    exact A.residualCoordinate_slot_degree i
  · intro i
    rw [residualHom_X]
    exact A.topPart.residualCoordinate_slot_degree i
  · intro i
    rw [residualHom_X, residualHom_X]
    exact A.residualCoordinate_sub_topPart_lower i

theorem residualCoordinate_eval (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (b : Fin d → ℝ) (i : Fin d) :
    aeval (Sum.elim t b) (A.residualCoordinate i) =
      b i - (A.slots t).center b i := by
  rw [residualCoordinate, map_sub, aeval_X, slotPolynomialLift_eval]
  rfl

theorem residualCoordinate_eval_int (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (b : Fin d → ℤ) (i : Fin d) :
    aeval (Sum.elim t (fun j => (b j : ℝ))) (A.residualCoordinate i) =
      (A.slots t).residual b i :=
  A.residualCoordinate_eval t (fun j => (b j : ℝ)) i

theorem residualHom_eval (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (b : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    aeval (Sum.elim t b) (A.residualHom P) =
      aeval (fun i => b i - (A.slots t).center b i) P := by
  rw [residualHom, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f => aeval f P)
  funext i
  exact A.residualCoordinate_eval t b i

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem topResidualShift_degree (A : PolynomialSlots σ d w) (i : Fin d) :
    rename (earlierSlot i) (-A.topPart.specializeCenter 0 i) ∈ weightedSupportLE w (w i) := by
  simpa only [map_neg] using (weightedSupportLE w (w i)).neg_mem
    (A.topPart.specializeCenter_full_degree 0 i)

noncomputable def topResidualEquiv (A : PolynomialSlots σ d w) :
    MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  triangularPolynomialEquiv w (fun i => -A.topPart.specializeCenter 0 i) A.topResidualShift_degree

theorem topResidualEquiv_X (A : PolynomialSlots σ d w) (i : Fin d) :
    A.topResidualEquiv (X i) = X i - rename (earlierSlot i) (A.topPart.specializeCenter 0 i) := by
  rw [topResidualEquiv, triangularPolynomialEquiv_X, map_neg, ← sub_eq_add_neg]

theorem topResidualEquiv_degree (A : PolynomialSlots σ d w)
    {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ weightedSupportLE w n) :
    A.topResidualEquiv p ∈ weightedSupportLE w n :=
  triangularPolynomialEquiv_degree w _ A.topResidualShift_degree hp

theorem topResidualEquiv_inverse_degree (A : PolynomialSlots σ d w)
    {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ weightedSupportLE w n) :
    A.topResidualEquiv.symm p ∈ weightedSupportLE w n :=
  triangularPolynomialEquiv_inverse_degree w _ A.topResidualShift_degree hp

theorem topResidualEquiv_lift (A : PolynomialSlots σ d w) :
    (rename (Sum.inr : Fin d → σ ⊕ Fin d)).comp A.topResidualEquiv.toAlgHom =
      A.topPart.residualHom := by
  apply MvPolynomial.algHom_ext
  intro i
  change rename Sum.inr (A.topResidualEquiv (X i)) = A.topPart.residualHom (X i)
  rw [topResidualEquiv_X, map_sub, rename_X, residualHom_X, residualCoordinate,
    topPart_lift_specialize]

noncomputable def loweringHom (A : PolynomialSlots σ d w) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ Fin d) ℝ :=
  A.residualHom.comp A.topResidualEquiv.symm.toAlgHom

theorem loweringHom_comp_top (A : PolynomialSlots σ d w) :
    A.loweringHom.comp A.topResidualEquiv.toAlgHom = A.residualHom := by
  apply AlgHom.ext
  intro p
  change A.residualHom (A.topResidualEquiv.symm (A.topResidualEquiv p)) = A.residualHom p
  rw [AlgEquiv.symm_apply_apply]

theorem loweringHom_degree (A : PolynomialSlots σ d w)
    {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ weightedSupportLE w n) :
    A.loweringHom p ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n := by
  change A.residualHom (A.topResidualEquiv.symm p) ∈ _
  apply polynomialHom_preserves_weightedDegree w _ A.residualHom _
    (A.topResidualEquiv_inverse_degree hp)
  intro i
  rw [residualHom_X]
  exact A.residualCoordinate_degree i

theorem loweringHom_X_lower (A : PolynomialSlots σ d w) (i : Fin d) :
    A.loweringHom (X i) - X (Sum.inr i) ∈
      weightedSupportLT (Sum.elim (fun _ : σ => 0) w) (w i) := by
  have h := A.residualHom_sub_topPart_lower
    (A.topResidualEquiv_inverse_degree (weightedSupportLE_X w i))
  have he : A.topPart.residualHom (A.topResidualEquiv.symm (X i)) = X (Sum.inr i) := by
    rw [← A.topResidualEquiv_lift]
    change rename Sum.inr (A.topResidualEquiv (A.topResidualEquiv.symm (X i))) = _
    rw [AlgEquiv.apply_symm_apply, rename_X]
  rw [he] at h
  exact h

end Erdos3.PolynomialSlots

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} {d : ℕ}

noncomputable def patchParameterSpecialization (t : σ → ℝ) :
    MvPolynomial (σ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  aeval (Sum.elim (fun a => C (t a)) X)

theorem patchParameterSpecialization_X_slot (t : σ → ℝ) (i : Fin d) :
    patchParameterSpecialization t (X (Sum.inr i)) = X i := by
  simp only [patchParameterSpecialization, aeval_X, Sum.elim_inr]

theorem patchParameterSpecialization_degree (v : σ → ℕ) (w : Fin d → ℕ) (t : σ → ℝ)
    {n : ℕ} {P : MvPolynomial (σ ⊕ Fin d) ℝ} (hP : P ∈ weightedSupportLE (Sum.elim v w) n) :
    patchParameterSpecialization t P ∈ weightedSupportLE w n := by
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro a
  cases a with
  | inl j => exact weightedSupportLE_C w (v j) (t j)
  | inr j => exact weightedSupportLE_X w j

theorem patchParameterSpecialization_lower (v : σ → ℕ) (w : Fin d → ℕ) (t : σ → ℝ)
    {n : ℕ} {P : MvPolynomial (σ ⊕ Fin d) ℝ} (hP : P ∈ weightedSupportLT (Sum.elim v w) n) :
    patchParameterSpecialization t P ∈ weightedSupportLT w n := by
  apply weightedSupportLT_map _ _ (patchParameterSpecialization t) _ hP
  intro a
  cases a with
  | inl j =>
      simp only [patchParameterSpecialization, aeval_X, Sum.elim_inl]
      exact weightedSupportLE_C w (v j) (t j)
  | inr j =>
      rw [patchParameterSpecialization_X_slot]
      exact weightedSupportLE_X w j

theorem patchParameterSpecialization_eval (t : σ → ℝ) (b : Fin d → ℝ)
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    aeval b (patchParameterSpecialization t P) = aeval (Sum.elim t b) P := by
  rw [patchParameterSpecialization, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f => aeval f P)
  funext a
  cases a with
  | inl j => simp only [Sum.elim_inl, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | inr j => simp only [Sum.elim_inr, aeval_X]

namespace PolynomialSlots

variable {w : Fin d → ℕ}

noncomputable def loweringAtHom (A : PolynomialSlots σ d w) (t : σ → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  (patchParameterSpecialization t).comp A.loweringHom

theorem loweringAtHom_lower (A : PolynomialSlots σ d w) (t : σ → ℝ) (i : Fin d) :
    A.loweringAtHom t (X i) - X i ∈ weightedSupportLT w (w i) := by
  have h := patchParameterSpecialization_lower (fun _ => 0) w t (A.loweringHom_X_lower i)
  rw [map_sub, patchParameterSpecialization_X_slot] at h
  exact h

noncomputable def loweringAt (A : PolynomialSlots σ d w) (t : σ → ℝ) :
    WeightedLoweringAut w ℝ :=
  WeightedLoweringAut.ofHom w (A.loweringAtHom t) (A.loweringAtHom_lower t)

theorem loweringAt_apply (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (P : MvPolynomial (Fin d) ℝ) : (A.loweringAt t).val P = A.loweringAtHom t P := rfl

theorem loweringAt_comp_top (A : PolynomialSlots σ d w) (t : σ → ℝ) :
    (A.loweringAt t).val.toAlgHom.comp A.topResidualEquiv.toAlgHom =
      (patchParameterSpecialization t).comp A.residualHom := by
  apply AlgHom.ext
  intro P
  change patchParameterSpecialization t (A.loweringHom (A.topResidualEquiv P)) =
    patchParameterSpecialization t (A.residualHom P)
  exact congrArg (patchParameterSpecialization t) (DFunLike.congr_fun A.loweringHom_comp_top P)

noncomputable def loweringPoint (A : PolynomialSlots σ d w) (t : σ → ℝ) (b : Fin d → ℝ) :
    Fin d → ℝ := fun i => aeval b ((A.loweringAt t).val (X i))

theorem loweringAt_aeval (A : PolynomialSlots σ d w) (t : σ → ℝ) (b : Fin d → ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    aeval b ((A.loweringAt t).val P) = aeval (A.loweringPoint t b) P := by
  change aeval b ((A.loweringAt t).val.toAlgHom P) = _
  rw [MvPolynomial.aeval_unique (A.loweringAt t).val.toAlgHom, MvPolynomial.comp_aeval_apply]
  rfl

theorem top_factorization_coordinate (A : PolynomialSlots σ d w)
    (t : σ → ℝ) (b : Fin d → ℝ) (i : Fin d) :
    aeval (A.loweringPoint t b) (A.topResidualEquiv (X i)) =
      b i - (A.slots t).center b i := by
  have he := congrArg (fun F : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ =>
    aeval b (F (X i))) (A.loweringAt_comp_top t)
  change aeval b ((A.loweringAt t).val (A.topResidualEquiv (X i))) =
    aeval b (patchParameterSpecialization t (A.residualHom (X i))) at he
  rw [A.loweringAt_aeval, patchParameterSpecialization_eval, residualHom_X,
    residualCoordinate_eval] at he
  exact he

theorem top_factorization_residual (A : PolynomialSlots σ d w)
    (t : σ → ℝ) (b : Fin d → ℤ) :
    (fun i => aeval (A.loweringPoint t (fun j => (b j : ℝ))) (A.topResidualEquiv (X i))) =
      (A.slots t).residual b := by
  funext i
  exact A.top_factorization_coordinate t (fun j => (b j : ℝ)) i

end PolynomialSlots

namespace PolynomialPatch

variable {s : ℕ}

theorem value_top_factorization (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t = ∑' b : Fin d → ℤ,
      A.kernel.value (fun i => aeval (A.form.loweringPoint t (fun j => (b j : ℝ)))
        (A.form.topResidualEquiv (X i))) := by
  simp_rw [PolynomialSlots.top_factorization_residual]
  rfl

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ τ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem reparam_topPart_center (A : PolynomialSlots σ d w)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin d) :
    (A.reparam f hf).topPart.center i =
      aeval (parameterSubstitution f i) (A.topPart.center i) := by
  exact (aeval_weightedHomogeneousComponent (patchSlotWeight w i)
    (patchSlotWeight w i) (parameterSubstitution f i)
    (parameterSubstitution_slot_homogeneous f i) (w i) (A.center i)).symm

theorem reparam_topPart_specializeCenter (A : PolynomialSlots σ d w)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin d) :
    (A.reparam f hf).topPart.specializeCenter 0 i =
      A.topPart.specializeCenter 0 i := by
  unfold specializeCenter
  rw [A.reparam_topPart_center f hf, MvPolynomial.comp_aeval_apply]
  let q : σ → MvPolynomial (Fin i.val) ℝ := fun a =>
    aeval (Sum.elim (fun _ : τ => 0) X) (parameterSubstitution f i (Sum.inl a))
  have hinput :
      (fun a => aeval (Sum.elim (fun j : τ => C ((0 : τ → ℝ) j)) X)
        (parameterSubstitution f i a)) = Sum.elim q X := by
    funext a
    cases a <;> simp [q, parameterSubstitution]
  rw [hinput]
  exact A.topPart_aeval_independent i q (fun a => C ((0 : σ → ℝ) a)) X

theorem reparam_topResidualEquiv (A : PolynomialSlots σ d w)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) :
    (A.reparam f hf).topResidualEquiv = A.topResidualEquiv := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  change (A.reparam f hf).topResidualEquiv (X i) = A.topResidualEquiv (X i)
  rw [topResidualEquiv_X, topResidualEquiv_X,
    A.reparam_topPart_specializeCenter f hf]

theorem reparam_specialized_residualHom (A : PolynomialSlots σ d w)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (patchParameterSpecialization t).comp (A.reparam f hf).residualHom =
      (patchParameterSpecialization (fun a => aeval t (f a))).comp A.residualHom := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro x
  simp only [AlgHom.comp_apply, ← MvPolynomial.aeval_eq_eval]
  rw [patchParameterSpecialization_eval, patchParameterSpecialization_eval,
    residualHom_X, residualHom_X, residualCoordinate_eval, residualCoordinate_eval,
    reparam_slots]

theorem reparam_loweringAt (A : PolynomialSlots σ d w)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (A.reparam f hf).loweringAt t = A.loweringAt (fun a => aeval t (f a)) := by
  have hc := (A.reparam f hf).loweringAt_comp_top t
  rw [A.reparam_topResidualEquiv f hf, A.reparam_specialized_residualHom f hf,
    ← A.loweringAt_comp_top] at hc
  apply Subtype.ext
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext
  intro P
  have h := congrArg (fun F : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ =>
    F (A.topResidualEquiv.symm P)) hc
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using h

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def symbolicShearHom (A : PolynomialSlots σ d w) :
    MvPolynomial (σ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ Fin d) ℝ :=
  aeval (Sum.elim (fun a => X (Sum.inl a)) (fun i => A.loweringHom (X i)))

theorem symbolicShearHom_parameter (A : PolynomialSlots σ d w) (a : σ) :
    A.symbolicShearHom (X (Sum.inl a)) = X (Sum.inl a) := by
  simp only [symbolicShearHom, aeval_X, Sum.elim_inl]

theorem symbolicShearHom_slot (A : PolynomialSlots σ d w) (i : Fin d) :
    A.symbolicShearHom (X (Sum.inr i)) = A.loweringHom (X i) := by
  simp only [symbolicShearHom, aeval_X, Sum.elim_inr]

theorem symbolicShearHom_degree (A : PolynomialSlots σ d w)
    {n : ℕ} {P : MvPolynomial (σ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n) :
    A.symbolicShearHom P ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n := by
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro j
  cases j with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr i => exact A.loweringHom_degree (weightedSupportLE_X w i)

theorem symbolicShearHom_specialization (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (A.symbolicShearHom P) =
      A.loweringAtHom t (patchParameterSpecialization t P) := by
  have h : (patchParameterSpecialization t).comp A.symbolicShearHom =
      (A.loweringAtHom t).comp (patchParameterSpecialization t) := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j with
    | inl a =>
      simp [AlgHom.comp_apply, symbolicShearHom_parameter, patchParameterSpecialization,
        loweringAtHom]
    | inr i =>
      change patchParameterSpecialization t (A.symbolicShearHom (X (Sum.inr i))) =
        A.loweringAtHom t (patchParameterSpecialization t (X (Sum.inr i)))
      rw [symbolicShearHom_slot, patchParameterSpecialization_X_slot]
      rfl
  exact DFunLike.congr_fun h P

theorem symbolicShearDifference_specialization (A : PolynomialSlots σ d w) (t : σ → ℝ)
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (polynomialHomDifference A.symbolicShearHom P) =
      polynomialHomDifference (A.loweringAt t).val.toAlgHom (patchParameterSpecialization t P) := by
  change patchParameterSpecialization t (A.symbolicShearHom P - P) =
    A.loweringAtHom t (patchParameterSpecialization t P) - patchParameterSpecialization t P
  rw [map_sub, symbolicShearHom_specialization]

theorem symbolicShearDifference_pow_specialization (A : PolynomialSlots σ d w)
    (t : σ → ℝ) (k : ℕ) (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t ((polynomialHomDifference A.symbolicShearHom ^ k) P) =
      (polynomialHomDifference (A.loweringAt t).val.toAlgHom ^ k)
        (patchParameterSpecialization t P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, symbolicShearDifference_specialization, ih,
      pow_succ', Module.End.mul_apply]

theorem symbolicShearDifference_pow_degree (A : PolynomialSlots σ d w) (k : ℕ)
    {n : ℕ} {P : MvPolynomial (σ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n) :
    (polynomialHomDifference A.symbolicShearHom ^ k) P ∈
      weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (weightedSupportLE _ n).sub_mem (A.symbolicShearHom_degree ih) ih

end Erdos3.PolynomialSlots

end

section

namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R] [Algebra ℚ R]
variable {w₀ w₁ : σ → ℕ} {v₀ : τ → ℕ}

theorem polynomialShearExp_weightedSupportLE
    (D : PolynomialShearLieAlgebra w₀ R)
    (hD : ∀ i, D.val (X i) ∈ weightedSupportLE w₁ (w₁ i))
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w₁ n) :
    polynomialShearExp D P ∈ weightedSupportLE w₁ n := by
  have hP₀ : P ∈ weightedSupportLE w₀ (P.weightedTotalDegree w₀) :=
    (mem_weightedSupportLE_iff w₀ _ P).mpr le_rfl
  have hD₁ : ∀ i, D.val (X i) ∈ weightedSupportDrop w₁ (w₁ i) 0 := by
    simpa only [weightedSupportDrop_zero] using hD
  have hP₁ : P ∈ weightedSupportDrop w₁ n 0 := by
    simpa only [weightedSupportDrop_zero] using hP
  rw [polynomialShearExp_eq_sum D hP₀]
  apply ((weightedSupportLE (R := R) w₁ n).restrictScalars ℚ).sum_mem
  intro k hk
  apply ((weightedSupportLE (R := R) w₁ n).restrictScalars ℚ).smul_mem
  change (D.val.toLinearMap ^ k) P ∈ weightedSupportLE w₁ n
  simpa only [Nat.mul_zero, Nat.add_zero, weightedSupportDrop_zero] using
    weightedDerivation_pow w₁ D.val 0 hD₁ hP₁ k

omit [Algebra ℚ R] in

theorem polynomialShear_pow_intertwine
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (D : PolynomialShearLieAlgebra w₀ R) (E : PolynomialShearLieAlgebra v₀ R)
    (hφ : ∀ P, φ (D.val P) = E.val (φ P)) (k : ℕ) (P : MvPolynomial σ R) :
    φ ((D.val.toLinearMap ^ k) P) = (E.val.toLinearMap ^ k) (φ P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change φ (D.val ((D.val.toLinearMap ^ k) P)) =
        E.val ((E.val.toLinearMap ^ k) (φ P))
      rw [hφ, ih]

theorem polynomialShearExp_intertwine_of_degree
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (D : PolynomialShearLieAlgebra w₀ R) (E : PolynomialShearLieAlgebra v₀ R)
    (hφ : ∀ P, φ (D.val P) = E.val (φ P))
    {P : MvPolynomial σ R} {n : ℕ}
    (hP : P ∈ weightedSupportLE w₀ n) (hφP : φ P ∈ weightedSupportLE v₀ n) :
    φ (polynomialShearExp D P) = polynomialShearExp E (φ P) := by
  rw [polynomialShearExp_eq_sum D hP, polynomialShearExp_eq_sum E hφP, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_rat_smul, polynomialShear_pow_intertwine φ D E hφ]

theorem polynomialShearExp_intertwine
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (D : PolynomialShearLieAlgebra w₀ R) (E : PolynomialShearLieAlgebra v₀ R)
    (hφ : ∀ P, φ (D.val P) = E.val (φ P)) (P : MvPolynomial σ R) :
    φ (polynomialShearExp D P) = polynomialShearExp E (φ P) := by
  let n := max (P.weightedTotalDegree w₀) ((φ P).weightedTotalDegree v₀)
  have hP : P ∈ weightedSupportLE w₀ n :=
    (mem_weightedSupportLE_iff w₀ n P).mpr (le_max_left _ _)
  have hφP : φ P ∈ weightedSupportLE v₀ n :=
    (mem_weightedSupportLE_iff v₀ n (φ P)).mpr (le_max_right _ _)
  exact polynomialShearExp_intertwine_of_degree φ D E hφ hP hφP

end Erdos3

end

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators

variable {σ : Type*} {d : ℕ} (w : Fin d → ℕ)
variable [Fintype (PolynomialShearIndex w)]
variable (c : PolynomialShearIndex w → MvPolynomial σ ℝ)

noncomputable def polynomialSymbolicShearTerm (a : PolynomialShearIndex w) :
    MvPolynomial (σ ⊕ Fin d) ℝ :=
  rename Sum.inl (c a) * rename Sum.inr (monomial a.2.val 1)

private theorem symbolic_rename_degree {ι κ : Type*} (v : ι → ℕ) (z : κ → ℕ)
    (f : ι → κ) (hf : ∀ i, z (f i) = v i)
    {P : MvPolynomial ι ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE v n) :
    rename f P ∈ weightedSupportLE z n := by
  rw [rename_eq_aeval]
  apply weightedSupportLE_aeval v z _ _ hP
  intro i
  simpa only [Function.comp_apply, hf] using weightedSupportLE_X (R := ℝ) z (f i)

omit [Fintype (PolynomialShearIndex w)] in
theorem polynomialSymbolicShearTerm_slot_degree (a : PolynomialShearIndex w) :
    polynomialSymbolicShearTerm w c a ∈
      weightedSupportLE (Sum.elim (fun _ : σ => 0) w) (Finsupp.weight w a.2.val) := by
  have hp : c a ∈ weightedSupportLE (fun _ : σ => 0) 0 := by
    intro α hα
    simp [Finsupp.weight_apply, Finsupp.sum]
  have hc := symbolic_rename_degree (fun _ : σ => 0)
    (Sum.elim (fun _ : σ => 0) w) Sum.inl (fun _ => rfl) hp
  have hm := symbolic_rename_degree w (Sum.elim (fun _ : σ => 0) w)
    Sum.inr (fun _ => rfl) (weightedSupportLE_monomial w a.2.val (1 : ℝ))
  exact (by simpa only [zero_add, polynomialSymbolicShearTerm] using weightedSupportLE_mul hc hm)

omit [Fintype (PolynomialShearIndex w)] in
theorem polynomialSymbolicShearTerm_total_degree
    (hc : ∀ a, c a ∈ weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a))
    (a : PolynomialShearIndex w) :
    polynomialSymbolicShearTerm w c a ∈
      weightedSupportLE (Sum.elim (fun _ : σ => 1) w) (w a.1) := by
  have hp := symbolic_rename_degree (fun _ : σ => 1)
    (Sum.elim (fun _ : σ => 1) w) Sum.inl (fun _ => rfl) (hc a)
  have hm := symbolic_rename_degree w (Sum.elim (fun _ : σ => 1) w)
    Sum.inr (fun _ => rfl) (weightedSupportLE_monomial w a.2.val (1 : ℝ))
  apply weightedSupportLE_mono _ (weightedSupportLE_mul hp hm)
  have ha := a.2.property
  unfold polynomialShearDeficit
  omega

noncomputable def polynomialSymbolicShearSlot (i : Fin d) : MvPolynomial (σ ⊕ Fin d) ℝ :=
  ∑ a : PolynomialShearIndex w, if a.1 = i then polynomialSymbolicShearTerm w c a else 0

theorem polynomialSymbolicShearSlot_lower (i : Fin d) :
    polynomialSymbolicShearSlot w c i ∈
      weightedSupportDrop (Sum.elim (fun _ : σ => 0) w) (w i) 1 := by
  classical
  apply Submodule.sum_mem
  intro a ha
  split_ifs with hi
  · intro α hα
    have h := polynomialSymbolicShearTerm_slot_degree w c a hα
    change Finsupp.weight (Sum.elim (fun _ : σ => 0) w) α ≤ Finsupp.weight w a.2.val at h
    have hb := a.2.property
    change Finsupp.weight (Sum.elim (fun _ : σ => 0) w) α + 1 ≤ w i
    have hiw := congrArg w hi
    omega
  · exact Submodule.zero_mem _

noncomputable def polynomialSymbolicShearDerivation :
    PolynomialShearLieAlgebra (Sum.elim (fun _ : σ => 0) w) ℝ := by
  refine ⟨MvPolynomial.mkDerivation ℝ (Sum.elim (fun _ => 0) (polynomialSymbolicShearSlot w c)), ?_⟩
  intro i
  rw [MvPolynomial.mkDerivation_X]
  cases i with
  | inl i => exact Submodule.zero_mem _
  | inr i => exact polynomialSymbolicShearSlot_lower w c i

theorem polynomialSymbolicShearDerivation_X_parameter (i : σ) :
    (polynomialSymbolicShearDerivation w c).val (X (Sum.inl i)) = 0 :=
  MvPolynomial.mkDerivation_X _ _ _

theorem polynomialSymbolicShearDerivation_X_slot (i : Fin d) :
    (polynomialSymbolicShearDerivation w c).val (X (Sum.inr i)) =
      polynomialSymbolicShearSlot w c i := MvPolynomial.mkDerivation_X _ _ _

theorem polynomialSymbolicShearDerivation_total_degree
    (hc : ∀ a, c a ∈ weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a))
    (i : σ ⊕ Fin d) :
    (polynomialSymbolicShearDerivation w c).val (X i) ∈
      weightedSupportLE (Sum.elim (fun _ : σ => 1) w) (Sum.elim (fun _ : σ => 1) w i) := by
  classical
  cases i with
  | inl i => rw [polynomialSymbolicShearDerivation_X_parameter]; exact Submodule.zero_mem _
  | inr i =>
    rw [polynomialSymbolicShearDerivation_X_slot]
    apply Submodule.sum_mem
    intro a ha
    split_ifs with hi
    · simpa only [hi, Sum.elim_inr] using polynomialSymbolicShearTerm_total_degree w c hc a
    · exact Submodule.zero_mem _

theorem polynomialSymbolicShearExp_total_degree
    (hc : ∀ a, c a ∈ weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a))
    {P : MvPolynomial (σ ⊕ Fin d) ℝ} {n : ℕ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n) :
    polynomialShearExp (polynomialSymbolicShearDerivation w c) P ∈
      weightedSupportLE (Sum.elim (fun _ : σ => 1) w) n :=
  polynomialShearExp_weightedSupportLE _ (polynomialSymbolicShearDerivation_total_degree w c hc) hP

end Erdos3

end

section

namespace Erdos3
open MvPolynomial
variable {σ : Type*} {d : ℕ} (p : σ → ℕ) (w : Fin d → ℕ)
variable [Fintype (PolynomialShearIndex w)]
variable (c : PolynomialShearIndex w → MvPolynomial σ ℝ)

private theorem weighted_symbolic_rename_degree {ι κ : Type*} (v : ι → ℕ) (z : κ → ℕ)
    (f : ι → κ) (hf : ∀ i, z (f i) = v i)
    {P : MvPolynomial ι ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE v n) :
    rename f P ∈ weightedSupportLE z n := by
  rw [rename_eq_aeval]
  apply weightedSupportLE_aeval v z _ _ hP
  intro i
  simpa only [Function.comp_apply, hf] using weightedSupportLE_X (R := ℝ) z (f i)

omit [Fintype (PolynomialShearIndex w)] in
theorem polynomialSymbolicShearTerm_weighted_degree
    (hc : ∀ a, c a ∈ weightedSupportLE p (polynomialShearDeficit w a))
    (a : PolynomialShearIndex w) :
    polynomialSymbolicShearTerm w c a ∈
      weightedSupportLE (Sum.elim p w) (w a.1) := by
  have hp := weighted_symbolic_rename_degree p
    (Sum.elim p w) Sum.inl (fun _ => rfl) (hc a)
  have hm := weighted_symbolic_rename_degree w (Sum.elim p w)
    Sum.inr (fun _ => rfl) (weightedSupportLE_monomial w a.2.val (1 : ℝ))
  apply weightedSupportLE_mono _ (weightedSupportLE_mul hp hm)
  have ha := a.2.property
  unfold polynomialShearDeficit
  omega

theorem polynomialSymbolicShearDerivation_weighted_degree
    (hc : ∀ a, c a ∈ weightedSupportLE p (polynomialShearDeficit w a))
    (i : σ ⊕ Fin d) :
    (polynomialSymbolicShearDerivation w c).val (X i) ∈
      weightedSupportLE (Sum.elim p w) (Sum.elim p w i) := by
  classical
  cases i with
  | inl i => rw [polynomialSymbolicShearDerivation_X_parameter]; exact Submodule.zero_mem _
  | inr i =>
    rw [polynomialSymbolicShearDerivation_X_slot]
    apply Submodule.sum_mem
    intro a ha
    split_ifs with hi
    · simpa only [hi, Sum.elim_inr] using polynomialSymbolicShearTerm_weighted_degree p w c hc a
    · exact Submodule.zero_mem _

theorem polynomialSymbolicShearExp_weighted_degree
    (hc : ∀ a, c a ∈ weightedSupportLE p (polynomialShearDeficit w a))
    {P : MvPolynomial (σ ⊕ Fin d) ℝ} {n : ℕ}
    (hP : P ∈ weightedSupportLE (Sum.elim p w) n) :
    polynomialShearExp (polynomialSymbolicShearDerivation w c) P ∈
      weightedSupportLE (Sum.elim p w) n :=
  polynomialShearExp_weightedSupportLE _ (polynomialSymbolicShearDerivation_weighted_degree p w c hc) hP

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedPolynomialEndomorphisms
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def weightedPolynomialEndDrop (w : σ → ℕ) (s k : ℕ) :
    Submodule R (Module.End R (weightedSupportLE (R := R) w s)) where
  carrier := {F | ∀ n r (P : weightedSupportLE (R := R) w s),
    (P : MvPolynomial σ R) ∈ weightedSupportDrop w n r →
      (F P : MvPolynomial σ R) ∈ weightedSupportDrop w n (r + k)}
  zero_mem' := fun n r _P _h => (weightedSupportDrop w n (r + k)).zero_mem
  add_mem' := fun hF hG n r P h => (weightedSupportDrop w n (r + k)).add_mem
    (hF n r P h) (hG n r P h)
  smul_mem' := fun c _F hF n r P h => (weightedSupportDrop w n (r + k)).smul_mem c
    (hF n r P h)

theorem weightedPolynomialEndDrop_antitone (w : σ → ℕ) (s : ℕ) :
    Antitone (weightedPolynomialEndDrop (R := R) w s) := by
  intro a b hab F hF n r P hP
  exact weightedSupportDrop_antitone (Nat.add_le_add_left hab r) (hF n r P hP)

theorem weightedPolynomialEndDrop_mul (w : σ → ℕ) (s a b : ℕ)
    {F G : Module.End R (weightedSupportLE (R := R) w s)}
    (hF : F ∈ weightedPolynomialEndDrop w s a) (hG : G ∈ weightedPolynomialEndDrop w s b) :
    F * G ∈ weightedPolynomialEndDrop w s (a + b) := by
  intro n r P hP
  have h := hF n (r + b) (G P) (hG n r P hP)
  change (F (G P) : MvPolynomial σ R) ∈ weightedSupportDrop w n (r + (a + b))
  simpa only [Nat.add_assoc, Nat.add_comm b a] using h

theorem weightedPolynomialEndDrop_one (w : σ → ℕ) (s : ℕ) :
    (1 : Module.End R (weightedSupportLE (R := R) w s)) ∈ weightedPolynomialEndDrop w s 0 := by
  intro n r P hP
  change (P : MvPolynomial σ R) ∈ weightedSupportDrop w n (r + 0)
  simpa only [Nat.add_zero] using hP

theorem weightedPolynomialEndDrop_terminal (w : σ → ℕ) (s : ℕ)
    {F : Module.End R (weightedSupportLE (R := R) w s)}
    (hF : F ∈ weightedPolynomialEndDrop w s (s + 1)) : F = 0 := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  have h := hF s 0 P (by simpa only [weightedSupportDrop_zero] using P.property)
  exact weightedSupportDrop_eq_zero (by omega) h

noncomputable def weightedPolynomialEndAlgebra (w : σ → ℕ) (s : ℕ) :
    Subalgebra R (Module.End R (weightedSupportLE (R := R) w s)) :=
  (weightedPolynomialEndDrop w s 0).toSubalgebra (weightedPolynomialEndDrop_one w s)
    (fun _ _ hF hG => weightedPolynomialEndDrop_mul w s 0 0 hF hG)

noncomputable instance weightedPolynomialEndAlgebraRing (w : σ → ℕ) (s : ℕ) :
    Ring (weightedPolynomialEndAlgebra (R := R) w s) :=
  @Subalgebra.toRing R (Module.End R (weightedSupportLE (R := R) w s)) _ _ _
    (weightedPolynomialEndAlgebra w s)

theorem polynomialShearEnd_mem_drop (w : σ → ℕ) (s k : ℕ)
    {D : PolynomialShearLieAlgebra w R} (hD : D ∈ polynomialShearLayer (R := R) w k) :
    polynomialShearEnd D s ∈ weightedPolynomialEndDrop w s k := by
  intro n r P hP
  exact weightedDerivation_apply w D.val k hD hP

noncomputable def weightedPolynomialEndLayer (w : σ → ℕ) (s k : ℕ) :
    Submodule ℚ (weightedPolynomialEndAlgebra (R := ℚ) w s) :=
  (weightedPolynomialEndDrop w s k).comap (weightedPolynomialEndAlgebra w s).val.toLinearMap

noncomputable def weightedPolynomialEndFiltration (w : σ → ℕ) (s : ℕ) :
    NilpotentAlgebraFiltration (weightedPolynomialEndAlgebra (R := ℚ) w s) s where
  layer := weightedPolynomialEndLayer w s
  antitone := by
    intro a b hab F hF
    exact weightedPolynomialEndDrop_antitone w s hab hF
  zero_eq_top := by
    apply top_unique
    intro F hF
    exact F.property
  mul_mem := by
    intro a b F G hF hG
    exact weightedPolynomialEndDrop_mul w s a b hF hG
  terminal := by
    apply bot_unique
    intro F hF
    change F = 0
    exact Subtype.ext (weightedPolynomialEndDrop_terminal w s hF)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearFactorialIntegrality
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

theorem WeightedLoweringAut.difference_pow_degree (e : WeightedLoweringAut w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) (k : ℕ) :
    (polynomialHomDifference e.val.toAlgHom ^ k) P ∈ weightedSupportLE w n := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact weightedSupportLT_le (e.difference_lower ih)

theorem WeightedLoweringAut.difference_pow_lower (e : WeightedLoweringAut w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) (k : ℕ) :
    (polynomialHomDifference e.val.toAlgHom ^ (k + 1)) P ∈ weightedSupportLT w n := by
  rw [pow_succ', Module.End.mul_apply]
  exact e.difference_lower (e.difference_pow_degree hP k)

variable [Algebra ℚ R]

noncomputable def polynomialShearLogOn (e : WeightedLoweringAut w R) (n : ℕ) :
    Module.End R (weightedSupportLE (R := R) w n) :=
  nilpotentLog ((e.degreeAction n).toLinearMap - 1)

theorem polynomialShearLogOn_sum (e : WeightedLoweringAut w R) (n : ℕ)
    (P : weightedSupportLE (R := R) w n) :
    (polynomialShearLogOn e n P : MvPolynomial σ R) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (k + 1) / k) •
        (polynomialHomDifference e.val.toAlgHom ^ k) (P : MvPolynomial σ R) := by
  simp [polynomialShearLogOn,
    nilpotentLog_eq_sum (a := (e.degreeAction n).toLinearMap - 1)
      (e.degreeAction_difference_pow_zero n), e.degreeAction_difference_pow_coe]

theorem polynomialShearLogOn_mono (e : WeightedLoweringAut w R)
    {m n : ℕ} (hmn : m ≤ n) (P : weightedSupportLE (R := R) w m) :
    (polynomialShearLogOn e n ⟨P.val, weightedSupportLE_mono hmn P.property⟩ :
      MvPolynomial σ R) = (polynomialShearLogOn e m P : MvPolynomial σ R) := by
  let inc : weightedSupportLE (R := R) w m →ₗ[R] weightedSupportLE (R := R) w n :=
    Submodule.inclusion (fun _ h => weightedSupportLE_mono hmn h)
  have hc : ((e.degreeAction n).toLinearMap - 1) ∘ₗ inc =
      inc ∘ₗ ((e.degreeAction m).toLinearMap - 1) := by
    apply LinearMap.ext
    intro Q
    rfl
  have h := nilpotentLog_intertwine (e.degreeAction_difference_nilpotent m)
    (e.degreeAction_difference_nilpotent n) hc
  exact congrArg Subtype.val (LinearMap.congr_fun h P)

theorem polynomialShearLogOn_leibniz (e : WeightedLoweringAut w R) (m n : ℕ)
    (P : weightedSupportLE (R := R) w m) (Q : weightedSupportLE (R := R) w n) :
    (polynomialShearLogOn e (m + n) (weightedPolynomialMul w m n P Q) : MvPolynomial σ R) =
      (polynomialShearLogOn e m P : MvPolynomial σ R) * Q.val +
        P.val * (polynomialShearLogOn e n Q : MvPolynomial σ R) := by
  have h := nilpotentLog_bilinear (weightedPolynomialMul (R := R) w m n)
    (e.degreeAction m).toLinearMap (e.degreeAction n).toLinearMap
    (e.degreeAction (m + n)).toLinearMap
    (e.degreeAction_difference_nilpotent m) (e.degreeAction_difference_nilpotent n)
    (e.degreeAction_difference_nilpotent (m + n))
    (fun x y => Subtype.ext (map_mul e.val x.val y.val)) P Q
  exact congrArg Subtype.val h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ}

noncomputable def polynomialShearLogValue (e : WeightedLoweringAut w R)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  polynomialShearLogOn e (P.weightedTotalDegree w)
    ⟨P, (mem_weightedSupportLE_iff w _ P).mpr le_rfl⟩

theorem polynomialShearLogValue_eq_on (e : WeightedLoweringAut w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearLogValue e P = (polynomialShearLogOn e n ⟨P, hP⟩ : MvPolynomial σ R) :=
  (polynomialShearLogOn_mono e ((mem_weightedSupportLE_iff w n P).mp hP)
    ⟨P, (mem_weightedSupportLE_iff w _ P).mpr le_rfl⟩).symm

theorem polynomialShearLogValue_eq_sum (e : WeightedLoweringAut w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearLogValue e P = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (k + 1) / k) • (polynomialHomDifference e.val.toAlgHom ^ k) P := by
  rw [polynomialShearLogValue_eq_on e hP]
  exact polynomialShearLogOn_sum e n ⟨P, hP⟩

theorem polynomialShearLogValue_add (e : WeightedLoweringAut w R)
    (P Q : MvPolynomial σ R) :
    polynomialShearLogValue e (P + Q) = polynomialShearLogValue e P + polynomialShearLogValue e Q := by
  let n := P.weightedTotalDegree w + Q.weightedTotalDegree w
  have hp : P ∈ weightedSupportLE w n :=
    (mem_weightedSupportLE_iff w n P).mpr (Nat.le_add_right _ _)
  have hq : Q ∈ weightedSupportLE w n :=
    (mem_weightedSupportLE_iff w n Q).mpr (Nat.le_add_left _ _)
  rw [polynomialShearLogValue_eq_on e ((weightedSupportLE w n).add_mem hp hq),
    polynomialShearLogValue_eq_on e hp, polynomialShearLogValue_eq_on e hq]
  exact congrArg Subtype.val ((polynomialShearLogOn e n).map_add ⟨P, hp⟩ ⟨Q, hq⟩)

theorem polynomialShearLogValue_smul (e : WeightedLoweringAut w R)
    (c : R) (P : MvPolynomial σ R) :
    polynomialShearLogValue e (c • P) = c • polynomialShearLogValue e P := by
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  rw [polynomialShearLogValue_eq_on e ((weightedSupportLE w _).smul_mem c hp),
    polynomialShearLogValue_eq_on e hp]
  exact congrArg Subtype.val ((polynomialShearLogOn e _).map_smul c ⟨P, hp⟩)

theorem polynomialShearLogValue_mul (e : WeightedLoweringAut w R)
    (P Q : MvPolynomial σ R) :
    polynomialShearLogValue e (P * Q) =
      polynomialShearLogValue e P * Q + P * polynomialShearLogValue e Q := by
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  have hq : Q ∈ weightedSupportLE w (Q.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ Q).mpr le_rfl
  rw [polynomialShearLogValue_eq_on e (weightedSupportLE_mul hp hq),
    polynomialShearLogValue_eq_on e hp, polynomialShearLogValue_eq_on e hq]
  exact polynomialShearLogOn_leibniz e _ _ ⟨P, hp⟩ ⟨Q, hq⟩

theorem polynomialShearLogValue_C (e : WeightedLoweringAut w R) (c : R) :
    polynomialShearLogValue e (C c) = 0 := by
  rw [polynomialShearLogValue_eq_sum e (weightedSupportLE_C w 0 c)]
  simp

noncomputable def polynomialShearLogDerivation (e : WeightedLoweringAut w R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun := polynomialShearLogValue e
  map_add' := polynomialShearLogValue_add e
  map_smul' := polynomialShearLogValue_smul e
  map_one_eq_zero' := by simpa using polynomialShearLogValue_C e 1
  leibniz' P Q := by
    change polynomialShearLogValue e (P * Q) =
      P • polynomialShearLogValue e Q + Q • polynomialShearLogValue e P
    rw [polynomialShearLogValue_mul]
    simp only [smul_eq_mul]
    ring

theorem polynomialShearLogValue_lower (e : WeightedLoweringAut w R)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialShearLogValue e P ∈ weightedSupportLT w n := by
  rw [polynomialShearLogValue_eq_sum e hP, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero]
  apply (weightedSupportLT w n).sum_mem
  intro k hk
  exact (weightedSupportLT (R := R) w n).restrictScalars ℚ |>.smul_mem _
    (e.difference_pow_lower hP k)

noncomputable def polynomialShearLog (e : WeightedLoweringAut w R) :
    PolynomialShearLieAlgebra w R :=
  ⟨polynomialShearLogDerivation e, fun i => by
    change polynomialShearLogValue e (X i) ∈ weightedSupportDrop w (w i) 1
    rw [weightedSupportDrop_one]
    exact polynomialShearLogValue_lower e (weightedSupportLE_X w i)⟩

theorem polynomialShearLog_apply (e : WeightedLoweringAut w R) (P : MvPolynomial σ R) :
    (polynomialShearLog e).val P = polynomialShearLogValue e P := rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ}

theorem polynomialShearLog_end (e : WeightedLoweringAut w R) (n : ℕ) :
    polynomialShearEnd (polynomialShearLog e) n = polynomialShearLogOn e n := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact polynomialShearLogValue_eq_on e P.property

theorem polynomialShearExp_degreeAction (D : PolynomialShearLieAlgebra w R) (n : ℕ) :
    ((polynomialShearExpAut D).degreeAction n).toLinearMap = polynomialShearExpOn D n := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact polynomialShearExp_eq_on D P.property

theorem polynomialShearExp_log (e : WeightedLoweringAut w R) :
    polynomialShearExpAut (polynomialShearLog e) = e := by
  apply Subtype.ext
  apply DFunLike.ext
  intro P
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  rw [polynomialShearExpAut_apply, polynomialShearExp_eq_on _ hp]
  unfold polynomialShearExpOn
  rw [polynomialShearLog_end, polynomialShearLogOn,
    exp_nilpotentLog (e.degreeAction_difference_nilpotent _)]
  simp [WeightedLoweringAut.degreeAction_apply_coe]

theorem polynomialShearLog_exp (D : PolynomialShearLieAlgebra w R) :
    polynomialShearLog (polynomialShearExpAut D) = D := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  change polynomialShearLogValue (polynomialShearExpAut D) (X i) = D.val (X i)
  rw [polynomialShearLogValue_eq_on _ (weightedSupportLE_X w i)]
  unfold polynomialShearLogOn
  rw [polynomialShearExp_degreeAction, polynomialShearExpOn,
    nilpotentLog_exp_sub_one (polynomialShearEnd_isNilpotent D (w i))]
  rfl

noncomputable def polynomialShearExpLogEquiv (w : σ → ℕ) :
    PolynomialShearLieAlgebra w R ≃ WeightedLoweringAut w R where
  toFun := polynomialShearExpAut
  invFun := polynomialShearLog
  left_inv := polynomialShearLog_exp
  right_inv := polynomialShearExp_log

theorem polynomialShearExpAut_injective :
    Function.Injective (polynomialShearExpAut (w := w) (R := R)) :=
  (polynomialShearExpLogEquiv w).injective

theorem polynomialShearExpAut_surjective :
    Function.Surjective (polynomialShearExpAut (w := w) (R := R)) :=
  (polynomialShearExpLogEquiv w).surjective

theorem polynomialShearLog_injective :
    Function.Injective (polynomialShearLog (w := w) (R := R)) :=
  (polynomialShearExpLogEquiv w).symm.injective

theorem polynomialShearLog_surjective :
    Function.Surjective (polynomialShearLog (w := w) (R := R)) :=
  (polynomialShearExpLogEquiv w).symm.surjective

end Erdos3

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def symbolicLogSlot (A : PolynomialSlots σ d w) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin d) ℝ :=
  ∑ k ∈ Finset.range (w i + 1), ((-1 : ℚ) ^ (k + 1) / k) •
    (polynomialHomDifference A.symbolicShearHom ^ k) (X (Sum.inr i))

theorem symbolicLogSlot_degree (A : PolynomialSlots σ d w) (i : Fin d) :
    A.symbolicLogSlot i ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) (w i) := by
  apply (weightedSupportLE _ _).sum_mem
  intro k hk
  exact (weightedSupportLE (Sum.elim (fun _ : σ => 1) w) (w i)).restrictScalars ℚ |>.smul_mem _
    (A.symbolicShearDifference_pow_degree k (weightedSupportLE_X _ (Sum.inr i)))

theorem symbolicLogSlot_specialization (A : PolynomialSlots σ d w) (t : σ → ℝ) (i : Fin d) :
    patchParameterSpecialization t (A.symbolicLogSlot i) =
      (polynomialShearLog (A.loweringAt t)).val (X i) := by
  change patchParameterSpecialization t (A.symbolicLogSlot i) = polynomialShearLogValue (A.loweringAt t) (X i)
  rw [polynomialShearLogValue_eq_sum (A.loweringAt t) (weightedSupportLE_X w i)]
  unfold symbolicLogSlot
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_rat_smul, symbolicShearDifference_pow_specialization, patchParameterSpecialization_X_slot]

end Erdos3.PolynomialSlots

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} {w : σ → ℕ}

theorem polynomialShear_scaled_pow (D : PolynomialShearLieAlgebra w ℚ)
    (c : ℚ) (k : ℕ) (P : MvPolynomial σ ℚ) :
    ((c • D).val.toLinearMap ^ k) P = c ^ k • (D.val.toLinearMap ^ k) P := by
  change ((c • D.val.toLinearMap) ^ k) P = _
  rw [smul_pow, LinearMap.smul_apply]

theorem polynomialShear_factorial_exp_integral (s : ℕ) (hw : ∀ i, w i ≤ s)
    (D : PolynomialShearLieAlgebra w ℚ)
    (hD : ∀ i, D.val (X i) ∈ integerCoefficientPolynomials σ) :
    polynomialShearExpAut ((s.factorial : ℚ) • D) ∈ integerWeightedLoweringSubgroup w := by
  intro i
  rw [polynomialShearExpAut_apply, polynomialShearExp_eq_sum _
    (weightedSupportLE_mono (hw i) (weightedSupportLE_X w i))]
  apply (integerCoefficientPolynomials σ).sum_mem
  intro k hk
  rw [polynomialShear_scaled_pow, smul_smul]
  exact integerCoefficientPolynomials_rat_smul
    (factorial_exp_scalar_integer s k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (integerPolynomialDerivation_pow D.val hD (integerCoefficientPolynomials_X i) k)

theorem polynomialShear_factorial_log_integral (s : ℕ) (hw : ∀ i, w i ≤ s)
    (e : WeightedLoweringAut w ℚ) (he : e ∈ integerWeightedLoweringSubgroup w) (i : σ) :
    (s.factorial : ℚ) • (polynomialShearLog e).val (X i) ∈ integerCoefficientPolynomials σ := by
  rw [polynomialShearLog_apply, polynomialShearLogValue_eq_sum _
    (weightedSupportLE_mono (hw i) (weightedSupportLE_X w i)), Finset.smul_sum]
  apply (integerCoefficientPolynomials σ).sum_mem
  intro k hk
  rw [smul_smul]
  exact integerCoefficientPolynomials_rat_smul
    (factorial_log_scalar_integer s k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (integerWeightedLowering_difference_pow e he (integerCoefficientPolynomials_X i) k)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PolynomialShearBCH
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ : Type*}

noncomputable def polynomialShearAssociativeAction (w : σ → ℕ) (s : ℕ) :
    PolynomialShearLieAlgebra w ℚ →ₗ⁅ℚ⁆ weightedPolynomialEndAlgebra (R := ℚ) w s where
  toLinearMap :=
    { toFun := fun D => ⟨polynomialShearEnd D s,
        weightedPolynomialEndDrop_antitone w s (Nat.zero_le 1)
          (polynomialShearEnd_mem_drop w s 1 D.property)⟩
      map_add' := by
        intro D E
        apply Subtype.ext
        exact (polynomialShearAction w s).map_add D E
      map_smul' := by
        intro c D
        apply Subtype.ext
        exact (polynomialShearAction w s).map_smul c D }
  map_lie' := by
    intro D E
    apply Subtype.ext
    exact (polynomialShearAction w s).map_lie D E

theorem polynomialShearAssociativeAction_positive (w : σ → ℕ) (s : ℕ)
    (D : PolynomialShearLieAlgebra w ℚ) :
    polynomialShearAssociativeAction w s D ∈ (weightedPolynomialEndFiltration w s).layer 1 :=
  polynomialShearEnd_mem_drop w s 1 D.property

theorem polynomialShearExpOn_lieBCH (w : σ → ℕ) (s : ℕ)
    (D E : PolynomialShearLieAlgebra w ℚ) :
    polynomialShearExpOn (lieBCH s D E) s = polynomialShearExpOn D s * polynomialShearExpOn E s := by
  let F := weightedPolynomialEndFiltration w s
  let φ := polynomialShearAssociativeAction w s
  have hp (A : PolynomialShearLieAlgebra w ℚ) : φ A ∈ F.layer 1 :=
    polynomialShearAssociativeAction_positive w s A
  have hnil (A : PolynomialShearLieAlgebra w ℚ) : IsNilpotent (φ A) :=
    F.isNilpotent_of_mem le_rfl (hp A)
  have he : IsNilpotent.exp (φ (lieBCH s D E)) = IsNilpotent.exp (φ D) * IsNilpotent.exp (φ E) := by
    rw [map_lieBCH, F.lieBCH_eq (hp D) (hp E)]
    exact exp_nilpotentBCH (F.layerAlgebra 1) F.positive_nilpotent (hp D) (hp E)
  have hv := congrArg (weightedPolynomialEndAlgebra (R := ℚ) w s).val he
  rw [map_mul, IsNilpotent.map_exp (hnil (lieBCH s D E)),
    IsNilpotent.map_exp (hnil D), IsNilpotent.map_exp (hnil E)] at hv
  exact hv

theorem polynomialShearExpAut_lieBCH (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)
    (D E : PolynomialShearLieAlgebra w ℚ) :
    polynomialShearExpAut (lieBCH s D E) = polynomialShearExpAut D * polynomialShearExpAut E := by
  apply WeightedLoweringAut.degreeActionHom_injective s hw
  apply LinearEquiv.toLinearMap_injective
  change ((polynomialShearExpAut (lieBCH s D E)).degreeAction s).toLinearMap =
    ((polynomialShearExpAut D).degreeAction s).toLinearMap *
      ((polynomialShearExpAut E).degreeAction s).toLinearMap
  rw [polynomialShearExp_degreeAction, polynomialShearExp_degreeAction,
    polynomialShearExp_degreeAction]
  exact polynomialShearExpOn_lieBCH w s D E

noncomputable def polynomialShearBCHEquiv (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearFiltration w s hw).Group ≃* WeightedLoweringAut w ℚ where
  toFun A := polynomialShearExpAut A.coord
  invFun e := ⟨polynomialShearLog e⟩
  left_inv A := NilpotentLieBCHGroup.ext (polynomialShearLog_exp A.coord)
  right_inv := polynomialShearExp_log
  map_mul' A B := polynomialShearExpAut_lieBCH w s hw A.coord B.coord

theorem weightedLoweringAut_isNilpotent (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Group.IsNilpotent (WeightedLoweringAut w ℚ) := by
  let := (polynomialShearFiltration w s hw).isNilpotentGroup
  exact Group.nilpotent_of_mulEquiv (polynomialShearBCHEquiv w s hw)

theorem weightedLoweringAut_nilpotencyClass_le (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Group.nilpotencyClass (WeightedLoweringAut w ℚ) ≤ s := by
  let := (polynomialShearFiltration w s hw).isNilpotentGroup
  exact (Group.nilpotencyClass_le_of_surjective (polynomialShearBCHEquiv w s hw).toMonoidHom
    (polynomialShearBCHEquiv w s hw).surjective).trans
      (polynomialShear_group_nilpotencyClass_le w s hw)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisCoordinateBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]

theorem basisCoordinateMap_apply_eq_sum (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ[ℝ] M) (v : ι → ℝ) (k : κ) :
    basisCoordinateMap e f φ v k = ∑ i, f.repr (φ (e i)) k * v i := by
  rw [basisCoordinateMap_apply, Basis.equivFun_symm_apply]
  change f.repr (φ (∑ i, v i • e i)) k = _
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem basisCoordinateMap_L2_bound (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ[ℝ] M) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (basisCoordinateMap e f φ v) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have heq : basisCoordinateMap e f φ v = fun k => ∑ i, f.repr (φ (e i)) k * v i :=
    funext (basisCoordinateMap_apply_eq_sum e f φ v)
  rw [heq]
  exact coordinateL2Norm_matrix_entry_bound (fun k i => f.repr (φ (e i)) k) B hB hφ v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearRationalFiltration
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] (w : σ → ℕ)

noncomputable instance (priority := 100) polynomialShearRatLieAlgebra :
    LieAlgebra ℚ (PolynomialShearLieAlgebra w R) where
  lie_smul c D E := by
    rw [← IsScalarTower.algebraMap_smul R c E, lie_smul, IsScalarTower.algebraMap_smul]

noncomputable def polynomialShearRatFiltration (s : ℕ) (hw : ∀ i, w i ≤ s) :
    NilpotentLieFiltration (PolynomialShearLieAlgebra w R) s where
  layer i := (polynomialShearLayer (R := R) w i).restrictScalars ℚ
  antitone := polynomialShearLayer_antitone w
  one_eq_top := by rw [polynomialShearLayer_one]; rfl
  lie_mem := polynomialShearLayer_bracket w _ _
  terminal := by rw [polynomialShearLayer_terminal w s hw]; rfl

noncomputable def weightedPolynomialEndRatLayer (s k : ℕ) :
    Submodule ℚ (weightedPolynomialEndAlgebra (R := R) w s) :=
  ((weightedPolynomialEndDrop w s k).comap
    (weightedPolynomialEndAlgebra (R := R) w s).val.toLinearMap).restrictScalars ℚ

noncomputable def weightedPolynomialEndRatFiltration (s : ℕ) :
    NilpotentAlgebraFiltration (weightedPolynomialEndAlgebra (R := R) w s) s where
  layer := weightedPolynomialEndRatLayer w s
  antitone := by
    intro a b hab F hF
    exact weightedPolynomialEndDrop_antitone w s hab hF
  zero_eq_top := by
    apply top_unique
    intro F hF
    exact F.property
  mul_mem := by
    intro a b F G hF hG
    exact weightedPolynomialEndDrop_mul w s a b hF hG
  terminal := by
    apply bot_unique
    intro F hF
    change F = 0
    exact Subtype.ext (weightedPolynomialEndDrop_terminal w s hF)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHLatticeImageGap
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped ContDiff

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

theorem rightVelocity_mapReal (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)
    (g : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity f (mapReal (hM := hM) φ g)).comp (basisCoordinateMap e f φ.toLinearMap) =
      (basisCoordinateMap e f φ.toLinearMap).comp (rightVelocity e g) := by
  let A := basisCoordinateMap e f φ.toLinearMap
  have hc : rightTranslate f (mapReal (hM := hM) φ g⁻¹) ∘ A = A ∘ rightTranslate e g⁻¹ := by
    funext x
    exact (basisCoordinateMap_rightTranslate e f φ g⁻¹ x).symm
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  have ho := (contDiff_rightTranslate f (mapReal (hM := hM) φ g⁻¹) 1).differentiable (by decide)
  have hd := congrArg (fun F : (ι → ℝ) → (κ → ℝ) => fderiv ℝ F (basisHomeomorph e g)) hc
  rw [fderiv_comp _ ho.differentiableAt A.differentiableAt,
    fderiv_comp _ A.differentiableAt hi.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at hd
  dsimp only [A] at hd
  rw [← mapReal_basisHomeomorph e f φ, map_inv] at hd
  exact hd

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

section Norm

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem norm_tangent_eq_coordinateL2Norm (e : Basis ι ℝ L) (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g, ‖v‖ = coordinateL2Norm (rightVelocity e g v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  rw [norm_eq_sqrt_real_inner]
  change Real.sqrt (rightInnerForm e g v v) = _
  simpa only [coordinateL2Norm, pow_two] using
    congrArg Real.sqrt (rightInnerForm_apply e g v v)

end Norm

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem norm_mfderiv_mapReal_le {C : ℝ}
    (hA : ∀ w, coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap w) ≤ C * coordinateL2Norm w)
    (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    letI := rightRiemannianBundle (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hM) f
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v‖ ≤ C * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  intro v
  have hv := mfderiv_mapReal_coordinates (hM := hM) e f φ g v
  have hc := congrArg (fun T : (ι → ℝ) →L[ℝ] (κ → ℝ) => T v)
    (rightVelocity_mapReal (hM := hM) e f φ g)
  have hvel := (congrArg (fun w : κ → ℝ => rightVelocity f (mapReal (hM := hM) φ g) w) hv).trans hc
  calc
    ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v‖ =
        coordinateL2Norm (rightVelocity f (mapReal (hM := hM) φ g)
          (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v)) :=
      norm_tangent_eq_coordinateL2Norm f _ _
    _ = coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap (rightVelocity e g v)) :=
      congrArg coordinateL2Norm hvel
    _ ≤ C * coordinateL2Norm (rightVelocity e g v) := hA _
    _ = C * ‖v‖ := congrArg (C * ·) (norm_tangent_eq_coordinateL2Norm e g v).symm

theorem lipschitz_mapReal_of_coordinate_bound {C : ℝ≥0} (hC : 0 < C)
    (hA : ∀ w, coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap w) ≤ C * coordinateL2Norm w) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith C (mapReal (hnil := hnil) (hM := hM) φ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  apply riemannianEDist_le_mul_of_mfderiv_bound hC (contMDiff_mapReal e f φ 1)
  intro g v
  have h := ENNReal.ofReal_le_ofReal (norm_mfderiv_mapReal_le (hM := hM) e f φ hA g v)
  simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ofReal_norm,
    ENNReal.ofReal_coe_nnreal] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s t : ℕ} (e : Basis ι ℝ L)
  (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥)

theorem lipschitz_changeStep :
    letI := rightMetricSpace (hnil := hs) e
    letI := rightMetricSpace (hnil := ht) e
    LipschitzWith 1 (changeStep hs ht) := by
  apply lipschitz_mapReal_of_coordinate_bound (hnil := hs) (hM := ht)
    e e (LieHom.id : L →ₗ⁅ℝ⁆ L) (by norm_num : (0 : ℝ≥0) < 1)
  intro w
  change coordinateL2Norm (e.equivFun (e.equivFun.symm w)) ≤ 1 * coordinateL2Norm w
  rw [LinearEquiv.apply_symm_apply, one_mul]

theorem isometry_changeStep :
    letI := rightMetricSpace (hnil := hs) e
    letI := rightMetricSpace (hnil := ht) e
    Isometry (changeStep hs ht) := by
  let := rightMetricSpace (hnil := hs) e
  let := rightMetricSpace (hnil := ht) e
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul] using (lipschitz_changeStep e hs ht).dist_le_mul x y
  · have h := (lipschitz_changeStep e ht hs).dist_le_mul (changeStep hs ht x) (changeStep hs ht y)
    rw [show changeStep ht hs (changeStep hs ht x) = x from rfl,
      show changeStep ht hs (changeStep hs ht y) = y from rfl] at h
    simpa only [NNReal.coe_one, one_mul] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem rightTranslate_fderiv_zero_rightVelocity (e : Basis ι ℝ L)
    (g : NilpotentLieBCHGroup L s hnil) :
    (fderiv ℝ (rightTranslate e g) 0).comp (rightVelocity e g) =
      ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have h := rightTranslate_fderiv_leftInverse e g⁻¹ (basisHomeomorph e g)
  rw [rightTranslate_coordinates, mul_inv_cancel] at h
  simpa only [inv_inv, rightTranslate_coordinates, mul_inv_cancel, basisHomeomorph_apply,
    coord_one, map_zero, rightVelocity] using h

theorem coordinate_norm_le_rightVelocity (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) (v : ι → ℝ) :
    ‖v‖ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * coordinateL2Norm (rightVelocity e g v) := by
  have h := congrArg (fun A : (ι → ℝ) →L[ℝ] (ι → ℝ) => A v)
    (rightTranslate_fderiv_zero_rightVelocity e g)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  calc
    ‖v‖ = ‖fderiv ℝ (rightTranslate e g) 0 (rightVelocity e g v)‖ := congrArg norm h.symm
    _ ≤ ‖fderiv ℝ (rightTranslate e g) 0‖ * ‖rightVelocity e g v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * coordinateL2Norm (rightVelocity e g v) :=
      mul_le_mul (norm_fderiv_rightTranslate_zero_le e c hstructure hc g B hB hg)
        (norm_le_coordinateL2Norm _) (norm_nonneg _) (bchBoxCoordinateBound_nonneg _ _ _ (by linarith))

omit [IsScalarTower ℚ ℝ L] in
theorem mfderiv_basisHomeomorph_coordinates (e : Basis ι ℝ L)
    (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v = v := by
  let := basisChartedSpace (hnil := hnil) e
  have hm := (contMDiff_basisHomeomorph (hnil := hnil) e 1).mdifferentiableAt (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) g (basisHomeomorph e) = id := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_symm_apply,
      extChartAt_model_space_eq_id, Homeomorph.apply_symm_apply, id_eq]
    rfl
  rw [hm.mfderiv_abuse, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id]
  rfl

theorem norm_mfderiv_basisHomeomorph_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖tangentModelVector (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v)‖ ≤
        bchBoxCoordinateBound s (Fintype.card ι) H B * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  have hcoords : tangentModelVector
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v) = tangentModelVector v :=
    mfderiv_basisHomeomorph_coordinates e g v
  apply (congrArg norm hcoords).le.trans
  exact (coordinate_norm_le_rightVelocity e c hstructure hc g B hB hg v).trans_eq
    (congrArg (bchBoxCoordinateBound s (Fintype.card ι) H B * ·)
      (norm_tangent_eq_coordinateL2Norm e g v).symm)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def coordinateLine (e : Basis ι ℝ L) (v : ι → ℝ) (t : ℝ) :
    NilpotentLieBCHGroup L s hnil := (basisHomeomorph e).symm (t • v)

variable (e : Basis ι ℝ L) (v : ι → ℝ)

@[simp] theorem coordinateLine_zero : coordinateLine (hnil := hnil) e v 0 = 1 := by
  apply ext
  change e.equivFun.symm ((0 : ℝ) • v) = 0
  simp only [zero_smul, map_zero]

@[simp] theorem coordinateLine_one :
    coordinateLine (hnil := hnil) e v 1 = (basisHomeomorph e).symm v := by
  simp only [coordinateLine, one_smul]

theorem contMDiff_coordinateLine (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) n (coordinateLine (hnil := hnil) e v) := by
  let := basisChartedSpace (hnil := hnil) e
  exact (contMDiff_basisHomeomorph_symm e n).comp (contMDiff_id.smul contMDiff_const)

theorem rightTranslate_coordinateLine_inv (t u : ℝ) :
    rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ (u • v) = (u - t) • v := by
  change e.equivFun (lieBCH s (e.equivFun.symm (u • v)) (-e.equivFun.symm (t • v))) = _
  rw [map_smul, map_smul, lieBCH_eq_add_of_lie_eq_zero hnil (by simp [smul_lie, lie_smul])]
  simp only [map_add, map_neg, map_smul, LinearEquiv.apply_symm_apply, sub_eq_add_neg, add_smul, neg_smul]

variable [IsScalarTower ℚ ℝ L]

theorem rightVelocity_coordinateLine (t : ℝ) :
    rightVelocity e (coordinateLine (hnil := hnil) e v t) v = v := by
  have hl : HasDerivAt (fun u : ℝ => u • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hr := ((contDiff_rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ 1).differentiable
    one_ne_zero).differentiableAt (x := t • v) |>.hasFDerivAt
  have hcomp := hr.comp_hasDerivAt t hl
  have heq : rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ ∘ (fun u : ℝ => u • v) =
      fun u : ℝ => (u - t) • v := funext (rightTranslate_coordinateLine_inv e v t)
  rw [heq] at hcomp
  have hd : HasDerivAt (fun u : ℝ => (u - t) • v) v t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const v
  simpa only [rightVelocity, coordinateLine, Homeomorph.apply_symm_apply] using hcomp.unique hd

omit [IsScalarTower ℚ ℝ L] in
theorem mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1 = v := by
  let := basisChartedSpace (hnil := hnil) e
  have hm := (contMDiff_coordinateLine (hnil := hnil) e v 1).mdifferentiableAt (x := t) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) t (coordinateLine (hnil := hnil) e v) =
      fun u : ℝ => u • v := by
    funext u
    simp [writtenInExtChartAt, coordinateLine]
  rw [hm.mfderiv_abuse, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change deriv (fun u : ℝ => u • v) t = v
  exact (show HasDerivAt (fun u : ℝ => u • v) v t by
    simpa using (hasDerivAt_id t).smul_const v).deriv

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M)
  (φ : NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM)
  (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (hA : homCoordinates e f φ = A)

include hA

theorem linear_hom_basisHomeomorph (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph f (φ g) = A (basisHomeomorph e g) := by
  rw [← homCoordinates_apply e f φ, hA]

theorem contMDiff_linear_hom (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) n φ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph f).isOpenEmbedding
  have hc := A.contDiff.contMDiff.comp (contMDiff_basisHomeomorph (hnil := hnil) e n)
  convert hc using 1; try rfl
  funext g
  exact linear_hom_basisHomeomorph e f φ A hA g

theorem mfderiv_linear_hom_coordinates (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v = A v := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  have hm := (contMDiff_linear_hom e f φ A hA 1).mdifferentiableAt (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) g φ = A := by
    funext x
    simpa only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_apply,
      basis_extChartAt_symm_apply, homCoordinates] using congrFun hA x
  rw [hm.mfderiv_abuse, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, ContinuousLinearMap.fderiv]
  rfl

variable [IsScalarTower ℚ ℝ L] [IsScalarTower ℚ ℝ M]

theorem rightVelocity_linear_hom (g : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity f (φ g)).comp A = A.comp (rightVelocity e g) := by
  have hc : rightTranslate f (φ g⁻¹) ∘ A = A ∘ rightTranslate e g⁻¹ := by
    funext v
    have h := homCoordinates_rightTranslate e f φ g⁻¹ v
    rw [hA] at h
    exact h.symm
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  have ho := (contDiff_rightTranslate f (φ g⁻¹) 1).differentiable (by decide)
  have hd := congrArg (fun F : (ι → ℝ) → (κ → ℝ) => fderiv ℝ F (basisHomeomorph e g)) hc
  rw [fderiv_comp _ ho.differentiableAt A.differentiableAt,
    fderiv_comp _ A.differentiableAt hi.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at hd
  rw [← linear_hom_basisHomeomorph e f φ A hA, map_inv] at hd
  exact hd

theorem norm_mfderiv_linear_hom_le {C : ℝ}
    (hbound : ∀ w, coordinateL2Norm (A w) ≤ C * coordinateL2Norm w)
    (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    letI := rightRiemannianBundle (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hM) f
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v‖ ≤ C * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  intro v
  have hv := mfderiv_linear_hom_coordinates e f φ A hA g v
  have hc := congrArg (fun T : (ι → ℝ) →L[ℝ] (κ → ℝ) => T v)
    (rightVelocity_linear_hom e f φ A hA g)
  have hvel := (congrArg (fun w : κ → ℝ => rightVelocity f (φ g) w) hv).trans hc
  calc
    _ = coordinateL2Norm (rightVelocity f (φ g)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v)) := norm_tangent_eq_coordinateL2Norm f _ _
    _ = coordinateL2Norm (A (rightVelocity e g v)) := congrArg coordinateL2Norm hvel
    _ ≤ C * coordinateL2Norm (rightVelocity e g v) := hbound _
    _ = C * ‖v‖ := congrArg (C * ·) (norm_tangent_eq_coordinateL2Norm e g v).symm

theorem lipschitz_linear_hom {C : ℝ≥0} (hC : 0 < C)
    (hbound : ∀ w, coordinateL2Norm (A w) ≤ C * coordinateL2Norm w) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith C φ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  apply riemannianEDist_le_mul_of_mfderiv_bound hC (contMDiff_linear_hom e f φ A hA 1)
  intro g v
  have h := ENNReal.ofReal_le_ofReal (norm_mfderiv_linear_hom_le e f φ A hA hbound g v)
  simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ofReal_norm,
    ENNReal.ofReal_coe_nnreal] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchLogMetricConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨bchBoxCoordinateBound s d H B + 1,
    add_nonneg (bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg) zero_le_one⟩

theorem bchLogMetricConstant_pos (s d H : ℕ) (B : ℝ≥0) : 0 < bchLogMetricConstant s d H B := by
  change 0 < bchBoxCoordinateBound s d H B + 1
  have := bchBoxCoordinateBound_nonneg s d H B.coe_nonneg
  linarith

namespace NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem edist_coordinates_le_of_near_one (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H B
    (C : ℝ≥0∞) * edist 1 g < B →
      edist (basisHomeomorph (hnil := hnil) e 1) (basisHomeomorph e g) ≤ C * edist 1 g := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H B
  dsimp only
  intro hnear
  apply coordinate_edist_le_of_riemannianEDist_lt (bchLogMetricConstant_pos s (Fintype.card ι) H B)
    (contMDiff_basisHomeomorph e 1) 1 g ?_ hnear
  intro z hz v
  have hznorm : ‖basisHomeomorph e z‖ ≤ B := by
    simpa only [Metric.mem_closedBall, basisHomeomorph_apply, coord_one, map_zero,
      dist_zero_right] using hz
  have hzbox (i) : |e.repr z.coord i| ≤ B := by
    have hi := (norm_le_pi_norm (basisHomeomorph e z) i).trans hznorm
    simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs] using hi
  have hv := norm_mfderiv_basisHomeomorph_le e c hstructure hc z B hB hzbox v
  have hAC : bchBoxCoordinateBound s (Fintype.card ι) H B ≤ (C : ℝ) := by
    change bchBoxCoordinateBound s (Fintype.card ι) H B ≤ bchBoxCoordinateBound s (Fintype.card ι) H B + 1
    linarith
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg v))
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal hv'

theorem norm_coordinates_le_of_near_one (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H B
    (C : ℝ) * dist 1 g < B → ‖basisHomeomorph e g‖ ≤ C * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H B
  dsimp only
  intro hnear
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB
  have hnearE : (C : ℝ≥0∞) * edist 1 g < B := by
    have h : ENNReal.ofReal ((C : ℝ) * dist 1 g) < ENNReal.ofReal (B : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hBpos).mpr hnear
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
    simpa only [edist_dist] using h
  have h := edist_coordinates_le_of_near_one e c hstructure hc B hB g hnearE
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top 1 g)) h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    basisHomeomorph_apply, coord_one, map_zero, dist_zero_left,
    ENNReal.toReal_ofReal (norm_nonneg _)] using hr

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchInverseBoxConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  (⟨bchBoxCoordinateBound s d H B, bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg⟩ + 2 * B) *
    bchLogMetricConstant s d H 1

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dist_coordinates_le_bchInverseBoxConstant
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g h : NilpotentLieBCHGroup L s hnil)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) (hh : ∀ i, |e.repr h.coord i| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    dist (basisHomeomorph e g) (basisHomeomorph e h) ≤
      bchInverseBoxConstant s (Fintype.card ι) H B * dist g h := by
  let := rightMetricSpace (hnil := hnil) e
  let A := bchBoxCoordinateBound s (Fintype.card ι) H B
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  have hA : 0 ≤ A := bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg
  change dist (basisHomeomorph e g) (basisHomeomorph e h) ≤
    (A + 2 * (B : ℝ)) * (C : ℝ) * dist g h
  by_cases hnear : (C : ℝ) * dist g h < 1
  · let z := h * g⁻¹
    have hdist : dist 1 z = dist g h := by
      simpa only [mul_inv_cancel] using (rightMetricSpace_isometry_mul_right e g⁻¹).dist_eq g h
    have hz : ‖basisHomeomorph e z‖ ≤ (C : ℝ) * dist g h := by
      have hn : (C : ℝ) * dist 1 z < (1 : ℝ≥0) := by simpa only [hdist, NNReal.coe_one] using hnear
      simpa only [hdist] using norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl z hn
    have hzbox : ∀ i, |basisHomeomorph e z i| ≤ B := by
      intro i
      have hi : |basisHomeomorph e z i| ≤ ‖basisHomeomorph e z‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph e z) i
      exact ((hi.trans hz).trans hnear.le).trans hB
    have hzero : basisHomeomorph (hnil := hnil) e 1 = 0 := by
      simp only [basisHomeomorph_apply, coord_one, map_zero]
    have hRzero : rightTranslate e g 0 = basisHomeomorph e g := by
      rw [← hzero, rightTranslate_coordinates, one_mul]
    have hzg : z * g = h := by simp only [z, inv_mul_cancel_right]
    have hLip := (lipschitzOn_rightTranslate_box e c hstructure hc g B hB hg).dist_le_mul
      (basisHomeomorph e z) hzbox 0
      (show ∀ i, |(0 : ι → ℝ) i| ≤ (B : ℝ) by simpa only [Pi.zero_apply, abs_zero] using fun _ : ι => B.coe_nonneg)
    have hfirst : dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ A * ‖basisHomeomorph e z‖ := by
      rw [rightTranslate_coordinates, hzg, hRzero, dist_zero_right] at hLip
      simpa only [NNReal.toReal, dist_comm, A] using hLip
    calc
      _ ≤ A * ‖basisHomeomorph e z‖ := hfirst
      _ ≤ A * ((C : ℝ) * dist g h) := mul_le_mul_of_nonneg_left hz hA
      _ ≤ (A + 2 * (B : ℝ)) * ((C : ℝ) * dist g h) :=
        mul_le_mul_of_nonneg_right (by linarith [B.coe_nonneg]) (by positivity)
      _ = _ := by ring
  · have hdist : dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ 2 * (B : ℝ) := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      change |e.repr g.coord i - e.repr h.coord i| ≤ _
      exact (abs_sub _ _).trans (by linarith [hg i, hh i])
    calc
      _ ≤ 2 * (B : ℝ) := hdist
      _ ≤ 2 * (B : ℝ) * ((C : ℝ) * dist g h) :=
        le_mul_of_one_le_right (by positivity) (le_of_not_gt hnear)
      _ ≤ (A + 2 * (B : ℝ)) * ((C : ℝ) * dist g h) := by gcongr; linarith
      _ = _ := by ring

theorem lipschitzOn_basisHomeomorph_box
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (B : ℝ≥0) (hB : 1 ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzOnWith (bchInverseBoxConstant s (Fintype.card ι) H B) (basisHomeomorph (hnil := hnil) e)
      {g | ∀ i, |e.repr g.coord i| ≤ B} := by
  let := rightMetricSpace (hnil := hnil) e
  apply LipschitzOnWith.of_dist_le_mul
  intro g hg h hh
  exact dist_coordinates_le_bchInverseBoxConstant e c hstructure hc B hB g h hg hh

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

noncomputable def bchLatticeSeparationRadius (s d H l : ℕ) : ℝ :=
  1 / ((l : ℝ) + 1) / (bchLogMetricConstant s d H 1 : ℝ)

theorem bchLatticeSeparationRadius_pos (s d H l : ℕ) : 0 < bchLatticeSeparationRadius s d H l := by
  have hC : (0 : ℝ) < bchLogMetricConstant s d H 1 := bchLogMetricConstant_pos _ _ _ _
  unfold bchLatticeSeparationRadius
  positivity

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eq_one_of_subgroup_of_dist_lt (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l)
    (γ : NilpotentLieBCHGroup L s hnil) (hγ : γ ∈ Γ) :
    letI := rightMetricSpace (hnil := hnil) e
    dist 1 γ < bchLatticeSeparationRadius s (Fintype.card ι) H l → γ = 1 := by
  let := rightMetricSpace (hnil := hnil) e
  intro hsmall
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  have hC : (0 : ℝ) < C := bchLogMetricConstant_pos _ _ _ _
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hscaled : (C : ℝ) * dist 1 γ < 1 / ((l : ℝ) + 1) := by
    have h := (lt_div_iff₀ hC).mp hsmall
    simpa only [mul_comm] using h
  have hunit : 1 / ((l : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hn := norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl γ (hscaled.trans_le hunit)
  apply eq_one_of_subgroup_grid_of_small_coordinates e Γ l hl hgrid γ hγ
  intro i
  have hi : |e.repr γ.coord i| ≤ ‖basisHomeomorph e γ‖ := by
    simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (basisHomeomorph e γ) i
  exact ((hi.trans hn).trans_lt hscaled).trans (one_div_lt_one_div_of_lt hl' (by linarith))

theorem latticeSeparationRadius_le_dist (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l)
    (γ : NilpotentLieBCHGroup L s hnil) (hγ : γ ∈ Γ) (hne : γ ≠ 1) :
    letI := rightMetricSpace (hnil := hnil) e
    bchLatticeSeparationRadius s (Fintype.card ι) H l ≤ dist 1 γ := by
  let := rightMetricSpace (hnil := hnil) e
  by_contra! h
  exact hne (eq_one_of_subgroup_of_dist_lt e c hstructure hc Γ l hl hgrid γ hγ h)

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem one_le_bchLogMetricConstant (s d H : ℕ) (B : ℝ≥0) :
    1 ≤ bchLogMetricConstant s d H B := by
  change (1 : ℝ) ≤ bchBoxCoordinateBound s d H B + 1
  linarith [bchBoxCoordinateBound_nonneg s d H B.coe_nonneg]

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dist_coordinates_le_of_near_box
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g h : NilpotentLieBCHGroup L s hnil)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H 1
    (C : ℝ) * dist g h < 1 →
      dist (basisHomeomorph e g) (basisHomeomorph e h) ≤
        bchBoxCoordinateBound s (Fintype.card ι) H B * C * dist g h := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  dsimp only
  intro hnear
  let z := h * g⁻¹
  have hdist : dist 1 z = dist g h := by
    simpa only [mul_inv_cancel] using (rightMetricSpace_isometry_mul_right e g⁻¹).dist_eq g h
  have hz : ‖basisHomeomorph e z‖ ≤ (C : ℝ) * dist g h := by
    have hn : (C : ℝ) * dist 1 z < (1 : ℝ≥0) := by simpa only [hdist, NNReal.coe_one] using hnear
    simpa only [hdist] using norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl z hn
  have hzbox (i) : |basisHomeomorph e z i| ≤ B := by
    have hi : |basisHomeomorph e z i| ≤ ‖basisHomeomorph e z‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph e z) i
    exact ((hi.trans hz).trans hnear.le).trans hB
  have hzero : basisHomeomorph (hnil := hnil) e 1 = 0 := by
    simp only [basisHomeomorph_apply, coord_one, map_zero]
  have hRzero : rightTranslate e g 0 = basisHomeomorph e g := by
    rw [← hzero, rightTranslate_coordinates, one_mul]
  have hzg : z * g = h := by simp only [z, inv_mul_cancel_right]
  have hLip := (lipschitzOn_rightTranslate_box e c hstructure hc g B hB hg).dist_le_mul
    (basisHomeomorph e z) hzbox 0 (by
      intro i
      simpa only [Pi.zero_apply, abs_zero] using B.coe_nonneg)
  rw [rightTranslate_coordinates, hzg, hRzero, dist_zero_right] at hLip
  calc
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * ‖basisHomeomorph e z‖ := by
      simpa only [dist_comm, NNReal.toReal] using hLip
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * ((C : ℝ) * dist g h) :=
      mul_le_mul_of_nonneg_left hz (bchBoxCoordinateBound_nonneg s _ H B.coe_nonneg)
    _ = _ := by ring

theorem dist_coordinates_le_of_near_unit_box
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g h : NilpotentLieBCHGroup L s hnil) (hg : ∀ i, |e.repr g.coord i| ≤ 1) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H 1
    (C : ℝ) * dist g h < 1 →
      dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ (C : ℝ) ^ 2 * dist g h := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  dsimp only
  intro hnear
  let z := h * g⁻¹
  have hdist : dist 1 z = dist g h := by
    simpa only [mul_inv_cancel] using (rightMetricSpace_isometry_mul_right e g⁻¹).dist_eq g h
  have hz : ‖basisHomeomorph e z‖ ≤ (C : ℝ) * dist g h := by
    have hn : (C : ℝ) * dist 1 z < (1 : ℝ≥0) := by simpa only [hdist, NNReal.coe_one] using hnear
    simpa only [hdist] using norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl z hn
  have hzbox (i) : |basisHomeomorph e z i| ≤ 1 := by
    have hi : |basisHomeomorph e z i| ≤ ‖basisHomeomorph e z‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph e z) i
    exact ((hi.trans hz).trans hnear.le)
  have hzero : basisHomeomorph (hnil := hnil) e 1 = 0 := by
    simp only [basisHomeomorph_apply, coord_one, map_zero]
  have hRzero : rightTranslate e g 0 = basisHomeomorph e g := by
    rw [← hzero, rightTranslate_coordinates, one_mul]
  have hzg : z * g = h := by simp only [z, inv_mul_cancel_right]
  have hLip := (lipschitzOn_rightTranslate_box e c hstructure hc g 1 le_rfl hg).dist_le_mul
    (basisHomeomorph e z) hzbox 0 (by simp)
  rw [rightTranslate_coordinates, hzg, hRzero, dist_zero_right] at hLip
  have hAC : bchBoxCoordinateBound s (Fintype.card ι) H 1 ≤ (C : ℝ) := by
    change bchBoxCoordinateBound s (Fintype.card ι) H 1 ≤ bchBoxCoordinateBound s (Fintype.card ι) H 1 + 1
    linarith
  calc
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H 1 * ‖basisHomeomorph e z‖ := by
      simpa only [dist_comm, NNReal.toReal] using hLip
    _ ≤ (C : ℝ) * ‖basisHomeomorph e z‖ := mul_le_mul_of_nonneg_right hAC (norm_nonneg _)
    _ ≤ (C : ℝ) * ((C : ℝ) * dist g h) := mul_le_mul_of_nonneg_left hz C.coe_nonneg
    _ = _ := by ring

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Matrix NNReal

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem rational_kernel_of_near_bounded_point
    (e : Basis κ ℝ L) (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Q : Matrix ι κ ℚ) (HQ B : ℝ≥0) (hB : 1 ≤ B)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ HQ) (l : ℕ) (hl : 0 < l)
    (g γ : NilpotentLieBCHGroup L s hnil)
    (hg : ∀ i, |e.repr g.coord i| ≤ B)
    (hγ : basisHomeomorph e γ ∈ realDenominatorGrid l)
    (hkernel : (fun i j => (Q i j : ℝ)) *ᵥ basisHomeomorph e g = 0) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card κ) H 1
    let A := bchBoxCoordinateBound s (Fintype.card κ) H B
    (C : ℝ) * dist g γ < 1 →
    ((matrixDenominator Q * l : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
      (A * C) * dist g γ < 1 →
    (fun i j => (Q i j : ℝ)) *ᵥ basisHomeomorph e γ = 0 := by
  let := rightMetricSpace (hnil := hnil) e
  dsimp only
  intro hnear hsmall
  apply rational_matrix_kernel_separation Q HQ hQ l hl (basisHomeomorph e γ) (basisHomeomorph e g)
    hγ hkernel
  have hcoord := dist_coordinates_le_of_near_box e c hstructure hc B hB g γ hg hnear
  rw [dist_comm] at hcoord
  calc
    _ ≤ ((matrixDenominator Q * l : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
        (bchBoxCoordinateBound s (Fintype.card κ) H B *
          (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ) * dist g γ) := by
      exact mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ < 1 := by nlinarith [hsmall]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Matrix NNReal

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lattice_translate_mem_of_small_dist
    (e : Basis κ ℝ L) (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Q : Matrix ι κ ℚ) (HQ B K : ℝ≥0) (hB : 1 ≤ B)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ HQ) (l : ℕ) (hl : 0 < l)
    (J : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hJ : ∀ g, g ∈ J ↔ (fun i j => (Q i j : ℝ)) *ᵥ basisHomeomorph e g = 0)
    (x y γ : NilpotentLieBCHGroup L s hnil) (hx : x ∈ J) (hy : y ∈ J)
    (hγ : basisHomeomorph e γ ∈ realDenominatorGrid l)
    (hxy : ∀ i, |e.repr (y⁻¹ * x).coord i| ≤ B)
    (hleft : letI := rightMetricSpace (hnil := hnil) e; LipschitzWith K (fun z => y⁻¹ * z)) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card κ) H 1
    let A := bchBoxCoordinateBound s (Fintype.card κ) H B
    (C : ℝ) * K * dist x (y * γ) < 1 →
    ((matrixDenominator Q * l : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
      (A * C) * K * dist x (y * γ) < 1 → γ ∈ J := by
  let := rightMetricSpace (hnil := hnil) e
  dsimp only
  intro hnear hsmall
  have hdist : dist (y⁻¹ * x) γ ≤ (K : ℝ) * dist x (y * γ) := by
    simpa only [inv_mul_cancel_left] using hleft.dist_le_mul x (y * γ)
  apply (hJ γ).mpr
  apply rational_kernel_of_near_bounded_point e c hstructure hc Q HQ B hB hQ l hl (y⁻¹ * x) γ
    hxy hγ ((hJ _).mp (J.mul_mem (J.inv_mem hy) hx))
  · calc
      _ ≤ (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ) * (K * dist x (y * γ)) :=
        mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg _)
      _ < 1 := by nlinarith [hnear]
  · have hA := bchBoxCoordinateBound_nonneg s (Fintype.card κ) H B.coe_nonneg
    calc
      _ ≤ ((matrixDenominator Q * l : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
          (bchBoxCoordinateBound s (Fintype.card κ) H B *
            (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ)) * (K * dist x (y * γ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ < 1 := by nlinarith [hsmall]

theorem exists_uniform_lattice_image_gap
    (e : Basis κ ℝ L) (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Q : Matrix ι κ ℚ) (HQ B K : ℝ≥0) (hB : 1 ≤ B)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ HQ) (l : ℕ) (hl : 0 < l)
    (J Λ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hJ : ∀ g, g ∈ J ↔ (fun i j => (Q i j : ℝ)) *ᵥ basisHomeomorph e g = 0)
    (hΛ : ∀ γ ∈ Λ, basisHomeomorph e γ ∈ realDenominatorGrid l)
    (S : Set (NilpotentLieBCHGroup L s hnil)) (hS : S ⊆ J)
    (hprod : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |e.repr (y⁻¹ * x).coord i| ≤ B)
    (hleft : letI := rightMetricSpace (hnil := hnil) e;
      ∀ y ∈ S, LipschitzWith K (fun z => y⁻¹ * z)) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card κ) H 1
    let A := bchBoxCoordinateBound s (Fintype.card κ) H B
    ∃ ε : ℝ≥0, 0 < ε ∧
      (ε : ℝ)⁻¹ = (C : ℝ) * K +
        ((matrixDenominator Q * l : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
          (A * C) * K + 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ γ ∈ Λ, dist x (y * γ) < ε → γ ∈ J := by
  let := rightMetricSpace (hnil := hnil) e
  let a : ℝ := (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ) * K
  let b : ℝ := ((matrixDenominator Q * l : ℕ) : ℝ) *
    (((Fintype.card κ : ℝ) + 1) * (HQ + 1)) *
    (bchBoxCoordinateBound s (Fintype.card κ) H B *
      (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ)) * K
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by
    have := bchBoxCoordinateBound_nonneg s (Fintype.card κ) H B.coe_nonneg
    dsimp [b]
    positivity
  have hr : 0 < a + b + 1 := by linarith
  let ε : ℝ≥0 := ⟨(a + b + 1)⁻¹, (inv_pos.mpr hr).le⟩
  refine ⟨ε, show (0 : ℝ) < (a + b + 1)⁻¹ from inv_pos.mpr hr, ?_, ?_⟩
  · exact inv_inv (a + b + 1)
  · intro x hx y hy γ hγ hnear
    have hscaled : (a + b + 1) * dist x (y * γ) < 1 := by
      have h := mul_lt_mul_of_pos_left hnear hr
      change (a + b + 1) * dist x (y * γ) < (a + b + 1) * (a + b + 1)⁻¹ at h
      simpa only [mul_inv_cancel₀ hr.ne'] using h
    apply lattice_translate_mem_of_small_dist e c hstructure hc Q HQ B K hB hQ l hl
      J hJ x y γ (hS hx) (hS hy) (hΛ γ hγ) (hprod x hx y hy) (hleft y hy)
    · change a * dist x (y * γ) < 1
      nlinarith [dist_nonneg (x := x) (y := y * γ)]
    · change b * dist x (y * γ) < 1
      nlinarith [dist_nonneg (x := x) (y := y * γ)]

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PolynomialShearBCHOver
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def polynomialShearAssociativeActionOver (w : σ → ℕ) (s : ℕ) :
    PolynomialShearLieAlgebra w R →ₗ⁅R⁆ weightedPolynomialEndAlgebra (R := R) w s where
  toLinearMap :=
    { toFun := fun D => ⟨polynomialShearEnd D s,
        weightedPolynomialEndDrop_antitone w s (Nat.zero_le 1)
          (polynomialShearEnd_mem_drop w s 1 D.property)⟩
      map_add' := by
        intro D E
        apply Subtype.ext
        exact (polynomialShearAction w s).map_add D E
      map_smul' := by
        intro c D
        apply Subtype.ext
        exact (polynomialShearAction w s).map_smul c D }
  map_lie' := by
    intro D E
    apply Subtype.ext
    exact (polynomialShearAction w s).map_lie D E

noncomputable def polynomialShearAssociativeRatAction (w : σ → ℕ) (s : ℕ) :
    PolynomialShearLieAlgebra w R →ₗ⁅ℚ⁆ weightedPolynomialEndAlgebra (R := R) w s where
  toLinearMap := (polynomialShearAssociativeActionOver (R := R) w s).toLinearMap.restrictScalars ℚ
  map_lie' := by
    intro D E
    exact (polynomialShearAssociativeActionOver (R := R) w s).map_lie D E

theorem polynomialShearAssociativeActionOver_positive (w : σ → ℕ) (s : ℕ)
    (D : PolynomialShearLieAlgebra w R) :
    polynomialShearAssociativeRatAction (R := R) w s D ∈ (weightedPolynomialEndRatFiltration (R := R) w s).layer 1 :=
  polynomialShearEnd_mem_drop w s 1 D.property

theorem polynomialShearExpOn_lieBCH_over (w : σ → ℕ) (s : ℕ)
    (D E : PolynomialShearLieAlgebra w R) :
    polynomialShearExpOn (lieBCH s D E) s = polynomialShearExpOn D s * polynomialShearExpOn E s := by
  let F := weightedPolynomialEndRatFiltration (R := R) w s
  let φ := polynomialShearAssociativeRatAction (R := R) w s
  have hp (A : PolynomialShearLieAlgebra w R) : φ A ∈ F.layer 1 :=
    polynomialShearAssociativeActionOver_positive w s A
  have hnil (A : PolynomialShearLieAlgebra w R) : IsNilpotent (φ A) :=
    F.isNilpotent_of_mem le_rfl (hp A)
  have he : IsNilpotent.exp (φ (lieBCH s D E)) = IsNilpotent.exp (φ D) * IsNilpotent.exp (φ E) := by
    rw [map_lieBCH, F.lieBCH_eq (hp D) (hp E)]
    exact exp_nilpotentBCH (F.layerAlgebra 1) F.positive_nilpotent (hp D) (hp E)
  have hv := congrArg (weightedPolynomialEndAlgebra (R := R) w s).val he
  rw [map_mul, IsNilpotent.map_exp (hnil (lieBCH s D E)),
    IsNilpotent.map_exp (hnil D), IsNilpotent.map_exp (hnil E)] at hv
  exact hv

theorem polynomialShearExpAut_lieBCH_over (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)
    (D E : PolynomialShearLieAlgebra w R) :
    polynomialShearExpAut (lieBCH s D E) = polynomialShearExpAut D * polynomialShearExpAut E := by
  apply WeightedLoweringAut.degreeActionHom_injective s hw
  apply LinearEquiv.toLinearMap_injective
  change ((polynomialShearExpAut (lieBCH s D E)).degreeAction s).toLinearMap =
    ((polynomialShearExpAut D).degreeAction s).toLinearMap *
      ((polynomialShearExpAut E).degreeAction s).toLinearMap
  rw [polynomialShearExp_degreeAction, polynomialShearExp_degreeAction,
    polynomialShearExp_degreeAction]
  exact polynomialShearExpOn_lieBCH_over w s D E

noncomputable def polynomialShearBCHEquivOver (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearRatFiltration (R := R) w s hw).Group ≃* WeightedLoweringAut w R where
  toFun A := polynomialShearExpAut A.coord
  invFun e := ⟨polynomialShearLog e⟩
  left_inv A := NilpotentLieBCHGroup.ext (polynomialShearLog_exp A.coord)
  right_inv := polynomialShearExp_log
  map_mul' A B := polynomialShearExpAut_lieBCH_over w s hw A.coord B.coord

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateSubstitutionAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ R S : Type*} [DecidableEq σ] [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_monomial_update (f : σ → S) (i : σ) (u : S) (a : σ →₀ ℕ) :
    MvPolynomial.aeval (R := R) (Function.update f i u) (MvPolynomial.monomial a 1) =
      u ^ a i * (a.erase i).prod (fun j n => f j ^ n) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    ← Finsupp.mul_prod_erase' a i (fun j n => Function.update f i u j ^ n) (fun _ => pow_zero _)]
  rw [Function.update_self]
  congr 1
  apply Finsupp.prod_congr
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    simp only [Finsupp.mem_support_iff, Finsupp.erase_same, ne_eq, not_true_eq_false] at hj
  rw [Function.update_of_ne hji]

theorem aeval_monomial_update_eq_of_zero (f : σ → S) (i : σ) (u v : S)
    (a : σ →₀ ℕ) (ha : a i = 0) :
    MvPolynomial.aeval (R := R) (Function.update f i u) (MvPolynomial.monomial a 1) =
      MvPolynomial.aeval (R := R) (Function.update f i v) (MvPolynomial.monomial a 1) := by
  simp only [aeval_monomial_update, ha, pow_zero]

theorem aeval_monomial_update_add (f : σ → S) (i : σ) (u v : S)
    (a : σ →₀ ℕ) (ha : a i ≤ 1) :
    MvPolynomial.aeval (R := R) (Function.update f i (u + v)) (MvPolynomial.monomial a 1) =
      MvPolynomial.aeval (R := R) (Function.update f i u) (MvPolynomial.monomial a 1) +
      MvPolynomial.aeval (R := R) (Function.update f i v) (MvPolynomial.monomial a 1) -
      MvPolynomial.aeval (R := R) (Function.update f i 0) (MvPolynomial.monomial a 1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h <;>
    simp only [aeval_monomial_update, h, pow_zero, pow_one] <;> ring

end Erdos3

end

end OAI
end

