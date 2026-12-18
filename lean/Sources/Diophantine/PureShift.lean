import DotsKummerBundle
import Mathlib.Algebra.CharP.Lemmas

/-! Red57. Over the actual geometric residue field, a constant nonzero
odd-prime division polynomial forces the monic numerator of [q] to be
X^(q^2) plus a constant. No separability assertion is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace DotsDivision.Pure
open WeierstrassCurve Affine.Point Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] {W : Affine F} {q : ℕ} [Fact q.Prime] {c : F}

theorem pair {A B : W.Point} (ha : A ≠ 0) (hb : B ≠ 0)
    (h : xc A = xc B) : A = B ∨ A = -B := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y he =>
    cases B with
    | zero => exact (hb rfl).elim
    | some x' y' he' => exact (X_eq_iff (h₁:=he) (h₂:=he')).mp h

theorem trivial_kernel (hq : 2 < q) (hc : c ≠ 0) (h : W.preΨ' q = C c)
    {P : W.Point} (hz : q • P = 0) : P = 0 := by
  by_contra hp
  have he := (root_iff hq hp).mpr hz
  rw [h,eval_C] at he
  exact hc he

variable [CharP F q]

omit [Fact q.Prime] in
theorem two_ne (F : Type*) [Field F] [CharP F q] (hq : 2 < q) : (2:F) ≠ 0 := by
  intro h
  have h' : ((2:ℕ):F) = 0 := by simpa only [Nat.cast_ofNat] using h
  exact hq.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F q 2).mp h'))

/-- Simultaneous control, excluding just the finite set of lower-order abscissae. -/
theorem safe (hq : 2 < q) (hc : c ≠ 0) (h : W.preΨ' q = C c) :
    ∃ S : Finset F, ∀ P : W.Point, P ≠ 0 → xc P ∉ S →
      (W.Φ (q:ℤ)).eval (xc P) = xc (q • P) * c^2 := by
  let T := fun i : ℕ => (W.preΨ' i).roots.toFinset
  let S := W.Ψ₂Sq.roots.toFinset ∪ (range q).biUnion T
  refine ⟨S,fun P hp hs => ?_⟩
  have no (i : ℕ) (hi : 0 < i) (hil : i ≤ q) : i • P ≠ 0 := by
    intro hz
    have hil' : i < q := lt_of_le_of_ne hil (fun e => hp (trivial_kernel hq hc h (e ▸ hz)))
    let d := addOrderOf P
    have hd : d ∣ i := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    have hm : d < q := lt_of_le_of_lt (Nat.le_of_dvd hi hd) hil'
    have h₀ : 0 < d := Nat.pos_of_dvd_of_pos hd hi
    have he : d • P = 0 := addOrderOf_nsmul_eq_zero P
    have h₁ : d ≠ 1 := fun e => hp (by rw [e,one_smul] at he; exact he)
    apply hs
    apply mem_union.mpr
    by_cases h₂ : d = 2
    · rw [h₂] at he
      have h₄ : (4:F) ≠ 0 := by
        rw [show (4:F) = 2^2 by ring]
        exact pow_ne_zero _ (two_ne F hq)
      exact Or.inl (Multiset.mem_toFinset.mpr ((mem_roots
        (ne_zero_of_natDegree_gt (W.natDegree_Ψ₂Sq_pos h₄))).mpr (two_torsion hp he)))
    have hd' : (d:F) ≠ 0 := fun hu => hm.not_ge
      (Nat.le_of_dvd h₀ ((CharP.cast_eq_zero_iff F q d).mp hu))
    refine Or.inr (mem_biUnion.mpr ⟨d,mem_range.mpr hm,Multiset.mem_toFinset.mpr
      ((mem_roots (W.preΨ'_ne_zero hd')).mpr (exact_root (by omega) he ?_))⟩)
    intro j hj hjd hz'
    exact hjd.not_ge (Nat.le_of_dvd hj (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz'))
  have hh := (finite_formula hq.le ((Fact.out : q.Prime).odd_of_ne_two (by omega)) no).2
  rwa [h,eval_C] at hh

variable [IsAlgClosed F]

/-- One finite fibre away from bad values suffices; multiplicity is retained. -/
theorem single_fibre {p : F[X]} (hd : p.natDegree = q^2) (hm : p.Monic)
    (S : Finset F) (hi : ∀ x y : F, x ∉ S → y ∉ S → p.eval x = p.eval y → x=y) :
    ∃ b : F, ∀ x : F, p.eval x = x^(q^2)+b := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (S.image fun x => p.eval x)
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by rw [hd];positivity)
  let f := p - C t
  have hmf : f.Monic := hm.sub_of_left (lt_of_le_of_lt degree_C_le hd')
  have hdf : f.natDegree = q^2 := natDegree_sub_C.trans hd
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f
    (natDegree_pos_iff_degree_pos.mp (by rw [hdf];positivity)).ne'
  have aux {x : F} (hx : f.IsRoot x) : p.eval x = t ∧ x ∉ S := by
    change (p - C t).eval x = 0 at hx
    rw [eval_sub,eval_C,sub_eq_zero] at hx
    exact ⟨hx,fun h => ht (mem_image.mpr ⟨x,h,hx⟩)⟩
  have hs := IsAlgClosed.splits f
  have hr : f.roots = Multiset.replicate (q^2) a := by
    rw [←hdf,hs.natDegree_eq_card_roots]
    refine Multiset.eq_replicate_card.mpr fun x hx => ?_
    obtain ⟨he,hx'⟩ := aux ((mem_roots hmf.ne_zero).mp hx)
    exact hi x a hx' (aux ha).2 (he.trans (aux ha).1.symm)
  refine ⟨t - a^(q^2),fun x => ?_⟩
  have he := hs.eval_eq_prod_roots_of_monic hmf x
  rw [hr,Multiset.map_replicate,Multiset.prod_replicate,sub_pow_char_pow] at he
  change (p-C t).eval x = _ at he
  rw [eval_sub,eval_C] at he
  linear_combination he

theorem shift [W.IsElliptic] (hq : 2 < q) (hc : c ≠ 0) (h : W.preΨ' q = C c) :
    ∃ b : F, ∀ x : F, (W.Φ (q:ℤ)).eval x = x^(q^2) + b := by
  obtain ⟨S,hS⟩ := safe hq hc h
  apply single_fibre (q:=q) (by rw [natDegree_Φ,Int.natAbs_natCast]) (W.leadingCoeff_Φ _) S
  intro x y hx hy he
  obtain ⟨u,hu⟩ := above W (two_ne F hq) x
  obtain ⟨v,hv⟩ := above W (two_ne F hq) y
  let P := some x u hu
  let Q := some y v hv
  have hp : P ≠ 0 := some_ne_zero hu
  have hq' : Q ≠ 0 := some_ne_zero hv
  change (W.Φ (q:ℤ)).eval (xc P) = (W.Φ (q:ℤ)).eval (xc Q) at he
  rw [hS P hp hx,hS Q hq' hy] at he
  have e := mul_right_cancel₀ (pow_ne_zero _ hc) he
  have ap : q • P ≠ 0 := fun hz => hp (trivial_kernel hq hc h hz)
  have aq : q • Q ≠ 0 := fun hz => hq' (trivial_kernel hq hc h hz)
  change xc P = xc Q
  rcases pair ap aq e with H|H
  · have h' : P-Q = 0 := trivial_kernel hq hc h (by rw [smul_sub,H,sub_self])
    rw [sub_eq_zero.mp h']
  · have h' : P-(-Q) = 0 := trivial_kernel hq hc h (by rw [smul_sub,smul_neg,H,sub_self])
    rw [sub_eq_zero.mp h',xc_neg]

end DotsDivision.Pure
#print axioms DotsDivision.Pure.safe
#print axioms DotsDivision.Pure.shift
