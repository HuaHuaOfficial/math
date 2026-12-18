import DotsPureLift

/-! Red61. Two actual good places. A torsion point fixed by both square
Frobenius elements is killed by a uniform integer. The target has no
supersingularity condition; no point count formula is used. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace DotsCurve.CM.RealSlope
open G5.AstraFrob AstraSelmer DotsDivision TateImage Good Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [CharP k q] {u : k}
  {ρ : ZI →+* k} {g : GI} {m : ℚ}

open Polynomial in
theorem fixed_fibre (hq : 2 < q) (hu : iterateFrobenius k q 2 u = u) :
    ∃ B : Finset (Points u), B.card ≤ 2 * q^2 + 1 ∧
      ∀ P, onPoints (iterateFrobenius k q 2) hu P = P → P ∈ B := by
  let p : k[X] := X^(q^2) - X
  have hd : p.natDegree = q^2 := natDegree_X_pow_sub_X (by nlinarith)
  have hne : p ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hd];nlinarith)
  have aux (x : k) : ∃ A : Points u, ∀ P : Points u, P ≠ 0 → xc P=x →
      P=A ∨ P= -A := by
    by_cases h : ∃ A : Points u, A ≠ 0 ∧ xc A = x
    · obtain ⟨A,ha,hx⟩ := h
      exact ⟨A,fun P hp hy => Pure.pair hp ha (hy.trans hx.symm)⟩
    exact ⟨0,fun P hp hy => (h ⟨P,hp,hy⟩).elim⟩
  choose r hr using aux
  let T := p.roots.toFinset.image r
  refine ⟨insert 0 (T ∪ T.image Neg.neg),?_,?_⟩
  · have ht : T.card ≤ q^2 := card_image_le.trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq hd))
    have hv : (T.image Neg.neg).card ≤ T.card := card_image_le
    have hi := card_insert_le (0:Points u) (T ∪ T.image Neg.neg)
    have hj := card_union_le T (T.image Neg.neg)
    omega
  intro P he
  by_cases hp : P = 0
  · exact mem_insert.mpr (Or.inl hp)
  have hx : (xc P)^(q^2) = xc P := by
    have hxx : xc (onPoints (iterateFrobenius k q 2) hu P) = (xc P)^(q^2) := by
      cases P with
      | zero => exact (hp rfl).elim
      | some x y h => rfl
    rw [←hxx,he]
  have hy : r (xc P) ∈ T := mem_image_of_mem _
    (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr
      (by change p.eval (xc P)=0; rw [show p = X^(q^2)-X from rfl,eval_sub,eval_pow,eval_X,hx,sub_self])))
  apply mem_insert_of_mem
  apply mem_union.mpr
  rcases hr (xc P) P hp rfl with h|h
  · exact Or.inl (h.symm ▸ hy)
  · exact Or.inr (mem_image.mpr ⟨_,hy,h.symm⟩)

def cap (q : ℕ) : ℕ := Nat.factorial (2 * q^2 + 1)

theorem fixed_mul {P : Geom m} {σ : GI} (h : act m σ P=P) (n : ℕ) :
    act m σ (n • P) = n • P := by
  let G := pointHom σ.toRingHom (σ.commutes m)
  change G P = P at h
  change G (n • P) = n • P
  rw [map_nsmul,h]

theorem prime_to_cap (hq : 2 < q) (hb : Clean ρ (ι ℚ m)) (hg : Residual q g ρ)
    {P : Geom m} (hp : act m (g^2) P = P) {n : ℕ} (hn : ¬ q ∣ n) (hz : n • P=0) :
    cap q • P=0 := by
  obtain ⟨u,_,hs⟩ := hb.1
  have rat (σ : GI) : σ (ι ℚ m) = ι ℚ m := σ.commutes m
  have e := rat (g^2)
  have h' := hs.transfer (σ:=g^2) (iterateFrobenius k q 2) (residual_pair hg)
  rw [e] at h'
  have hu := h'.unique hs
  obtain ⟨f,hf⟩ := old_group hq hb hs
  obtain ⟨B,hB,hw⟩ := fixed_fibre hq hu
  let d := addOrderOf P
  have hd : d ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd
    (Nat.pos_of_ne_zero (fun h => hn (by rw [h];exact dvd_zero _)))
  let r := fun i : Fin d => f (i.val • P)
  have hi {i j : Fin d} (he : r i = r j) : i ≤ j := by
    by_contra ht
    change ¬i.val ≤ j.val at ht
    have hl : j.val < i.val := lt_of_not_ge ht
    have hdiff : n • (i.val • P - j.val • P) = 0 := by
      rw [smul_sub,smul_comm n i.val,smul_comm n j.val,hz,smul_zero,smul_zero,sub_zero]
    have huv : i.val • P - j.val • P = 0 := injects_old hq hb hs hf hn hdiff
      (by rw [map_sub];exact sub_eq_zero.mpr he)
    have hv : d ∣ i.val - j.val := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      calc
        (i.val-j.val) • P = (i.val-j.val) • P + j.val • P - j.val • P :=
          (add_sub_cancel_right _ _).symm
        _ = 0 := by rw [←add_smul,Nat.sub_add_cancel hl.le,huv]
    exact (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt).not_ge
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hv)
  have hin : Function.Injective r := fun _ _ e => le_antisymm (hi e) (hi e.symm)
  have ht : univ.image r ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply hw
    have h := (hf _).unique (carry_through (σ:=g^2) e hu (residual_pair hg) (hf (i.val • P)))
    change f (act m (g^2) (i.val • P)) = _ at h
    rw [fixed_mul hp] at h
    exact h.symm
  have hl := (card_le_card ht).trans hB
  rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin] at hl
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_factorial hpos hl)

theorem two_caps {r : ℕ} [Fact r.Prime] {k' : Type} [Field k'] [CharP k' r]
    {ρ' : ZI →+* k'} {g' : GI} (hq : 2 < q) (hr : 2 < r) (hne : q ≠ r)
    (hb : Clean ρ (ι ℚ m)) (hc : Clean ρ' (ι ℚ m))
    (hg : Residual q g ρ) (hg' : Residual r g' ρ')
    {P : Geom m} (hp : act m (g^2) P=P) (hp' : act m (g'^2) P=P)
    (ht : IsOfFinAddOrder P) : (cap q * cap r) • P = 0 := by
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  obtain ⟨a,d,hd,hnd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' q (by omega)
  have h₁ : d • (q^a • P) = 0 := by rw [←mul_smul,mul_comm,←hnd,hz]
  have h₂ := prime_to_cap hq hb hg (fixed_mul hp _) hd h₁
  rw [smul_comm] at h₂
  have h₃ : ¬ r ∣ q^a := fun h => hne
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) (Fact.out : q.Prime)).mp
      ((Fact.out : r.Prime).dvd_of_dvd_pow h)).symm
  rw [mul_comm,mul_smul]
  exact prime_to_cap hr hc hg' (fixed_mul hp' _) h₃ h₂

end DotsCurve.CM.RealSlope
#print axioms DotsCurve.CM.RealSlope.fixed_fibre
#print axioms DotsCurve.CM.RealSlope.prime_to_cap
#print axioms DotsCurve.CM.RealSlope.two_caps
