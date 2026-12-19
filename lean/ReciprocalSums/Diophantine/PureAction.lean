import ReciprocalSums.Diophantine.PureShift
import ReciprocalSums.KummerTheory.PrimeTo

/-! In the marked special fibre, the three 2-torsion abscissae
force the Frobenius square to act by [q] up to one global sign.
Lower-order exceptions are removed by the group law, not by assuming
geometric points have infinite order. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.Diophantine.Division.Pure
open WeierstrassCurve Finset ReciprocalSums.EllipticCurves ReciprocalSums.Selmer
open scoped Classical

section Groups
variable {A : Type*} [AddCommGroup A] {S : Finset A}

private theorem dichotomy_aux (F G : A →+ A)
    (h : ∀ a, a ∉ S → F a = 0 ∨ G a = 0)
    (hi : Set.Infinite {a | F a = 0}) :
    (∀ a, F a = 0) ∨ (∀ a, G a = 0) := by
  have many (x : A) : ∃ r, F r = 0 ∧ x+r ∉ S := by
    obtain ⟨r,hr,hs⟩ := hi.exists_notMem_finset (S.image (fun t => t-x))
    exact ⟨r,hr,fun he => hs (mem_image.mpr ⟨x+r,he,by abel⟩)⟩
  by_cases h' : ∀ a, F a = 0 → G a = 0
  · right
    intro a
    obtain ⟨r,hr,hs⟩ := many a
    have e : G (a+r) = 0 := (h _ hs).elim (h' _) id
    rwa [map_add,h' _ hr,add_zero] at e
  left
  push Not at h'
  obtain ⟨u,hu,hgu⟩ := h'
  intro a
  obtain ⟨r,hr,hs⟩ := hi.exists_notMem_finset
    ((S.image (fun t => t-a)) ∪ (S.image (fun t => t-u-a)))
  change F r = 0 at hr
  have h₁ : a+r ∉ S := fun he => hs (mem_union.mpr (.inl
    (mem_image.mpr ⟨a+r,he,by abel⟩)))
  have h₂ : a+r+u ∉ S := fun he => hs (mem_union.mpr (.inr
    (mem_image.mpr ⟨a+r+u,he,by abel⟩)))
  rcases h _ h₁ with h₁|h₁
  · rwa [map_add,hr,add_zero] at h₁
  rcases h _ h₂ with h₂|h₂
  · rwa [map_add,hu,add_zero,map_add,hr,add_zero] at h₂
  rw [map_add,h₁,zero_add] at h₂
  exact (hgu h₂).elim

theorem dichotomy [Infinite A] (F G : A →+ A)
    (h : ∀ a, a ∉ S → F a = 0 ∨ G a = 0) :
    (∀ a, F a = 0) ∨ (∀ a, G a = 0) := by
  have hi : Set.Infinite ({a | F a = 0} ∪ {a | G a = 0} : Set A) := by
    intro he
    apply Set.infinite_univ (α:=A)
    apply (he.union S.finite_toSet).subset
    intro a _
    by_cases ha : a ∈ S
    · exact Or.inr ha
    exact Or.inl (h a ha)
  rcases Set.infinite_union.mp hi with hf|hg
  · exact dichotomy_aux F G h hf
  · exact (dichotomy_aux (S:=S) G F (fun a ha => (h a ha).symm) hg).symm
end Groups

variable {k : Type} [Field k] [IsAlgClosed k] {q : ℕ} [Fact q.Prime] [CharP k q]
  {u c : k}

open Polynomial in
private theorem at_two {W : Affine k} {x : k} (ho : Odd q)
    (hc : W.preΨ' q = C c) (hx : W.Ψ₂Sq.eval x = 0) :
    (W.Φ (q:ℤ)).eval x = x * c^2 := by
  obtain ⟨n,rfl⟩ := ho
  rw [Nat.cast_add,Nat.cast_one,Φ_ofNat,ite_eq_left (even_two_mul n),
    ite_eq_left (even_two_mul n),hc]
  simp only [mul_one,eval_sub,eval_mul,eval_X,eval_pow,eval_C,hx,mul_zero,sub_zero]

open Polynomial in
private theorem cubic (u x : k) : (E u).Ψ₂Sq.eval x = 4*x*(x-1)*(x-u) := by
  simp only [Ψ₂Sq,eval_mul,eval_C,eval_pow,eval_X,eval_add,b₂,b₄,b₆,E]
  ring

theorem marked [hΔ : (E u).IsElliptic] (hq : 2<q)
    (h₀ : c ≠ 0) (h : (E u).preΨ' q = Polynomial.C c) :
    u^(q^2)=u ∧ c^2=1 ∧ ∀ x, ((E u).Φ (q:ℤ)).eval x = x^(q^2) := by
  obtain ⟨b,hb⟩ := shift hq h₀ h
  have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hzero := at_two (x:=0) ho h (by rw [cubic];ring)
  rw [hb,zero_pow (show q^2≠0 from pow_ne_zero _ (show q ≠ 0 by omega)),zero_add,zero_mul] at hzero
  subst b
  have hone := at_two (x:=1) ho h (by rw [cubic];ring)
  rw [hb,add_zero,one_pow,one_mul] at hone
  have ht := at_two (x:=u) ho h (by rw [cubic];ring)
  rw [hb,add_zero,←hone,mul_one] at ht
  exact ⟨ht,hone.symm,fun x => (hb x).trans (add_zero _)⟩

theorem action [hΔ : (E u).IsElliptic] (hq : 2<q)
    (h₀ : c ≠ 0) (h : (E u).preΨ' q = Polynomial.C c) :
    ∃ e : iterateFrobenius k q 2 u = u,
      (∀ P : Points u, onPoints (iterateFrobenius k q 2) e P = q • P) ∨
      (∀ P : Points u, onPoints (iterateFrobenius k q 2) e P = -(q • P)) := by
  obtain ⟨he,hc,hm⟩ := marked hq h₀ h
  have e : iterateFrobenius k q 2 u = u := he
  refine ⟨e,?_⟩
  obtain ⟨S,hS⟩ := safe hq h₀ h
  choose v hv using above (E u) (two_ne k hq)
  let j := fun x : k => Affine.Point.some x (v x) (hv x)
  have hx : ∀ x, xc (j x) = x := fun _ => rfl
  letI : Infinite (Points u) := Infinite.of_injective j (Function.LeftInverse.injective
    (show Function.LeftInverse xc j from hx))
  let T := S.image j
  let B := insert (0:Points u) (T ∪ T.image Neg.neg)
  let R := pointHom (iterateFrobenius k q 2) e
  let J := q • (AddMonoidHom.id (Points u))
  have hp (P) (hP : P ∉ B) : (R-J) P = 0 ∨ (R+J) P = 0 := by
    have hn : P ≠ 0 := fun e' => hP (mem_insert.mpr (Or.inl e'))
    have hs : xc P ∉ S := by
      intro hs'
      have hj : j (xc P) ∈ T := mem_image_of_mem _ hs'
      apply hP
      apply mem_insert_of_mem
      apply mem_union.mpr
      rcases Pure.pair hn (Affine.Point.some_ne_zero (hv (xc P))) (hx _).symm with he'|he'
      · exact Or.inl (he'.symm ▸ hj)
      · exact Or.inr (mem_image.mpr ⟨_,hj,he'.symm⟩)
    have hr : R P ≠ 0 := by
      intro hr'
      apply hn
      apply onPoints_injective (iterateFrobenius k q 2) e
      exact hr'.trans (map_zero R).symm
    have hj : q • P ≠ 0 := fun h' => hn (trivial_kernel hq h₀ h h')
    have hx' : xc (R P) = (xc P)^(q^2) := by
      cases P with
      | zero => exact (hn rfl).elim
      | some x y hy => rfl
    have hs' := hS P hn hs
    rw [hm,hc,mul_one] at hs'
    change R P - q • P = 0 ∨ R P + q • P = 0
    rcases Pure.pair hr hj (hx'.trans hs') with d|d
    · exact Or.inl (sub_eq_zero.mpr d)
    · exact Or.inr (by rw [d,neg_add_cancel])
  rcases dichotomy (R-J) (R+J) hp with hd|hd
  · exact Or.inl (fun P => sub_eq_zero.mp (hd P))
  · exact Or.inr (fun P => sub_eq_zero.mp (by rw [sub_neg_eq_add]; exact hd P))

end ReciprocalSums.Diophantine.Division.Pure
