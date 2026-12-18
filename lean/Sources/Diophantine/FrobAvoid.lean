import DotsFrobZeros
import DotsKummerBundle

/-! Red71. Excluding the actual collisions in the Frobenius divisor.
Two explicit polynomial conditions suffice for both doubling exceptions.
Characteristic p is allowed throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace DotsCurve.FrobProof
open DotsDivision DotsDivision.Kummer WeierstrassCurve Inert Polynomial
open scoped Classical

variable {k : Type} [Field k] {v : k}

lemma double_eq {P : Points v} (hn : P ≠ 0) (hd : P + P ≠ 0) :
    (xx P ^ 2 - v)^2 = xx (P+P) * (4*xx P*(xx P-1)*(xx P-v)) := by
  have hp : Rep P (xx P) 1 := by
    refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [one_mul]
      cases P with
      | zero => exact (hn rfl).elim
      | some => rfl
    · rw [one_mul]
      cases P with
      | zero => exact (hn rfl).elim
      | some => rfl
  obtain ⟨z,_,hx,hy⟩ := hp.double
  have eq : d₀ (E v) (xx P) 1 = xx (P+P) * d₁ (E v) (xx P) 1 := by
    rw [hx,hy]
    generalize P+P = W at hd ⊢
    cases W with
    | zero => exact (hd rfl).elim
    | some x y h =>
      change z*x=x*(z*1)
      ring
  simp only [d₀,d₁,E,b₂,b₄,b₆,b₈] at eq
  linear_combination eq

def test (v : k) (r s : ℕ) : k[X] :=
  ((X^r) ^ 2 - C v)^2 - X^s * (C 4*X^r*(X^r-C 1)*(X^r-C v))

theorem roots_finite (v : k) (h : v≠0) (r s : ℕ) (hr : r≠0) (hs : s≠0) :
    Set.Finite { x : k | ((x^r)^2 - v)^2 = x^s * (4*x^r*(x^r-1)*(x^r-v)) } := by
  have hn : test v r s ≠ 0 := by
    intro e
    have hz := congrArg (fun f : k[X] => f.eval 0) e
    simp only [test,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_zero,zero_pow hr,zero_pow hs,
      zero_pow (by decide : 2≠0),zero_mul,zero_sub,sub_zero,neg_sq] at hz
    exact pow_ne_zero 2 h hz
  refine (Polynomial.finite_setOfPred_isRoot hn).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq,IsRoot,test]
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X]
  exact sub_eq_zero.mpr hx

lemma x_preimage {S : Set k} (h : S.Finite) :
    {P : Points v | xx P ∈ S}.Finite := by
  change (xx (m:=v) ⁻¹' S).Finite
  apply Set.Finite.preimage' h
  intro x _
  let D := {P : Points v | xx P=x ∧ P≠0}
  by_cases hp : D.Nonempty
  · obtain ⟨P,hP,hp⟩ := hp
    apply (Set.Finite.insert 0 (Set.Finite.insert P (Set.finite_singleton (-P)))).subset
    intro Q hQ
    change xx Q=x at hQ
    by_cases hq : Q=0
    · exact .inl hq
    refine .inr ((same_fiber Q P).mp ?_)
    have hx : xx Q=xx P := hQ.trans hP.symm
    cases Q with
    | zero => exact (hq rfl).elim
    | some =>
      cases P with
      | zero => exact (hp rfl).elim
      | some => exact congrArg some hx
  apply (Set.finite_singleton (0 : Points v)).subset
  exact fun Q hQ => show Q=0 from Classical.byContradiction fun hq => hp ⟨Q,hQ,hq⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] {u : ZMod p}

theorem frob_inj : Function.Injective (frob k u) :=
  AstraSelmer.onPoints_injective (frobenius k p) (from_base k u)

theorem bad_finite (h : subfield k u ≠ 0) [Finite (fixed (-frob k u))] :
    {P : Fiber k u | ¬Admissible (frob k u) P}.Finite := by
  have hn := (Fact.out : p.Prime).ne_zero
  have h₀ := Set.finite_range (fun Z : fixed (-frob k u) => Z.val)
  have h₁ := x_preimage (v:=subfield k u) (roots_finite _ h 1 p one_ne_zero hn)
  have h₂ := x_preimage (v:=subfield k u) (roots_finite _ h p 1 hn one_ne_zero)
  apply (h₀.union (h₁.union h₂)).subset
  intro P hp
  by_cases he : frob k u P = -P
  · exact .inl ⟨⟨P,in_fixed.mpr (by rw [AddMonoidHom.neg_apply,he,neg_neg])⟩,rfl⟩
  have hp' : P ≠ 0 := fun e => he (by rw [e,map_zero,neg_zero])
  have hfp : frob k u P ≠ 0 :=
    fun e => hp' (frob_inj (e.trans (map_zero _).symm))
  have hx : xx (frob k u P) = xx P ^ p := by
    cases P with
    | zero => exact (hp' rfl).elim
    | some => rfl
  refine .inr ?_
  by_cases h₃ : frob k u P=P+P
  · have hd := double_eq hp' (fun e => hfp (h₃.trans e))
    rw [←h₃,hx] at hd
    exact .inl (by simp only [Set.mem_ofPred_eq,pow_one];exact hd)
  have h₄ : frob k u P+frob k u P=P := Classical.byContradiction fun H => hp ⟨he,h₃,H⟩
  have hd := double_eq hfp (fun e => hp' (h₄.symm.trans e))
  rw [h₄,hx] at hd
  exact .inr (by simp only [Set.mem_ofPred_eq,pow_one];exact hd)

theorem bad_pullback {A : Type} [AddCommGroup A] (F : A →+ A) [Finite (fixed F)]
    (hf : Function.Injective F) {S : Set A} (h : S.Finite) :
    {R : A | F (F R) - F R ∈ S}.Finite := by
  have h₁ : ((fun P => F P - P) ⁻¹' S).Finite := by
    apply h.preimage'
    intro b _
    by_cases hb : ∃ t, F t - t = b
    · obtain ⟨t,rfl⟩ := hb
      refine (Set.finite_range (fun Z : fixed F => Z.val+t)).subset ?_
      intro P hP
      change F P-P=F t-t at hP
      refine ⟨⟨P-t,in_fixed.mpr ?_⟩,sub_add_cancel P t⟩
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hP
    apply Set.finite_empty.subset
    exact fun P hP => (hb ⟨P,hP⟩).elim
  change (F ⁻¹' ((fun P => F P - P) ⁻¹' S)).Finite
  exact h₁.preimage (f:=F) hf.injOn

lemma many [IsAlgClosed k] (hd : (E v).Δ ≠ 0) : Infinite (Points v) := by
  choose y hy using fun x : k => IsAlgClosed.exists_pow_nat_eq (x*(x-1)*(x-v))
    (by decide : 0<2)
  let j : k → Points v := fun x => Affine.Point.some x (y x)
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (equation.mpr (hy x)))
  exact Infinite.of_injective j (Function.LeftInverse.injective
    (show Function.LeftInverse xx j from fun _ => rfl))

end DotsCurve.FrobProof
#print axioms DotsCurve.FrobProof.double_eq
#print axioms DotsCurve.FrobProof.bad_finite
#print axioms DotsCurve.FrobProof.bad_pullback