import AstraOrderEvaluation
import AstraOrderGenerator

/-!
# The chosen 2-adic embedding of the quadratic order

A simple root of X²−X+(p+1)/4 lifts from zero modulo 2. Consequently
the chosen dyadic ideal maps into (2), with the same statement for
every power. The norm identity proves injectivity of the evaluation.
-/
noncomputable section
namespace AstraQuadraticOrder
open Algebra Ideal Polynomial

theorem even_root {c : ℤ} (hc : (2:ℤ)∣c) :
    ∃ z : ℤ_[2], z^2=z-(c:ℤ_[2]) ∧ (2:ℤ_[2]) ∣ z := by
  let k : ℤ_[2] := c
  have hk : ‖k‖<1 := (PadicInt.norm_int_lt_one_iff_dvd c).mpr (by simpa)
  let f : Polynomial ℤ_[2] := X^2-X+C k
  have hf : ‖aeval (0:ℤ_[2]) (derivative f)‖=1 := by norm_num [f]
  have ht : ‖aeval (0:ℤ_[2]) f‖ < ‖aeval (0:ℤ_[2]) (derivative f)‖^2 := by
    rw [hf,one_pow]
    simpa [f] using hk
  obtain ⟨z,hz,hn,-⟩ := hensels_lemma ht
  have hz' : z^2-z+k=0 := by simpa [f] using hz
  rw [hf,sub_zero] at hn
  exact ⟨z,by change z^2=z-k;linear_combination hz',
    by simpa using (PadicInt.norm_lt_one_iff_dvd z).mp hn⟩

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A] {p : ℕ} {r ω : A}

theorem eval_injective {B : Type*} [CommRing B] [CharZero B]
    (hp : p.Prime) (hr : r^2=-(p:A)) (f : A →+* B) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := congrArg f (char_eq x)
  rw [map_pow,map_sub,map_mul,hx,map_intCast,map_intCast] at h
  have hn : Algebra.norm ℤ x=0 := by
    apply (Int.cast_injective (α:=B))
    simp at h
    simpa using h
  obtain ⟨b,_,hc,he⟩ := coordinates hp hr x
  rw [hn] at he
  have hb : b=0 := by
    by_contra h'
    have hh := mul_pos (by exact_mod_cast hp.pos : (0:ℤ)<p) (sq_pos_of_ne_zero h')
    nlinarith [sq_nonneg (trace ℤ A x)]
  rw [hb] at he hc
  have ht : trace ℤ A x=0 := by nlinarith
  rw [ht] at hc
  simpa using hc

theorem even_embedding (hp : p.Prime) (hm : p%8=7) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    ∃ f : A →+* ℤ_[2], Function.Injective f ∧ (2:ℤ_[2]) ∣ f ω := by
  obtain ⟨c,hc,he⟩ : ∃ c : ℤ, (p:ℤ)+1=4*c ∧ (2:ℤ)∣c :=
    ⟨2*(((p:ℤ)+1)/8),by omega,by omega⟩
  obtain ⟨z,hz,hd⟩ := even_root he
  obtain ⟨f,hf⟩ := evaluation hp hr hw hc hz
  exact ⟨f,eval_injective hp hr f,hf.symm ▸ hd⟩

omit [IsDomain A] [CharZero A] [IsQuadraticExtension ℤ A] in
theorem dyadic_image {f : A →+* ℤ_[2]} (hf : (2:ℤ_[2]) ∣ f ω) (n : ℕ) :
    Ideal.map f (dyadic ω^n)=span {(2:ℤ_[2])^n} := by
  rw [Ideal.map_pow,dyadic,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton,map_ofNat,
      sup_eq_left.mpr (span_singleton_le_span_singleton.mpr hf),span_singleton_pow]

omit [IsDomain A] [CharZero A] [IsQuadraticExtension ℤ A] in
theorem image_generator {f : A →+* ℤ_[2]} (hf : (2:ℤ_[2]) ∣ f ω)
    {n : ℕ} {x : A} (hx : dyadic ω^n=span {x}) :
    Associated (f x) ((2:ℤ_[2])^n) := by
  have h := dyadic_image hf n
  rw [hx,Ideal.map_span,Set.image_singleton] at h
  exact span_singleton_eq_span_singleton.mp h

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.even_embedding
#print axioms AstraQuadraticOrder.image_generator
