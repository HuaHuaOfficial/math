import ReciprocalSums.TraceOrbits.Mapped
import ReciprocalSums.TraceMatrices.Double
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Subring

/-! The constructed point is the signed group trace, not a second test point. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors

open CoordinateRing (XYIdeal')
variable {ι : Type} [DecidableEq k] {x y : ι → k}

theorem principal_sum (s : Finset ι) (h : ∀ i, (E m).Nonsingular (x i) (y i))
    {t b : k} (ht : (E m).Nonsingular t b)
    {z : (E m).CoordinateRing} (hz : z≠0)
    (he : (∏ i ∈ s,pointIdeal m (x i) (y i))*pointIdeal m t b=Ideal.span {z}) :
    (∑ i ∈ s, Point.some (x i) (y i) (h i)) + Point.some t b ht = 0 := by
  apply (Point.toClass_eq_zero _).mp
  rw [map_add,map_sum]
  apply Additive.toMul.injective
  rw [toMul_add,toMul_sum]
  have hw {x' y' : k} (hp : (E m).Nonsingular x' y') :
      (Point.toClass (Point.some x' y' hp)).toMul =
      ClassGroup.mk (E m).FunctionField (XYIdeal' hp) := rfl
  simp_rw [hw]
  rw [←map_prod,←map_mul]
  change _ = (1 : ClassGroup (E m).CoordinateRing)
  let w := ∏ i ∈ s, XYIdeal' (h i)
  have h₀ : (↑(w*XYIdeal' ht) : FractionalIdeal (E m).CoordinateRing⁰ (E m).FunctionField) =
      ↑((∏ i ∈ s,pointIdeal m (x i) (y i))*pointIdeal m t b) := by
    rw [FractionalIdeal.coeIdeal_mul,Units.val_mul]
    change (↑(∏ i ∈ s, XYIdeal' (h i)) : FractionalIdeal (E m).CoordinateRing⁰
      (E m).FunctionField) * _ = _
    exact congrArg (· * (XYIdeal' ht).val) (product_as_fractional s h)
  rw [←map_one (ClassGroup.mk (R := (E m).CoordinateRing) (E m).FunctionField)]
  apply (ClassGroup.mk_eq_mk_of_coe_ideal h₀ (J':=(⊤ : Ideal (E m).CoordinateRing))
    (by rfl)).mpr
  exact ⟨1,z,one_ne_zero,hz,by rw [Ideal.mul_top,Ideal.span_singleton_one,Ideal.top_mul];exact he⟩

end ReciprocalSums.TraceOrbits
end

/-! For each individual split family, exactly the four determinants miss vertical sums. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors

variable [CharZero k] {L ι : Type} [Field L] [CharZero L] [DecidableEq L] (ψ : k →+* L)
  (s : Finset ι) (x y : ι → L)

theorem checked_iff (h₀ : m ≠ 0) (h₁ : m ≠ 1)
    (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hu : IsCoprime f (cubic m))
    (hb : IsCoprime f (2*B)) (hx : f.map ψ = absc s x)
    (hy : ∀ i, y i = (B.map ψ).eval (x i))
    (hp : ∀ i,(E (ψ m)).Nonsingular (x i) (y i))
    : Checks m r f B ↔ (2:ℕ) • (∑ i ∈ s, Point.some (x i) (y i) (hp i)) ≠ 0 := by
  refine ⟨?_,detected ψ s x y h₀ h₁ hf hf' hd hu hb hx hy hp⟩
  intro hc
  obtain ⟨P,Q,R,u,w,t,b,hr⟩ := residue (show Cert m r f B from ⟨hf',hf,hd,hc⟩)
  obtain ⟨z,hz,he⟩ := hr.mapped ψ
  have h₁' : absc s x ∣ (B.map ψ)^2-cubic (ψ m) := by
    rw [←hx,←cubic_map,←Polynomial.map_pow,←Polynomial.map_sub]
    obtain ⟨d,hdd⟩ := hd
    exact ⟨d.map ψ,by rw [hdd,Polynomial.map_mul]⟩
  have h₂' : IsCoprime (absc s x) (2*B.map ψ) := by
    obtain ⟨u,v,hv⟩ := hb
    refine ⟨u.map ψ,v.map ψ,?_⟩
    have hv' := congrArg (Polynomial.map ψ) hv
    simpa [hx] using hv'
  have ht : (E (ψ m)).Nonsingular (ψ t) (ψ b) := by
    refine (smooth ((map_ne_zero_iff ψ ψ.injective).mpr h₀)
      (show ψ m ≠ 1 by rw [←map_one ψ]; exact ψ.injective.ne h₁)).mpr ?_
    simpa only [map_pow,map_sub,map_one,map_mul] using congrArg ψ hr.hpt
  have he' : (∑ i ∈ s, Point.some (x i) (y i) (hp i)) + Point.some (ψ t) (ψ b) ht = 0 := by
    apply principal_sum s hp ht hz
    simp_rw [hy]
    rw [←root_factor x s h₁' h₂',←hx]
    exact he
  rw [eq_neg_of_add_eq_zero_left he',smul_neg,neg_ne_zero]
  exact (ReciprocalSums.TraceDivisibility.nonvertical ht).mpr ((map_ne_zero_iff ψ ψ.injective).mpr hr.hb)

theorem doubled_iff (h₀ : m ≠ 0) (h₁ : m ≠ 1)
    (hf : 0 < f.natDegree) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hb : IsCoprime f (2*B)) (hx : f.map ψ = absc s x)
    (hy : ∀ i, y i = (B.map ψ).eval (x i))
    (hp : ∀ i,(E (ψ m)).Nonsingular (x i) (y i))
    {u v : k[X]} (hi : u*(2*B)+v*f=1) :
    Checks m (f.natDegree-1) (f^2) (newton m B u) ↔
      (4:ℕ) • (∑ i ∈ s, Point.some (x i) (y i) (hp i)) ≠ 0 := by
  obtain ⟨hu,hb'⟩ := double_coprime hd hb u
  have he := fun i => ReciprocalSums.EllipticCurves.equation.mp (hp i).1
  rw [checked_iff ψ (Finset.univ (α:=Fin 2) ×ˢ s) (fun i => x i.2) (fun i => y i.2)
    h₀ h₁ (by rw [natDegree_pow];omega) (hf'.pow 2) (newton_div hd hi) hu hb'
    (by rw [Polynomial.map_pow,hx,double_roots]) (newton_eval ψ x y hy he u)
    (fun i => hp i.2)]
  rw [Finset.sum_product, Fin.sum_univ_two]
  let z := ∑ i ∈ s, Point.some (x i) (y i) (hp i)
  change ((2:ℕ) • (z+z) ≠ 0) ↔ ((4:ℕ) • z ≠ 0)
  simp only [←two_nsmul,smul_smul,show (2:ℕ)*2=4 from rfl]

end ReciprocalSums.TraceOrbits
end

/-! Galois interpolation on a full finite orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}


variable {I : Type} [Fintype I] {x y : I → k}

lemma orbit_div (hx : Function.Injective x) (hp : ∀ i : I, P.eval (x i)=0) :
    absc Finset.univ x ∣ P := by
  unfold absc
  exact Finset.prod_dvd_of_coprime
    (fun i _ j _ h => pairwise_coprime_X_sub_C hx h)
    (fun i _ => dvd_iff_isRoot.mpr (hp i))

lemma orbit_inverse [DecidableEq I] [CharZero k] (hx : Function.Injective x)
    (hy : ∀ i, B.eval (x i) ≠ 0) :
    IsCoprime (absc Finset.univ x) (2*B) := by
  let u := Lagrange.interpolate Finset.univ x (fun i => (2 * B.eval (x i))⁻¹)
  have hd : absc Finset.univ x ∣ 1-u*(2*B) := by
    apply orbit_div hx
    intro i
    have he : u.eval (x i) = (2 * B.eval (x i))⁻¹ :=
      Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)
    rw [eval_sub,eval_one,eval_mul,eval_mul,he,eval_ofNat,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero (hy i)),sub_self]
  obtain ⟨v,hv⟩ := hd
  exact ⟨v,u,by linear_combination -hv⟩

lemma orbit_map (σ : k →+* k) (e : Equiv.Perm I) (he : ∀ i, σ (x i) = x (e i)) :
    (absc Finset.univ x).map σ = absc Finset.univ x := by
  simp only [absc,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,he]
  exact Equiv.prod_comp e (fun i => X-C (x i))

lemma interp_map [DecidableEq I] (σ : k →+* k) (e : Equiv.Perm I)
    (hx : Function.Injective x) (he : ∀ i, σ (x i) = x (e i))
    (hy : ∀ i, σ (y i) = y (e i)) :
    (Lagrange.interpolate Finset.univ x y).map σ = Lagrange.interpolate Finset.univ x y := by
  apply Lagrange.eq_interpolate_of_eval_eq y hx.injOn
  · rw [degree_map_eq_of_injective σ.injective]
    exact Lagrange.degree_interpolate_lt y hx.injOn
  intro j _
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [←he,eval_map_apply,Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i),hy]

end ReciprocalSums.TraceOrbits
end

/-! A book contains only polynomials and one Bezout identity over the field of definition. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}


variable {L I : Type} [Field L] [Fintype I] {x y : I → L} (ψ : k →+* L)

structure Book (m : k) (x y : I → L) (f B u v : k[X]) : Prop where
  size : f.natDegree=Fintype.card I
  monic : f.Monic
  cong : f ∣ B^2-cubic m
  inverse : u*(2*B)+v*f=1
  abscissae : f.map ψ = absc Finset.univ x
  ordinates : ∀ i, y i=(B.map ψ).eval (x i)

theorem of_two_maps [DecidableEq I] [CharZero L] (hx : Function.Injective x)
    (hy : ∀ i, y i ≠ 0)
    (he : ∀ i, y i ^ 2 = x i * (x i - 1) * (x i - ψ m))
    (hf : f.map ψ = absc Finset.univ x)
    (hB : B.map ψ = Lagrange.interpolate Finset.univ x y) :
    ∃ u v : k[X], Book ψ m x y f B u v := by
  have hi : ∀ i, y i=(B.map ψ).eval (x i) := by
    intro i
    rw [hB]
    exact (Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)).symm
  have hh : IsCoprime f (2*B) := by
    rw [←Polynomial.isCoprime_map ψ, hf,Polynomial.map_mul,Polynomial.map_ofNat]
    apply orbit_inverse hx
    intro i
    rw [←hi]
    exact hy i
  obtain ⟨u,v,hu⟩ := hh.symm
  refine ⟨u,v,?_,?_,?_,hu,hf,hi⟩
  · rw [←natDegree_map_eq_of_injective ψ.injective f,hf,absc,←Lagrange.nodal_eq,
      Lagrange.natDegree_nodal,Finset.card_univ]
  · rw [←Polynomial.monic_map_iff (f:=ψ),hf,absc,←Lagrange.nodal_eq]
    exact Lagrange.nodal_monic
  rw [←Polynomial.map_dvd_map' ψ,hf,Polynomial.map_sub,Polynomial.map_pow,cubic_map]
  apply orbit_div hx
  intro i
  rw [eval_sub,eval_pow,←hi,cubic_eval,he,sub_self]

end ReciprocalSums.TraceOrbits
end

/-! Down to the true companion, using the given action on the entries only. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility WeierstrassCurve
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}
variable {I : Type} [Fintype I]

abbrev incl (χ : Quad ℚ) : cutField χ →+* Ω ℚ := (cutField χ).val.toRingHom

theorem coeff_fixed {F : (Ω ℚ)[X]}
    (h : ∀ σ : Γ ℚ, χ σ=1 → F.map σ.toRingHom=F) :
    ∃ f : (cutField χ)[X], f.map (incl χ)=F := by
  apply (mem_map_range (incl χ)).mpr
  intro n
  refine ⟨⟨F.coeff n,?_⟩,rfl⟩
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  change σ.toRingHom (F.coeff n)=_
  rw [←coeff_map,h σ hσ]

variable {x y : I → Ω ℚ}

def StableCoords (χ : Quad ℚ) (x y : I → Ω ℚ) : Prop :=
  ∀ σ : Γ ℚ, χ σ=1 → ∃ e : Equiv.Perm I, ∀ i,
    σ (x i) = x (e i) ∧ σ (y i) = y (e i)

theorem book_exists [DecidableEq I] (hs : StableCoords χ x y) (hx : Function.Injective x)
    (hy : ∀ i, y i ≠ 0) (hp : ∀ i, (E (ι ℚ m)).Nonsingular (x i) (y i)) :
    ∃ f B u v : (cutField χ)[X], Book (incl χ) (fieldParam χ m) x y f B u v := by
  have h₁ (σ : Γ ℚ) (hσ : χ σ=1) :
      (absc Finset.univ x).map σ.toRingHom=absc Finset.univ x := by
    obtain ⟨e,he⟩ := hs σ hσ
    exact orbit_map σ.toRingHom e (fun i => (he i).1)
  have h₂ (σ : Γ ℚ) (hσ : χ σ=1) :
      (Lagrange.interpolate Finset.univ x y).map σ.toRingHom=
        Lagrange.interpolate Finset.univ x y := by
    obtain ⟨e,he⟩ := hs σ hσ
    exact interp_map σ.toRingHom e hx (fun i => (he i).1) (fun i => (he i).2)
  obtain ⟨f,hf⟩ := coeff_fixed h₁
  obtain ⟨B,hB⟩ := coeff_fixed h₂
  exact ⟨f,B,of_two_maps (incl χ) hx hy (fun i => ReciprocalSums.EllipticCurves.equation.mp (hp i).1) hf hB⟩

end ReciprocalSums.TraceOrbits
end

/-! Exact equality with the absolute (two conjugates) trace on the attached real sample. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility WeierstrassCurve
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}
variable {I : Type} [Fintype I]

open Affine
variable {d : ℕ} {F : I → Geom m} {x y : I → Ω ℚ} {C : ℕ}
  {f B u v : (cutField χ)[X]}

omit [Fintype I] in
lemma coordinates (ho : OrbitAt m χ d F)
    (hp : ∀ i,(E (ι ℚ m)).Nonsingular (x i) (y i))
    (hp' : ∀ i, d • F i=Point.some (x i) (y i) (hp i)) :
    StableCoords χ x y := by
  intro σ hσ
  obtain ⟨e,he⟩ := ho σ hσ
  refine ⟨e,fun i => ?_⟩
  have hi := he i
  rw [hp',hp',act_some,Point.some.injEq] at hi
  exact hi

variable [Fact p.Prime]

lemma four_iff (s : Sample K ε m) (hc : CompanionData C m p χ)
    {T : Geom m} (ht : T ∈ overQuadratic m χ) :
    (4:ℕ) • T ≠ 0 ↔ (2:ℕ) • T ≠ 0 := by
  constructor
  · intro h he
    exact h (show ((2:ℕ)*2) • T=0 by rw [mul_smul, he,smul_zero])
  intro h he
  obtain ⟨U,rfl⟩ := (cut_points χ m T).mp ht
  have hu : IsOfFinAddOrder U := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨4,by decide,over_inj χ m (by rw [map_nsmul,he,map_zero])⟩
  exact h (by rw [←map_nsmul,cut_torsion s hc.2.2.1 hc.2.2.2.2.1 hu,map_zero])

theorem Book.exact_trace [Nonempty I] (s : Sample K ε m) (hc : CompanionData C m p χ)
    (ho : OrbitAt m χ d F)
    (hp : ∀ i,(E (ι ℚ m)).Nonsingular (x i) (y i))
    (hp' : ∀ i,d • F i=Point.some (x i) (y i) (hp i))
    (hb : Book (incl χ) (fieldParam χ m) x y f B u v) (τ : Γ ℚ) :
    Checks (fieldParam χ m) (f.natDegree-1) (f^2) (newton (fieldParam χ m) B u) ↔
      Total τ d F≠0 := by
  obtain ⟨hn,hl,-,-⟩ := geom_values s hc.2.2.2.2.1 (Fact.out : p.Prime)
  have hi : IsCoprime f (2*B) := IsCoprime.symm ⟨u,v,hb.inverse⟩
  have hd : 0<f.natDegree := by rw [hb.size]; exact Fintype.card_pos
  rw [doubled_iff (incl χ) Finset.univ x y hn hl hd hb.monic hb.cong hi hb.abscissae
    hb.ordinates hp hb.inverse,total_double s hc ho,←four_iff s hc (orbit_fixed ho)]
  have he : Partial d F = ∑ i, Point.some (x i) (y i) (hp i) :=
    Finset.sum_congr rfl fun i _ => hp' i
  rw [he]
  rfl

end ReciprocalSums.TraceOrbits
end

/-! Canonical signed support, with multiplicities. Both absolute conjugates are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility WeierstrassCurve
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}
variable {I : Type} [Fintype I]

variable {A : Type} [AddCommGroup A] [DecidableEq A]

def countAt (F : I → A) (P : A) : ℕ :=
  (Finset.univ.filter fun i => F i=P).card

def excess (F : I → A) (P : A) : ℕ :=
  countAt F P - countAt F (-P)

def oriented (F : I → A) : Finset A :=
  (Finset.univ.image F).filter fun P => 0 < excess F P

abbrev repeats (F : I → A) : Type :=
  Σ P : oriented F, Fin (excess F P.val)

def reduced (F : I → A) (j : repeats F) : A := j.1.val

lemma mem_oriented {F : I → A} {P : A} : P ∈ oriented F ↔ 0<excess F P := by
  rw [oriented,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have ht : 0 < countAt F P := by unfold excess at h;omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ht
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

lemma neg_missing {F : I → A} {P : A} (h : P ∈ oriented F) : -P ∉ oriented F := by
  intro h'
  rw [mem_oriented] at h h'
  unfold excess at h h'
  rw [neg_neg] at h'
  omega

lemma strip_negation (F : I → A) :
    (2:ℕ) • (∑ i, F i) = (2:ℕ) • (∑ j, reduced F j) := by
  let t : Finset A := Finset.univ.image F ∪ Finset.univ.image (fun i => -F i)
  let w (P : A) := min (countAt F P) (countAt F (-P))
  have hn (P : A) (hp : P ∈ t) : -P ∈ t := by
    rcases Finset.mem_union.mp hp with h|h <;>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hi))
    rw [neg_neg]
    exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hi))
  have h₂ : (2:ℕ) • (∑ P ∈ t, w P • P) = 0 := by
    rw [two_nsmul,add_eq_zero_iff_eq_neg,←Finset.sum_neg_distrib]
    apply Finset.sum_bij' (fun a _ => -a) (fun a _ => -a) hn hn
      (fun a _ => neg_neg a) (fun a _ => neg_neg a)
    intro P _
    have hw : w (-P)=w P := by unfold w;rw [neg_neg,min_comm]
    rw [hw,smul_neg,neg_neg]
  have he : (∑ i, F i) = ∑ P ∈ t, (excess F P + w P) • P := by
    have hum : ∀ i ∈ Finset.univ, F i ∈ t :=
      fun i hi => Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hi))
    refine (Finset.sum_fiberwise_of_maps_to' hum (fun P => P)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.sum_const]
    change countAt F P • P = _
    congr 1
    simp only [excess,w]
    omega
  have he' : (∑ j, reduced F j) = ∑ P ∈ t, excess F P • P := by
    unfold reduced
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    have hs : oriented F ⊆ t := fun P h =>
      Finset.mem_union.mpr (.inl (Finset.mem_filter.mp h).1)
    exact (Finset.sum_coe_sort (oriented F) (fun P => excess F P • P)).trans
      (Finset.sum_subset hs (fun P _ hp => by
        rw [Nat.eq_zero_of_not_pos (mt mem_oriented.mpr hp),zero_smul]))
  simp only [add_smul,Finset.sum_add_distrib] at he
  rw [he,he',smul_add,h₂,add_zero]

end ReciprocalSums.TraceOrbits
end

/-! The same subgroup acts on signed support and each canonical copy. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility WeierstrassCurve
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}
variable {I : Type} [Fintype I]

open Affine

variable {d : ℕ} {F : I → Geom m}
abbrev entries (d : ℕ) (F : I → Geom m) (i : I) : Geom m := d • F i
abbrev distinct (d : ℕ) (F : I → Geom m) (P : oriented (entries d F)) : Geom m := P.val

lemma count_invariant (ho : OrbitAt m χ d F) (σ : Γ ℚ) (hσ : χ σ=1)
    (P : Geom m) : countAt (entries d F) P=countAt (entries d F) (act m σ P) := by
  obtain ⟨e,he⟩ := ho σ hσ
  apply Finset.card_equiv e
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ,true_and]
  change d • F i = P ↔ d • F (e i) = _
  rw [←he]
  exact (onPoints_injective σ.toRingHom (σ.commutes m)).eq_iff.symm

lemma excess_invariant (ho : OrbitAt m χ d F) (σ : Γ ℚ) (hσ : χ σ=1)
    (P : Geom m) : excess (entries d F) P=excess (entries d F) (act m σ P) := by
  have hi : act m σ (-P)= -act m σ P := map_neg (actHom m σ) P
  rw [excess,excess,count_invariant ho σ hσ P,count_invariant ho σ hσ (-P),hi]

theorem orientation_perm (ho : OrbitAt m χ d F) (σ : Γ ℚ) (hσ : χ σ=1) :
    ∃ e : Equiv.Perm (oriented (entries d F)), ∀ i,
      act m σ i.val=(e i).val ∧ excess (entries d F) i.val=excess (entries d F) (e i).val := by
  let g (i : oriented (entries d F)) : oriented (entries d F) :=
    ⟨act m σ i.val,mem_oriented.mpr ((excess_invariant ho σ hσ i.val) ▸
      mem_oriented.mp i.property)⟩
  have hi : Function.Injective g := by
    intro i j hij
    exact Subtype.ext (onPoints_injective σ.toRingHom (σ.commutes m) (congrArg Subtype.val hij))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),
    fun i => ⟨rfl,excess_invariant ho σ hσ i.val⟩⟩

theorem distinct_stable (ho : OrbitAt m χ d F) :
    OrbitAt m χ 1 (distinct d F) := by
  intro σ hσ
  obtain ⟨e,he⟩ := orientation_perm ho σ hσ
  exact ⟨e,fun i => by rw [one_smul,one_smul]; exact (he i).1⟩

theorem copies_stable (ho : OrbitAt m χ d F) :
    OrbitAt m χ 1 (reduced (entries d F)) := by
  intro σ hσ
  obtain ⟨e,he⟩ := orientation_perm ho σ hσ
  let j : Equiv.Perm (repeats (entries d F)) :=
    Equiv.sigmaCongr e (fun P => finCongr (he P).2)
  exact ⟨j,fun i => by rw [one_smul,one_smul]; exact (he i.1).1⟩

lemma oriented_coords (d : ℕ) (F : I → Geom m) :
    ∃ (x y : oriented (entries d F) → Ω ℚ),
      (∀ i,(E (ι ℚ m)).Nonsingular (x i) (y i) ∧
        y i≠0 ∧ ∃ h, (i : Geom m)=Point.some (x i) (y i) h) ∧ Function.Injective x := by
  have hh (P : oriented (entries d F)) :
      ∃ (x y : Ω ℚ) (h : (E (ι ℚ m)).Nonsingular x y), P.val=Point.some x y h ∧ y≠0 := by
    have hn : -P.val≠P.val := fun h => neg_missing P.property (h.symm ▸ P.property)
    cases he : P.val with
    | zero => exact (hn (by rw [he];rfl)).elim
    | some x y h =>
      refine ⟨x,y,h,rfl,?_⟩
      intro hy
      apply hn
      rw [he,Point.neg_some,Point.some.injEq,neg_y]
      rw [hy,neg_zero]
      exact ⟨rfl,rfl⟩
  choose x y h he using hh
  refine ⟨x,y,fun i => ⟨h i,(he i).2,_,(he i).1⟩,?_⟩
  intro i j hx
  have hy : y i^2=y j^2 := by
    rw [ReciprocalSums.EllipticCurves.equation.mp (h i).1,ReciprocalSums.EllipticCurves.equation.mp (h j).1,hx]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy with hi|hi
  · apply Subtype.ext
    rw [(he i).1,(he j).1,Point.some.injEq]
    exact ⟨hx,hi⟩
  have hn : -j.val=i.val := by
    rw [(he i).1,(he j).1,Point.neg_some,Point.some.injEq,neg_y]
    exact ⟨hx.symm,hi.symm⟩
  exact (neg_missing j.property (hn.symm ▸ i.property)).elim

end ReciprocalSums.TraceOrbits
end

/-! Thicken an interpolated graph algebraically, preserving all ordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}


lemma thicken (hd : f ∣ B^2-cubic m) (hc : IsCoprime f (2*B)) (n : ℕ) :
    ∃ D : k[X], f ∣ B-D ∧ f^(n+1) ∣ D^2-cubic m ∧ IsCoprime (f^(n+1)) (2*D) := by
  induction n with
  | zero => exact ⟨B,by rw [sub_self]; exact dvd_zero _,by simpa using hd,by simpa using hc⟩
  | succ n ih =>
    obtain ⟨A,ha,ht,hi⟩ := ih
    obtain ⟨u,v,hv⟩ := hi.symm
    have hpow : f^(n.succ+1) ∣ (f^(n+1))^2 := by
      rw [←pow_mul]
      exact pow_dvd_pow f (by omega)
    refine ⟨newton m A u,?_,hpow.trans (newton_div ht hv),
      (double_coprime ht hi u).2.of_isCoprime_of_dvd_left hpow⟩
    rw [show B-newton m A u = (B-A)+u*(A^2-cubic m) by unfold newton; ring]
    exact dvd_add ha (dvd_mul_of_dvd_right ((dvd_pow_self f (Nat.succ_ne_zero n)).trans ht) _)

variable {L I J : Type} [Field L] [Fintype I] [Fintype J]
  {x y : I → L} {ψ : k →+* L} {u v : k[X]}

lemma Book.thicken_copies (h : Book ψ m x y f B u v)
    (ρ : J → I) {g : k[X]} (hg : g.map ψ = absc Finset.univ (fun j => x (ρ j))) :
    ∃ D u' v' : k[X], Book ψ m (fun j => x (ρ j)) (fun j => y (ρ j)) g D u' v' := by
  have hv : IsCoprime f (2*B) := IsCoprime.symm ⟨u,v,h.inverse⟩
  obtain ⟨D,hD,hd,hi⟩ := thicken h.cong hv (Fintype.card J)
  have hgf : g ∣ f^(Fintype.card J+1) := by
    have hj : g.map ψ ∣ (f.map ψ)^(Fintype.card J) := by
      rw [hg,h.abscissae]
      have hz : (∏ _ : J, absc Finset.univ x) = (absc Finset.univ x)^(Fintype.card J) := by
        rw [Finset.prod_const,Finset.card_univ]
      rw [←hz]
      apply Finset.prod_dvd_prod_of_dvd
      exact fun j _ => Finset.dvd_prod_of_mem (fun i => X-C (x i)) (Finset.mem_univ (ρ j))
    rw [←Polynomial.map_dvd_map' ψ,Polynomial.map_pow,pow_succ]
    exact dvd_mul_of_dvd_left hj _
  obtain ⟨u',v',hi'⟩ := (hi.of_isCoprime_of_dvd_left hgf).symm
  refine ⟨D,u',v',?_,?_,hgf.trans hd,hi',hg,?_⟩
  · rw [←natDegree_map_eq_of_injective ψ.injective g,hg,absc,←Lagrange.nodal_eq,
      Lagrange.natDegree_nodal,Finset.card_univ]
  · rw [←Polynomial.monic_map_iff (f:=ψ),hg,absc,←Lagrange.nodal_eq]
    exact Lagrange.nodal_monic
  intro j
  obtain ⟨q,hq⟩ := hD
  have he := congrArg (fun Z : k[X] => (Z.map ψ).eval (x (ρ j))) hq
  rw [Polynomial.map_sub,Polynomial.map_mul,h.abscissae,absc,←Lagrange.nodal_eq,
    eval_sub,eval_mul,Lagrange.eval_nodal_at_node (Finset.mem_univ (ρ j)),zero_mul] at he
  exact (h.ordinates _).trans (sub_eq_zero.mp he)

end ReciprocalSums.TraceOrbits
end

/-! The exact trace book exists for every input family, even when no nonzero trace exists. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility WeierstrassCurve
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}
variable {I : Type} [Fintype I]

open Affine
variable {d : ℕ} {F : I → Geom m} {f B u v : (cutField χ)[X]}

def TraceBook (χ : Quad ℚ) (d : ℕ) (F : I → Geom m) (f B u v : (cutField χ)[X]) : Prop :=
  ∃ (x y : repeats (entries d F) → Ω ℚ)
    (hp : ∀ i,(E (ι ℚ m)).Nonsingular (x i) (y i)),
    (∀ i, reduced (entries d F) i=Point.some (x i) (y i) (hp i)) ∧
    Book (incl χ) (fieldParam χ m) x y f B u v

theorem trace_book (ho : OrbitAt m χ d F) :
    ∃ f B u v : (cutField χ)[X], TraceBook χ d F f B u v := by
  obtain ⟨x,y,hp,hx⟩ := oriented_coords d F
  have hp₀ := fun i => (hp i).1
  have hp₁ (i) : (1:ℕ) • distinct d F i=Point.some (x i) (y i) (hp₀ i) := by
    obtain ⟨h',he⟩ := (hp i).2.2
    rw [one_smul]
    exact he
  have hxy := coordinates (distinct_stable ho) hp₀ hp₁
  obtain ⟨f,B,u,v,h⟩ := book_exists hxy hx (fun i => (hp i).2.1) hp₀
  let ρ : repeats (entries d F) → oriented (entries d F) := Sigma.fst
  have hR (i) : (1:ℕ) • reduced (entries d F) i=
      Point.some (x (ρ i)) (y (ρ i)) (hp₀ (ρ i)) := hp₁ (ρ i)
  have hs := coordinates (copies_stable ho) (x:=fun i => x (ρ i)) (y:=fun i => y (ρ i))
    (fun i => hp₀ (ρ i)) hR
  have hfix (σ : Γ ℚ) (hσ : χ σ=1) :
      (absc Finset.univ (fun i => x (ρ i))).map σ.toRingHom =
        absc Finset.univ (fun i => x (ρ i)) := by
    obtain ⟨e,he⟩ := hs σ hσ
    exact orbit_map σ.toRingHom e (fun i => (he i).1)
  obtain ⟨g,hg⟩ := coeff_fixed hfix
  obtain ⟨D,u',v',hg'⟩ := h.thicken_copies ρ hg
  refine ⟨g,D,u',v',(fun i => x (ρ i)),(fun i => y (ρ i)),(fun i => hp₀ (ρ i)),?_,hg'⟩
  exact fun i => (one_smul ℕ _).symm.trans (hR i)

def Outcome (m : ℚ) (χ : Quad ℚ) (f B u : (cutField χ)[X]) : Prop :=
  0<f.natDegree ∧ Checks (fieldParam χ m) (f.natDegree-1) (f^2) (newton (fieldParam χ m) B u)

variable [Fact p.Prime] {A : ℕ}

theorem TraceBook.exact_value (s : Sample K ε m) (hc : CompanionData A m p χ)
    (ho : OrbitAt m χ d F) (h : TraceBook χ d F f B u v) (τ : Γ ℚ) :
    Outcome m χ f B u ↔ Total τ d F≠0 := by
  obtain ⟨x,y,hp,he,hb⟩ := h
  have he' (i) : (1:ℕ) • reduced (entries d F) i = Point.some (x i) (y i) (hp i) :=
    (one_smul ℕ _).trans (he i)
  have htotal : Total τ d F=Total τ 1 (reduced (entries d F)) := by
    rw [total_double s hc ho,total_double s hc (copies_stable ho)]
    simp only [Partial,one_smul]
    exact strip_negation (entries d F)
  rw [htotal]
  constructor
  · rintro ⟨hd,hc'⟩
    rw [hb.size] at hd
    have := Fintype.card_pos_iff.mp hd
    exact (hb.exact_trace s hc (copies_stable ho) hp he' τ).mp hc'
  intro hn
  have : Nonempty (repeats (entries d F)) := by
    by_contra he₀
    have : IsEmpty (repeats (entries d F)) := not_nonempty_iff.mp he₀
    exact hn (by simp [Total])
  exact ⟨by rw [hb.size];exact Fintype.card_pos,(hb.exact_trace s hc (copies_stable ho) hp he' τ).mpr hn⟩

end ReciprocalSums.TraceOrbits
end

/-! The universal quantifier here is not vacuous: trace_book above constructs the records. -/
namespace ReciprocalSums.TraceOrbits
open Polynomial
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TraceDivisibility ReciprocalSums.IntegerRepresentation
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}

def Success (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ (n d : ℕ) (F : Fin n → Geom m), OrbitAt m χ d F ∧
    ∀ f B u v : (cutField χ)[X], TraceBook χ d F f B u v → Outcome m χ f B u

def OrbitInput (b : ℕ) (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData b m p χ ∧ Success m χ

theorem success_iff [Fact p.Prime] (s : Sample K ε m) {a : ℕ} (hc : CompanionData a m p χ) :
    Success m χ ↔ Absolute m χ := by
  constructor
  · rintro ⟨n,d,F,ho,ha⟩
    obtain ⟨τ,hτ⟩ := hc.2.2.2.2.2.1
    obtain ⟨f,B,u,v,hb⟩ := trace_book ho
    exact ⟨n,d,F,τ,hτ,ho,(hb.exact_value s hc ho τ).mp (ha f B u v hb)⟩
  rintro ⟨n,d,F,τ,_,ho,ht⟩
  exact ⟨n,d,F,ho,fun f B u v hb => (hb.exact_value s hc ho τ).mpr ht⟩

theorem input_iff (s : Sample K ε m) (b : ℕ) : OrbitInput b m ↔ RankHere m := by
  rw [←abs_selected_iff s b]
  constructor
  · rintro ⟨p,hp,χ,hc,ht⟩
    exact ⟨p,hp,χ,hc,(success_iff s hc).mp ht⟩
  rintro ⟨p,hp,χ,hc,ht⟩
  exact ⟨p,hp,χ,hc,(success_iff s hc).mpr ht⟩

theorem full_of_orbit (b : ℕ) (h : WithSample (OrbitInput b)) : Full :=
  full_of_rank (h.change fun _ _ _ s => (input_iff s b).mp)
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ok ← try
    checkClosed ``full_of_orbit ``Full
    pure true
  catch _ => pure false
  if ok then throwError "Conditional orbit theorem passed the closed gate"
  logInfo "REJECTED ReciprocalSums.TraceOrbits.full_of_orbit : Full (extra hypothesis)"
end ReciprocalSums.TraceOrbits
