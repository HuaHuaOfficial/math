import ReciprocalSums.TameSymbols.Unramified

/-!
# First coefficient of a conjugation-invariant tame quadratic action

Conjugation swaps the two primary classes. Among nontrivial strict
classes only the rational radical remains fixed.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.Arithmetic.Scalar (Classes classMap classPush bitMap slot restrict_class)
open scoped Classical
variable {K : Type} [Field K] [CharZero K]
    {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {F G : K →+* ℚ_[2]} {q : Γ K → ZMod 2}
    {s : K →+* K}

def ExtendsBar (A : Type) [CommRing A] [IsDomain A] [Algebra.IsQuadraticExtension ℤ A]
    [Algebra A K] (s : K →+* K) : Prop :=
  ∀ y : A, s (algebraMap A K y)=algebraMap A K (bar A y)

omit [CharZero A] [CharZero K] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem extends_bar : ∃ s : K →+* K, ExtendsBar A s := by
  let u := (algebraMap A K).comp (bar A)
  have hu : Function.Injective u := (IsFractionRing.injective A K).comp
    (show Function.LeftInverse (bar A) (bar A) from bar_bar).injective
  exact ⟨IsFractionRing.lift hu,fun y => IsFractionRing.lift_algebraMap hu y⟩

omit [CharZero A] [CharZero K] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem bar_class (hs : ExtendsBar A s) (hx : x≠0) (hy : bar A x≠0) :
    classPush s (elem K hx)=elem K hy ∧ classPush s (elem K hy)=elem K hx := by
  have h₁ : Units.map s.toMonoidHom (unitOf K hx)=unitOf K hy := Units.ext (hs x)
  have h₂ : Units.map s.toMonoidHom (unitOf K hy)=unitOf K hx := by
    apply Units.ext
    change s (algebraMap A K (bar A x))=algebraMap A K x
    rw [hs (bar A x),bar_bar]
  simp only [elem,ReciprocalSums.Arithmetic.Scalar.classPush_mk,h₁,h₂,and_self]

theorem linear_rational (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:A)∣x-1)
    (hns : ¬IsSquare (f (bar A x))) (hfg : Conjugate A F G)
    (hq : CharOn ⊤ q) (hsp : SupportedBit f q) (hf : AtMostUr F q) (hg : AtMostUr G q)
    (hs : ExtendsBar A s) (hsq : ∀ σ, q (resGal s σ)=q σ)
    (hne : ∃ σ, q σ≠0) {χ : Quad K} (hχ : Cuts (r:K) χ) :
    ∀ σ, q σ=bits χ σ := by
  obtain ⟨z,hz⟩ := bits_class hq
  have hz' : z ∈ tameStrict f F := by
    refine ⟨hsp z hz,?_⟩
    change classPush F z=1
    apply (bits_trivial _).mp
    intro σ
    rw [←bits_restrict,←hz]
    exact ur_vanish hd hm hd7 hδ hw hn hx hu hns hfg hq hsp hf hg σ
  have he : classPush s z=z := by
    apply (squareEquiv K).injective
    rw [←restrict_class]
    apply bits_ext
    intro σ
    change bits (squareEquiv K z) (resGal s σ)=bits (squareEquiv K z) σ
    rw [←hz,←hz,hsq]
  have h₁ := generator_ne (P:=place f) hx
  have h₂ := generator_ne (P:=place (f.comp (bar A))) (bar_generator hx)
  obtain ⟨h₃,h₄⟩ := bar_class hs h₁ h₂
  obtain ⟨ha,hb,hpa,hqa,hpb,hqb⟩ := generator_pair hn hx hu hns F
  have hne' : elem K h₁≠elem K h₂ := fun h => hpa ((congrArg (V (place f)) h).trans hpb)
  rcases strict_four (ReciprocalSums.Arithmetic.Scalar.any_embedding hd hm hd7 hδ hw F).1 ha hb hpa hqa hpb hqb hz'
    with h|h|h|h
  · obtain ⟨σ,hσ⟩ := hne
    exact (hσ ((hz σ).trans ((bits_trivial z).mpr h σ))).elim
  · rw [h] at he
    exact (hne' (he.symm.trans h₃)).elim
  · rw [h] at he
    exact (hne' (h₄.symm.trans he)).elim
  have hrz := h.trans (product_class K h₁ h₂ hn hN)
  have hχ' : squareEquiv K z=χ := by
    rw [hrz]
    exact ((cuts_character (rUnit K r)).eq_iff hχ).mpr
      (by change IsSquare ((r:K)/r);rw [div_self hχ.ne];exact IsSquare.one)
  exact fun σ => (hz σ).trans (by rw [hχ'])

end ReciprocalSums.TameSymbols
