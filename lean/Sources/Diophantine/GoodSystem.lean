import DotsGoodDiagram
import ReceiverNormQ

/-! Red80a. A ring of convergent integral series and a genuine two-stage
specialization diagram. We use the entire upper half-plane after
z ↦ Dz: all the expansions here are integral homogeneous coordinates,
not coordinate ratios across their poles. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open Center.Receiver.CM.QSeries.Wheel UpperHalfPlane Filter Function
open scoped Classical Topology
variable {S S' : Type} [CommRing S] [CommRing S']
    {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

def analytic (e : S →+* ℂ) : Subring (PowerSeries S × (ℍ → ℂ)) where
  carrier := {x | QAt x.2 (PowerSeries.map e x.1)}
  zero_mem' := by
    change QAt (fun _ : ℍ => (0:ℂ)) (PowerSeries.map e 0)
    rw [map_zero]
    simpa using QAt.const 0
  one_mem' := by
    change QAt (fun _ : ℍ => (1:ℂ)) (PowerSeries.map e 1)
    rw [map_one]
    simpa using QAt.const 1
  add_mem' := by
    intro a b ha hb
    change QAt (a.2+b.2) (PowerSeries.map e (a.1+b.1))
    rw [map_add]
    exact QAt.add ha hb
  mul_mem' := by
    intro a b ha hb
    change QAt (a.2*b.2) (PowerSeries.map e (a.1*b.1))
    rw [map_mul]
    exact QAt.mul ha hb
  neg_mem' := by
    intro a ha
    change QAt (-a.2) (PowerSeries.map e (-a.1))
    rw [map_neg]
    change QAt a.2 (PowerSeries.map e a.1) at ha
    intro z
    simpa only [map_neg,Pi.neg_apply,neg_mul] using (ha z).neg

namespace analytic
variable {e : S →+* ℂ} {π : S →+* k}

def formal (e : S →+* ℂ) : analytic e →+* PowerSeries S :=
  (RingHom.fst _ _).comp (analytic e).subtype

def evalZ (e : S →+* ℂ) (z : ℍ) : analytic e →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp ((RingHom.snd _ _).comp (analytic e).subtype)

def fixed (e : S →+* ℂ) (x : S) : analytic e :=
  ⟨(PowerSeries.C x,fun _ => e x),by
    change QAt (fun _ => e x) (PowerSeries.map e (PowerSeries.C x))
    rw [PowerSeries.map_C]
    exact QAt.const _⟩

lemma series_at (a : analytic e) : QAt (fun z => evalZ e z a)
    (PowerSeries.map e (formal e a)) := a.2

lemma limit (a : analytic e) :
    Tendsto (fun z => evalZ e z a) atImInfty
      (𝓝 (e (PowerSeries.constantCoeff (formal e a)))) := by
  have h := tendsto_atImInfty_of_hasSum_qExpansion
    (c:=fun i => PowerSeries.coeff i (PowerSeries.map e (formal e a))) one_pos
    (show ∀ z : ℍ, HasSum (fun i => PowerSeries.coeff i (PowerSeries.map e (formal e a)) •
      (Periodic.qParam 1 z)^i) (evalZ e z a) from series_at a)
  simpa only [PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply] using h

def reduce (e : S →+* ℂ) (π : S →+* k) : analytic e →+* PowerSeries k :=
  (PowerSeries.map π).comp (formal e)

def close (e : S →+* ℂ) (π : S →+* k) : analytic e →+* k :=
  PowerSeries.constantCoeff.comp (reduce e π)

lemma closes (a : analytic e) : close e π a=π (PowerSeries.constantCoeff (formal e a)) := by
  change PowerSeries.constantCoeff (PowerSeries.map π (formal e a)) = _
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma unique (he : Injective e) (a : analytic e)
    (h : ∀ᶠ z : ℍ in atImInfty, evalZ e z a=0) : formal e a=0 :=
  PowerSeries.map_injective e he (((series_at a).zero_of_eventually h).trans (map_zero _).symm)

def test (he : Injective e) (π : S →+* k) (m : S)
    {c : ℂ} {u : k} {v : K} (hc : e m=c) (hu : π m=u)
    (hv : algebraMap (PowerSeries k) K (PowerSeries.C u)=v) :
    Diagram (analytic e) ℍ c u v where
  par := fixed e m
  loc := atImInfty
  read := evalZ e
  base := close e π
  gen := (algebraMap (PowerSeries k) K).comp (reduce e π)
  read_par := fun _ => hc
  base_par := by
    rw [closes]
    change π (PowerSeries.constantCoeff (PowerSeries.C m))=u
    rwa [PowerSeries.constantCoeff_C]
  gen_par := by
    change algebraMap (PowerSeries k) K (PowerSeries.map π (PowerSeries.C m))=v
    rwa [PowerSeries.map_C,hu]
  open_ne := by
    intro r hr
    rw [closes] at hr
    have hne : e (PowerSeries.constantCoeff (formal e r))≠0 := by
      intro h
      have e₁ := he (h.trans (map_zero e).symm)
      exact hr (by rw [e₁,map_zero])
    exact (limit r).eventually_ne hne
  gen_ne := by
    intro r hr h
    have h' := IsFractionRing.injective (PowerSeries k) K
      (show algebraMap (PowerSeries k) K (reduce e π r)=algebraMap (PowerSeries k) K 0
        from h.trans (map_zero _).symm)
    exact hr (show PowerSeries.constantCoeff (reduce e π r)=0 by rw [h',map_zero])
  rigid := by
    intro r hr
    change algebraMap (PowerSeries k) K (PowerSeries.map π (formal e r))=0
    rw [unique he r hr,map_zero,map_zero]

end analytic
end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.analytic.unique
#print axioms DotsCurve.FrobProof.Triples.analytic.test
end

/-! Red80b. Passing from genuine homogeneous expansions through the
simultaneous centre to an affine point over a *field*.  The Y-unit
property, rather than a derivative or a truncated formal group,
controls the first order in the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open WeierstrassCurve Filter UpperHalfPlane
open scoped Classical

variable {R F k K Z : Type} [CommRing R] [Field F] [Field k] [Field K]
  {c : F} {u : k} {v : K} {A : Coord R}

lemma specialize (D : Diagram R Z c u v) {f : Z → Points c}
    (h : ∀ᶠ z in D.loc, Shows (D.read z ∘ A) (f z))
    (P : Points u) (hp : Shows (D.base ∘ A) P) :
    ∃ Q : Points v, Realizes D A f P Q := by
  refine ⟨Projective.Point.toAffine (model v) (D.gen ∘ A),h,hp,?_,rfl⟩
  have he (z : Z) (hz : Shows (D.read z ∘ A) (f z)) :
      D.read z (MvPolynomial.eval A (model D.par).polynomial)=0 := by
    have hh := hz.ns.1
    rw [show model c=Projective.map (model D.par) (D.read z) by rw [change_model,D.read_par],
      Projective.Equation,Projective.map_polynomial,
      MvPolynomial.eval_map,←MvPolynomial.eval₂_comp] at hh
    exact hh
  have hq := hp.ns
  rw [show model u=Projective.map (model D.par) D.base by rw [change_model,D.base_par]] at hq
  rw [show model v=Projective.map (model D.par) D.gen by rw [change_model,D.gen_par]]
  unfold Projective.Nonsingular at hq ⊢
  simp only [Projective.Equation, Projective.map_polynomial, Projective.map_polynomialX,
    Projective.map_polynomialY, Projective.map_polynomialZ,
    MvPolynomial.eval_map,←MvPolynomial.eval₂_comp] at hq ⊢
  exact ⟨D.rigid _ (h.mono he),hq.2.imp (D.gen_ne _) (Or.imp (D.gen_ne _) (D.gen_ne _))⟩

lemma origin {X : Coord k} (hx : X 0=0) (hy : X 1≠0) (hz : X 2=0) :
    Shows X (0:Points u) := by
  refine ⟨?_,Projective.Point.toAffine_of_Z_eq_zero hz⟩
  refine (Projective.nonsingular_of_Z_eq_zero hz).mpr ⟨?_,Or.inr ?_⟩
  · rw [Projective.equation_of_Z_eq_zero hz,hx]
    exact zero_pow (by decide : 3≠0)
  · simpa only [hx,mul_zero,zero_mul,zero_pow (by decide : 2≠0),add_zero,sub_zero]
      using pow_ne_zero 2 hy

section Field
open PowerSeries Inert
variable [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K]

theorem lens {P : Points v} {A : Coord k⟦X⟧}
    (h : Shows (algebraMap k⟦X⟧ K ∘ A) P) (hy : constantCoeff (A 1)≠0) :
    ∃ f : k⟦X⟧, f.order=(A 0).order ∧ tau P=algebraMap k⟦X⟧ K f := by
  obtain ⟨y,he⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hy)
  have hn : (algebraMap k⟦X⟧ K ∘ A) 1 ≠ 0 := by
    rw [Function.comp_apply,←he]
    exact (y.isUnit.map _).ne_zero
  refine ⟨-(A 0) * ↑y⁻¹,?_,?_⟩
  · have ho : (↑y⁻¹:k⟦X⟧).order = 0 := order_zero_of_isUnit (y⁻¹).isUnit
    rw [order_mul,order_neg,ho,add_zero]
  · rw [h.tangent hn,Function.comp_apply,Function.comp_apply,←he,map_mul,map_neg]
    apply (div_eq_iff (y.isUnit.map (algebraMap k⟦X⟧ K)).ne_zero).mpr
    rw [mul_assoc,←map_mul,Units.inv_mul,map_one,mul_one]

variable {p : ℕ} [Fact p.Prime] [CharP K p] {w : ZMod p}

theorem at_base {P : Fiber K w} {A : Coord k⟦X⟧}
    (h : Shows (algebraMap k⟦X⟧ K ∘ A) P)
    (hx : constantCoeff (A 0)=0) (hy : constantCoeff (A 1)≠0) :
    Tiny k P := by
  intro hP
  obtain ⟨f,hf,he⟩ := lens h hy
  refine ⟨f,?_,order_ne_zero_iff_constCoeff_eq_zero.mp ?_,he⟩
  · have hn : A 1 ≠ 0 := fun hh => hy (by rw [hh,map_zero])
    have hz := h.not_x hP ((map_ne_zero_iff _ (IsFractionRing.injective k⟦X⟧ K)).mpr hn)
    intro hz'
    have tx : A 0=0 := order_eq_top.mp (by rw [←hf,hz',order_zero])
    exact hz (by rw [Function.comp_apply,tx,map_zero])
  · rw [hf]
    exact order_ne_zero_iff_constCoeff_eq_zero.mpr hx

theorem leading {P : Fiber K w} {A : Coord k⟦X⟧}
    (h : Shows (algebraMap k⟦X⟧ K ∘ A) P)
    (hy : constantCoeff (A 1)≠0)
    {d : ℕ} (hd : 0<d) (hp : d<p) (hx : (A 0).order=d) : First k P := by
  obtain ⟨f,hf,he⟩ := lens h hy
  exact ⟨f,d,hd,hp,hf.trans hx,he⟩
end Field

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.specialize
#print axioms DotsCurve.FrobProof.Triples.at_base
#print axioms DotsCurve.FrobProof.Triples.leading
end

/-! Red80c. Restriction across w=s^p does NOT use injectivity of a
specialized derivative.  The Z coordinate of a primitive word vanishes
as a whole power series. Reading every p-th coefficient suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open Center.Receiver.CM.QSeries.Wheel UpperHalfPlane Filter Function
open scoped Classical

variable {S : Type} [CommRing S] {k K : Type} [Field k] [Field K]
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    {e : S →+* ℂ} {π : S →+* k} {c : ℂ} {u : k} {v : K}

/-- A simultaneous specialization, with genuine readout on ℍ. -/
structure System (e : S →+* ℂ) (π : S →+* k) (c : ℂ) (u : k) (v : K) where
  injective : Injective e
  par : S
  complex : e par=c
  residual : π par=u
  generic : algebraMap (PowerSeries k) K (PowerSeries.C u)=v

namespace System
open analytic
variable (D : System e π c u v) {F : ℍ → Points c} {Q : Points v}

abbrev diagram : Diagram (analytic e) ℍ c u v :=
  analytic.test D.injective π D.par D.complex D.residual D.generic

lemma reads {A : Coord (analytic e)} (h : Realizes D.diagram A F 0 Q) :
    Shows (algebraMap (PowerSeries k) K ∘ (reduce e π ∘ A)) Q := h.reduced

lemma tiny {p : ℕ} [Fact p.Prime] [CharP K p] {w : ZMod p}
    (B : System e π c u (Inert.subfield K w))
    {P : Inert.Fiber K w} (h : Pass B.diagram F P) : Tiny k P := by
  obtain ⟨A,hA⟩ := h
  exact at_base (B.reads hA) hA.centre.at_zero.1 hA.centre.at_zero.2.1

def stretch (r : ℕ) [Fact r.Prime] (a : analytic e) : analytic e :=
  ⟨(PowerSeries.expand r (Fact.out:r.Prime).ne_zero (formal e a),
    fun z => evalZ e (tile r none z) a),by
     change QAt ((fun z => evalZ e z a) ∘ tile r none)
       (PowerSeries.map e (PowerSeries.expand r (Fact.out:r.Prime).ne_zero (formal e a)))
     rw [PowerSeries.map_expand]
     exact (series_at a).expand⟩

lemma reduce_stretch (r : ℕ) [Fact r.Prime] (a : analytic e) :
    reduce e π (stretch r a) =
      PowerSeries.expand r (Fact.out:r.Prime).ne_zero (reduce e π a) :=
  PowerSeries.map_expand .. 

lemma close_stretch (r : ℕ) [Fact r.Prime] (a : analytic e) :
    close e π (stretch r a) = close e π a := by
  change PowerSeries.constantCoeff (reduce e π (stretch r a)) =
    PowerSeries.constantCoeff (reduce e π a)
  rw [reduce_stretch,PowerSeries.constantCoeff_expand]

theorem pull_zero (r : ℕ) [Fact r.Prime] (ht : Anchor D.diagram)
    (h : Pass D.diagram F Q) (hz : Pass D.diagram (F ∘ tile r none) 0) : Q=0 := by
  obtain ⟨A,hA⟩ := h
  have hs : ∀ᶠ z in D.diagram.loc,
      Shows (D.diagram.read z ∘ (stretch r ∘ A)) ((F ∘ tile r none) z) :=
    (tile_tendsto (r:=r) none).eventually hA.tail
  have he : D.diagram.base ∘ (stretch r ∘ A) = D.diagram.base ∘ A :=
    funext fun i => close_stretch (π:=π) r (A i)
  obtain ⟨P,hP⟩ := specialize D.diagram (A:=stretch r ∘ A) hs 0
    (by rw [he];exact hA.centre)
  have hp : P=0 := Pass.unique (D:=D.diagram) ⟨_,hP⟩ hz ht EventuallyEq.rfl
  have hx := (D.reads hP).z.mpr hp
  apply (D.reads hA).z.mp
  change algebraMap (PowerSeries k) K (reduce e π (stretch r (A 2)))=0 at hx
  have hf := IsFractionRing.injective (PowerSeries k) K (hx.trans (map_zero _).symm)
  rw [reduce_stretch] at hf
  have he : reduce e π (A 2)=0 := by
    apply PowerSeries.ext
    intro n
    have eq := congrArg (PowerSeries.coeff (r*n)) hf
    rw [PowerSeries.coeff_expand_mul,map_zero] at eq
    rwa [map_zero]
  change algebraMap (PowerSeries k) K (reduce e π (A 2))=0
  rw [he,map_zero]

end System
end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.System.tiny
#print axioms DotsCurve.FrobProof.Triples.System.pull_zero
end
