import ReciprocalSums.GaloisActions.CrossGCount
import ReciprocalSums.Diophantine.InertMatrices

/-! Both signed orders are computed on the same reduced split cubic;
the two genuine fourth-torsion directions supply the two thinness tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.TateModule ReciprocalSums.Frobenius WeierstrassCurve
open ReciprocalSums.Selmer (Γ Quad ι emb_zero fixed_of_frobenius)
open ReciprocalSums.EllipticCurves.TateImage (RealConj muBar)
open ReciprocalSums.EllipticCurves.Inert (subfield from_base fixed in_fixed point signed_count Specializes
  Analyzer IdentityAt Thin thin_of_moving tors in_tors)
open G5.CTSk (act act_mul)
open scoped Classical
variable {α β : ℚ} {a p b ℓ : ℕ} {χ : Quad ℚ} {τ γ : Γ ℚ}
    {U : Axes (Geom α β)}

namespace Opposite
section Residue
variable {k : Type} [Field k] [Fact ℓ.Prime] [CharP k ℓ] {u v : ZMod ℓ}

def xOf {r t : k} : Points r t → Option k
  | .zero => none
  | .some x _ _ => some x

theorem x_of_neg {r t : k} (P : Points r t) : xOf (-P)=xOf P := by
  cases P <;> rfl

theorem same_fiber {r t : k} (P Q : Points r t) :
    xOf P=xOf Q ↔ P=Q ∨ P= -Q := by
  cases P with
  | zero => cases Q <;> simp [xOf]
  | some x y h =>
    cases Q with
    | zero =>
      change some x=none ↔ _=0 ∨ _= -(0:Points r t)
      rw [neg_zero]
      simp
    | some z w g =>
      rw [xOf,xOf,Option.some.injEq,Affine.Point.neg_some,
        Affine.Point.some.injEq,Affine.Point.some.injEq,neg_y]
      refine ⟨fun he => ?_,fun he => he.elim And.left And.left⟩
      subst z
      have he := sq_eq_sq_iff_eq_or_eq_neg.mp
        ((equation.mp h.1).trans (equation.mp g.1).symm)
      exact he.imp (fun ht => ⟨rfl,ht⟩) (fun ht => ⟨rfl,ht⟩)

theorem x_of_frob (P : Series.Space k u v) :
    xOf (Series.power k u v P)=(xOf P).map (frobenius k ℓ) := by
  cases P <;> rfl

theorem signed_x (s : fixed (Series.power k u v) ⊕ fixed (-Series.power k u v)) :
    ∃ i : Option (ZMod ℓ), i.map (subfield k)=xOf (point s) := by
  have hh : xOf (Series.power k u v (point s))=xOf (point s) := by
    cases s with
    | inl P => exact congrArg xOf (in_fixed.mp P.property)
    | inr P =>
      have hp : Series.power k u v P.val= -P.val := neg_eq_iff_eq_neg.mp (in_fixed.mp P.property)
      exact (congrArg xOf hp).trans (x_of_neg _)
  rw [x_of_frob] at hh
  cases hx : xOf (point s) with
  | none => exact ⟨none,rfl⟩
  | some x =>
    rw [hx,Option.map_some,Option.some.injEq] at hh
    obtain ⟨i,hi⟩ := fixed_of_frobenius (p:=ℓ) (x:=x) hh
    exact ⟨some i,congrArg some hi⟩

omit [Fact ℓ.Prime] in
theorem all_x [IsAlgClosed k] (hd : (E (subfield k u) (subfield k v)).Δ≠0)
    (i : Option (ZMod ℓ)) :
    ∃ P : Series.Space k u v, i.map (subfield k)=xOf P := by
  cases i with
  | none => exact ⟨0,rfl⟩
  | some i =>
    let x := subfield k i
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-subfield k u)*(x-subfield k v))
      (by decide : 0<2)
    exact ⟨.some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
      (equation.mpr hy)),rfl⟩

theorem signs_total [IsAlgClosed k] (hd : (E (subfield k u) (subfield k v)).Δ≠0) :
    Finite (fixed (Series.power k u v)) ∧ Finite (fixed (-Series.power k u v)) ∧
    Nat.card (fixed (Series.power k u v))+Nat.card (fixed (-Series.power k u v))=(ℓ+1)*2 := by
  choose label hl using fun s : fixed (Series.power k u v) ⊕ fixed (-Series.power k u v) => signed_x s
  rw [show ℓ+1=Fintype.card (Option (ZMod ℓ)) by rw [Fintype.card_option,ZMod.card]]
  apply signed_count label
  intro i
  obtain ⟨P,hP⟩ := all_x hd i
  refine ⟨P,?_,?_⟩
  · rw [←same_fiber,x_of_frob,←hP]
    cases i with
    | none => rfl
    | some i => exact congrArg some (from_base k i)
  · intro s
    rw [←same_fiber,←hP,←hl s]
    exact (Option.map_injective (subfield k (ℓ:=ℓ)).injective).eq_iff.symm

end Residue
variable {G : Type*} [AddCommGroup G] {F : G →+ G} {f : Geom α β →+ G}

theorem two (h : Specializes f) (s : RadicalFrame α β) : Nat.card (tors G 2)=4 := by
  have hc : Nat.card {X : Geom α β // X+X=0}=4 :=
    torsion_card (emb_zero (s.pos.trans s.lt).ne') (emb_zero s.pos.ne') ((ι ℚ).injective.ne s.lt.ne')
  have he (X : {X : Geom α β // X+X=0}) : f X.val ∈ tors G 2 := by
    rw [in_tors,two_smul,←map_add,X.property,map_zero]
  let e : {X : Geom α β // X+X=0} → tors G 2 := fun X => ⟨_,he X⟩
  rw [←hc]
  symm
  apply Nat.card_eq_of_bijective e
  refine ⟨?_,?_⟩
  · intro x y hxy
    apply Subtype.ext
    rw [←sub_eq_zero]
    exact h.injects _ (by rw [smul_sub,two_smul,two_smul,x.property,y.property,sub_zero])
      (by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val hxy)
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,hxy⟩ := h.lifts y hy
    rw [two_smul] at hx
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

theorem fixed_two (h : Specializes f) (s : RadicalFrame α β)
    (hh : ∀ x, f (act (stable α β) γ x)=F (f x)) (x : G) (hx : (2:ℕ) • x=0) :
    F x=x := by
  obtain ⟨y,hy,rfl⟩ := h.lifts x hx
  rw [two_smul] at hy
  rw [←hh,geom_fixed_of_two (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' _ hy γ]

theorem identity (h : Specializes f) (s : RadicalFrame α β)
    (aux : Auxiliary U χ τ p a b ℓ γ) (hh : ∀ x, f (act (stable α β) γ x)=F (f x)) :
    IdentityAt F a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := h.lift_tors (geom_frame (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne').half _ _ hx
  rw [←hh,←hh,←act_mul,←pow_two,aux.fixed y hy]

theorem signs (h : Specializes f) (s : RadicalFrame α β)
    (real : RealConj τ) (ha : 2≤a) (aux : Auxiliary U χ τ p a b ℓ γ)
    (hh : ∀ x, f (act (stable α β) γ x)=F (f x)) :
    Thin (fixed F) ∧ Thin (fixed (-F)) := by
  obtain ⟨V,hV⟩ := s.four real
  let P := V.P.point 2
  let Q := V.Q.point 2
  have hP : P+P=V.P.point 1 := V.P.step 1
  have hQ : Q+Q=V.Q.point 1 := V.Q.step 1
  have hP' : act (stable α β) τ P=P+V.P.point 1 := hV.1.1
  have hQ' : act (stable α β) τ Q=Q := hV.1.2
  have h₀ : (2:ℕ) • V.P.point 1=0 := by rw [two_smul]; exact V.span.p2
  have h₁ : (2:ℕ) • V.Q.point 1=0 := by rw [two_smul]; exact V.span.q2
  have p4 : (4:ℕ) • P=0 := by rw [show (4:ℕ)=2*2 by rfl,←smul_smul,two_smul ℕ P,hP,h₀]
  have q4 : (4:ℕ) • Q=0 := by rw [show (4:ℕ)=2*2 by rfl,←smul_smul,two_smul ℕ Q,hQ,h₁]
  have hc (X : Geom α β) (hX : (4:ℕ) • X=0) : F (f X)=f (act (stable α β) τ X) := by
    have hd : (4:ℕ) ∣ 2^a := Nat.pow_dvd_pow 2 ha
    rw [←hh,close_action aux.close _ (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hX) hd))]
  refine ⟨thin_of_moving (two h s) (fixed_two h s hh) (P:=f P) (by rw [←map_nsmul,p4,map_zero]) ?_,
    thin_of_moving (two h s) ?_ (P:=f Q) (by rw [←map_nsmul,q4,map_zero]) ?_⟩
  · rw [hc P p4,hP',map_add]
    intro he
    have hzero := add_left_cancel (he.trans (add_zero _).symm)
    exact V.span.pn (h.injects _ h₀ hzero)
  · intro x hx
    rw [AddMonoidHom.neg_apply,fixed_two h s hh x hx]
    rw [two_smul] at hx
    exact (eq_neg_of_add_eq_zero_left hx).symm
  · rw [AddMonoidHom.neg_apply,hc Q q4,hQ']
    intro he
    have hzero : f (V.Q.point 1)=0 := by
      rw [←hQ,map_add]
      exact neg_eq_iff_add_eq_zero.mp he
    exact V.span.qn (h.injects _ h₁ hzero)

end Opposite
variable {k : Type} [Field k] [Fact ℓ.Prime] [CharP k ℓ] {ρ : ZI →+* k}

theorem Reduction.analysis [IsAlgClosed k] {f : Geom α β →+ fiber α β ℓ k}
    (h : Reduction α β ℓ ρ γ f) (s : RadicalFrame α β)
    (aux : Counted U χ τ p a b ℓ γ) (real : RealConj τ) (ha : 2≤a)
    {r t : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (ht : Series.pointTrace (E α β) ℓ=2^a*t) :
    Analyzer (Series.power k (muBar α ℓ) (muBar β ℓ)) a r t := by
  obtain ⟨hp,hm⟩ := Opposite.signs h.special s real ha aux.toAuxiliary h.frobenius
  obtain ⟨fp,fm,hs⟩ := Opposite.signs_total (good_fiber k aux.good)
  rw [aux.traceEq] at ht
  rw [fixed_points] at hs
  change Nat.card (Points (muBar α ℓ) (muBar β ℓ)) +
    Nat.card (fixed (-Series.power k (muBar α ℓ) (muBar β ℓ))) = (ℓ+1)*2 at hs
  unfold pointCount at ht
  refine ⟨⟨fp,hp,?_⟩,⟨fm,hm,?_⟩,Opposite.identity h.special s aux.toAuxiliary h.frobenius⟩
  · rw [fixed_points,mul_sub,←hr,←ht]
    omega
  · rw [mul_add,←hr,←ht]
    omega

end ReciprocalSums.CrossPrime.Triad
