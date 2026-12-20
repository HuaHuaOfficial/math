import ReciprocalSums.WeilPairing.Motion
import ReciprocalSums.GaloisActions.CrossGTrace
import ReciprocalSums.LevelStructures.CrossKBPut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ ι Ω emb_zero Quad Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.Shear WeierstrassCurve
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Good (store inc drop Sp spec rat_place)
open ReciprocalSums.EllipticCurves.Inert (Specializes)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.WeilPairing.Moving (Compatible reduced_base loc cut_exponent geometric_place)
open ReciprocalSums.DescentCohomology.Bank (Cap)
open OddBound Filter ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
variable {α β:ℚ} {r:ℕ} [hr:Fact r.Prime] {γ:Γ ℚ}

variable {k:Type} [Field k] [CharP k r] {ρ:ZI→+*k}
theorem finite_fix {u t:ZMod r} {X:Geom α β} {Q:Series.Space k u t}
    (hp:Compatible r ρ) (h:Carries ρ X Q)
    (hf:∀g:Γ ℚ_[r], G5.CTSk.act (stable (α:ℚ_[r]) (β:ℚ_[r])) g (put α β r 1 X)=
      put α β r 1 X) : Series.power k u t Q=Q:=by
  have he (P:Geom α β) : put α β r 1 P=(diagram α β).r (vertex r) P:=by
    change (diagram α β).r (vertex r) ((diagram α β).ρ ((1:Γ ℚ)⁻¹) P) = _
    rw [inv_one,(diagram α β).one]
  simp only [he] at hf
  obtain ⟨v,hi,hd,hi',hd'⟩:=h
  subst X Q
  unfold toPoint at hf ⊢
  by_cases hc:(drop ρ ∘ v) 2=0
  · rw [Projective.Point.toAffine_of_Z_eq_zero hc]
    rfl
  have ha:(inc ρ ∘ v) 2≠0:=by
    intro hz
    have hv:v 2=0:=Subtype.ext hz
    exact hc (by rw [Function.comp_apply,hv,map_zero])
  rw [Projective.Point.toAffine_of_Z_ne_zero hd hc]
  simp only [Projective.Point.toAffine_of_Z_ne_zero hi ha] at hf
  let xy : Geom (α:ℚ_[r]) (β:ℚ_[r]) → PadicAlgCl r × PadicAlgCl r
    | .zero => (0,0)
    | .some x y _ => (x,y)
  have hs (i:Fin 3) : Sp ρ ((inc ρ ∘ v) i / (inc ρ ∘ v) 2)
      ((drop ρ ∘ v) i / (drop ρ ∘ v) 2) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (spec ρ (v i)).mul ((spec ρ (v 2)).inv hc)
  apply (Affine.Point.some.injEq ..).mpr
  exact ⟨reduced_base hp (hs 0) (fun g=>congrArg (fun P=>(xy P).1) (hf g)),
    reduced_base hp (hs 1) (fun g=>congrArg (fun P=>(xy P).2) (hf g))⟩

variable (ha:α≠0) (hb:β≠0) (hab:α≠β)
include ha hb hab in
theorem lift_at (p:ℕ) [Fact p.Prime] (e:ℕ) (P:Geom (α:ℚ_[p]) (β:ℚ_[p])) (hp:(2:ℕ)^e • P=0) :
    ∃X:Geom α β, (2:ℕ)^e • X=0 ∧ put α β p 1 X=P:=by
  have h:Specializes (put α β p 1):=by
    constructor
    · intro x _ hx
      apply put_injective α β p 1
      rw [hx,map_zero]
    intro y hy
    rw [two_smul] at hy
    let T:={x:Geom α β//x+x=0}
    let U:={x:Geom (α:ℚ_[p]) (β:ℚ_[p])//x+x=0}
    have ht:Nat.card T=4:=torsion_card (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)
    have hu:Nat.card U=4:=torsion_card (emb_zero (Rat.cast_ne_zero.mpr ha))
      (emb_zero (Rat.cast_ne_zero.mpr hb)) ((ι ℚ_[p]).injective.ne (Rat.cast_injective.ne hab))
    let _ : Finite T:=Nat.finite_of_card_ne_zero (ht.trans_ne (by decide))
    let _ : Finite U:=Nat.finite_of_card_ne_zero (hu.trans_ne (by decide))
    let f:T→U:=fun x=>⟨put α β p 1 x.val,by rw [←map_add,x.property,map_zero]⟩
    have hb':Function.Bijective f:=(Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun x y h=>Subtype.ext (put_injective α β p 1 (congrArg Subtype.val h)),ht.trans hu.symm⟩
    obtain ⟨w,hw⟩:=hb'.2 ⟨y,hy⟩
    exact ⟨w.val,(two_smul ℕ w.val).trans w.property,congrArg Subtype.val hw⟩
  exact h.lift_tors (halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)) e P hp

end ReciprocalSums.CrossPrime.Triad.Bank
end
