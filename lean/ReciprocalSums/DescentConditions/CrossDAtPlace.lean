import ReciprocalSums.DescentConditions.CrossDCleanFrob
import ReciprocalSums.LevelStructures.CrossKBPut
import ReciprocalSums.DescentConditions.CrossDUniform

/-! A single chosen embedding carries every dyadic torsion level.
The inertia and Frobenius identities are on the same local cubic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.EllipticCurves.Tower OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace Filter MulAction
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise

open ReciprocalSums.Shear WeierstrassCurve
open ReciprocalSums.Selmer (emb_zero)
open ReciprocalSums.CrossPrime.Triad.Bank (put put_act put_injective)
section
theorem full_frame {k:Type} [Field k] [CharZero k] {α β:k} (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    ReciprocalSums.Shear.Frame (geomTor ha hb hab 1 (-1)) (geomTor ha hb hab (-1) 1) := by
  simp only [geomTor,tor1n,torn1]
  refine ⟨halve (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab),
    t0_double _ _ _,t1_double _ _ _,Affine.Point.some_ne_zero _,Affine.Point.some_ne_zero _,?_,?_⟩
  · intro h
    rw [T₀,Ta,Affine.Point.some.injEq] at h
    exact emb_zero ha h.1.symm
  intro P hP
  obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) P hP
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp [t01]

theorem bare_axes {k:Type} [Field k] [CharZero k] {α β:k}
    (ha:α≠0) (hb:β≠0) (hab:α≠β):Nonempty (Axes (Geom α β)):=
  axes_of_frame (full_frame ha hb hab)
end

variable {α β:ℚ}
section
variable (ha:α≠0) (hb:β≠0) (hab:α≠β)
include ha hb hab in
theorem lift_label (b:GI) (p:ℕ) [Fact p.Prime] (e:ℕ) (P:Geom (α:ℚ_[p]) (β:ℚ_[p])) (hp:(2:ℕ)^e • P=0) :
    ∃X:Geom α β, (2:ℕ)^e • X=0 ∧ put α β p b X=P:=by
  have h:Specializes (put α β p b):=by
    constructor
    · intro x _ hx
      apply put_injective α β p b
      rw [hx,map_zero]
    intro y hy
    rw [two_smul] at hy
    let T:={x:Geom α β//x+x=0}
    let U:={x:Geom (α:ℚ_[p]) (β:ℚ_[p])//x+x=0}
    have ht:Nat.card T=4:=torsion_card (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)
    have hu:Nat.card U=4:=torsion_card (emb_zero (Rat.cast_ne_zero.mpr ha))
      (emb_zero (Rat.cast_ne_zero.mpr hb)) ((ι ℚ_[p]).injective.ne (Rat.cast_injective.ne hab))
    letI : Finite T:=Nat.finite_of_card_ne_zero (ht.trans_ne (by decide))
    letI : Finite U:=Nat.finite_of_card_ne_zero (hu.trans_ne (by decide))
    let f:T→U:=fun x=>⟨put α β p b x.val,by rw [←map_add,x.property,map_zero]⟩
    have hb':Function.Bijective f:=(Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun x y h=>Subtype.ext (put_injective α β p b (congrArg Subtype.val h)),ht.trans hu.symm⟩
    obtain ⟨w,hw⟩:=hb'.2 ⟨y,hy⟩
    exact ⟨w.val,(two_smul ℕ w.val).trans w.property,congrArg Subtype.val hw⟩
  exact h.lift_tors (halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)) e P hp

end
variable {p e:ℕ} [hp:Fact p.Prime]

theorem sample_at (s:RadicalFrame α β) :
    (α:ℚ_[p])≠0 ∧ (β:ℚ_[p])≠0 ∧ (α:ℚ_[p])≠(β:ℚ_[p]) :=
  ⟨Rat.cast_ne_zero.mpr (s.pos.trans s.lt).ne', Rat.cast_ne_zero.mpr s.pos.ne',
    Rat.cast_injective.ne s.lt.ne'⟩

theorem exact_inertia (s:RadicalFrame α β) (b:GI) (t:Γ ℚ_[p])
    (ht:AtInertia p (atVertex p b t)) (_h₂:2<p) (ho:¬p∣Geometry.bad α β)
    (x:Vect (α:ℚ_[p]) (β:ℚ_[p]) e) : vectors _ _ e t x=x:=by
  obtain ⟨X,hX,h⟩:=lift_label (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' b p e x.val x.property
  have hv:=congrArg (put α β p b) (Geometry.at_odd s ho ht X hX)
  rw [put_act,h] at hv
  exact Subtype.ext hv

theorem exact_local (s:RadicalFrame α β) (b:GI) (f:Γ ℚ_[p])
    (hf:AbsoluteFrob p (atVertex p b f)) (h₂:2<p) (ho:¬p∣Geometry.bad α β)
    (x:Vect (α:ℚ_[p]) (β:ℚ_[p]) e) :
    vectors _ _ e f (vectors _ _ e f x)-Series.pointTrace (E α β) p • vectors _ _ e f x+p • x=0:=by
  obtain ⟨X,hX,h⟩:=lift_label (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' b p e x.val x.property
  have hh:=Clean.true_frob (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' hf h₂ ho e X hX
  have hv:=congrArg (put α β p b) hh
  rw [map_add,map_zsmul,map_zsmul,put_act,put_act,h,natCast_zsmul] at hv
  apply Subtype.ext
  change G5.CTSk.act (stable (α:ℚ_[p]) (β:ℚ_[p])) f
    (G5.CTSk.act (stable (α:ℚ_[p]) (β:ℚ_[p])) f x.val)-
    Series.pointTrace (E α β) p • G5.CTSk.act (stable (α:ℚ_[p]) (β:ℚ_[p])) f x.val+
      p • x.val=0
  rw [sub_add_eq_add_sub]
  exact sub_eq_zero.mpr hv

end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
