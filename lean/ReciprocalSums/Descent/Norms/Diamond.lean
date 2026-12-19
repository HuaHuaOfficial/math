import ReciprocalSums.Descent.Norms.Pane

/-! Complete any rectangular corner in the odd cyclic divisors.  No root
in an arbitrary (possibly nonreduced) target ring is excluded by dividing
a difference there. A formal gcd is forced to be linear instead. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
open Polynomial Spoke
open scoped Classical
local notation "k" => ZMod 2
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r s d : ℕ} {H W : BP} {B : Type} [CommRing B]

theorem star (e : Equation r H) (f : Equation s W) (hd : d≠0) :
    ∃ V : Finset T, V.card=r ∧ ∀ t∈V,
      (H.map ((clock s f.prime.ne_zero 1).comp (pane (d*s*r)))).eval t=0 ∧
      (W.map ((clock s f.prime.ne_zero 1).comp (pane d))).eval t≠0 := by
  let n := d*s^2
  have hs := f.prime.ne_zero
  have hr := e.prime.ne_zero
  have hn : n≠0 := mul_ne_zero hd (pow_ne_zero _ hs)
  have hlt : d<n := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hd) (one_lt_pow₀ f.prime.one_lt (by decide))
  obtain ⟨ζ,hζ⟩ := angular r e.odd
  obtain ⟨ξ,hξ⟩ := angular s f.odd
  let t i := clock n hn 1 (route r ζ i)
  have ht : Function.Injective t := (clock_inj hn one_ne_zero).comp (route_inj e.prime hζ)
  let j : Option (Fin r) := some ⟨0,e.prime.pos⟩
  let U := (Finset.univ : Finset (Option (Fin r))).erase j
  refine ⟨U.image t,?_,?_⟩
  · rw [Finset.card_image_of_injective _ ht,show U=Finset.univ.erase j from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_option,Fintype.card_fin,
      Nat.add_sub_cancel]
  intro a ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  have hhigh : (clock s hs 1).comp (pane (d*s*r)) = (clock n hn 1).comp (pane r) := by
    rw [turn hs (mul_ne_zero (mul_ne_zero hd hs) hr),turn hn hr,
      show s*(d*s*r)=n*r by dsimp [n];ring]
  have hlow : (clock s hs 1).comp (pane d) = (clock d hd 1).comp (pane s) := by
    rw [turn hs hd,turn hd hs,mul_comm s d]
  rw [hhigh,hlow]
  refine ⟨(e.classify (clock n hn 1) (clock_inj hn one_ne_zero) hζ _).mpr ⟨u,rfl⟩,?_⟩
  intro hz
  obtain ⟨v,hv⟩ := (f.classify (clock d hd 1) (clock_inj hd one_ne_zero) hξ _).mp hz
  cases v with
  | some l =>
    have hl := congrArg (PowerSeries.coeff d) hv
    have hnil : PowerSeries.coeff d (t u)=0 := PowerSeries.coeff_expand_of_not_dvd n hn _ (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd) hlt)
    rw [hnil,route,clock_rot,ray hd,one_mul] at hl
    exact pow_ne_zero _ (hξ.ne_zero hs) hl.symm
  | none =>
    have hj : t j = clock d hd 1 (route s ξ none) := by
      dsimp only [t,j,route]
      rw [clock_rot,clock_base hd (pow_ne_zero _ hs),pow_zero,one_pow,one_mul]
    exact (Finset.mem_erase.mp hu).1 (ht (hv.trans hj.symm))

namespace Port
variable (P : Port T B)

theorem diamond (e : Equation r H) (f : Equation s W)
    (hd : d≠0) (ι : k →+* B) {u v w : B}
    (hu : P.ties (one d) u)
    (hw : P.ties (one (d*s*r)) w)
    (hvw : (modAt H ι w).eval v=0)
    (hvu : (modAt W ι u).eval v=0) :
    ∃ Q : Port T B, P.rolls Q ∧ Q.ties (one (d*s)) v ∧
      ∀ U : Subring T, P.src≤U → one (d*s)∈U → Q.src≤U := by
  obtain ⟨a,ha,ha'⟩ := hw
  obtain ⟨b,hb,hb'⟩ := hu
  obtain ⟨V,hV,hv⟩ := star e f hd
  let σ := clock s f.prime.ne_zero 1
  let φ := σ.comp P.src.subtype
  have hφ : Function.Injective φ := (clock_inj f.prime.ne_zero one_ne_zero).comp Subtype.val_injective
  have hds := mul_ne_zero hd f.prime.ne_zero
  have hdsr := mul_ne_zero hds e.prime.ne_zero
  have hg := P.parcel_deg e a ha hdsr
  have hg0 : P.parcel H a≠0 := fun h => by rw [h,natDegree_zero] at hg;omega
  refine P.resolve φ hφ _ _ (P.parcel H a) (P.parcel W b) hg0 ?_ ?_ ?_ ?_ V ?_ ?_
  · rw [coe_eval₂RingHom,←eval_map,P.parcel_base a ha hdsr]
    exact from_high e hds
  · rw [coe_eval₂RingHom,←eval_map,P.parcel_base b hb hd]
    exact from_low f hd
  · rw [coe_eval₂RingHom,←eval_map,P.parcel_value a ι,ha']
    exact hvw
  · rw [coe_eval₂RingHom,←eval_map,P.parcel_value b ι,hb']
    exact hvu
  · rw [hg,hV]
  intro t ht
  simp only [coe_eval₂RingHom]
  rw [←eval_map,←eval_map,show φ=σ.comp P.src.subtype from rfl,←Polynomial.map_map,
      ←Polynomial.map_map,P.parcel_base a ha hdsr,P.parcel_base b hb hd,Polynomial.map_map,Polynomial.map_map]
  exact hv t ht
end Port
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
