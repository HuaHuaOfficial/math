import ReciprocalSums.Descent.Norms.Gate

/-! A single *fixed* bad reduction polynomial. Its coefficients do not
depend on the CM field, any of the labels, or the dyadic height. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open Polynomial Filter IsUltrametricDist Tate Cascade
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
local notation "k" => ZMod 2
variable {N n h:ℕ} {A:Type}

def tests (N n:ℕ) : Submonoid (room N) where
  carrier := {x | ∃ P:ℤ[X], P.map (Int.castRingHom k) ≠ 0 ∧
    eval₂RingHom (Int.castRingHom _) (live N n) P = x}
  one_mem' := ⟨1,by rw [Polynomial.map_one]; exact one_ne_zero,map_one _⟩
  mul_mem' := by
    rintro x y ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    exact ⟨P*Q,by rw [Polynomial.map_mul];exact mul_ne_zero hP hQ,map_mul _ _ _⟩

namespace Scene
variable (W:Scene N A)

def lineSet (n:ℕ) := (tests N n).map W.cut

section generic
variable (D:Type) [CommRing D] [Algebra W.cutRing D] [IsLocalization (W.lineSet n) D]
include W D

theorem eliminate (hN:N=n*2^h) (hn:Odd n)
    (hv:∀d,d*2∣N → ∀ᶠ t in W.l,
      ‖W.atZ t (live N (d*2))-(W.atZ t (live N d))^2‖≤1/2)
    {b:room N} (hb:light N b≠0) :
    ∃ (P:ℤ[X]) (y:room N), P.map (Int.castRingHom k) ≠ 0 ∧
      ∀ᶠ t in W.l,
      ‖P.eval₂ (Int.castRingHom K₂) (W.atZ t (live N n))-W.atZ t b*W.atZ t y‖ ≤ 1/2 := by
  let f : room N →+* D := (algebraMap W.cutRing D).comp W.cut
  have htwo : (2:D) = 0 := by
    have hh : W.cut 2=0 := (W.cut_zero _).mpr <|
      Eventually.of_forall fun t => by rw [map_ofNat,two_norm]
    rw [←map_ofNat f 2]
    dsimp only [f,RingHom.comp_apply]
    rw [hh,map_zero]
  have hker : RingHom.ker (Int.castRingHom k) ≤ RingHom.ker (Int.castRingHom D) := by
    intro a ha
    have ha' : (a:k)=0 := RingHom.mem_ker.mp ha
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha'
    refine RingHom.mem_ker.mpr ?_
    change (a:D)=0
    rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,htwo,zero_mul]
  let ι : k→+*D := (Int.castRingHom k).liftOfSurjective ZMod.intCast_surjective
    ⟨Int.castRingHom D,hker⟩
  have hgen (p:k[X]) (hp:p≠0) : IsUnit (at₀ ι (f (live N n)) p) := by
    obtain ⟨q,rfl⟩ := proxy_onto p
    rw [←RingHom.comp_apply,proxying,RingHom.comp_apply]
    have hup (x:room N) (hx:x∈tests N n) : IsUnit (f x) :=
      IsLocalization.map_units D (⟨W.cut x,x,hx,rfl⟩ : W.lineSet n)
    exact hup _ ⟨q,hp,rfl⟩
  have hs (d:ℕ) (hd:d*2∣N) : f (live N (d*2))=(f (live N d))^2 := by
    apply sub_eq_zero.mp
    have hh : W.cut (live N (d*2)-(live N d)^2)=0 :=
      (W.cut_zero _).mpr (by simpa only [map_sub,map_pow] using hv d hd)
    rw [←map_pow,←map_sub]
    dsimp only [f,RingHom.comp_apply]
    rw [hh,map_zero]
  have hx := (transport hN hn f ι hgen hs b).2 hb
  obtain ⟨_,⟨z,⟨P,hP,hz⟩,rfl⟩,v,he⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (S:=D) (M:=W.lineSet n)).mp hx
  subst z
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨P,y,hP,?_⟩
  have hh : W.cut (eval₂RingHom (Int.castRingHom _) (live N n) P-b*y)=0 := by
    rw [map_sub,map_mul,sub_eq_zero]
    exact he.trans (congrArg (fun a => W.cut b*a) hy.symm)
  filter_upwards [(W.cut_zero _).mp hh] with t ht
  have hnat : (W.atZ t).comp (eval₂RingHom (Int.castRingHom _) (live N n)) =
      eval₂RingHom (Int.castRingHom _) (W.atZ t (live N n)) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,coe_eval₂RingHom,eval₂_X]
  rw [map_sub,map_mul,←RingHom.comp_apply,hnat,coe_eval₂RingHom] at ht
  exact ht
end generic
end Scene

theorem exceptional (hN:N=n*2^h) (hn:Odd n) {b:room N} (hb:light N b≠0) :
    ∃P:ℤ[X], P.map (Int.castRingHom k) ≠ 0 ∧ ∀ f:room N →+* K₂,
    (∀x,‖f x‖≤1) → (∀d,d*2∣N→‖f (live N (d*2))-(f (live N d))^2‖≤1/2) →
    ‖f b‖<1 → ‖P.eval₂ (Int.castRingHom K₂) (f (live N n))‖<1 := by
  let E := {f:room N →+* K₂ // (∀x,‖f x‖≤1) ∧
    ∀d,d*2∣N→‖f (live N (d*2))-(f (live N d))^2‖≤1/2}
  let W : Scene N E := ⟨⊤,fun t => t.val,fun x =>
    Eventually.of_forall (fun t => t.property.1 x)⟩
  obtain ⟨P,y,hP,hy⟩ := W.eliminate (Localization (W.lineSet n)) hN hn
    (fun d hd => Eventually.of_forall fun t => t.property.2 d hd) hb
  refine ⟨P,hP,?_⟩
  intro f hf hv hbad
  have ht : ‖P.eval₂ (Int.castRingHom K₂) (f (live N n))-f b*f y‖≤1/2 :=
    (eventually_top.mp hy) ⟨f,hf,hv⟩
  have hle := norm_add_le_max (P.eval₂ (Int.castRingHom K₂) (f (live N n))-f b*f y) (f b*f y)
  rw [sub_add_cancel] at hle
  refine hle.trans_lt (max_lt (ht.trans_lt (by norm_num)) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf y)).trans_lt hbad

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
