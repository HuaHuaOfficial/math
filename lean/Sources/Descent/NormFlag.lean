import ReceiverNormStalk

/-! The dyadic branch and the full primitive cusp certificate.  In the
generic stalk the transverse factor of the two-isogeny relation is a unit.
Hence each doubled-index generator already equals the precise Frobenius
lift modulo 2, even in a target with nilpotents. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Polynomial Spoke Sheet Cascade
open scoped Classical
local notation "I" => PowerSeries ℤ
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {N n r d h : ℕ} {B:Type} [CommRing B]

theorem col_doubled (hd:d≠0) : col (d*2)=(col d)^2 := by
  rw [Nat.mul_comm,←col_mul (by decide : 2≠0) hd,square]

theorem fold_spec (x:S) :
    Spoke.pair x (x^2)=(spec x).comp (evalRingHom ((X:k[X])^2)) := by
  apply Polynomial.ringHom_ext'
  · apply DFunLike.ext
    intro a
    simp only [RingHom.comp_apply,pair_C,coe_evalRingHom,eval_C]
  rw [pair_X,RingHom.comp_apply,coe_evalRingHom,eval_X,map_pow,spec_X]

theorem large (hd:d≠0) {G:BP} (hg:Spoke.pair reducedJ (col 2) G≠0) :
    Spoke.pair (col d) (col (d*2)) G≠0 := by
  rw [col_doubled hd,fold_spec,RingHom.comp_apply]
  have hc : col 2=reducedJ^2 := by rw [col,dite_eq_left (by decide : 2≠0),square]
  rw [hc,fold_spec,RingHom.comp_apply] at hg
  intro hz
  exact hg ((congrArg (spec reducedJ) (spec_col hd (hz.trans (map_zero _).symm))).trans (map_zero _))

def twinAt (ι:k→+*B) (x y:B) : BP→+*B := eval₂RingHom (at₀ ι x) y

theorem transfer (f:room N→+*B) (ι:k→+*B) (x y:room N) (g:Polynomial (Polynomial ℤ)) :
    twinAt ι (f x) (f y) (g.map proxy)=f (applyAt x y g) := by
  rw [twinAt,coe_eval₂RingHom,eval₂_map,proxying]
  rw [←RingHom.comp_apply f (applyAt x y),apply_natural]
  have hh : f.comp (eval₂RingHom (Int.castRingHom _) x) =
      eval₂RingHom (Int.castRingHom _) (f x) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,coe_eval₂RingHom,eval₂_X]
  rw [hh];rfl

theorem square_at (hN:N≠0) (h:d*2∣N) (f : room N→+*B) (ι:k→+*B)
    (hu : ∀ G:BP, Spoke.pair reducedJ (col 2) G≠0 →
      IsUnit (twinAt ι (f (live N d)) (f (live N (d*2))) G)) :
    f (live N (d*2))=(f (live N d))^2 := by
  have hd:= dvd_trans (dvd_mul_right d 2) h
  obtain ⟨b,e,hb,-⟩ := stride Nat.prime_two (ne_zero_of_dvd_ne_zero hN hd)
  have hv := reduce_val f (split_eq (live_eq hd) (live_eq h) hb)
  rw [split_map _ _ _ ι,modAt,eval_map] at hv
  change twinAt ι (f (live N d)) (f (live N (d*2))) (sheet (fun j i => (b j i:k)))=0 at hv
  obtain ⟨G,he,hg⟩ := simple e
  rw [he,map_mul,map_sub] at hv
  have huge := hu G hg
  have hx := huge.mul_left_inj.mp (hv.trans (zero_mul _).symm)
  simp only [twinAt,coe_eval₂RingHom,eval₂_X,eval₂_C,map_pow,at₀_X] at hx
  exact sub_eq_zero.mp hx

theorem on_room {P:room N→Prop}
    (gen : ∀ d, d∣N → P (live N d))
    (zero : P 0) (one : P 1)
    (add : ∀ x y, P x → P y → P (x+y))
    (neg : ∀ x, P x → P (-x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (x : room N) : P x := by
  refine Subring.closure_induction (s:={u:I | ∃ d, d∣N ∧ u=axis d})
    (p:=fun x h => P ⟨x,h⟩) ?_ zero one
    (fun x y hx hy => add ⟨x,hx⟩ ⟨y,hy⟩)
    (fun x hx => neg ⟨x,hx⟩)
    (fun x y hx hy => mul ⟨x,hx⟩ ⟨y,hy⟩) x.property
  rintro _ ⟨d,hd,rfl⟩
  have hh := gen d hd
  rw [live,dite_eq_left hd] at hh
  exact hh

theorem connect (hN:N=n*2^h) (hn:Odd n) (f:room N→+*B) (ι:k→+*B)
    (hgen : ∀ a:k[X], a≠0 → IsUnit (at₀ ι (f (live N n)) a))
    (hvert : ∀ d, d*2∣N → f (live N (d*2))=(f (live N d))^2) :
    ∃ P:Port T B, ∀ x:room N, P.ties (emb (light N x)) (f x) := by
  have hn' : N≠0 := by rw [hN];exact mul_ne_zero (odd_nz hn) (pow_ne_zero _ (by decide))
  have hd : n∣N := by rw [hN];exact dvd_mul_right _ _
  obtain ⟨P,-,hP⟩ := (pathway hn' hn hd f ι hgen).all
  refine ⟨P,on_room ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdiv
      have hd' := ne_zero_of_dvd_ne_zero hn' hdiv
      by_cases hc:2∣d
      · obtain ⟨u,hu⟩ := hc
        rw [Nat.mul_comm] at hu
        subst d
        have h₀ := left_ne_zero_of_mul hd'
        have h₁ := dvd_trans (dvd_mul_right u 2) hdiv
        have ht := ih u (by omega) h₁
        rw [light_eq hn' hdiv,col_doubled h₀,←light_eq hn' h₁,map_pow,hvert u hdiv]
        obtain ⟨x,hx,hy⟩ := ht
        exact ⟨x^2,by rw [map_pow,hx],by rw [map_pow,hy]⟩
      have hut := Nat.prime_two.coprime_iff_not_dvd.mpr hc
      have hu : d∣n := (hut.symm.pow_right h).dvd_of_dvd_mul_right (by rwa [←hN])
      rw [light_eq hn' hdiv,←bare hd']
      exact hP d hu
  · exact ⟨0,by rw [map_zero,map_zero,map_zero],by rw [map_zero,map_zero]⟩
  · exact ⟨1,by rw [map_one,map_one,map_one],by rw [map_one,map_one]⟩
  · rintro x y ⟨t,ht,ht'⟩ ⟨u,hu,hu'⟩
    exact ⟨t+u,by simp only [map_add,ht,hu],by simp only [map_add,ht',hu']⟩
  · rintro x ⟨t,ht,ht'⟩
    exact ⟨-t,by simp only [map_neg,ht],by simp only [map_neg,ht']⟩
  · rintro x y ⟨t,ht,ht'⟩ ⟨u,hu,hu'⟩
    exact ⟨t*u,by simp only [map_mul,ht,hu],by simp only [map_mul,ht',hu']⟩

theorem transport (hN:N=n*2^h) (hn:Odd n) (f:room N→+*B) (ι:k→+*B)
    (hgen : ∀ a:k[X], a≠0 → IsUnit (at₀ ι (f (live N n)) a))
    (hvert : ∀ d, d*2∣N → f (live N (d*2))=(f (live N d))^2) (x:room N) :
    (light N x=0 → f x=0) ∧ (light N x≠0 → IsUnit (f x)) := by
  obtain ⟨P,hP⟩ := connect hN hn f ι hgen hvert
  obtain ⟨t,ht,hy⟩ := hP x
  rw [←hy]
  constructor
  · intro hx
    have hz : t=0 := Subtype.ext (ht.trans (by rw [hx,map_zero];rfl))
    rw [hz,map_zero]
  intro hx
  apply P.unit
  intro hz
  apply hx
  apply emb_inj
  rw [←ht,hz,map_zero,map_zero]

section Specialize
-- Keep the localization generic so reduction of the algebra operations
-- never unfolds the concrete Ore localization quotient.
variable (D:Type) [CommRing D] [Algebra (quotient N) D] [IsLocalization (denom N) D]

include D in
theorem harvest (hN:N=n*2^h) (hn:Odd n) {x:room N} (hx:light N x=0) :
    ∃ a b:room N, light N a≠0 ∧ a*x=2*b := by
  have hn' : N≠0 := by rw [hN];exact mul_ne_zero (odd_nz hn) (pow_ne_zero _ (by decide))
  have hd : n∣N := by rw [hN];exact dvd_mul_right _ _
  let f : room N →+* D := (algebraMap (quotient N) D).comp (res N)
  have htwo : (2:D) = 0 := by
    rw [←map_ofNat f 2]
    dsimp only [f,RingHom.comp_apply]
    rw [(res_zero _).mpr (dvd_refl _),map_zero]
  have hker : RingHom.ker (Int.castRingHom k) ≤ RingHom.ker (Int.castRingHom D) := by
    intro a ha
    have ha' : (a:k)=0 := RingHom.mem_ker.mp ha
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha'
    refine RingHom.mem_ker.mpr ?_
    change (a:D)=0
    rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,htwo,zero_mul]
  let ι : k→+*D := (Int.castRingHom k).liftOfSurjective ZMod.intCast_surjective
    ⟨Int.castRingHom D,hker⟩
  have hup {p:room N} (hp : light N p≠0) : IsUnit (f p) :=
    IsLocalization.map_units D (⟨res N p,p,hp,rfl⟩ : denom N)
  have hgen (p:k[X]) (hp:p≠0) : IsUnit (at₀ ι (f (live N n)) p) := by
    obtain ⟨q,rfl⟩ := proxy_onto p
    rw [←RingHom.comp_apply,proxying,RingHom.comp_apply]
    apply hup
    rw [←RingHom.comp_apply,←proxying _ PowerSeries.C,RingHom.comp_apply,light_eq hn' hd]
    exact fun hz => hp (spec_col (odd_nz hn) (hz.trans (map_zero _).symm))
  have hs (d:ℕ) (hd:d*2∣N) : f (live N (d*2))=(f (live N d))^2 := by
    refine square_at hn' hd f ι ?_
    intro G hg
    have hd' := dvd_trans (dvd_mul_right d 2) hd
    obtain ⟨g,rfl⟩ := Polynomial.map_surjective proxy proxy_onto G
    rw [transfer]
    apply hup
    rw [←transfer _ PowerSeries.C,light_eq hn' hd',light_eq hn' hd]
    exact large (ne_zero_of_dvd_ne_zero hn' hd') hg
  have h₀ := (transport hN hn f ι hgen hs x).1 hx
  obtain ⟨⟨_,p,hp,rfl⟩,hz⟩ :=
    (IsLocalization.map_eq_zero_iff (denom N) D (res N x)).mp h₀
  change res N p*res N x=0 at hz
  rw [←map_mul,res_zero] at hz
  exact ⟨p,hz.choose,hp,hz.choose_spec⟩
end Specialize

set_option maxHeartbeats 280000 in
theorem saturate (hN:N=n*2^h) (hn:Odd n) {x:room N} (hx:light N x=0) :
    ∃ a b:room N, light N a≠0 ∧ a*x=2*b := by
  exact harvest (N:=N) (box N) hN hn hx

#print axioms square_at
#print axioms transport
#print axioms saturate
end DotsCurve.Center.Receiver.CM.QSeries.Quay
