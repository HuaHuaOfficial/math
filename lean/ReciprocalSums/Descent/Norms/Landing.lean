import ReciprocalSums.Descent.Norms.Gate
import ReciprocalSums.Descent.Norms.Cusp
import ReciprocalSums.CMForms.CMDirect
import ReciprocalSums.CMForms.CMGauss

/-! The actual M projected at the two j coordinates read in the square level.
No geometric integrality or normalization of M is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open Wheel UpperHalfPlane Filter Function Return Return.Landing
open scoped Topology Classical
local notation "CP" => PowerSeries ℂ
local notation "K₂" => ℂ_[2]
variable {N:ℕ} {z:ℍ} {M:Model} {m δ:ℚ}

def apron (N:ℕ) := live N 1 * live N N

theorem initial_chart (hN:N≠0) (hz:regular N z) :
    atChart hN hz (live N 1)=chartFn z := by
  rw [atChart_live hN hz (one_dvd _)]
  congr 1
  apply UpperHalfPlane.ext
  rw [scale_value,Nat.cast_one,one_mul]

theorem whole (hN:N≠0) (hz:regular N z) (d:ℕ) (hd:d∣N) :
    atChart hN hz (live N d) ≠ 0 := by
  rw [atChart_live hN hz hd]
  exact div_ne_zero (ModularForm.discriminant_ne_zero _) (pow_ne_zero _ (hz d hd (ne_zero_of_dvd_ne_zero hN hd)))

theorem apron_ne (hN:N≠0) (hz:regular N z) :
    atChart hN hz (apron N) ≠ 0 := by
  rw [apron,map_mul]
  exact mul_ne_zero (whole hN hz _ (one_dvd _)) (whole hN hz _ (dvd_refl _))

theorem recover (hN:1<N) (hz:regular N z) (i:Fin 2) :
    atChart (show N≠0 by omega) hz (apron N) * bothJ hN z i =
      atChart (show N≠0 by omega) hz (if i=0 then live N N else live N 1) := by
  let h := (show N≠0 by omega)
  have t : ∀ w:ℍ, chartFn w≠0 → chartFn w * jj w = 1 := by
    intro w hw
    have eq : jj w = (chartFn w)⁻¹ := by rw [jj,chartFn,inv_div]
    rw [eq,mul_inv_cancel₀ hw]
  have a := whole h hz 1 (one_dvd _)
  have b := whole h hz N (dvd_refl _)
  rw [initial_chart] at a
  have c : atChart h hz (live N N) = chartFn (otherZ hN z) :=
    atChart_live h hz (dvd_refl _)
  rw [c] at b
  fin_cases i
  · change atChart h hz (live N 1 * live N N) * jj z = atChart h hz (live N N)
    rw [map_mul,initial_chart,mul_right_comm,t _ a,one_mul]
  change atChart h hz (live N 1 * live N N) * jj (otherZ hN z) = atChart h hz (live N 1)
  rw [map_mul,c,mul_assoc,t _ b,mul_one]

theorem clearing (hN:1<N) (P:MvPolynomial (Fin 2) ℤ) :
    ∃ e:ℕ, ∃ x:room N, ∀(z:ℍ) (hz:regular N z),
      atChart (show N≠0 by omega) hz x =
        (atChart (show N≠0 by omega) hz (apron N))^e *
        MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (bothJ hN z) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,c,fun z hz => ?_⟩
    rw [map_intCast,pow_zero,one_mul,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom]
  | add P Q hP hQ =>
    obtain ⟨e,x,hx⟩ := hP
    obtain ⟨d,y,hy⟩ := hQ
    refine ⟨e+d, x*(apron N)^d+y*(apron N)^e, fun z hz => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hx,hy,pow_add,map_add]
    ring
  | mul_X P i hP =>
    obtain ⟨e,x,hx⟩ := hP
    refine ⟨e+1,x*(if i=0 then live N N else live N 1),fun z hz => ?_⟩
    rw [map_mul,← recover hN,hx,map_mul,MvPolynomial.eval₂Hom_X',pow_succ]
    ring

theorem pair_clear (hN:1<N) (M:Model) :
    ∃ e:ℕ, ∃ x y:room N, ∀(z:ℍ) (hz:regular N z),
      let f := atChart (show N≠0 by omega) hz
      f x = (f (apron N))^e * Landing.chart M N z 0 ∧
      f y = (f (apron N))^e * Landing.chart M N z 1 := by
  obtain ⟨e,x,hx⟩ := clearing hN (M 0)
  obtain ⟨d,y,hy⟩ := clearing hN (M 1)
  refine ⟨e+d,x*(apron N)^d,y*(apron N)^e,?_⟩
  intro t ht
  dsimp only
  rw [chart_val M hN t,map_mul,map_mul,map_pow,map_pow,hx,hy,pow_add]
  unfold coords
  constructor <;> ring

def scalar (M:Model) (N:ℕ) (δ:ℚ) (z:ℍ) :=
   (-Landing.chart M N z 0/Landing.chart M N z 1)/(δ:ℂ)

theorem clear_model (hN:1<N) (M:Model) (hd:δ≠0) :
    ∃ x y:room N, ∀(z:ℍ) (hz:regular N z), Landing.chart M N z 1 ≠ 0 →
      let f := atChart (show N≠0 by omega) hz
      f y ≠ 0 ∧ f x=f y*scalar M N δ z := by
  obtain ⟨e,x,y,he⟩ := pair_clear hN M
  refine ⟨(- (δ.den:room N))*x,(δ.num:room N)*y,?_⟩
  intro t ht hv
  have hδ : (δ.num:ℂ)≠0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hd)
  have hδ' : (δ.den:ℂ)≠0 := Nat.cast_ne_zero.mpr δ.den_nz
  dsimp only
  rw [map_mul,map_intCast,map_mul,map_neg,map_natCast,(he _ ht).1,(he _ ht).2]
  constructor
  · exact mul_ne_zero hδ (mul_ne_zero (pow_ne_zero _ (apron_ne (by omega) ht)) hv)
  rw [scalar,Rat.cast_def]
  field_simp

theorem rational_germ (hN:1<N) {U:CP} (hd:δ≠0)
    (hU : Tail (scalar M N δ) U)
    (hn : ∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 1≠0) :
    ∃ x y:room N, y≠0 ∧ cp N x=cp N y*U ∧
      ∀(z:ℍ) (hz:regular N z), Landing.chart M N z 1 ≠ 0 →
        atChart (show N≠0 by omega) hz x =
          atChart (show N≠0 by omega) hz y*scalar M N δ z := by
  obtain ⟨x,y,hxy⟩ := clear_model hN M hd
  have hreg := ready N (by omega)
  obtain ⟨z,hz,hn'⟩ := (hreg.and hn).exists
  refine ⟨x,y,fun h => (hxy z hz hn').1 (by rw [h,map_zero]),?_,fun z hz hv => (hxy z hz hv).2⟩
  apply Tail.splice hreg (supports_chart (by omega) x).choose_spec
    (supports_chart (by omega) y).choose_spec hU
  filter_upwards [hreg,hn] with z hz hv
  exact (hxy z hz hv).2

-- The formal identity is checked over ℂ, transferred first to ℚ and
-- then to ℚ₂.  No map between the two analytic topologies is used.
theorem descend {x y:room N} {Q:PowerSeries ℚ} {W:PowerSeries ℤ_[2]}
    (h : cp N x=cp N y*PowerSeries.map (algebraMap ℚ ℂ) Q)
    (hw : PowerSeries.map (algebraMap ℚ ℚ_[2]) Q =
      PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) W) :
    dark N x=dark N y*W := by
  let f (K:Type) [CommRing K] := (PowerSeries.map (algebraMap ℤ K)).comp (room N).subtype
  have base {K L:Type} [CommRing K] [CommRing L] (g:K→+*L) (u:room N) :
      PowerSeries.map g (f K u)=f L u := by
    dsimp only [f,RingHom.comp_apply]
    rw [←RingHom.comp_apply,←PowerSeries.map_comp,
      show g.comp (algebraMap ℤ K) = algebraMap ℤ L by exact Subsingleton.elim _ _]
  have hQ : f ℚ x=f ℚ y*Q := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [map_mul,base,base]
    exact h
  apply PowerSeries.map_injective (algebraMap ℤ_[2] ℚ_[2]) (fun _ _ h => Subtype.ext h)
  change PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) (f ℤ_[2] x) =
    PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) (f ℤ_[2] y * W)
  rw [map_mul,base,base,←hw,←base (algebraMap ℚ ℚ_[2]),←base (algebraMap ℚ ℚ_[2]),
    hQ,map_mul]

variable {L:PeriodPair} {a d:ℂ} (D:ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d)

def Match (M:Model) (m δ:ℚ) (N:ℕ) : Prop := ∀ᶠ z:ℍ in atImInfty,
    Landing.chart M N z 2≠0 ∧
    Landing.chart M N z 0=Landing.chart M N z 2 * WP.x L a d (arg m N 0 ((δ:ℂ)/D.r) z) ∧
    Landing.chart M N z 1=Landing.chart M N z 2 * D.y (arg m N 0 ((δ:ℂ)/D.r) z)

theorem deflate (hd:δ≠0) (h:Match D M m δ N) :
    (∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 1≠0) ∧
    (∀ᶠ z:ℍ in atImInfty, scalar M N δ z=reading D m N 0 δ (qt z)) := by
  have hδ : (δ:ℂ)≠0 := Rat.cast_ne_zero.mpr hd
  have ht : ∀ᶠ z:ℍ in atImInfty, Yreg D m N 0 δ (qt z)≠0 :=
    (qt_zero.mono_right nhdsWithin_le_nhds).eventually
      ((Y_analytic D m (allow_zero N) hd).continuousAt.eventually_ne
      (by rw [Y_zero _ _ (allow_zero N),div_ne_zero_iff]; exact ⟨neg_ne_zero.mpr one_ne_zero,
          pow_ne_zero _ hδ⟩))
  apply eventually_and.mp
  filter_upwards [h,ht,qt_zero.eventually (punctured D m (allow_zero N) hd)]
    with z h he hδz
  rw [lens_y _ hδz] at he
  have hv : D.y (arg m N 0 ((δ:ℂ)/D.r) z)≠0 := right_ne_zero_of_mul he
  refine ⟨by rw [h.2.2];exact mul_ne_zero h.1 hv,?_⟩
  rw [scalar,h.2.1,h.2.2,reading_chart _ hδz]
  change (-(Landing.chart M N z 2 * WP.x L a d (arg m N 0 ((δ:ℂ)/D.r) z)) /
    (Landing.chart M N z 2 * D.y (arg m N 0 ((δ:ℂ)/D.r) z))) / (δ:ℂ) =
    -WP.x L a d (arg m N 0 ((δ:ℂ)/D.r) z) / ((δ:ℂ)*D.y (arg m N 0 ((δ:ℂ)/D.r) z))
  have hz := h.1
  field_simp

theorem start (hN:1<N) (support:supports m N) (hm:‖1-(m:ℚ_[2])‖<1)
    (he:WP.lam L a d=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match D M m δ N) :
    ∃(x y:room N) (W:PowerSeries ℤ_[2]), y≠0 ∧ dark N x=dark N y*W ∧
      PowerSeries.map PadicInt.toZMod W=deprived N ∧
      (∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 1≠0) ∧
      ∀(z:ℍ) (hz:regular N z), Landing.chart M N z 1 ≠ 0 →
        atChart (show N≠0 by omega) hz x =
          atChart (show N≠0 by omega) hz y*scalar M N δ z := by
  have hz : N≠0 := by omega
  have h2 := support 2 Nat.prime_two (bad_even m)
  obtain ⟨Q,W,hQ,hw,hc⟩ := DyadicJet.true_shadow D he hz h2 hd hm hδ
  obtain ⟨hn,ht⟩ := deflate D hd h
  have ha := Tail.analytic (p:=PowerSeries.map (algebraMap ℚ ℂ) Q)
    (reading_analytic D m (allow_zero N) hd)
    (fun j => by rw [PowerSeries.coeff_map]; exact (hQ j).1.symm)
  have htail : Tail (scalar M N δ) (PowerSeries.map (algebraMap ℚ ℂ) Q) := by
    filter_upwards [ha,ht] with z ha ht
    have hqt : qt z = Periodic.qParam 1 z := by
      simp only [qt,Periodic.qParam,Complex.ofReal_one,div_one]
    rw [ht,hqt]
    exact ha
  obtain ⟨x,y,hy,heq,hg⟩ := rational_germ hN hd htail hn
  exact ⟨x,y,W,hy,descend heq hw,hc.trans (QSeries.compare support hz),hn,hg⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay

end

/-! Uniform pullback along every marked CM fibre, under the same embedding σ.
The level filter quantifies over all the varying label and basis choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate UpperHalfPlane Filter IsUltrametricDist Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {N:ℕ} {z:ℍ} {σ:ℂ→+*K₂} {P:Polynomial ℤ} {c:ℝ}

theorem tether {k d:ℕ} (ho:Odd d) :
    scaleZ (2^k*d) (mul_ne_zero (pow_ne_zero _ (by decide)) ho.pos.ne') z = stretch z k d ho := by
  apply UpperHalfPlane.ext
  rw [scale_value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem all_norm (hv:Vertical σ N z P c) (d:ℕ) (hd:d∣N) (he:d≠0) :
    ‖σ (chartFn (scaleZ d he z))‖=1 := by
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd he
  rw [tether hu]
  exact hv.1 _ _ hu hd

theorem all_regular (hv:Vertical σ N z P c) : regular N z := by
  intro d hd he hh
  have ht := all_norm hv d hd he
  rw [chartFn,hh,zero_pow (by decide : 3≠0),div_zero,map_zero,norm_zero] at ht
  exact zero_ne_one ht

def place (σ:ℂ→+*K₂) (N:ℕ) [NeZero N] (z:ℍ) : room N →+* K₂ :=
  if hz:regular N z then σ.comp (atChart (NeZero.ne _) hz)
  else (Int.castRingHom K₂).comp (PowerSeries.constantCoeff.comp (room N).subtype)

theorem place_live [NeZero N] (hz:regular N z) (σ:ℂ→+*K₂) {d:ℕ} (hd:d∣N) :
    place σ N z (live N d) = σ (chartFn (scaleZ d (ne_zero_of_dvd_ne_zero (NeZero.ne _) hd) z)) := by
  rw [place,dite_eq_left hz,RingHom.comp_apply,atChart_live _ _ hd]

theorem small [NeZero N] (hv:Vertical σ N z P c) (x:room N) :
    ‖place σ N z x‖≤1 := by
  induction x using on_room with
  | gen d hd =>
    rw [place_live (all_regular hv) σ hd]
    exact (all_norm hv d hd _).le
  | zero => simp
  | one => simp
  | add x y hx hy =>
    rw [map_add]
    exact (norm_add_le_max _ _).trans (max_le hx hy)
  | mul x y hx hy =>
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  | neg x hx => rwa [map_neg,norm_neg]

theorem rise [NeZero N] (hv:Vertical σ N z P c) (d:ℕ) (hd:d*2∣N) :
    ‖place σ N z (live N (d*2))-(place σ N z (live N d))^2‖≤1/2 := by
  have hz := all_regular hv
  have h := dvd_trans (dvd_mul_right d 2) hd
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (ne_zero_of_dvd_ne_zero (NeZero.ne N) h)
  rw [show 2^k*u*2=2^(k+1)*u by ring] at hd ⊢
  rw [place_live hz σ hd,place_live hz σ h,tether hu,tether hu]
  exact (hv.2.1 k u hu hd).trans (by norm_num)

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p:ℕ} {f:Form p N} (o:Oriented A f) {π : A→+*ZMod N} [NeZero N]
    (S:DyadicAt p π)

def levels : Filter ℍ where
  sets := {U₀ | ∃ k:ℕ, ∀ n:ℕ, k≤n → ∀ (D:Fibre S.e o (n+1)) (I:Ideal A) (u:U (n+1))
    (y v:A) (z:ℍ), Clean I N → Fits D I u y v → o.i y=o.i (2*v)*(z:ℂ) → z∈U₀}
  univ_sets := ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro U V ⟨k,hk⟩ h
    exact ⟨k,fun n hn D I u y v z hi hf hz => h (hk n hn D I u y v z hi hf hz)⟩
  inter_sets := by
    rintro U V ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨max k l,fun n hn D I u y v z hi hf hz =>
      ⟨hk n ((le_max_left _ _).trans hn) D I u y v z hi hf hz,
       hl n ((le_max_right _ _).trans hn) D I u y v z hi hf hz⟩⟩

theorem overs (P₀:ℍ→Prop) :
    (∀ᶠ z in levels o S, P₀ z) ↔ ∃ k:ℕ, ∀ n:ℕ, k≤n →
      ∀ (D:Fibre S.e o (n+1)) (I:Ideal A) (u:U (n+1))
      (y v:A) (z:ℍ), Clean I N → Fits D I u y v → o.i y=o.i (2*v)*(z:ℂ) → P₀ z :=
  Iff.rfl

variable [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (hσ:∀ x, σ (o.i x)=incl (S.e x)) (hm:p%8=7) (hd:2∣N) (hfans:Fans π)

include hσ hm hd hfans
theorem site (hP:P.map (Int.castRingHom (ZMod 2))≠0) (hc:c<1) :
    ∀ᶠ z in levels o S, Vertical σ N z P c :=
  (overs o S _).mpr (AxisPair.vertical o S hσ hm hd hfans hP hc)

theorem exists_site : ∀ᶠ z in levels o S, Vertical σ N z 1 0 :=
  site o S hσ hm hd hfans (by rw [Polynomial.map_one]; exact one_ne_zero) zero_lt_one

def deck : Scene N ℍ where
  l := levels o S
  atZ := place σ N
  bounded x := (exists_site o S hσ hm hd hfans).mono fun _ h => small h x

theorem sound {n:ℕ} (ho:Odd n) (hdiv:n∣N) : (deck o S hσ hm hd hfans).Sound n := by
  constructor
  · intro g hg
    change Tendsto (fun z => ‖g.eval₂ (Int.castRingHom K₂) (place σ N z (live N n))‖)
      (levels o S) (𝓝 1)
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro r hr
      filter_upwards [site o S hσ hm hd hfans hg hr] with z hz
      rw [place_live (all_regular hz) σ hdiv]
      exact hz.2.2 n ho hdiv
    intro r hr
    filter_upwards [exists_site o S hσ hm hd hfans] with z hz
    let x := Polynomial.eval₂RingHom (Int.castRingHom (room N)) (live N n)
    have h : (place σ N z).comp x =
        Polynomial.eval₂RingHom (Int.castRingHom K₂) (place σ N z (live N n)) := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      unfold x
      rw [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
    have hx := small hz (x g)
    rw [←RingHom.comp_apply,h,Polynomial.coe_eval₂RingHom] at hx
    exact hx.trans_lt hr
  intro d h
  exact (exists_site o S hσ hm hd hfans).mono fun _ hz => rise hz d h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
