import ReciprocalSums.LocalRamification.RamLog
import ReciprocalSums.Descent.SplitPrimes.Avoid
/-! A single chart on a true geometric track. The angular variable acts
on the original projective point over AA. The extension to complex inputs
serves only to transport polynomial formulae at algebraic values. -/
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
open Tube Tube.WireLog WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage
variable {A:Type} [CommRing A] {N p n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}
    {m δ:ℚ} {M:Model} {z:ℍ} {Ξ:ℂ→+Points (m:ℂ)} {c:ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

def track (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (L:AddSubgroup A) (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (u:ℤ_[2]ˣ) (n:ℕ) : Geom m :=
  AxisPair.read ιc M m (point (marker π π' n) o (layer o e L u n))

theorem Action.place (ht:Action σ ιc g τ) (w:ℤ_[2]ˣ) (P:Geom m) :
    placePoint (σ.comp ιc) m (act m (g w).val P)=placePoint ((τ w).comp ιc) m P := by
  cases P with
  | zero => rfl
  | some x y hn =>
    rw [act_some]
    change onPoints (σ.comp ιc) (show (σ.comp ιc) (ι ℚ m)=(m:K₂) from map_ratCast _ m)
        (.some _ _ (act_ns (g w).val hn)) =
      onPoints ((τ w).comp ιc) (show ((τ w).comp ιc) (ι ℚ m)=(m:K₂) from map_ratCast _ m)
        (.some x y hn)
    rw [onPoints_some,onPoints_some,Affine.Point.some.injEq]
    exact ⟨(ht.2 w x).symm,(ht.2 w y).symm⟩

theorem actual_pair {hN:1<N} {P:PairClass} (hm:m≠0) (hl:m≠1)
    (h:Param M m hN 0 Ξ c) (ha:AlgebraicAt ιc P)
    (hj:dualJ P=bothJ hN z) (hy:Landing.chart M N z 1≠0)
    (hs:Landing.chart M N z 2≠0) (σ:ℂ→+*K₂) (δ:ℚ) :
    let R:=placePoint (σ.comp ιc) m (AxisPair.read ιc M m P)
    (∃(x y:K₂) (hx:(E (m:K₂)).Nonsingular x y),R=.some x y hx ∧ y≠0) ∧
      dist1 R=σ (offset M N z) ∧ ratio R/(δ:K₂)=σ (scalar M N δ z) := by
  have hx := (read_at hm hl h ha hj hs).1
  have he : σ.comp ιc ∘ coords M (liftJ ιc P) = σ ∘ Landing.chart M N z := by
    rw [chart_val M hN z,show ⇑(σ.comp ιc)=σ ∘ ιc from rfl,Function.comp_assoc,
      coords_map, show ιc ∘ liftJ ιc P=dualJ P from ha,hj]
  obtain ⟨h₁,h₂⟩ := project_map (σ.comp ιc)
    (show σ.comp ιc (ι ℚ m)=(m:K₂) from map_ratCast (σ.comp ιc) m) hx
  rw [he] at h₁ h₂
  have hz : (σ ∘ Landing.chart M N z) 2 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs
  have hv : (σ ∘ Landing.chart M N z) 1 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hy
  have hR : placePoint (σ.comp ιc) m (AxisPair.read ιc M m P)=
      toPoint (v:=(m:K₂)) (σ ∘ Landing.chart M N z) := h₂.symm
  refine ⟨?_,?_,?_⟩
  · rw [hR]
    unfold toPoint
    rw [Projective.Point.toAffine_of_Z_ne_zero h₁ hz]
    exact ⟨_,_,_,rfl,div_ne_zero hv hz⟩
  · rw [hR]
    unfold toPoint
    rw [Projective.Point.toAffine_of_Z_ne_zero h₁ hz]
    change (σ (Landing.chart M N z 0)/σ (Landing.chart M N z 2)-1)⁻¹=_
    rw [offset,map_div₀,map_sub,div_sub_one (show σ (Landing.chart M N z 2)≠0 from hz),
      inv_div]
  · have he:=tagged hm hl h ha hj hs σ (δ:K₂)
    rw [scalar,map_div₀,map_div₀,map_neg,map_ratCast]
    exact he

theorem Pad.both [NeZero N] (hN:1<N) (h:Pad o π L z) :
    dualJ (point π o L)=bothJ hN z := by
  have ht:=h.rows N (dvd_refl _) (NeZero.ne _)
  have he:ZMod.castHom (dvd_refl N) (ZMod N)=RingHom.id _:=Subsingleton.elim _ _
  rw [Head.part,he,RingHom.id_comp] at ht
  change ![(cusp (L.map o.i.toAddMonoidHom))⁻¹,
    (cusp ((_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π L).map o.i.toAddMonoidHom))⁻¹]=_
  rw [h.first.j,ht.j]
  rfl

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A]

theorem algebraic_track (S:DyadicAt p π) (o:Oriented A f) (ιc:AA→+*ℂ)
    (hm:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (h:Wide L) (π':A→+*ZMod N) :
    AlgebraicAt ιc (point π' o L) := by
  have hl:Wide (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π' L) := by
    obtain ⟨k,hk,hr⟩:=h
    refine ⟨k*N,Nat.mul_pos hk (NeZero.pos _),fun x=>?_⟩
    rw [Nat.cast_mul,mul_assoc]
    exact ⟨hr _,by simp⟩
  obtain ⟨a,ha⟩:=algebraic_cusp S o ιc hm hχ h
  obtain ⟨b,hb⟩:=algebraic_cusp S o ιc hm hχ hl
  have he:dualJ (point π' o L)=ιc ∘ ![a⁻¹,b⁻¹] := by
    change ![(cusp (L.map o.i.toAddMonoidHom))⁻¹,
      (cusp ((_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π' L).map o.i.toAddMonoidHom))⁻¹]=_
    rw [←ha,←hb]
    funext i
    fin_cases i <;> simp
  rw [AlgebraicAt,liftJ,he]
  funext i
  exact congrArg ιc (Function.leftInverse_invFun ιc.injective _)

theorem Pad.live_value (S:DyadicAt p π) (hN:1<N)
    (hm:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (h:Wide L)
    (hm₀:m≠0) (hm₁:m≠1) (hp:Param M m hN 0 Ξ c)
    (hs:AwayXYZ M N p) (hz:Pad o π' L z) (ht:Action σ ιc g τ) (w:ℤ_[2]ˣ) (δ:ℚ) :
    let R:=placePoint (σ.comp ιc) m (act m (g w).val (AxisPair.read ιc M m (point π' o L)))
    (∃(x y:K₂) (hx:(E (m:K₂)).Nonsingular x y),R=.some x y hx ∧ y≠0) ∧
      dist1 R=τ w (offset M N z) ∧ ratio R/(δ:K₂)=τ w (scalar M N δ z) := by
  obtain ⟨_,hy,hs',_⟩:=hs h hz.first
  rw [ht.place]
  exact actual_pair hm₀ hm₁ hp (algebraic_track S o ιc hm hχ h π')
    (hz.both hN) hy hs' _ _

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay

end

set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
open Tube Tube.WireLog WeierstrassCurve
variable {A:Type} [CommRing A] {N p n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}
    {m δ:ℚ} {M:Model} {z:ℍ} {Ξ:ℂ→+Points (m:ℂ)} {c:ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

open ReciprocalSums.EllipticCurves.TateImage
/-- One threshold before the discriminant and any embedding. All the
ordinary labels, both unshifted and rotated, obey a single polynomial
approximation rule at once; the conductor-zero input has reversed mark. -/
theorem integral_tracks {K:ℕ} {ε:ℚ} [NeZero N]
    (sm:Sample K ε m) (hN:1<N) (support:supports m N)
    {Λ:PeriodPair} {α β:ℂ} (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark Λ α β)
    (he:WP.lam Λ α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) (hp:Param M m hN 0 Ξ c) :
    ∃ B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
      [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
      [Module.Finite ℤ A] {p:ℕ} [Fact p.Prime] {f:Form p N}
      {π π':A→+*ZMod N} {L:AddSubgroup A} (o:Oriented A f) (S:DyadicAt p π)
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {χ:Quad ℚ} {G:Geom m→+K₂}
      {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {g:ℤ_[2]ˣ→cutGroup χ},
      B<p → p%8=7 → ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ →
      (∀a,σ (o.i a)=incl (S.e a)) → (∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1) →
      g 1=1 → (∀w,Rotor ρ w (g w)) → Ray.Calibrated (σ.comp ιc) δ G →
      Reverse o π π' → OddSpan L → covered π L →
      ∀u:ℤ_[2]ˣ,∀{V:Type},∀s:Grid V,GridFits N s →
        let F := fun v=>act m (g (s.turn v)).val (track o S.e π π' L ιc M m u (s.atLevel v))
        (fun v=>G (F v))∈s.row ∧ (fun v=>tag (σ.comp ιc) (δ:K₂) (F v))∈s.row := by
  have h2:=support 2 Nat.prime_two (bad_even m)
  have hm:=sample_bound sm
  have hq:‖1-(m:ℚ_[2])‖≤1/4 := by
    have he' : ‖algebraMap ℚ_[2] K₂ (1-(m:ℚ_[2]))‖ = ‖1-(m:ℚ_[2])‖ :=
      PadicComplex.norm_extends' 2 (1-(m:ℚ_[2]))
    rw [←he',map_sub,map_one,map_ratCast]
    exact hm
  obtain ⟨j,d,hodd,hprod⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have heq:=hprod.trans (mul_comm _ _)
  have hdn:d∣N:=⟨_,heq⟩
  obtain ⟨P,hP,h₁⟩:=on_ratio hN support (hq.trans_lt (by norm_num)) E he hd hδ h heq hodd
  obtain ⟨Q,hQ,h₂⟩:=on_offset hN M heq hodd
  obtain ⟨B₁,b₁⟩:=clean_uniform hP
  obtain ⟨B₂,b₂⟩:=clean_uniform hQ
  obtain ⟨B₃,b₃⟩:=avoid hN hd h
  refine ⟨max B₁ (max B₂ B₃),?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' L o S σ ιc χ G k _ _ ρ g
    hb h7 hχ hσ hρ h1 hg hc hr hl hcov u V s hs
  obtain ⟨τ,hτ⟩:=action σ ιc g h1
  obtain ⟨z,hz⟩:=plates S hr hN h2 hl hcov u
  obtain ⟨Φ,hΦ,hb',hr'⟩:=actual_rows S hr h2 h7 hχ hσ hl u hg hρ hτ hs hz
  have hcleP:=b₁ o S hσ (by omega) h2 h7 hr hl hb' d hodd hdn
  have hcleQ:=b₂ o S hσ (by omega) h2 h7 hr hl hb' d hodd hdn
  have haway : AwayXYZ M N p := b₃ p (by omega) (Fact.out : p.Prime)
  let ι:=σ.comp ιc
  let φ:=fun v=>τ (s.turn v)
  let Z:=fun v=>z (s.atLevel v)
  let F:=fun v=>act m (g (s.turn v)).val (track o S.e π π' L ιc M m u (s.atLevel v))
  let R:=fun v=>placePoint ι m (F v)
  have hw (v:V) : Wide (layer o S.e L u (s.atLevel v)) := wide_layer hl _ _
  have hdv (v:V):=haway (hw v) (hz _ (hs.2.2 v)).first
  have hval (v:V):=(hz _ (hs.2.2 v)).live_value S hN h7 hχ (hw v)
    sm.gates.1.ne' sm.gates.2.1.ne hp haway hτ (s.turn v) δ
  have htag:(fun v=>tag ι (δ:K₂) (F v))∈s.row := by
    convert h₁ s Φ φ Z hΦ hcleP hr' (fun v=>(hdv v).2.1) using 1
    funext v
    exact (hval v).2.2
  have hconst:=ring_constant s δ hδ
  have hrat:(fun v=>ratio (R v))∈s.row := by
    convert s.row.mul_mem htag hconst using 1
    funext v
    exact (div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hd : (δ:K₂)≠0)).symm
  have hthin (v:V):Thin (R v) := by
    have hu:‖ratio (R v)‖≤1:=packet_bound s.small hrat v
    obtain ⟨x,y,hx,hxy,hy⟩:=(hval v).1
    change R v=.some x y hx at hxy
    rw [hxy] at hu ⊢
    exact Thin.of_size hm hx hy hu
  have hoff (v:V):dist1 (R v)=φ v (offset M N (Z v)) := (hval v).2.1
  have hA:(fun v=>dist1 (R v))∈s.row := by
    convert h₂ s Φ φ Z hΦ hcleQ hr' (fun v=>(hdv v).2.2.2)
      (by rw [←hoff];exact ((hthin _).bounds hm).1) using 1
    exact funext hoff
  have hD:(fun _:V=>1-(m:K₂))∈s.row := by
    simpa only [Rat.cast_sub,Rat.cast_one] using
      ring_constant s (1-m) (by rw [Rat.cast_sub,Rat.cast_one];exact hq.trans (by norm_num))
  refine ⟨?_,htag⟩
  apply logarithm hm hD hthin hA hrat (δ:K₂) htag
  intro v
  have H:=(hc (F v) (packet_bound s.small htag v)).1
  simp only [Ray.rational_step] at H
  exact H

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
