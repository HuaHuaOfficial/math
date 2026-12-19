import ReciprocalSums.CMForms.CMPulseMaster
import ReciprocalSums.LocalRamification.RamTransform
import ReciprocalSums.CMForms.CMPulseOrbit
import ReciprocalSums.CMForms.CMPulseRailTag
import ReciprocalSums.CMForms.CMPlaceTwo

/-! For each row of an Amice expansion, enter every odd
frequency at its signed log and its actual address. Duplicate addresses
and frequencies contribute with their full multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k a N:ℕ} {J:Type} [Fintype J]

def stamp (N:ℕ) (c:ℤ_[2]ˣ) (j:M h) (u:ℕ) : Joint N h :=
  (red N (-c.val*Wave.angle u), j)

def ledger (N:ℕ) (c:ℤ_[2]ˣ) (ξ:J→M h) (W:J→Wave) : Joint N h→coeffs :=
  fun t => ∑ j,∑ u∈(W j).odd,
    if stamp N c (ξ j) u=t then (⟨(W j).a u,(W j).ok u⟩:coeffs) else 0

theorem view_ledger (N:ℕ) (c:ℤ_[2]ˣ) (ξ:J→M h) (W:J→Wave) (i:ℤ)
    (f:Joint N h→K₂) :
    ∑ t,f t*(view i ∘ ledger N c ξ W) t =
    ∑ j,∑ u∈(W j).odd,f (stamp N c (ξ j) u)*(W j).a u i:=by
  simp only [ledger,Function.comp_apply,map_sum,apply_ite,map_zero,
    Finset.mul_sum,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rfl

theorem stamp_read (hn:n≤N) (c:ℤ_[2]ˣ) (j:M h) (u:ℕ) (θ:Test n) :
    θ (truncate hn (stamp N c j u)).1 = coefficient c θ (red n (Wave.angle u)):=by
  change θ (ZMod.castHom (pow_dvd_pow 2 hn) (M n) (red N (-c.val*Wave.angle u)))=_
  rw [red_compat hn, map_mul,map_neg,coefficient,AddChar.mulShift_apply]

theorem ledger_center (N:ℕ) (c:ℤ_[2]ˣ) (ξ:J→M h) (W:J→Wave) (η:Test h) :
    centre η (view 0 ∘ ledger N c ξ W) = ∑ j,η (ξ j)*∑u∈(W j).odd,(W j).a u 0:=by
  have e:=view_ledger N c ξ W 0 (fun t=>η t.2)
  simp only [stamp,←Finset.mul_sum] at e
  exact e

theorem ledger_shell (hn:n≤N) (c:ℤ_[2]ˣ) (ξ:J→M h) (W:J→Wave) (i:ℤ)
    (θ:Test n) (η:Test h) :
    shell hn θ η (view i ∘ ledger N c ξ W) =
      ∑ j,η (ξ j)*(W j).readOdd i (coefficient c θ):=by
  unfold shell
  refine (view_ledger N c ξ W i (fun t=>θ (truncate hn t).1*η t.2)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [Wave.readOdd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [stamp_read]
  change (_ * η (ξ j)) * _=_
  ring

theorem sum_weighted_near {X Y:J→K₂} (ξ:J→M h) (η:Test h)
    (he:∀j,‖Y j-X j‖≤(1/2:ℝ)^k) :
    ‖(∑j,η (ξ j)*X j)-(∑j,η (ξ j)*Y j)‖≤(1/2:ℝ)^k:=by
  rw [←Finset.sum_sub_distrib]
  refine small_full (by positivity) _ (fun j=>?_)
  rw [←mul_sub,norm_mul,norm_phase,one_mul,norm_sub_rev]
  exact he j

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! All rows enter the same two-variable array, with
no averaging. The tame character need not have exact order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k a N:ℕ} {J:Type} [Fintype J]

open Wire.Coherent
variable {b:ℕ}

def four0 (Z:J→K₂) (ξ:J→M h) (η:Test h) : K₂ := ∑j,η (ξ j)*Z j

def four (Y:J→Tracks) (ξ:J→M h) (c:ℤ_[2]ˣ) (n:ℕ) (θ:Test n) (η:Test h) : K₂ :=
  ∑j,η (ξ j)*moment (Y j) n (coefficient c θ)

theorem all_waves (c:ℤ_[2]ˣ) (H:Coherent) (ξ:J→M h) (Z:J→K₂) (Y:J→Tracks)
    (hs:∀k:ℕ,∀j,∃W:Wave,H.Agrees (Y j) (Z j) a b k W) :
    Harmonic a (a+b) h c H.ψ (four0 Z ξ) (four Y ξ c):=by
  intro k
  choose W hW using hs k
  refine ⟨ledger (a+b) c ξ W, fun η=>?_, ?_⟩
  · rw [ledger_center, four0]
    exact sum_weighted_near ξ η (fun j=>(hW j).1)
  intro n hn hu θ η ht
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw [ledger_shell,four,Finset.mul_sum]
  let X:J→K₂:=fun j=>phase c (H.ψ (a+d)) θ *
    (W j).readOdd (-(↑(a+d+2):ℤ)) (coefficient c θ)
  have e:=sum_weighted_near (k:=k) (X:=X)
    (Y:=fun j=>moment (Y j) (a+d) (coefficient c θ)) ξ η
    (fun j=>(hW j).2 d (by omega) _ (coefficient_primitive c ht))
  simpa only [X,mul_left_comm (phase c (H.ψ (a+d)) θ)] using e

theorem full_strip (ha:0<a) (c:ℤ_[2]ˣ) (H:Coherent) (ξ:J→M h) (Z:J→K₂)
    (Y:J→Tracks) (hs:∀k:ℕ,∀j,∃W:Wave,H.Agrees (Y j) (Z j) a b k W)
    (hz:∃v:M h→ℤ_[2],∀η,centralProduct (four0 Z ξ) η=test₁ η (incl ∘ v))
    (hy:∀n,a≤n→n≤a+b→∃v:Joint n h→ℤ_[2],∀θ η,
      mixedProduct (four Y ξ c) n θ η=test₂ θ η (incl ∘ v)) :
    FiniteSheet a (a+b) h (centralProduct (four0 Z ξ)) (mixedProduct (four Y ξ c)) :=
  harmonic_sheet ha H.character hz hy (all_waves c H ξ Z Y hs)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! This identifies the single-row Amice formula with
the actual auxiliary-level address and dyadic label, not with an
unspecified point in an isomorphic orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {m δ:ℚ} {hm:m≠0} {hl:m≠1} {G:Geom m→+K₂} {l:ℤ}
open Tate.DyadicMarker QSeries.Quay Wire.Coherent
open ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Good
open PrincipalTest ReciprocalSums.QuadraticOrders Facing
open scoped nonZeroDivisors
variable {x:ClassGroup A→ℤ_[2]ˣ} {g:ℤ_[2]ˣ→cutGroup χ} {c:ℤ_[2]ˣ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {σ:ℂ→+*K₂}

def mass (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (G:Geom m→+K₂) (d:Angle.Pair A r) : K₂:=
  G (track o e π π' (Angle.layer R P d) ιc J m (x d.1) 0)

def strand (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (g:ℤ_[2]ˣ→cutGroup χ) (G:Geom m→+K₂)
    (d:Angle.Pair A r) : Tracks:=
  phases o e π π' (Angle.layer R P d) ιc J (x d.1) g G

theorem actual_center (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (G:Geom m→+K₂) :
    four0 (mass o e π π' R P ιc J x G) (Angle.address L a) =
      bare0 o π' ιc J R P L a G:=by
  funext η
  unfold four0 bare0 transform
  apply Finset.sum_congr rfl
  rintro ⟨i,t⟩ _
  have eq:=base_tame o e π π' R P i t (x i) ιc J m 1
  rw [one_smul ℤ] at eq
  simp only [mass,Function.comp_apply,eq]

variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]

theorem actual_shell (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hg:∀w,Rotor ρ w (g w)) (hc:∀w,(b (g w)).toAdd=c.val*log4 w)
    (hx:∀i,log4 (x i)=z i) (J:Model) (G:Geom m→+K₂)
    (D:Fibre S.e o n) (θ:Test n) (η:Test h) :
    four (strand o S.e π π' R P ιc J x g G) (Angle.address L a) c n θ η =
      bare o π ιc J R P L a z G D θ η:=by
  have hray:=ray_spectrum o S ho hχ ιc hd R P hr hu hz ha hb hσ he D
    (s:=fun w=>g (Tate.lift w)) (fun w=>hg _) c (fun w=>hc _) hx J θ
    (fun i t=>η (Angle.addr L a i t)) G 1
  dsimp only at hray
  refine Eq.trans ?_ (hray.trans ?_)
  · unfold four
    simp only [Wire.Coherent.moment,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _=>?_)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    have eq:=high_tame π π' D R P i t x ιc J m 1
    rw [one_smul ℤ] at eq
    simp only [strand,phases,eq,Angle.address]
    ring
  unfold bare transform
  refine Finset.sum_congr rfl (fun j _=>?_)
  exact (mul_assoc _ _ _).symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Use the same actual odd lattice for the two heads,
and one choice of the lifts simultaneously on every tested dyadic layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {m δ:ℚ} {hm:m≠0} {hl:m≠1} {G:Geom m→+K₂} {l:ℤ}
open Tate.DyadicMarker QSeries.Quay Wire.Coherent
open ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Good
open PrincipalTest ReciprocalSums.QuadraticOrders Facing
open scoped nonZeroDivisors
variable {x:ClassGroup A→ℤ_[2]ˣ} {g:ℤ_[2]ˣ→cutGroup χ} {c:ℤ_[2]ˣ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {σ:ℂ→+*K₂}

variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]

theorem actual_amplitude (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hg:∀w,Rotor ρ w (g w)) (hc:∀w,(b (g w)).toAdd=c.val*log4 w)
    (hx:∀i,log4 (x i)=z i) (J:Model) (G:Geom m→+K₂)
    (D:∀n,Fibre S.e o n) (H:Coherent) {s t:ℕ}
    (hw:∀k:ℕ,∀j:Angle.Pair A r,∃W:Wave,
      H.Agrees (phases o S.e π π' (Angle.layer R P j) ιc J (x j.1) g G)
        (G (track o S.e π π' (Angle.layer R P j) ιc J m (x j.1) 0)) s t k W) :
    Harmonic s (s+t) h c H.ψ (bare0 o π' ιc J R P L a G)
      (fun n=>bare o π ιc J R P L a z G (D n)):=by
  have w:=all_waves (a:=s) (b:=t) c H (Angle.address L a)
    (mass o S.e π π' R P ιc J x G) (strand o S.e π π' R P ιc J x g G) hw
  rw [actual_center] at w
  have ht:four (strand o S.e π π' R P ιc J x g G) (Angle.address L a) c =
      fun n=>bare o π ιc J R P L a z G (D n):=by
    funext n θ η
    exact actual_shell o S ho hχ ιc hd R P hr hu hz ha hb hσ he hg hc hx J G (D n) θ η
  rwa [ht] at w

theorem from_rows (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hn:r.Coprime N)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hh:Odd (Fintype.card (ClassGroup A))) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (T:Angle.Table o π π' ιc S.e R P hm hl J l z b L a ψ)
    (hG:Ray.Calibrated (σ.comp ιc) δ G)
    (D:∀n,Fibre S.e o n) (s t:ℕ) (hs':0<s) (hf:admissible N (s+2))
    (hw:∀g:ℤ_[2]ˣ→cutGroup χ,g 1=1→(∀w,Rotor ρ w (g w))→
      ∀{B:AddSubgroup A},OddSpan B→covered π B→∀u:ℤ_[2]ˣ,
      (∀j:ℕ,admissible N j→‖Tube.tag (σ.comp ιc) (δ:K₂) (track o S.e π π' B ιc J m u j)‖≤1) ∧
      ∀H:Coherent,∀k:ℕ,∃W:Wave,H.Agrees (phases o S.e π π' B ιc J u g G)
        (G (track o S.e π π' B ιc J m u 0)) s t k W) :
    FiniteSheet s (s+t) h (centralProduct (bare0 o π' ιc J R P L a G))
      (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))):=by
  obtain ⟨c,hc⟩:=unit_shift o S ho hχ ιc hσ he hd hh hu ha hb
  obtain ⟨x,hx⟩:=aligned z
  obtain ⟨g,h1,hg⟩:=rotors ρ (Fact.out:p.Prime) ho hχ
  obtain ⟨H⟩:=Coherent.exists_coherent
  obtain ⟨hu',hh'⟩:=actual_tags (o:=o) (e:=S.e) (π:=π) (π':=π') (m:=m) (J:=J)
    (ιc:=ιc) hd R P hr hn (σ.comp ιc) δ
    (fun h' h'' u=>(hw g h1 hg h' h'' u).1)
  refine bare_sheet (c:=c) T hG hχ hs D hu'
    (fun n hns _=>hh' (admissible_mono hf hns) (D n)) hs' H.character ?_
  apply actual_amplitude o S ho hχ ιc hd R P hr hu R.hq ha hb hσ he hg
    (fun w=>hc w (g w) (hg w)) hx J G D H
  intro k j
  obtain ⟨h',h''⟩:=layer_nice (π:=π) hd R P hr hn j
  exact (hw g h1 hg h' h'' (x j.1)).2 H k

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! One threshold for the original sample, chosen before
the CM discriminant, auxiliary prime and both depths. The initial and
augmented representative families agree on the nose. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]

open Tate.DyadicMarker QSeries.Quay QSeries.Jet ReciprocalSums.TateModule ReciprocalSums.OnePlace
open PrincipalTest ReciprocalSums.QuadraticOrders Facing WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage
open scoped nonZeroDivisors

theorem native_strip {K N:ℕ} {m δ ε:ℚ} {J:Model} {Ξ:ℂ→+Points (m:ℂ)}
    {u₀:ℂ} [NeZero N] (sm:Sample K ε m) (hN:1<N) (h4:4∣N)
    (support:QSeries.supports m N) {Λ:PeriodPair} {α β:ℂ} (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark Λ α β)
    (he:WP.lam Λ α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (hm:Match E J m δ N) (hp:Param J m hN 0 Ξ u₀) :
    ∃ B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
      [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
      [Module.Finite ℤ A] {p:ℕ} [Fact p.Prime] {f:Form p N}
      {π π':A→+*ZMod N} (o:Oriented A f) (S:DyadicAt p π)
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {χ:Quad ℚ} {G:Geom m→+K₂}
      {r q:ℕ} [Fact r.Prime] {R₀:Reps A N q} {R:Reps A N r} {P:Split A r}
      {z:ClassGroup A→ℤ_[2]} {b:cutGroup χ→*Multiplicative ℤ_[2]}
      {l:ℤ} {h:ℕ} {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
      {ψ:cutGroup χ→*Multiplicative (M h)},
      B<p → p%8=7 → Cuts (-(p:ℚ)) χ → IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) →
      (∀a,σ (o.i a)=incl (S.e a)) → Ray.Calibrated (σ.comp ιc) δ G →
      Reverse o π π' → Odd (Fintype.card (ClassGroup A)) → (∀x:A,IsUnit x→x=1 ∨ x= -1) →
      Odd r → r.Coprime N → R.rep=R₀.rep →
      Labels (e:=S.e) (o:=o) R₀ z → (∀w,Ray.Law ιc o S.e π R₀ z w (b w).toAdd) →
      Angle.Table o π π' ιc S.e R P sm.gates.1.ne' sm.gates.2.1.ne J l z b L a ψ →
      ∀D:(∀n,Fibre S.e o n),∀s t:ℕ,0<s→admissible N (s+2)→
      FiniteSheet s (s+t) h (centralProduct (bare0 o π' ιc J R P L a G))
        (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))):=by
  obtain ⟨B₁,h₁⟩:=integral_tracks sm hN support E he hd hδ hm hp
  obtain ⟨B₂,h₂⟩:=amice_tracks sm hN h4 support E he hd hδ hm hp
  refine ⟨max B₁ B₂,?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' o S σ ιc χ G r q _ R₀ R P z b l h L a ψ
    hb h7 hχ hs hσ hc hπ hh hu hr hn hR hz hw T D s t hs' hf
  obtain ⟨k,hk,hk',ρ,hρ⟩:=residue_two σ ιc
  let : Field k:=hk
  let : CharP k 2:=hk'
  have hz':Labels (e:=S.e) (o:=o) R z:=by
    intro i
    rw [hR]
    exact hz i
  have hw':∀g,Ray.Law ιc o S.e π R z g (b g).toAdd:=by
    intro w n D'
    obtain ⟨τ,hτ⟩:=hw w n D'
    refine ⟨τ,fun d=>⟨(hτ d).1,?_⟩⟩
    unfold Fibre.genuine
    rw [hR]
    exact (hτ d).2
  refine from_rows o S h7 hχ ιc (dvd_trans (by decide:2∣4) h4) R P hr hu hn hz' hw'
    hσ hρ hh hs T hc D s t hs' hf ?_
  intro g h1 hg B hspan hcov u
  refine ⟨fun j hj=>?_,fun H k'=>h₂ o S (by omega) h7 hχ hσ hρ h1 hg hc hπ
    hspan hcov u H s hs' hf t k'⟩
  refine packet_at (Y:=track o S.e π π' B ιc J m u) (σ.comp ιc) δ h1 hj (fun s' hs''=>?_)
  exact (h₁ o S (by omega) h7 hχ hσ hρ h1 hg hc hπ hspan hcov u s' hs'').2

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
