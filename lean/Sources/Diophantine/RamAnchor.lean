import DotsRamCommon
import ReceiverSplitReverse

/-! Primitive simultaneous projective coordinates. The exceptional
polynomial is chosen before the discriminant, but the order, the ideal,
the inertia fibre, the shifts, and the height set can all vary after it. -/
set_option maxHeartbeats 920000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open Polynomial IsUltrametricDist
variable {N n h:ℕ} {V:Type} {s:Grid V}

theorem projectivize (hN:N=n*2^h) (hn:Odd n)
    (x y:room N) (hy:y≠0) :
    ∃ a b:room N, (light N a≠0 ∨ light N b≠0) ∧
      ∀ (f:room N→+*K₂) (v:K₂), f x=f y*v → f a=f b*v := by
  obtain ⟨r,z,hz,hyz⟩ := content (show (room N).subtype y ≠ 0 from fun ht => hy (Subtype.ext ht))
  clear hy
  induction r generalizing x y z with
  | zero =>
    rw [pow_zero,one_mul] at hyz
    refine ⟨x,y,Or.inr ?_,fun _ _ h => h⟩
    rw [light,RingHom.comp_apply,hyz]
    exact hz
  | succ r ih =>
    by_cases hx:light N x=0
    · have hy : light N y=0 := by
        rw [light,RingHom.comp_apply,hyz,pow_succ',map_mul,map_mul,map_ofNat]
        rw [show (2:PowerSeries (ZMod 2))=0 from by
          rw [←map_ofNat (PowerSeries.C (R:=ZMod 2)) 2, show (2:ZMod 2)=0 by decide, map_zero],
          zero_mul,zero_mul]
      obtain ⟨u,b,hu,hb⟩ := saturate hN hn hy
      obtain ⟨v,a,hv,ha⟩ := saturate hN hn hx
      have hz' : ink ((room N).subtype (u*v)*z)≠0 := by
        rw [map_mul,map_mul,map_mul]
        exact mul_ne_zero (mul_ne_zero hu hv) hz
      have h₁ : (room N).subtype (v*b)=2^r*((room N).subtype (u*v)*z) := by
        have h := congrArg (room N).subtype hb
        rw [map_mul,hyz,pow_succ',map_mul,map_ofNat] at h
        rw [map_mul,map_mul]
        apply mul_left_cancel₀ (coeff_two ℤ)
        linear_combination -((room N).subtype v)*h
      obtain ⟨c,d,hd,ht⟩ := ih (x:=u*a) (y:=v*b) (z:=(room N).subtype (u*v)*z) hz' h₁
      refine ⟨c,d,hd,fun f w hw => ht f w ?_⟩
      have h₁ := congrArg f ha
      have h₂ := congrArg f hb
      rw [map_mul,map_mul,map_ofNat,hw] at h₁
      rw [map_mul,map_mul,map_ofNat] at h₂
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ (by norm_num : (2:K₂)≠0)
      linear_combination -(f u)*h₁+(f v)*w*h₂
    exact ⟨x,y,Or.inl hx,fun _ _ h => h⟩

def OnPacket (s:Grid V) (f:V→(room N→+*K₂)) :=
  ∀d:ℕ,d∣N → (fun v=>f v (live N d))∈s.row

variable {f:V→(room N→+*K₂)}

theorem OnPacket.all (h:OnPacket s f) (x:room N) : (fun v=>f v x)∈s.row := by
  induction x using on_room with
  | gen d hd => exact h _ hd
  | zero => simp only [map_zero];exact s.row.zero_mem
  | one => simp only [map_one];exact s.row.one_mem
  | add x y hx hy =>
    simp only [map_add]
    exact s.row.add_mem hx hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact s.row.mul_mem hx hy
  | neg x hx =>
    simp only [map_neg]
    exact s.row.neg_mem hx

theorem OnPacket.bound (h:OnPacket s f) (v:V) (x:room N) :
    ‖f v x‖≤1 := packet_bound s.small (h.all x) v

def CleanAt (n:ℕ) (P:ℤ[X]) (g:room N→+*K₂) : Prop :=
  (∀d:ℕ,d*2∣N → ‖g (live N (d*2))-(g (live N d))^2‖≤1/2) ∧
  ‖P.eval₂ (Int.castRingHom K₂) (g (live N n))‖=1

theorem unit_target (hN:N=n*2^h) (hn:Odd n) {u:room N} (hu:light N u≠0) :
    ∃P:ℤ[X], P.map (Int.castRingHom (ZMod 2))≠0 ∧
    ∀ (g:room N→+*K₂), (∀x,‖g x‖≤1) → CleanAt n P g → ‖g u‖=1 := by
  obtain ⟨P,hP,H⟩ := exceptional hN hn hu
  exact ⟨P,hP,fun g hg h => le_antisymm (hg _) (le_of_not_gt fun hbad =>
    (H g hg h.1 hbad).ne h.2)⟩

theorem ratio_target (hN:N=n*2^h) (hn:Odd n) (x y:room N) (hy:y≠0) :
    ∃P:ℤ[X], P.map (Int.castRingHom (ZMod 2))≠0 ∧
      ∀ {V:Type} (s:Grid V) (f:V→(room N→+*K₂)) (w:V→K₂), OnPacket s f →
        CleanAt n P (f s.base) → ‖w s.base‖≤1 →
        (∀v,f v x=f v y*w v) → w∈s.row := by
  obtain ⟨a,b,H,ht⟩ := projectivize hN hn x y hy
  let u := if light N b=0 then a else b
  have hu : light N u ≠0 := by
    unfold u
    split_ifs with hb
    · exact H.resolve_right (not_not.mpr hb)
    exact hb
  obtain ⟨P,hP,htest⟩ := unit_target hN hn hu
  refine ⟨P,hP,?_⟩
  intro V s f w hf hg hw he
  have hq (v:V) : f v a=f v b * w v := ht _ _ (he v)
  have hn := htest _ (hf.bound s.base) hg
  have hb : ‖f s.base b‖=1 := by
    by_cases hs: light N b=0
    · rw [show u=a from ite_eq_left hs,hq,norm_mul] at hn
      exact le_antisymm (hf.bound _ _) (hn.symm.le.trans
        (mul_le_of_le_one_right (norm_nonneg _) hw))
    rwa [show u=b from ite_eq_right hs] at hn
  have hnz (v:V) : f v b ≠0 := norm_ne_zero_iff.mp
    (show ‖f v b‖≠0 from (packet_unit s.small (hf.all b) s.base hb v).trans_ne one_ne_zero)
  have hi := packet_inv s.small (hf.all b) s.base hb
  have w' : w=(fun v=>f v b)⁻¹*(fun v=>f v a) := by
    ext v
    change w v=(f v b)⁻¹*f v a
    rw [hq,inv_mul_cancel_left₀ (hnz v)]
  rw [w']
  exact s.row.mul_mem hi (hf.all a)

end DotsCurve.Center.Receiver.CM.QSeries.Quay
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.projectivize
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.ratio_target

end


/-! Exact integral saturation at the centre with reversed dyadic level.
No uniformity across a growing set of auxiliary split primes is assumed. -/
set_option maxHeartbeats 760000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open Polynomial IsUltrametricDist PrincipalTest Facing

variable {A:Type} [CommRing A] {N p n h:ℕ} {f:Form p N}
   {π ρ:A→+*ZMod N} {L:AddSubgroup A}
   {o:Oriented A f} {σ:ℂ→+*K₂} {g:room N→+*K₂}

def OnCentre (o:Oriented A f) (σ:ℂ→+*K₂) (ρ:A→+*ZMod N) (L:AddSubgroup A)
    (g:room N→+*K₂) :=
  ∀d:ℕ,∀hd:d∣N, g (live N d) =
    σ (cusp ((_root_.DotsCurve.Center.Receiver.CM.level (Head.part ρ hd) L).map o.i.toAddMonoidHom))

theorem odd_level (h:OddSpan L) {π:A→+*ZMod N} (hN:Odd N) :
    OddSpan (_root_.DotsCurve.Center.Receiver.CM.level π L) := h.ker hN π.toAddMonoidHom

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A]
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [NeZero N]

theorem OnCentre.squares (hz:OnCentre o σ ρ L g) (S:DyadicAt p π)
    (hr:Reverse o π ρ) (hσ:∀a,σ (o.i a)=incl (S.e a))
    (hd:2∣N) (hm:p%8=7) (hl:OddSpan L) (d:ℕ) (h:d*2∣N) :
    ‖g (live N (d*2))-(g (live N d))^2‖≤1/2 := by
  obtain ⟨j,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd
    (ne_zero_of_dvd_ne_zero (NeZero.ne N) (dvd_trans (dvd_mul_right _ _) h))
  rw [show 2^j*u*2=2^(j+1)*u by ring] at h ⊢
  have hj : 2^j*u∣N := dvd_trans (by rw [show 2^(j+1)*u=2^j*u*2 by ring]; exact dvd_mul_right _ _) h
  have ht : u∣N := dvd_trans (dvd_mul_left _ _) hj
  have hs := odd_level (π:=Head.part π ht) hl hu
  obtain ⟨P,c,t,hc,he,-⟩ := ordinary_arc S o hd hm hs σ hσ
  rw [hz _ h,hz _ hj,hr.at_divisor S L hu h ht,hr.at_divisor S L hu hj ht,
    horizontal_chart S o hd hm hs hc he,horizontal_chart S o hd hm hs hc he,Nat.cast_succ]
  have hc' : (fun i=>screen (c i))∈Tate.Wire.coeffs := by
    have hi := Tate.Wire.inverse (Tate.Wire.coeffs.add_mem Tate.Wire.coeffs.one_mem
      (Tate.Wire.coeffs.mul_mem (ofNat_mem Tate.Wire.coeffs 256) hc.good))
      (fun i=>screen_den (Tate.Wire.bound hc.good i))
    have hv := Tate.Wire.coeffs.mul_mem hc.good (Tate.Wire.coeffs.pow_mem hi 3)
    convert hv using 1
    ext i
    simp only [screen,div_eq_mul_inv,inv_pow,Pi.pow_apply,Pi.inv_apply,Pi.add_apply,
      Pi.mul_apply,Pi.ofNat_apply]
  exact Tate.Wire.first hc' _

private theorem close_powers {x y:K₂} (hx:‖x‖=1) (hy:‖y‖=1)
    (h:‖x-y‖<1) (d:ℕ) : ‖x^d-y^d‖<1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show x^(d+1)-y^(d+1)=(x^d-y^d)*x + y^d*(x-y) by ring]
    exact (norm_add_le_max _ _).trans_lt (max_lt
      (by rw [norm_mul,hx,mul_one];exact ih)
      (by rw [norm_mul,norm_pow,hy,one_pow,one_mul];exact h))

theorem centre_uniform {P:ℤ[X]} (hP:P.map (Int.castRingHom (ZMod 2))≠0) :
    ∃B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A]
    [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {N p:ℕ} [Fact p.Prime] {f:Form p N} {π:A→+*ZMod N}
    (o:Oriented A f) (S:DyadicAt p π) {σ:ℂ→+*K₂},
    (∀a,σ (o.i a)=incl (S.e a)) → B<p → 2∣N → p%8=7 →
    ∀L:AddSubgroup A, OddSpan L →
    ‖P.eval₂ (Int.castRingHom K₂) (σ (cusp (L.map o.i.toAddMonoidHom)))‖=1 := by
  obtain ⟨d,hd,H⟩ := DyadicMarker.modulus hP
  obtain ⟨B,hB⟩ := exclude d hd
  refine ⟨B,?_⟩
  intro A _ _ _ _ _ _ _ N p _ f π o S σ hσ hp hN hm L hL
  let x:=σ (Jcut o L (Right o S.e) 0)
  let y:=σ (cusp (L.map o.i.toAddMonoidHom))
  have hx : Fingerprint p x := odd_marked S o hσ hN hm hL
  have hn : ‖x‖=1 := by
    obtain ⟨_,u,_,hu,he,_⟩ := hx
    exact hu ▸ he 0
  obtain ⟨hg,hr⟩ := j_unit S o hσ hN hm hL
  rw [invJ,map_inv₀] at hg hr
  have hy : ‖y‖=1 := by
    change ‖y⁻¹‖=1 at hg
    rw [norm_inv] at hg
    simpa using congrArg Inv.inv hg
  refine le_antisymm (Drift.integral P hy) (le_of_not_gt ?_)
  intro hbad
  have hc := H y hy hbad
  have hc' : ‖(y⁻¹)^d-1‖<1 := by
    have hn' : y≠0 := norm_ne_zero_iff.mp (by rw [hy];exact one_ne_zero)
    rw [inv_pow,←one_div,div_sub_one (pow_ne_zero _ hn'),norm_div,norm_pow,hy,
      one_pow,div_one,norm_sub_rev]
    exact hc
  apply (hB p hp Fact.out x hx).not_gt
  rw [←sub_add_sub_cancel (x^d) ((y⁻¹)^d) 1]
  exact (norm_add_le_max _ _).trans_lt
    (max_lt (close_powers hn hg (by rw [norm_sub_rev];exact hr) d) hc')

theorem clean_uniform {P:ℤ[X]} (hP:P.map (Int.castRingHom (ZMod 2))≠0) :
    ∃B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A]
    [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {N p:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N} {π ρ:A→+*ZMod N} {L:AddSubgroup A}
    (o:Oriented A f) (S:DyadicAt p π) {σ:ℂ→+*K₂} {g:room N→+*K₂},
    (∀a,σ (o.i a)=incl (S.e a)) → B<p → 2∣N → p%8=7 →
    Reverse o π ρ → OddSpan L → OnCentre o σ ρ L g →
    ∀n:ℕ,Odd n→n∣N→CleanAt n P g := by
  obtain ⟨B,hB⟩ := centre_uniform hP
  refine ⟨B,?_⟩
  intro A _ _ _ _ _ _ _ N p _ _ f π ρ L o S σ g hσ hp hN hm hr hL hg n hn hd
  refine ⟨hg.squares S hr hσ hN hm hL,?_⟩
  rw [hg n hd]
  exact hB o S (σ:=σ) hσ hp hN hm (_root_.DotsCurve.Center.Receiver.CM.level (Head.part ρ hd) L) (odd_level (π:=Head.part ρ hd) hL hn)

end DotsCurve.Center.Receiver.CM.QSeries.Quay
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.OnCentre.squares
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Quay.clean_uniform
