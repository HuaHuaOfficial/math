import ReciprocalSums.WeilPairing.Euler
import ReciprocalSums.DescentCohomology.CTGood

/-! The exact good-prime condition, not p greater than a model bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.Frobenius ReciprocalSums.Shear ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Geometry WeierstrassCurve
open scoped Classical Topology
variable {K p a e:ℕ} [hp:Fact p.Prime] {m ε:ℚ} (s:Sample K ε m)

include s in
theorem exact_frobenius {γ:Γ ℚ} (hf:AbsoluteFrob p γ)
    (h₂:2<p) (ho:¬p∣bad m) (x:Geom m) (hx:(2:ℕ)^e • x=0) :
    rho m γ (rho m γ x)+(p:ℤ) • x=pointTrace m p • rho m γ x:=by
  obtain ⟨L,hL,hchar,halg,ρ,hr⟩:=Good.choose_place hf
  have hp':¬p∣2:=fun h=>not_le.mpr h₂ (Nat.le_of_dvd (by decide) h)
  have htwo : (2:L)≠0 := by simpa using mt (CharP.cast_eq_zero_iff L p 2).mp hp'
  have hb : (bad m:L)≠0 := mt (CharP.cast_eq_zero_iff L p _).mp ho
  obtain ⟨_,hl,he⟩ := numerator s
  rw [bad,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le] at hb
  obtain ⟨h,hne⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨hd,hn⟩ := mul_ne_zero_iff.mp h
  let u := (m.num.natAbs:L)/m.den
  have hu : u≠0 := div_ne_zero hn hd
  have hu' : 1-u≠0 := by
    refine sub_ne_zero.mpr fun h => hne (sub_eq_zero.mpr ?_)
    exact (one_mul _).symm.trans ((div_eq_iff hd).mp h.symm).symm
  have hxL : Sp ρ (ι ℚ m) u := by
    exact ⟨m.num.natAbs,m.den,by rw [map_natCast];exact hd,
      by rw [map_natCast,map_natCast];exact he.symm,by rw [map_natCast,map_natCast];exact (mul_div_cancel₀ _ hd).symm⟩
  have hd₀ : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  have hd₁ : (E u).Δ≠0 := by
    rw [discriminant,show (16:L)=2^4 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hu))
      (pow_ne_zero _ hu')
  have hv:u=subfield L (muBar m p):=by
    have hh:(m.num.natAbs:ℤ)=m.num:=by rw [Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr s.gates.1)]
    have hu:(m.num.natAbs:L)=(m.num:L):=by
      simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:L)) hh
    simp only [u,muBar,map_div₀,map_natCast,map_intCast,hu]
  rw [hv] at hd₁
  rw [hv] at hxL
  obtain ⟨F,hF⟩:=specialization (ℓ:=p) hxL hd₀ hd₁ (sample_frame s).half
  have hK:=exact_two hxL hd₀ hd₁ hF
  have hφ:=frob_eq (w:=muBar m p) hF hr
  rw [←sub_eq_zero]
  apply hK.inj_tors e
  · have h₁ : (2^e:ℕ) • rho m γ x=0 := by rw [←map_nsmul,hx,map_zero]
    have h₂' : (2^e:ℕ) • rho m γ (rho m γ x)=0 := by rw [←map_nsmul,h₁,map_zero]
    rw [smul_sub,smul_add,h₂',smul_comm (2^e:ℕ) (p:ℤ),hx,smul_zero,
        smul_comm (2^e:ℕ) (pointTrace m p),h₁,smul_zero,add_zero,sub_zero]
  change F (act m γ (act m γ x)+(p:ℤ) • x-pointTrace m p • act m γ x)=0
  rw [map_sub,map_add,map_zsmul,map_zsmul,hφ,hφ,sub_eq_zero,
    natCast_zsmul]
  exact FrobProof.counted m h₂ (hd₁) (F x)
end ReciprocalSums.WeilPairing.FixedOdd
end

/-! Carry the same point and same place label to each 2-power layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.Frobenius ReciprocalSums.Shear ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Geometry WeierstrassCurve
open scoped Classical Topology
variable {K p a e:ℕ} [hp:Fact p.Prime] {m ε:ℚ} (s:Sample K ε m)


include s in
theorem lift_label (b:GI) (P:Geom (m:ℚ_[p])) (hP:(2:ℕ)^e • P=0) :
    ∃X:Geom m,(2:ℕ)^e • X=0 ∧ twistedPoint (vertex p) b m X=P:=by
  obtain ⟨X,hX,h⟩:=Moving.lift_at s p e P hP
  refine ⟨actHom m b X,by rw [←map_nsmul,hX,map_zero],?_⟩
  change mapGeom (placeMap (vertex p)) m (act m b⁻¹ (act m b X))=P
  rw [←act_mul,inv_mul_cancel,act_one]
  exact h

include s in
theorem exact_inertia (b:GI) (t:Γ ℚ_[p])
    (ht:AtInertia p (atVertex p b t)) (h₂:2<p) (ho:¬p∣bad m)
    (x:Vect (m:ℚ_[p]) e) : vectors _ e t x=x:=by
  have hp':¬p∣2:=fun h=>not_le.mpr h₂ (Nat.le_of_dvd (by decide) h)
  obtain ⟨X,hX,h⟩:=lift_label s b x.val (show (2:ℕ)^e • x.val=0 from x.property)
  apply Subtype.ext
  change act (m:ℚ_[p]) t x.val=x.val
  have hv:=congrArg (twistedPoint (vertex p) b m) (at_odd s hp' ho ht X hX)
  unfold atVertex at hv
  erw [twisted_action,h] at hv
  exact hv

include s in
theorem exact_local (b:GI) (f:Γ ℚ_[p])
    (hf:AbsoluteFrob p (atVertex p b f)) (h₂:2<p) (ho:¬p∣bad m)
    (x:Vect (m:ℚ_[p]) e) :
    vectors _ e f (vectors _ e f x)-pointTrace m p • vectors _ e f x+p • x=0:=by
  obtain ⟨X,hX,h⟩:=lift_label s b x.val (show (2:ℕ)^e • x.val=0 from x.property)
  have hh:=exact_frobenius s hf h₂ ho X hX
  change act m (atVertex p b f) (act m (atVertex p b f) X)+(p:ℤ) • X=
    pointTrace m p • act m (atVertex p b f) X at hh
  have hv:=congrArg (twistedPoint (vertex p) b m) hh
  unfold atVertex at hv
  erw [map_add,map_zsmul,map_zsmul,twisted_action,twisted_action,h,natCast_zsmul] at hv
  apply Subtype.ext
  change act (m:ℚ_[p]) f (act (m:ℚ_[p]) f x.val)-
    pointTrace m p • act (m:ℚ_[p]) f x.val+p • x.val=0
  rw [sub_add_eq_add_sub]
  exact sub_eq_zero.mpr hv

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! A good prime retained in the finite exceptional set. The actual
point trace, not a free scalar, gives the Euler annihilator on inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.Frobenius ReciprocalSums.Shear ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Geometry WeierstrassCurve
open scoped Classical Topology
variable {K p a e:ℕ} [hp:Fact p.Prime] {m ε:ℚ} (s:Sample K ε m)

variable {B:Type} [CommRing B]

def goodEuler (m:ℚ) (p:ℕ) [Fact p.Prime] (u:B) : B :=
  (p:B)-(pointTrace m p:B)*u+u^2

include s in
theorem good_wall {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (m:ℚ_[p]) e)}
    {z:Γ ℚ_[p]→(B→+Vect (m:ℚ_[p]) e)} (hz:Law R z)
    {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
    (h:Seen b Q R z f t) (hf:AbsoluteFrob p (atVertex p b f))
    (h₂:2<p) (ho:¬p∣bad m) (u:B)
    (ha:∀v y,R f v y=vectors _ e f (v (u*y)))
    (hi:∀v y,R t v y=vectors _ e t (v y))
    (g:Γ ℚ_[p]) (hg:InQ Q (atVertex p b g)) (y:B) :
    z g (goodEuler m p u*y)=0:=by
  have ht (v:B→+Vect (m:ℚ_[p]) e):R t v=v:=by
    apply AddMonoidHom.ext
    intro y
    rw [hi]
    exact exact_inertia s b t ⟨Q,hQ,hc,h.ramified⟩ h₂ ho _
  have he (x:Vect (m:ℚ_[p]) e):(2:ℕ)^e • x=0:=Subtype.ext x.property
  have hodd:=hp.out.odd_of_ne_two (Ne.symm h₂.ne)
  have h₀:=good_factor hodd he ha ht (exact_local s b f hf h₂ ho) h.singular_class
  have h₁:z t (goodEuler m p u*y)=0:=DFunLike.congr_fun h₀ y
  obtain ⟨i,hi,hj⟩:=h.ray g hg
  rw [hi]
  clear hi hj
  induction i with
  | zero=>rw [pow_zero,hz.one];rfl
  | succ i ih=>
    rw [pow_succ',hz,ht,AddMonoidHom.add_apply,h₁,ih,zero_add]

theorem pay_good {X:Type} [AddCommGroup X] (v:B→+X) (u:B)
    (h:∀y:B,v (goodEuler m p u*y)=0)
    (hb:goodEuler m p u∣(2:B)^a) : (2:ℕ)^a • v=0:=by
  obtain ⟨b,hb⟩:=hb
  apply AddMonoidHom.ext
  intro y
  change (2:ℕ)^a • v y=0
  rw [←map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hb,mul_assoc,h]

end ReciprocalSums.WeilPairing.FixedOdd
end

/- Original coefficient definitions for the wall comparison, moved before
the ramified estimates so the two matching readings use the same elements. -/
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
def localSign (D:ℚ_[p]) : ℤˣ := if IsSquare D then 1 else -1
end ReciprocalSums.WeilPairing.FixedOdd.Node
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology
def scaleAt (m:ℚ) (p:ℕ) [Fact p.Prime] : ℚ_[p] :=
  if ‖(m:ℚ_[p])‖<1 then 1 else if ‖(m:ℚ_[p])-1‖<1 then -1 else m

def badTrace (m:ℚ) (p:ℕ) [Fact p.Prime] : ℤ :=
  if Even (scaleAt m p).valuation then (localSign (-scaleAt m p):ℤ) else 0

section
variable {B:Type} [CommRing B]
def badEuler (m:ℚ) (p:ℕ) [Fact p.Prime] (w:B) : B :=
  if badTrace m p=0 then 1 else (p:B)-(badTrace m p:B)*w
end

def localEuler (m:ℚ) (p:ℕ) [Fact p.Prime] {B:Type} [CommRing B] (w:B) : B :=
  if p∣bad m then badEuler m p w else goodEuler m p w
end ReciprocalSums.WeilPairing.FixedOdd
end
