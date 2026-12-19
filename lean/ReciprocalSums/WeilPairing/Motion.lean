import ReciprocalSums.LocalOperators.Outer
import ReciprocalSums.Diophantine.Parity
import ReciprocalSums.Diophantine.GeometricReduction
import ReciprocalSums.Diophantine.BocksteinPlaces
import ReciprocalSums.Descent.SplitPrimes.FrobTrace
import ReciprocalSums.WeilPairing.Open
import ReciprocalSums.Frobenius.InertiaPrime

/-! # The actual local embedding and prime-field specialization
Reducing a global point which is rational in this completion gives a
Frobenius-fixed point.  This does not require surjectivity onto the
decomposition group and avoids a second arbitrary choice of prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Inert ReciprocalSums.DescentCohomology.Tame
open WeierstrassCurve IsLocalRing
open scoped Classical NNReal

variable {r:ℕ} [hr:Fact r.Prime]
abbrev loc (r:ℕ) [Fact r.Prime] : AA →+* PadicAlgCl r :=
  closureMap (placeMap (vertex r))

def Compatible (r:ℕ) [Fact r.Prime] {k:Type} [Field k] (ρ:ZI→+*k) : Prop :=
  (∀a:ZI,‖loc r (algebraMap ZI AA a)‖≤1) ∧
  ∀a:ZI,ρ a=0 ↔ ‖loc r (algebraMap ZI AA a)‖<1

theorem geometric_place (r:ℕ) [hr:Fact r.Prime] :
    ∃(k:Type) (_:Field k), CharP k r ∧ IsAlgClosed k ∧ ∃ρ:ZI→+*k, Compatible r ρ:=by
  let v:Valuation (PadicAlgCl r) ℝ≥0:=(PadicAlgCl.valued r).v
  let V:=v.valuationSubring
  let j:ZI→+*PadicAlgCl r:=(loc r).comp (algebraMap ZI AA)
  have hj (x:ZI) : v (j x) ≤ 1 := by
    have ht:IsIntegral ℤ (algebraMap ZI AA x):=x.property
    exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
      (IsIntegral.map_of_comp_eq (algebraMap ℤ v.integer) (loc r) (Subsingleton.elim _ _) ht)
  let f:ZI→+*V:={
    toFun x:=⟨j x,hj x⟩
    map_zero':=Subtype.ext (map_zero j)
    map_one':=Subtype.ext (map_one j)
    map_add' x y:=Subtype.ext (map_add j _ _)
    map_mul' x y:=Subtype.ext (map_mul j _ _) }
  let ψ:ZI→+*ResidueField V:=(IsLocalRing.residue V).comp f
  have hψ (x:ZI):ψ x=0 ↔ v (j x)<1:=by
    change IsLocalRing.residue V (f x)=0 ↔ _
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (v:=v)
  have hchar:CharP (ResidueField V) r:=by
    apply (CharP.charP_iff_prime_eq_zero (R:=ResidueField V) hr.out).mpr
    rw [←map_natCast ψ]
    apply (hψ _).mpr
    rw [map_natCast]
    have h:v (r:PadicAlgCl r)=1/(r:ℝ≥0):=PadicAlgCl.valuation_p r
    rw [h,div_lt_iff₀ (by exact_mod_cast hr.out.pos : (0:ℝ≥0)<r),one_mul]
    exact_mod_cast hr.out.one_lt
  let i:=algebraMap (ResidueField V) (AlgebraicClosure (ResidueField V))
  refine ⟨_,inferInstance,inferInstance,inferInstance,i.comp ψ,fun a=>?_,fun a=>?_⟩
  · exact hj a
  rw [RingHom.comp_apply,map_eq_zero_iff i i.injective,hψ]
  rfl

variable {k:Type} [Field k] [CharP k r] {ρ:ZI→+*k}
theorem reduced_base (hp:Compatible r ρ) {x:AA} {u:k} (hx:Sp ρ x u)
    (hf:∀g:Γ ℚ_[r], g (loc r x)=loc r x) : u^r=u:=by
  obtain ⟨z,hz⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ_[r]) (loc r x)).mpr hf
  obtain ⟨a,b,hb,hab,hu⟩:=hx
  let j:ZI→+*PadicAlgCl r:=(loc r).comp (algebraMap ZI AA)
  have h : j a=j b * (z:PadicAlgCl r):=by
    change loc r (algebraMap ZI AA a)=loc r (algebraMap ZI AA b) * algebraMap ℚ_[r] (PadicAlgCl r) z
    rw [hab,map_mul,hz]
  have hunit : ‖j b‖=1 := le_antisymm (hp.1 b) (not_lt.mp (mt (hp.2 b).mpr hb))
  have hle : ‖z‖≤1 := by
    have h' : ‖j a‖≤1:=hp.1 a
    rwa [h,norm_mul,PadicAlgCl.norm_extends,hunit,one_mul] at h'
  let w:ℤ_[r]:=⟨z,hle⟩
  let t:ℕ:=(PadicInt.toZMod w).val
  have hnear : ‖z-(t:ℚ_[r])‖<1:=by
    have he:‖w-(t:ℤ_[r])‖<1:=(ReciprocalSums.Diophantine.Parity.Sq.mod_zero _).mp
      (by rw [map_sub,map_natCast,show (t:ZMod r)=PadicInt.toZMod w from
        ZMod.natCast_zmod_val _,sub_self])
    rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at he
    exact he
  have hz' : ρ (a-b*t)=0:=by
    apply (hp.2 _).mpr
    change ‖j (a-b*t)‖<1
    have e:j (a-b*t)=j b*((z-(t:ℚ_[r]):ℚ_[r]):PadicAlgCl r):=by
      change j (a-b*t)=j b * algebraMap ℚ_[r] (PadicAlgCl r) (z-t)
      rw [map_sub,map_mul,map_natCast,h,map_sub,map_natCast,mul_sub]
    rwa [e,norm_mul,hunit,one_mul,PadicAlgCl.norm_extends]
  rw [map_sub,map_mul,map_natCast,hu,sub_eq_zero] at hz'
  rw [mul_left_cancel₀ hb hz']
  simpa only [map_natCast] using from_base k (t:ZMod r)

theorem finite_fix {m:ℚ} {w:ZMod r} {X:Geom m} {Q:Fiber k w}
    (hp:Compatible r ρ) (h:Carries ρ X Q)
    (hf:∀g:Γ ℚ_[r], act (m:ℚ_[r]) g (mapGeom (placeMap (vertex r)) m X)=
      mapGeom (placeMap (vertex r)) m X) : frob k w Q=Q:=by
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
  let xy : Geom (m:ℚ_[r]) → PadicAlgCl r × PadicAlgCl r
    | .zero => (0,0)
    | .some x y _ => (x,y)
  have hs (i:Fin 3) : Sp ρ ((inc ρ ∘ v) i / (inc ρ ∘ v) 2)
      ((drop ρ ∘ v) i / (drop ρ ∘ v) 2) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (spec ρ (v i)).mul ((spec ρ (v 2)).inv hc)
  apply (Affine.Point.some.injEq ..).mpr
  exact ⟨reduced_base hp (hs 0) (fun g=>congrArg (fun P=>(xy P).1) (hf g)),
    reduced_base hp (hs 1) (fun g=>congrArg (fun P=>(xy P).2) (hf g))⟩

end ReciprocalSums.WeilPairing.Moving
end

/-! # A bound from one good Frobenius on all rational 2-primary torsion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.Shear ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound Clock
open scoped Classical
variable {K r:ℕ} {ε m:ℚ} {γ:Γ ℚ} [Fact r.Prime] (s:Sample K ε m)

include s in
theorem lift_at (r:ℕ) [Fact r.Prime] (e:ℕ) (P:Geom (m:ℚ_[r])) (hp:(2:ℕ)^e • P=0) :
    ∃X:Geom m, (2:ℕ)^e • X=0 ∧ mapGeom (placeMap (vertex r)) m X=P:=by
  have h:Specializes (mapGeom (placeMap (vertex r)) m):=by
    constructor
    · intro x _ hx
      apply geom_map_inj
      rw [hx,map_zero]
    intro y hy
    rw [two_smul] at hy
    obtain ⟨T,ht⟩:=lift_geom_two s.gates.1.ne' s.gates.2.1.ne (vertex r) y hy
    exact ⟨T.val,T.property,ht⟩
  exact h.lift_tors (sample_frame s).half e P hp

include s in
theorem annihilate (hf:AbsoluteFrob r γ) (h₂:2<r) (hb:modelBound m<r)
    {e:ℕ} {X:Geom m} (hx:(2:ℕ)^e • X=0)
    (hfix:∀g:Γ ℚ_[r], act (m:ℚ_[r]) g (mapGeom (placeMap (vertex r)) m X)=
      mapGeom (placeMap (vertex r)) m X) :
    pointCount m r • X=0:=by
  obtain ⟨k',hk',hchar',_,ρ',hρ'⟩:=Good.choose_place hf
  have hd:=(hρ'.model s.gates.1.ne' s.gates.2.1.ne hb).2
  obtain ⟨k,hk,hchar,halg,ρ,hr⟩:=geometric_place r
  have hu:=rat_place (m:=m) (ℓ:=r) ρ (max_lt_iff.mp hb).1
  have he:=good_fiber k hd
  have hc:(E (ι ℚ m)).Δ≠0:=delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  obtain ⟨F,hF⟩:=specialization (ℓ:=r) hu hc he (sample_frame s).half
  apply (exact_two hu hc he hF).inj_tors e
  · rw [smul_comm,hx,smul_zero]
  have hr' := finite_fix hr (w:=muBar m r) (hF X) hfix
  have hp:=FrobProof.counted m h₂ he (F X)
  rw [hr',hr',pointTrace,sub_smul,add_smul,natCast_zsmul,natCast_zsmul,one_smul,
    add_comm (F X)] at hp
  rw [map_nsmul]
  exact (sub_eq_self.mp hp.symm)

theorem cut_exponent {A:Type} [AddCommGroup A] {a n e:ℕ} {x:A}
    (hx:(2:ℕ)^e • x=0) (hn:n • x=0) (ha:¬(2:ℕ)^a ∣ n) : (2:ℕ)^a • x=0:=by
  obtain ⟨d,_,hd⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  have h:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  rw [hd] at h
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hd]
  apply pow_dvd_pow
  by_contra! he
  exact ha (dvd_trans (pow_dvd_pow 2 he.le) h)

include s in
theorem count_ceiling (hf:AbsoluteFrob r γ) (h₂:2<r) (hb:modelBound m<r)
    {a:ℕ} (ha:¬(2:ℕ)^a ∣ pointCount m r) (e:ℕ) :
    Nat.card (Fixed (m:ℚ_[r]) ⊤ e)≤Nat.card (Cap (Geom m) a):=by
  letI:=finite_vectors s.gates.1.ne' s.gates.2.1.ne a
  choose f hk he using fun P:Fixed (m:ℚ_[r]) ⊤ e=>lift_at s r e P.val.val P.val.property
  have hh (P:Fixed (m:ℚ_[r]) ⊤ e) : (2:ℕ)^a • f P=0:=by
    apply cut_exponent (hk P) _ ha
    apply annihilate s hf h₂ hb (hk P)
    intro g
    rw [he]
    exact P.property g trivial
  apply Nat.card_le_card_of_injective (fun P=>(⟨f P,hh P⟩:Cap (Geom m) a))
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact (he P).symm.trans ((congrArg (mapGeom (placeMap (vertex r)) m)
    (congrArg Subtype.val h)).trans (he Q))

end ReciprocalSums.WeilPairing.Moving
end

/-! # Uniformity at the moving split odd place from the same measured trace -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank NumberField
open Filter Clock
open scoped Classical Topology
variable {K p:ℕ} {χ:Quad ℚ} {m ε:ℚ} (s:Sample K ε m)

theorem branch_all (hχ:Cuts (-(p:ℚ)) χ) {r:ℕ} [Fact r.Prime] (g:cutGroup χ)
    (hg:AbsoluteFrob r g.val) (h₂:2<r) (hr:p<r) (a:Γ ℚ) :
    (cutGroup χ).comap (atVertex r a).toMonoidHom=⊤:=by
  have hpn:0<p:=Nat.pos_of_ne_zero (fun h=>hχ.ne (by rw [h];simp))
  have hs:IsSquare (-(p:ZMod r)):=by
    obtain ⟨x,_,hx,hfix⟩:=hχ
    rw [map_neg,map_natCast] at hx
    have hi:IsIntegral ℤ x:=by
      apply IsIntegral.of_pow (show 0<2 by decide)
      rw [hx]
      exact (isIntegral_natCast (R:=ℤ) p).neg
    let u:ZI:=⟨x,hi⟩
    have hu:u^2=-(p:ZI):=by
      apply RingOfIntegers.ext
      change (algebraMap ZI AA) (u^2)=(algebraMap ZI AA) (-(p:ZI))
      rw [map_pow,map_neg,map_natCast]
      exact hx
    have hv:g.val • u=u:=by
      apply RingOfIntegers.ext
      change g.val x=x
      rw [hfix,show χ g.val=1 from g.property,sign_one,one_mul]
    obtain ⟨k,hk,hkp,ρ,hρ⟩:=hg.field
    exact fixed_square ρ hρ hv (by rw [map_neg,map_natCast,←map_pow,hu,map_neg,map_natCast])
  have hn:(p:ZMod r)≠0:=by
    intro h
    exact hr.not_ge (Nat.le_of_dvd hpn ((CharP.cast_eq_zero_iff (ZMod r) r _).mp h))
  have ht:IsSquare (Rat.castHom ℚ_[r] (-(p:ℚ))):=by
    have h:=ReciprocalSums.Diophantine.Parity.Sq.of_residue h₂.ne' (x:=-(p:ℤ_[r]))
      (by rw [map_neg,map_natCast];exact neg_ne_zero.mpr hn)
      (by rw [map_neg,map_natCast];exact hs)
    rw [map_neg,map_natCast]
    rw [PadicInt.coe_neg,PadicInt.coe_natCast] at h
    exact h
  have he:=((hχ.restrict (Rat.castHom ℚ_[r])).eq_iff cuts_one).mpr (by rw [div_one];exact ht)
  apply top_unique
  intro z _
  have hz:χ (resGal (Rat.castHom ℚ_[r]) z)=1:=
    congrArg (fun t:Quad ℚ_[r]=>t z) he
  change χ (a*resGal (Rat.castHom ℚ_[r]) z*a⁻¹)=1
  rw [map_mul,map_mul,hz,mul_one,map_inv,mul_inv_cancel]

include s in
theorem constant_place (χ:Quad ℚ) (p:ℕ) [Fact p.Prime] (ho:p≠2) :
    ∃c:ℕ,∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (m:ℚ_[p]) ((cutGroup χ).comap (atVertex p a).toMonoidHom) e)≤c:=by
  let H:Subgroup (Γ ℚ_[p]):=(cutGroup χ).comap (atVertex p 1).toMonoidHom
  have oh:IsOpen (H:Set (Γ ℚ_[p])):=(cut_open χ).preimage (atVertex p 1).continuous
  have hm:(m:ℚ_[p])≠0:=by exact_mod_cast s.gates.1.ne'
  have hl:(m:ℚ_[p])≠1:=by exact_mod_cast s.gates.2.1.ne
  obtain ⟨c,hc⟩:=finite_price p ho oh hm hl
  refine ⟨c,fun a e=>?_⟩
  have he:(cutGroup χ).comap (atVertex p a).toMonoidHom=H:=by
    ext g
    change χ (a*resGal (Rat.castHom ℚ_[p]) g*a⁻¹)=1 ↔
      χ (1*resGal (Rat.castHom ℚ_[p]) g*1⁻¹)=1
    rw [map_mul,map_mul,map_inv,mul_right_comm (χ a),mul_inv_cancel,one_mul,
      one_mul,inv_one,mul_one]
  rw [he]
  exact hc e

variable {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])

theorem bounded_power {f:I→ℕ} {x:ℤ_[2]} (hx:x≠0)
    (ht:Tendsto (fun i=>(f i:ℤ_[2])) L (𝓝 x)) :
    ∃a:ℕ,∀ᶠ i in L,¬(2:ℕ)^a ∣ f i:=by
  have hn:‖(2:ℤ_[2])‖=1/2:=by simpa using PadicInt.norm_p (p:=2)
  obtain ⟨a,ha⟩:=exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (by norm_num:(1/2:ℝ)<1)
  refine ⟨a,?_⟩
  filter_upwards [ht.norm.eventually (Ioi_mem_nhds ha)] with i hi
  rintro ⟨j,hj⟩
  change (1/2:ℝ)^a< ‖(f i:ℤ_[2])‖ at hi
  exact hi.not_ge (by
    change ‖(f i:ℤ_[2])‖≤(1/2:ℝ)^a
    rw [hj,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,hn]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))

include hp hr in
theorem bounded_count {g:I→Γ ℚ} (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i))
    (hg:Tendsto (fun i=>J_matrix s (g i)) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1) (hτ:(J_matrix s τ).trace≠2) :
    ∃a:ℕ,∀ᶠ i in L,¬(2:ℕ)^a ∣ pointCount m (r i):=by
  have ht:=TraceLift.limit s hp hr hf hg hd
  apply bounded_power (x:=1+1-(J_matrix s τ).trace)
  · rw [one_add_one_eq_two]
    exact sub_ne_zero.mpr hτ.symm
  have hn:=((ReciprocalSums.DescentCohomology.Turn.prime hr).add_const (1:ℤ_[2])).sub ht
  simpa only [pointTrace,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    sub_sub_cancel] using hn

include hp hr in
theorem uniform (hχ:Cuts (-(p:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>J_matrix s (g i).val) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1) (hτ:(J_matrix s τ).trace≠2) :
    ∃c:ℕ,∀ᶠ i in L,∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (m:ℚ_[r i]) ((cutGroup χ).comap (atVertex (r i) a).toMonoidHom) e)≤c:=by
  obtain ⟨b,hb⟩:=bounded_count s hp hr (g:=fun i=>(g i).val) hf hg hd hτ
  refine ⟨Nat.card (Cap (Geom m) b),?_⟩
  filter_upwards [hf,hb,hp.eventually (eventually_gt_atTop 2),
    hp.eventually (eventually_gt_atTop (modelBound m)),hp.eventually (eventually_gt_atTop p)]
    with i hfi hbi h₂ hmi hpi
  intro a e
  rw [branch_all hχ (g i) hfi h₂ hpi a]
  exact count_ceiling s hfi h₂ hmi hbi e

end ReciprocalSums.WeilPairing.Moving
end
