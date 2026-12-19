import ReciprocalSums.Descent.QuadraticPairs.Crowd
import ReciprocalSums.LocalFields.OneLocal
import ReciprocalSums.Frobenius.FrobAtPrime
import ReciprocalSums.RayClassGroups.Move
import ReciprocalSums.WeilPairing.Full

/-! Fixed odd primes: the geometric Kummer boundary on inertia costs an
integer depending only on the base parameter and the prime.  The auxiliary
dyadic clock, its height, the point and the division depth are quantified
*after* that integer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer Filter Finset IsUltrametricDist WeierstrassCurve
open ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
variable {m:ℚ_[p]}
variable {P Q:Geom m} {U:Subgroup (Γ ℚ_[p])} {e:ℕ}
variable {x y z a d l:(PadicAlgCl p)} {g:(Γ ℚ_[p])}
variable {B:Type} [Group B] [Finite B] {h:ℕ}

lemma FixedAt.zsmul (hf:FixedAt U P) (i:ℤ):FixedAt U (i • P):=by
  intro g hg
  change actHom m g (i • P)=_
  rw [map_zsmul,show actHom m g P=P from hf g hg]

lemma FixedAt.add (hf:FixedAt U P) (hq:FixedAt U Q):FixedAt U (P+Q):=by
  intro g hg
  rw [act_add,hf g hg,hq g hg]

theorem pay {j c:ℕ} (hj:0<j) (hc:j≤c) (hp:FixedAt U P) (ht:Lift U e (j • P)) :
    Lift U e ((2:ℕ)^c • P):=by
  obtain ⟨Q,hQ,hfix⟩:=ht
  have hd:Nat.gcd j (2^e) ∣ 2^c:=by
    obtain ⟨u,_,hu⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right j (2^e))
    have hm:u≤c:=(show u<2^u from Nat.lt_two_pow_self).le.trans
      ((hu.symm.le.trans (Nat.le_of_dvd hj (Nat.gcd_dvd_left _ _))).trans hc)
    rw [hu]
    exact pow_dvd_pow _ hm
  obtain ⟨b,hb⟩:=hd
  let s:=Nat.gcdA j (2^e)
  let t:=Nat.gcdB j (2^e)
  refine ⟨b • (s • Q+t • P),?_,((hfix.zsmul s).add (hp.zsmul t)).smul _⟩
  rw [hb,mul_comm (Nat.gcd _ _) b,mul_smul,smul_comm ((2:ℕ)^e) b]
  apply congrArg (fun R:Geom m=>b • R)
  rw [smul_add,smul_comm ((2:ℕ)^e) s,hQ,smul_comm ((2:ℕ)^e) t]
  have he:(Nat.gcd j (2^e) : ℤ)=s*(j:ℤ)+t*((2^e:ℕ):ℤ):=by
    rw [Nat.gcd_eq_gcd_ab]
    unfold s t
    ring
  have hh:=congrArg (fun u:ℤ=>u • P) he
  simp only [add_smul,mul_smul,natCast_zsmul] at hh
  exact hh.symm

lemma p_small: ‖(p:(PadicAlgCl p))‖<1:=by
  rw [←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,PadicAlgCl.norm_extends,Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

lemma coordinate_fixed (h:Cluster m a d l) (hf:act m g P=P):
    g (ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P)=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P:=by
  have hx: g (rawX P)=rawX P:=by
    have hv:rawX (act m g P)=g (rawX P):=by
      cases P with
      | zero=>exact (map_zero _).symm
      | some u v h=>rfl
    rw [hf] at hv
    exact hv.symm
  rw [ReciprocalSums.WeilPairing.FixedOdd.Node.projected,map_div₀,map_sub,hx,(h.rational g).1,(h.rational g).2.1]

theorem Cluster.multiple (hc:Cluster m a d l) (ho:p≠2) {b:ℕ} (hb:‖l‖=‖(p:(PadicAlgCl p))‖^b)
    (w:(Γ ℚ_[p])→*B) (hw:Nat.card B=2^h) (hs:∀σ:(Γ ℚ_[p]),w σ=1→act m σ P=P)
    (hg:Gentle g) (hy:y^2=(p:(PadicAlgCl p))) (hf:g y= -y) (hgw:w g=1) :
    ∃j:ℕ,0<j ∧ j≤2*(b+1) ∧ Regular a d (j • P):=by
  by_contra! hbad
  let Q (i:Fin (b+1)):= (i.val+1) • P
  let x (i:Fin (b+1)):=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i)
  have hd (i:Fin (b+1)):Q i+Q i≠0 ∧ ‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i+Q i)‖<1:=by
    have h':¬Regular a d (Q i+Q i):=by
      unfold Q
      rw [←add_smul]
      exact hbad _ (by omega) (by omega)
    exact ⟨fun e'=>h' (Or.inl e'),lt_of_not_ge fun e'=>h' (Or.inr e')⟩
  have hQ (i:Fin (b+1)):Q i≠0:=by
    intro he
    exact (hd i).1 (by rw [he,zero_add])
  have hx (i:Fin (b+1)):‖l‖<‖x i‖ ∧ ‖x i‖<1:=
    (hc.coord.duplicate (hd i).1).annulus (four ho) hc.pos hc.small (hd i).2
  have hnum (i:Fin (b+1)) : ∃k:Fin b,‖x i‖=‖(p:(PadicAlgCl p))‖^k.val:=by
    have hw':∀σ:(Γ ℚ_[p]),w σ=1→σ (x i)=x i:=by
      intro σ hσ
      apply coordinate_fixed hc
      change actHom m σ ((i.val+1) • P)=_
      rw [map_nsmul,show actHom m σ P=P from hs σ hσ]
    obtain ⟨k,hk⟩:=grid w hw hw' ho hg hy hf hgw (hc.pos.trans (hx i).1) (hx i).2
    refine ⟨⟨k,?_⟩,hk⟩
    by_contra! h'
    exact (hx i).1.not_ge (hk.le.trans
      ((pow_le_pow_of_le_one (norm_nonneg _) p_small.le h').trans_eq hb.symm))
  choose f hf' using hnum
  obtain ⟨i,j,hij,hij'⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have collide (i j:Fin (b+1)) (hne : j < i) (hij':f i=f j):False:=by
    have same:‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q j)‖=‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i)‖:=by
      change ‖x j‖=‖x i‖
      rw [hf' j,hf' i,hij']
    rcases hc.collision ho (hQ i) (hQ j) (hx i).1 (hx i).2 same with ha|ha
    · unfold Q at ha
      rw [←add_smul] at ha
      exact hbad _ (by omega) (by omega) ha
    unfold Q at ha
    have hsub:(i.val+1) • P-(j.val+1) • P=(i.val-j.val) • P:=by
      apply sub_eq_iff_eq_add.mpr
      rw [←add_smul,show i.val-j.val+(j.val+1)=i.val+1 by omega]
    rw [hsub] at ha
    exact hbad _ (by omega) (by omega) ha
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact collide j i h' hij'.symm
  exact collide i j h' hij'

def Bound (m:ℚ_[p]) (c:ℕ) : Prop :=
  ∀{U:Subgroup (Γ ℚ_[p])},(∀σ∈U,Gentle σ)→
  (∃g∈U,∃y:(PadicAlgCl p),y^2=(p:(PadicAlgCl p)) ∧ g y= -y)→
  ∀{B:Type} [Group B] [Finite B] {h:ℕ} (w:(Γ ℚ_[p])→*B),Nat.card B=2^h→
  (∀σ∈U,w σ=1)→∀ (e:ℕ) (D:Geom m),
  (∀σ:(Γ ℚ_[p]),w σ=1→act m σ ((2:ℕ)^e • D)=(2:ℕ)^e • D)→
    ∃Q:Geom m,(2:ℕ)^e • Q=0 ∧ ∀σ∈U,act m σ Q-Q=(2:ℕ)^c • (act m σ D-D)

theorem bound (ho:p≠2) (hm:m≠0) (hl:m≠1) : ∃c:ℕ,Bound m c:=by
  suffices ∃c:ℕ,∀{U:Subgroup (Γ ℚ_[p])},(∀σ∈U,Gentle σ)→
      (∃g∈U,∃y:(PadicAlgCl p),y^2=(p:(PadicAlgCl p)) ∧ g y= -y)→
      ∀{B:Type} [Group B] [Finite B] {h:ℕ} (w:(Γ ℚ_[p])→*B),Nat.card B=2^h→
      (∀σ∈U,w σ=1)→∀ (e:ℕ) (P:Geom m),
      (∀σ:(Γ ℚ_[p]),w σ=1→act m σ P=P)→Lift U e ((2:ℕ)^c • P) by
    obtain ⟨c,hc⟩:=this
    refine ⟨c,?_⟩
    intro U hu hg B _ _ h w hw hs e D hd
    obtain ⟨R,hR,hr⟩:=hc hu hg w hw hs e _ hd
    refine ⟨(2:ℕ)^c • D-R,?_,fun σ hσ=>?_⟩
    · rw [smul_sub,hR,smul_comm,sub_self]
    change actHom m σ ((2:ℕ)^c • D-R)-_=_
    rw [map_sub,map_nsmul,show actHom m σ R=R from hr σ hσ,smul_sub]
    change (2:ℕ)^c • act m σ D-R-_=_
    abel
  rcases choose_cluster hm hl with hsm|⟨a,d,l,hc⟩
  · refine ⟨2,?_⟩
    intro U hu hg B _ _ h w hw hs e P hd
    exact smooth_divide ho hm hl hu hsm (fun σ hσ=>hd _ (hs _ hσ)) trivial e
  obtain ⟨v,hv⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ_[p]) l).mpr
    (fun σ=>(hc.rational σ).2.2)
  have hv':‖v‖=‖l‖:=by rw [←PadicAlgCl.norm_extends p v,hv]
  have hv₀:0<v.valuation:=by
    have ht:=Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp (hc.pos.trans_eq hv'.symm))
    by_contra! h'
    exact hc.small.not_ge ((one_le_zpow₀ (by exact_mod_cast hp.out.one_lt.le : 1≤(p:ℝ))
      (neg_nonneg.mpr h')).trans_eq (ht.symm.trans hv'))
  let b:=v.valuation.toNat
  have hb:‖l‖=‖(p:(PadicAlgCl p))‖^b:=by
    rw [←hv',Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp (hc.pos.trans_eq hv'.symm)),
      ←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,PadicAlgCl.norm_extends,Padic.norm_p,
      ←zpow_neg_one,←zpow_natCast]
    unfold b
    rw [Int.toNat_of_nonneg hv₀.le,←zpow_mul,neg_one_mul]
  refine ⟨8*(b+1),?_⟩
  intro U hu hg B _ _ h w hw hs e P hd
  obtain ⟨g,hg,y,hy,hf⟩:=hg
  obtain ⟨j,hj,hj',hr⟩:=hc.multiple ho hb w hw hd (hu g hg) hy hf (hs _ hg)
  have hP:FixedAt (p:=p) (m:=m) U P:=fun σ hσ=>hd _ (hs _ hσ)
  have hh:=smooth_divide ho hm hl hu (hc.smooth ho hm hl) (hP.smul j) hr e
  rw [←mul_smul] at hh
  exact pay (by omega) (by omega) hP hh


section Real
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open Ideal NumberField MulAction
open scoped Pointwise

def gate (b:GI) (Q:Ideal ZI) : Subgroup (Γ ℚ_[p]) where
  carrier:={g|InQ Q (atVertex p b g)}
  one_mem':=by change InQ Q (atVertex p b 1);rw [map_one];intro x;rw [one_smul]
  mul_mem':=by
    intro g f hg hf
    change InQ Q (atVertex p b (g*f))
    rw [map_mul]
    exact InQ.mul hg hf
  inv_mem':=by
    intro g hg
    change InQ Q (atVertex p b g⁻¹)
    rw [map_inv]
    exact InQ.inv hg

theorem gate_flip {b:GI} {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {i:AA→+*(PadicAlgCl p)} (hi:Branch p b Q i) :
    ∃g∈gate (p:=p) b Q,∃y:(PadicAlgCl p),y^2=(p:(PadicAlgCl p)) ∧ g y= -y:=by
  obtain ⟨r,hr⟩:=ZI_pow (p:=2) (p:ZI)
  obtain ⟨g,hg,hgr⟩:=inertia_at_flip hp.out hr Q
  have hq:g∈stabilizer GI Q:=by
    apply mem_stabilizer_iff.mpr
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem,←Ideal.Quotient.eq_zero_iff_mem,InQ.inv hg,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [hi.full] at hq
  obtain ⟨t,ht⟩:=hq
  change atVertex p b t=g at ht
  subst g
  refine ⟨t,hg,i (algebraMap ZI AA r),?_,?_⟩
  · rw [←map_pow,←map_pow,hr,map_natCast,map_natCast]
  rw [←hi.lift]
  change i (algebraMap ZI AA (atVertex p b t • r))=_
  rw [hgr,map_neg,map_neg]

theorem inertia_cost (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    ∃k:ℕ,∀(b:GI)(Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
      (i:AA→+*(PadicAlgCl p)),Branch p b Q i→
    ∀{B:Type} [Group B] [Finite B] {h:ℕ}(w:(Γ ℚ_[p])→*B),Nat.card B=2^h→
      (∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→w g=1)→∀(e:ℕ)(D:Geom m),
      (∀g:(Γ ℚ_[p]),w g=1→act m g ((2:ℕ)^e • D)=(2:ℕ)^e • D)→
      ∃T:Geom m,(2:ℕ)^e • T=0 ∧ ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→
        act m g T-T=(2:ℕ)^k • (act m g D-D):=by
  obtain ⟨k,hk⟩:=bound ho hm hl
  refine ⟨k,?_⟩
  intro b Q hQ hP i hi B _ _ h w hw hs e D hd
  exact hk (U:=gate (p:=p) b Q) (fun g h' z hz=>hi.inertia h' hz) (gate_flip hi) w hw hs e D hd

end Real

end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end

/- Finite-table realization at a fixed odd prime. -/


/-! The one-place Kummer correction upgrades simultaneously to every
address. The exponent is taken before the place label, address group,
its height, the division exponent, and the entire family of lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]}

theorem inertia_rows (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    ∃k:ℕ,∀ (b:GI) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
      (i:AA→+*PadicAlgCl p), Branch p b Q i →
    ∀ {I:Type} [AddCommGroup I] [Finite I] {h:ℕ} (s:(Γ ℚ_[p])→I), Nat.card I=2^h →
      (∀g f,s (g*f)=s g+s f) →
      (∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→s g=0) →
    ∀ (e:ℕ) (D:I→Geom m),
      (∀g:(Γ ℚ_[p]),∀j:I,act m g ((2:ℕ)^e • D (j+s g))=(2:ℕ)^e • D j) →
    ∃x:I→Geom m,(∀j,(2:ℕ)^e • x j=0) ∧
      ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→∀j:I,
        act m g (x (j+s g))-x j=(2:ℕ)^k • (act m g (D (j+s g))-D j):=by
  obtain ⟨k,hk⟩:=ReciprocalSums.EllipticCurves.Tower.Binary.Odd.inertia_cost ho hm hl
  refine ⟨k,?_⟩
  intro b Q hQ hP i hi I aI fi h s he hs hI e D hD
  let w:(Γ ℚ_[p])→*Multiplicative I:=
    { toFun := fun g=>Multiplicative.ofAdd (s g)
      map_one' := by
        change s 1=0
        have hx:=hs 1 1
        rw [one_mul] at hx
        exact add_left_cancel (hx.symm.trans (add_zero _).symm)
      map_mul' := fun g f=>congrArg Multiplicative.ofAdd (hs g f) }
  have hw:Nat.card (Multiplicative I)=2^h:=
    (Nat.card_congr (@Multiplicative.ofAdd I).symm).trans he
  have hι:∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→w g=1:=fun g hg=>
    congrArg Multiplicative.ofAdd (hI g hg)
  have hc (j:I) : ∃T:Geom m,(2:ℕ)^e • T=0 ∧ ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→
      act m g T-T=(2:ℕ)^k • (act m g (D j)-D j):=by
    apply hk b Q i hi w hw hι e
    intro g hg
    change s g=0 at hg
    simpa only [hg,add_zero] using hD g j
  choose x hx hx' using hc
  refine ⟨x,hx,?_⟩
  intro g hg j
  rw [hI g hg,add_zero]
  exact hx' j g hg

end ReciprocalSums.WeilPairing.FixedOdd
