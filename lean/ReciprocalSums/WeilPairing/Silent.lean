import ReciprocalSums.WeilPairing.Conductor

/-! A one-clock bill follows from a point charge restricted to the
kernel of the angle. The orbit transports cost nothing; the final
anti-projection costs just one binary digit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}
variable {H:Subgroup (Γ K)} {a:ℕ}

def quiet (hb:Sweep H b) : Subgroup (Γ K) where
  carrier:={g | g∈H ∧ b g=0}
  one_mem':=⟨H.one_mem,hb.one⟩
  mul_mem' {g f} hg hf:=⟨H.mul_mem hg.1 hf.1,by rw [hb.comp _ hg.1 _ hf.1,hg.2,hf.2,zero_add]⟩
  inv_mem' {g} hg:=by
    refine ⟨H.inv_mem hg.1,?_⟩
    have h:=hb.comp _ (H.inv_mem hg.1) g hg.1
    rwa [inv_mul_cancel,hb.one,hg.2,add_zero,eq_comm] at h

theorem open_quiet (hb:Sweep H b) (oh:IsOpen (H:Set (Γ K))) :
    IsOpen (quiet hb:Set (Γ K)):=by
  apply (quiet hb).isOpen_of_mem_nhds (g:=1)
  filter_upwards [oh.mem_nhds H.one_mem,hb.loc 1] with g hg he
  exact ⟨hg,he.trans hb.one⟩

private lemma orbit_pick (hb:Sweep H b) :
    ∃(L:Circle d→Circle d) (u:Circle d→Γ K),
      (∀j,u j∈H) ∧ (∀j,j+b (u j)=L j) ∧ ∀j,∀g∈H,L (j+b g)=L j:=by
  let A:Circle d→Set (Circle d):=fun j=>{i | ∃g∈H,j+b g=i}
  have ne (j:Circle d) : (A j).Nonempty:=⟨j+b 1,1,H.one_mem,rfl⟩
  let pick:Set (Circle d)→Circle d:=fun B=>if h:B.Nonempty then Classical.choose h else 0
  let L:Circle d→Circle d:=fun j=>pick (A j)
  have hL (j:Circle d):∃g∈H,j+b g=L j:=by
    change pick (A j)∈A j
    unfold pick
    rw [dif_pos (ne j)]
    exact Classical.choose_spec (ne j)
  choose u hu he using hL
  refine ⟨L,u,hu,he,?_⟩
  intro j g hg
  have ha:A (j+b g)=A j:=by
    ext i
    constructor
    · rintro ⟨f,hf,h⟩
      exact ⟨g*f,H.mul_mem hg hf,by rw [hb.comp _ hg _ hf,←add_assoc,h]⟩
    rintro ⟨f,hf,h⟩
    refine ⟨g⁻¹*f,H.mul_mem (H.inv_mem hg) hf,?_⟩
    rw [add_assoc,←hb.comp _ hg _ (H.mul_mem (H.inv_mem hg) hf),mul_inv_cancel_left,h]
  exact congrArg pick ha

theorem from_quiet (hb:Sweep H b) (hq:Charge m (quiet hb) e a) :
    Bill m H b e (a+1):=by
  intro z hz hk hc hn
  have hp (j:Circle d) := hq (z j)
    (fun g hg f hf=>by rw [hz j g hg.1 f hf.1,hg.2,add_zero])
    (fun g hg=>hk j g hg.1) (hc j)
  choose p hp hx using hp
  obtain ⟨L,u,hu,he,hi⟩:=orbit_pick hb
  let Q:Circle d→Geom m:=fun j=>act m (u j) (p (L j))-(2:ℕ)^a • z j (u j)
  have hkill (j:Circle d) : (2:ℕ)^e • Q j=0:=by
    change (2:ℕ)^e • (actHom m (u j) (p (L j))-(2:ℕ)^a • z j (u j))=0
    rw [smul_sub,←map_nsmul,hp,map_zero,smul_comm,hk j _ (hu _),smul_zero,sub_zero]
  have hq' (j:Circle d) (g:Γ K) (hg:g∈H):
      act m g (Q (j+b g))-Q j=(2:ℕ)^a • z j g:=by
    let k:=j+b g
    let f:=(u j)⁻¹*(g*u k)
    have hf:f∈H:=H.mul_mem (H.inv_mem (hu _)) (H.mul_mem hg (hu _))
    have ht:u j*f=g*u k:=mul_inv_cancel_left _ _
    have hi':L k=L j:=hi j g hg
    have hf0:f∈quiet hb:=by
      refine ⟨hf,?_⟩
      apply add_left_cancel (a:=L j)
      rw [←he j,add_assoc,←hb.comp _ (hu _) _ hf,ht,hb.comp _ hg _ (hu _),←add_assoc,
        add_zero]
      exact (he k).trans (hi'.trans (he j).symm)
    have hv:=congrArg (actHom m (u j)) (hx (L j) f hf0)
    rw [map_sub,map_nsmul] at hv
    change act m (u j) (act m f (p (L j)))-act m (u j) (p (L j))=
      (2:ℕ)^a • act m (u j) (z (L j) f) at hv
    rw [←act_mul,ht,act_mul] at hv
    have hrow:=hz j (u j) (hu _) f hf
    rw [ht,he j,hz j g hg (u k) (hu k)] at hrow
    have ha:act m (u j) (z (L j) f)=z j g+act m g (z k (u k))-z j (u j):=by
      change _=z j g+act m g (z (j+b g) (u k))-z j (u j)
      rw [hrow,add_comm,add_sub_cancel_right]
    rw [ha,smul_sub,smul_add] at hv
    change act m g (act m (u k) (p (L k))-(2:ℕ)^a • z k (u k))-
      (act m (u j) (p (L j))-(2:ℕ)^a • z j (u j))=_
    rw [hi',act_sub,show act m g ((2:ℕ)^a • z k (u k))=(2:ℕ)^a • act m g (z k (u k))
      from map_nsmul (actHom m g) _ _]
    calc
      _=(act m g (act m (u k) (p (L j)))-act m (u j) (p (L j)))-
        (2:ℕ)^a • act m g (z k (u k))+(2:ℕ)^a • z j (u j):=by abel
      _=_:=by rw [hv];abel
  refine ⟨fun j=>Q j-Q (j+2^d),fun j=>?_,fun j=>?_,fun j g hg=>?_⟩
  · rw [smul_sub,hkill,hkill,sub_zero]
  · dsimp only
    rw [add_assoc,Ribbon.twice,add_zero,neg_sub]
  dsimp only
  rw [act_sub,add_right_comm j (b g) (2^d),sub_sub_sub_comm,hq' _ _ hg,hq' _ _ hg,
    hn _ _ hg,smul_neg,sub_neg_eq_add,pow_succ',mul_smul,two_smul]

end ReciprocalSums.WeilPairing.Moving
end

/-! One bound across all conjugate labels at a fixed place. The opening
of the silent subgroup is precisely where continuity of the angle enters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank Filter Descent Clock
open scoped Classical Topology
variable {p d h n e r:ℕ} [hr:Fact r.Prime] {χ:Quad ℚ} {m:ℚ} {S:Finset ℕ}
  {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Digit h}
  {t s:Γ ℚ→ℕ} {C D:Circle d→Row m}

private lemma quiet_conjugate (hθ:Visible (cutGroup χ) S θ)
    (hb:Sweep (cutGroup χ) (phase θ d)) {u g f:Γ ℚ} (he:f=u*g*u⁻¹)
    (hg:g∈quiet hb) : f∈quiet hb:=by
  have hf:f∈cutGroup χ:=by
    rw [he]
    exact (inferInstance : (cutGroup χ).Normal).conj_mem g hg.1 u
  let x:cutGroup χ:=⟨g,hg.1⟩
  let y:cutGroup χ:=⟨f,hf⟩
  have hz:shave (d+1) (θ x)=1:=by
    apply Multiplicative.toAdd.injective
    exact (phase_on θ d hg.1).symm.trans hg.2
  refine ⟨hf,?_⟩
  rw [phase_on θ d hf]
  change (shave (d+1) (θ y)).toAdd=0
  by_cases hu:u∈cutGroup χ
  · have ee:y=(⟨u,hu⟩:cutGroup χ)*x*(⟨u,hu⟩:cutGroup χ)⁻¹:=Subtype.ext he
    rw [ee,character_conj,hz]
    rfl
  rw [hθ.2.2.1 u hu x y he,map_inv,hz,inv_one]
  rfl

theorem quiet_invariant (hθ:Visible (cutGroup χ) S θ)
    (hb:Sweep (cutGroup χ) (phase θ d)) (a:Γ ℚ) :
    quiet (hb.at_place (vertex r) a)=quiet (hb.at_place (vertex r) 1):=by
  ext f
  let g:=resGal (Rat.castHom ℚ_[r]) f
  change a*g*a⁻¹∈quiet hb ↔ 1*g*1⁻¹∈quiet hb
  rw [one_mul,inv_one,mul_one]
  exact ⟨quiet_conjugate hθ hb (u:=a⁻¹) (by rw [←mul_assoc,←mul_assoc,
    inv_mul_cancel,one_mul,inv_inv,mul_assoc,inv_mul_cancel,mul_one]),
    quiet_conjugate hθ hb (u:=a) rfl⟩

theorem fixed_strip (hm:m≠0) (hl:m≠1) (hθ:Visible (cutGroup χ) S θ) (d:ℕ)
    (r:ℕ) [Fact r.Prime] (ho:r≠2) :
    ∃a:ℕ,∀u:Γ ℚ,∀e:ℕ,
      Bill (m:ℚ_[r]) ((cutGroup χ).comap (atVertex r u).toMonoidHom)
        (phase θ d ∘ atVertex r u) e (a+1):=by
  have hb:=phase_rule (cut_open χ) θ hθ.1 d
  have oh:IsOpen (((cutGroup χ).comap (atVertex r 1).toMonoidHom):Set (Γ ℚ_[r])):=
    (cut_open χ).preimage (atVertex r 1).continuous
  have hq:=open_quiet (hb.at_place (vertex r) 1) oh
  have h₀:(m:ℚ_[r])≠0:=by exact_mod_cast hm
  have h₁:(m:ℚ_[r])≠1:=by exact_mod_cast hl
  obtain ⟨a,ha⟩:=open_uniform r ho (H:=quiet (hb.at_place (vertex r) 1)) hq h₀ h₁
  refine ⟨a,fun u e=>from_quiet (hb.at_place (vertex r) u) ?_⟩
  have hplace:=congrArg (fun H:Subgroup (Γ ℚ_[r])=>Charge (m:ℚ_[r]) H e a)
    (quiet_invariant (r:=r) hθ hb u)
  exact hplace.mpr (ha e)

end ReciprocalSums.WeilPairing.Moving
end

/-! If the tame clock is silent, simultaneous transverse columns cost
the same as a single one, independently of precision and width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}
variable {H:Subgroup (Γ K)} {C D:Circle d→Row m} {a:ℕ}

theorem silent_price (hd:Active H b s n e D) (ha:Bill m H b e a)
    (hz:∀g∈H,s g=0):
    ∃x:Circle d→ℕ→Geom m,(∀j,Fit n e (x j)) ∧
      ∀j,∀g∈H,skew m s n g (x (j+b g))-x j=((2:ℕ)^a) • D j g:=by
  have hl (i:ℕ) : ∃P:Circle d→Geom m,(∀j,(2:ℕ)^e • P j=0) ∧
      ∀j,∀g∈H,act m g (P (j+b g))-P j=(2:ℕ)^a • D j g i:=by
    have hh (j:Circle d) (g:Γ K) (hg:g∈H) (f:Γ K) (hf:f∈H) :
        D j (g*f) i=D j g i+act m g (D (j+b g) f i):=by
      rw [hd.law j g hg f hf,skew_turn, hz g hg,
        turn_zero ((hd.support _ _ hf).twist g),Pi.add_apply,add_comm]
      rfl
    obtain ⟨P,hk,_,he⟩:=ha (fun j g=>D j g i) hh (fun j g hg=>(hd.support j g hg).kill i)
      (fun j=>hd.loc j i) (fun j g hg=>congrFun (hd.anti j g hg) i)
    exact ⟨P,hk,he⟩
  choose P hk he using hl
  let x:Circle d→ℕ→Geom m:=fun j i=>if i<n then P i j else 0
  have hx (j:Circle d) :Fit n e (x j):=by
    refine ⟨fun i hi=>if_neg (not_lt.mpr hi),fun i=>?_⟩
    simp only [x]
    split
    · exact hk i j
    rw [smul_zero]
  refine ⟨x,hx,fun j g hg=>?_⟩
  rw [skew_turn,hz g hg,turn_zero ((hx _).twist _)]
  funext i
  change act m g (x (j+b g) i)-x j i=(2:ℕ)^a • D j g i
  by_cases hi:i<n
  · simpa only [x,if_pos hi] using he i j g hg
  have h:=le_of_not_gt hi
  rw [(hx _).tail _ h,(hx _).tail _ h,(hd.support _ _ hg).tail _ h,act_zero,sub_zero,smul_zero]

theorem silent_split (hm:m≠0) (hl:m≠1) (hb:Sweep H b) (hs:Dual H t s n e)
    (hc:Active H b t n e C) (hd:Active H b s n e D)
    (ha:Bill m H b e a) (hz:∀g∈H,s g=0) {k:ℕ} (hk:a≤k) :
    Split H (2^e) (joint hm hl b s n e C (((2:ℕ)^k) • D)):=by
  obtain ⟨x,hx,h⟩:=silent_price hd ha hz
  apply joint_right hm hl hb hs hc (y:=fun j=>(2:ℕ)^(k-a) • x j)
    (fun j=>(hx j).scale _)
  intro j g hg
  change ((2:ℕ)^k) • D j g=_
  rw [map_nsmul,←smul_sub,h j g hg,←mul_smul,←pow_add,Nat.sub_add_cancel hk]

end ReciprocalSums.WeilPairing.Moving
end
