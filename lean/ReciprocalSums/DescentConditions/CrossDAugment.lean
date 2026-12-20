import ReciprocalSums.DescentConditions.CrossDCore

/-! The same dyadic charge of 16 at every stage. The odd scalar is
removed *only* from an element killed by a known power of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]

variable {m:ℚ} {J h n e r:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {y:Row (m:k)}
section
open Finset
theorem node_neutral (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    {V:Index h→Geom (m:k)} (hV:Shift t V) (hp:∀i,thin m (V i)) (h0:∑i,V i=0) :
    ∃W:Index h→Geom (m:k),Shift t W ∧ (∀i,thin m (W i)) ∧ diff W=V:=by
  obtain ⟨v,hv⟩:=tower hg
  obtain ⟨c,he,_⟩:=decode hg h (hv.2 h).1 hi (clock_zero t g) hZ hV hp
  have hc:∑i,c i=0:=by
    apply (algebraMap k L).injective
    apply toC.injective
    rw [←weave_total hv h (t g).toAdd c,map_sum,map_zero,map_zero]
    calc
      _ = ∑i,Z (local_view m (V i)) := sum_congr rfl (fun i _=>he i)
      _ = 0 := by rw [←map_sum,←map_sum,h0,map_zero,map_zero]
  obtain ⟨W,⟨hW,hw,eq⟩,_⟩:=node_encode s hg h (hv.2 h).1 ht hi (clock_zero t g) hZ
    (antiDiff c) (prefix_bound c (he.small (hv.2 h).1 hZ hp))
  refine ⟨W,hW,hw,?_⟩
  funext i
  change W (i-1)-W i=V i
  refine node_thin_unique s hZ ?_ (hp i) ?_
  · unfold thin
    rw [map_sub]
    exact node_diff_small s (hw _) (hw _)
  rw [map_sub,map_sub,←eq,←eq,←map_sub,←weave_diff,prefix_eq c hc,he]

theorem node_supported (s:Depth (m:C) J)
    {V:Index h→Geom (m:k)} (hV:Shift t V) (hp:∀i,thin m (V i)) (e:ℕ) :
    ∃w:Index h→Geom (m:k),w∈node_paid m (clock t) h e ∧ (2:ℕ)^e • w=V:=by

  have hm : m≠0:=by exact_mod_cast s.nonzero
  have hl : m≠1:=by exact_mod_cast s.not_one
  have hm' : (m:k)≠0:=by exact_mod_cast hm
  have hl' : (m:k)≠1:=by exact_mod_cast hl
  let X:=ReciprocalSums.Selmer.geometric_half hm' hl'
  let w:=fun i=>CM.AxisPair.Integral.halves X (V i) e
  have he:(2:ℕ)^e • w=V:=funext fun i=>CM.AxisPair.Integral.many X (V i) e
  refine ⟨w,⟨(scaled t w _).mp (he.symm ▸ hV),?_⟩,he⟩
  intro _ _ i
  rw [←Pi.smul_apply,he]
  exact hp i

theorem node_origin {d:Index h→Geom (m:k)} (hd:(2:ℕ)^e • d=0) (h0:∑i,d i=0) :
    ∃w:Index h→Geom (m:k),w∈node_paid m (clock t) h e ∧ diff w=d:=by
  have hn (i:Index h):(2:ℕ)^e • antiDiff d i=0:=by
    unfold antiDiff
    rw [smul_neg,Finset.smul_sum]
    simp only [←Pi.smul_apply,hd,Pi.zero_apply,sum_const_zero,neg_zero]
  refine ⟨antiDiff d,⟨?_,?_⟩,prefix_eq d h0⟩
  · intro σ i
    rw [←Pi.smul_apply,←map_nsmul,show (2:ℕ)^e • antiDiff d=0 from funext hn,map_zero]
    rfl
  intro _ s i
  rw [hn]
  unfold thin
  rw [map_zero]
  exact Tube.zero_in (by norm_num)

theorem node_augmentation (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    {d:Index h→Geom (m:k)} (hd:d∈node_paid m (clock t) h e) (h0:∑i,d i=0) :
    ∃w:Index h→Geom (m:k),w∈node_paid m (clock t) h e ∧ diff w=d:=by
  have h0': ∑i, ((2:ℕ)^e • d) i=0:=by
    simp only [Pi.smul_apply,←Finset.smul_sum,h0,smul_zero]
  obtain ⟨W,hW,hw,he⟩:=node_neutral s hg ht hi hZ ((scaled t d _).mpr hd.1) (hd.2 s) h0'
  obtain ⟨w,hw',he'⟩:=node_supported s hW hw e
  have hy:(2:ℕ)^e • (d-diff w)=0:=by
    rw [smul_sub,diff_smul,he',he,sub_self]
  obtain ⟨u,hu,hu'⟩:=node_origin (t:=t) hy (by simp only [Pi.sub_apply,sum_sub_distrib,h0,sum_diff,sub_zero])
  exact ⟨u+w,(node_paid _ _ _ _).add_mem hu hw',by rw [diff_add,hu',sub_add_cancel]⟩

theorem node_base_lift (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) (e:ℕ) :
    ∃d:Index h→Geom (m:k),d∈node_paid m (clock t) h e ∧
      (∀σ,charge (m:k) (clock t) h σ d=0) ∧ ∑i,d i=((16:ℕ)*price J) • base (m:k) P:=by
  obtain ⟨V,hV,hp,he⟩:=node_ordinary_lift s hg h ht hi (clock_zero t g) hZ P
  have hz (σ:G):charge (m:k) (clock t) h σ V=0:=by
    funext i
    change act (m:k) σ (V (i-(t σ).toAdd.val))-V i=0
    rw [ZMod.natCast_zmod_val,hV,sub_add_cancel,sub_self]
  refine ⟨V,⟨?_,?_⟩,hz,he⟩
  · intro σ i
    rw [hz,Pi.zero_apply,smul_zero]
  intro _ _ i
  exact node_thin_mul s (hp i) e


end

theorem Core.head {t:G→ℕ} (hy:y∈Core m t h (n+1) e) :
    ∃P:Geom (m:k), ∀σ,y σ n=act (m:k) σ P-P:=by
  obtain ⟨d,_,rfl⟩:=hy
  exact ⟨∑i,d i,paint_top t n d⟩

theorem Core.tip_point {t:G→ℕ} (hy:y∈Core m t h (n+1) e) :
    ∃(P:Geom (m:k)) (Q:Points (m:k)), (2:ℕ)^e • P=base (m:k) Q ∧
      ∀σ,y σ n=act (m:k) σ P-P:=by
  obtain ⟨P,hP⟩:=Core.head hy
  have he (σ:G):act (m:k) σ ((2:ℕ)^e • P)=(2:ℕ)^e • P:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hP σ).symm,
      ←Pi.smul_apply,←Pi.smul_apply,Core.kill hy]
    rfl
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  exact ⟨P,Q,hQ.symm,hP⟩

theorem Core.drop_cost (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Core m (clock t) h (n+1) e) (hz:∀σ,y σ n=0) :
    ((16:ℕ)*price J) • y∈Core m (clock t) h n e:=by
  obtain ⟨d,hd,rfl⟩:=hy
  have hs:∀σ,act (m:k) σ (∑i,d i)=∑i,d i:=by
    intro σ
    exact sub_eq_zero.mp ((paint_top (clock t) n d σ).symm.trans (hz σ))
  obtain ⟨P,hP⟩:=(act_fixed _).mp hs
  obtain ⟨R,hR,hr,he⟩:=node_base_lift s hg ht hi hZ P e
  have hsum:∑i,(((16:ℕ)*price J)•d-R) i=0:=by
    simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_sub_distrib,←Finset.smul_sum,he,hP,sub_self]
  obtain ⟨w,hw,eq⟩:=node_augmentation s hg ht hi hZ ((node_paid _ _ _ _).sub_mem
    ((node_paid _ _ _ _).nsmul_mem hd (16*price J)) hR) hsum
  have hz':paint (m:k) (clock t) h (n+1) R=0:=by
    funext σ
    change read (n+1) (FiniteRow.charge (m:k) (clock t) h σ R)=0
    rw [hr,map_zero]
  exact ⟨w,hw,by rw [←paint_diff hh hw.1,eq,map_sub,map_nsmul,hz',sub_zero]⟩

theorem Core.drop (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Core m (clock t) h (n+1) e) (hz:∀σ,y σ n=0) :
    (16:ℕ) • y∈Core m (clock t) h n e:=by

  obtain ⟨a,b,ha⟩:=price_bezout J e
  rw [←price_remove ha (Core.kill hy)]
  exact (Core _ _ _ _ _).nsmul_mem (Core.drop_cost s hg ht hi hZ hh hy hz) a

theorem Core.peel (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Core m (clock t) h (n+1) e)
    {u:Geom (m:k)} (hu:(2:ℕ)^e • u=0) (hz:∀σ,y σ n=act (m:k) σ u-u) :
    ∃z∈Walls (m:k) (clock t) (n+1) e,(16:ℕ) • (y-z)∈Core m (clock t) h n e:=by
  let x:ℕ→Geom (m:k):=tip (n+1) u
  have hx:∀j,n+1≤j→x j=0:=by
    intro j hj
    rw [show x=tip (n+1) u from rfl,tip_apply,if_neg (by omega)]
  have ha:∀j,(2:ℕ)^e • x j=0:=by
    intro j
    dsimp only [x]
    rw [tip_apply]
    split
    · exact hu
    exact smul_zero _
  have hw:edge (m:k) (clock t) (n+1) x∈Walls (m:k) (clock t) (n+1) e:=⟨x,hx,ha,rfl⟩
  refine ⟨_,hw,Core.drop s hg ht hi hZ hh
    ((Core _ _ _ _ _).sub_mem hy (Core.wall m (clock t) hh hw)) ?_⟩
  intro σ
  rw [Pi.sub_apply,Pi.sub_apply,hz,edge_head _ hx,show x n=u by simp [x,tip_apply],sub_self]


theorem Core.lift_cost (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (n:ℕ)
    {P:Geom (m:k)} {Q:Points (m:k)} (hp:(2:ℕ)^e • P=base (m:k) Q) :
    ∃z∈Core m (clock t) h (n+1) e, ∀σ,z σ n=((16:ℕ)*price J) • (act (m:k) σ P-P):=by
  obtain ⟨V,hV,hthin,he⟩:=node_ordinary_lift s hg h ht hi (clock_zero t g) hZ Q
  obtain ⟨w,_,hw⟩:=node_supported s hV hthin e
  let u:=((16:ℕ)*price J) • P - ∑i,w i
  have hu:(2:ℕ)^e • u=0:=by
    have hh: (2:ℕ)^e • ∑i,w i=∑i,V i:=by
      rw [Finset.smul_sum,←hw]
      rfl
    unfold u
    rw [smul_sub,hh,smul_comm,hp,he,sub_self]
  let d:=fun i=>w i+if i=0 then u else 0
  have hd:(2:ℕ)^e • d=V:=by
    funext i
    change (2:ℕ)^e • (w i+if i=0 then u else 0)=V i
    rw [smul_add,←Pi.smul_apply,hw]
    split <;> simp [hu]
  have hh:d∈node_paid m (clock t) h e:=by
    refine ⟨(scaled t d _).mp (by rw [hd];exact hV),?_⟩
    intro _ _ i
    rw [←Pi.smul_apply,hd]
    exact hthin i
  have hsum:∑i,d i=((16:ℕ)*price J) • P:=by
    simp [d,Finset.sum_add_distrib,u,add_comm]
  refine ⟨paint (m:k) (clock t) h (n+1) d,⟨d,hh,rfl⟩,?_⟩
  intro σ
  rw [paint_top,hsum]
  change actHom (m:k) σ (((16:ℕ)*price J) • P)-_=_
  rw [map_nsmul,smul_sub]
  rfl

theorem Core.lift_head (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (n:ℕ)
    {P:Geom (m:k)} {Q:Points (m:k)} (hp:(2:ℕ)^e • P=base (m:k) Q) :
    ∃z∈Core m (clock t) h (n+1) e, ∀σ,z σ n=(16:ℕ) • (act (m:k) σ P-P):=by

  obtain ⟨a,b,ha⟩:=price_bezout J e
  obtain ⟨z,hz,hz'⟩:=Core.lift_cost s hg ht hi hZ n hp
  refine ⟨a • z,(Core _ _ _ _ _).nsmul_mem hz a,?_⟩
  intro σ
  rw [Pi.smul_apply,Pi.smul_apply,hz']
  apply price_remove ha
  change (2:ℕ)^e • (actHom (m:k) σ P-P)=0
  rw [smul_sub,←map_nsmul,hp]
  exact sub_eq_zero.mpr (act_base σ Q)

theorem Core.ordinary_step (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Core m (clock t) h (n+1) e)
    {P:Geom (m:k)} (hz:∀σ,y σ n=act (m:k) σ P-P) :
    ∃z∈Core m (clock t) h (n+1) e,
      (16:ℕ) • ((16:ℕ) • y-z)∈Core m (clock t) h n e ∧
      ∀σ,z σ n=(16:ℕ) • y σ n:=by
  have he (σ:G):act (m:k) σ ((2:ℕ)^e • P)=(2:ℕ)^e • P:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hz σ).symm,
      ←Pi.smul_apply,←Pi.smul_apply,Core.kill hy]
    rfl
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  obtain ⟨z,hz',he'⟩:=Core.lift_head s hg ht hi hZ n hQ.symm
  refine ⟨z,hz',?_,fun σ=>by rw [he',hz]⟩
  apply Core.drop s hg ht hi hZ hh
    ((Core _ _ _ _ _).sub_mem ((Core _ _ _ _ _).nsmul_mem hy 16) hz')
  intro σ
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,he',hz,sub_self]

theorem Core.increase (m:ℚ) (u:G→ℕ) (h n:ℕ) (hr:r≤e) :
    Core m u h n r≤Core m u h n e:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le' hr
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨w,⟨?_,?_⟩,rfl⟩
  · intro σ i
    rw [pow_add,mul_smul,hw.1,smul_zero]
  intro _ s i
  rw [pow_add,mul_smul]
  exact node_thin_mul s (hw.2 s i) _

theorem Core.lower (s:Depth (m:C) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+n≤h) (hy:y∈Core m (clock t) h n e)
    (hr:r≤e) (hz:(2:ℕ)^r • y=0) :
    (2:ℕ)^(8*n) • y∈Core m (clock t) h n r:=by
  induction n generalizing y with
  | zero=>
    rw [show y=0 from funext fun σ=>funext fun i=>Core.tail hy σ i (Nat.zero_le i),smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih=>
    obtain ⟨P,hP⟩:=Core.head hy
    have he (σ:G):act (m:k) σ ((2:ℕ)^r • P)=(2:ℕ)^r • P:=by
      change actHom (m:k) σ _=_
      rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hP σ).symm,
        ←Pi.smul_apply,←Pi.smul_apply,hz]
      rfl
    obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
    obtain ⟨z,hz',he'⟩:=Core.lift_head s hg ht hi hZ n hQ.symm
    have hp:=Core.increase m (clock t) h (n+1) hr hz'
    have hu:=(Core _ _ _ _ _).sub_mem ((Core _ _ _ _ _).nsmul_mem hy 16) hp
    have hv:=Core.drop s hg ht hi hZ hh hu (by
      intro σ
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,he',hP,sub_self])
    have hw:=ih (by omega) hv (by
      rw [smul_comm ((2:ℕ)^r) (16:ℕ),smul_sub,Core.kill hz',
        smul_comm ((2:ℕ)^r) (16:ℕ),hz,smul_zero,sub_zero,smul_zero])
    rw [smul_sub,smul_sub] at hw
    have hi':=Core.rise m (clock t) (show r+(n+1)≤h by omega) hw
    have ha:=(Core _ _ _ _ _).add_mem hi'
      ((Core _ _ _ _ _).nsmul_mem ((Core _ _ _ _ _).nsmul_mem hz' 16) ((2:ℕ)^(8*n)))
    rw [sub_add_cancel] at ha
    rw [Nat.mul_succ,pow_add,mul_smul,show (2:ℕ)^8=16*16 by norm_num,mul_smul]
    exact ha


end ReciprocalSums.CrossDyad.Node
