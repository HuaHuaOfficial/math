import ReciprocalSums.Descent.LocalPascal
import ReciprocalSums.Descent.SplitPrimes.Cocycle

/-! Division of the ordinary augmentation kernel by the true shift
on an arbitrary finite unramified 2-power clock. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator
open Finset ReciprocalSums.Frobenius
open scoped Classical
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {A:Type} [AddCommGroup A] {t:G→*Multiplicative (Index h)}

theorem sum_diff (v:Index h→A) : ∑i,diff v i=0:=by
  change ∑i:Index h,(v (i-1)-v i)=0
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.subRight (1:Index h)).sum_comp v)

def antiDiff (v:Index h→A) (i:Index h):A:= -∑j∈range (i.val+1),v (j:Index h)

theorem prefix_at (v:Index h→A) (i:Index h) (hi:i≠0) :
    diff (antiDiff v) i=v i:=by
  have h1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp hi)
  have h2:(1:Index h).val=1:=by
    rw [←Nat.cast_one (R:=Index h),ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_le_of_lt h1 i.val_lt)]
  have h3:(i-1).val+1=i.val:=by
    rw [ZMod.val_sub (show (1:Index h).val ≤ i.val by rw [h2];exact h1),h2,Nat.sub_add_cancel h1]
  change antiDiff v (i-1)-antiDiff v i=v i
  unfold antiDiff
  rw [h3,sum_range_succ,ZMod.natCast_zmod_val]
  abel

theorem prefix_eq (v:Index h→A) (hv:∑i,v i=0) : diff (antiDiff v)=v:=by
  have hz:(∑i,(diff (antiDiff v) i-v i))=0:=by rw [sum_sub_distrib,sum_diff,hv,sub_zero]
  rw [sum_eq_single_of_mem 0 (mem_univ _)] at hz
  · funext i
    by_cases h:i=0
    · subst i; exact sub_eq_zero.mp hz
    exact prefix_at v i h
  intro i _ hi
  rw [prefix_at v i hi,sub_self]

theorem prefix_bound (v:Index h→k) (hv:∀i,‖v i‖≤1/2) : ∀i, ‖antiDiff v i‖≤1/2:=by
  intro i
  rw [antiDiff,norm_neg]
  generalize range _ = S
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (hv _) ih)


theorem weave_diff (g:G) (x:L) (j:ℕ) (d:Index h) (v:Index h→k) (i:Index h) :
    weave g x j d (diff v) i=weave g x j d v (i-1)-weave g x j d v i:=by
  unfold weave cluster
  rw [←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro u _
  change _ * algebraMap k L (v (i-u•d-1) - v (i-u•d))=_
  rw [map_sub,mul_sub,sub_right_comm i (u•d)]

theorem clock_zero (t:G→*Multiplicative (Index h)) (g:G) :
    (2:ℕ)^h • (t g).toAdd=0:=by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem neutral (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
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
  obtain ⟨W,⟨hW,hw,eq⟩,_⟩:=LocalTwo.Unram.Generator.encode s hg h (hv.2 h).1 ht hi (clock_zero t g) hZ
    (antiDiff c) (prefix_bound c (he.small (hv.2 h).1 hZ hp))
  refine ⟨W,hW,hw,?_⟩
  funext i
  change W (i-1)-W i=V i
  refine thin_unique s hZ ?_ (hp i) ?_
  · unfold thin
    rw [map_sub]
    exact diff_small s (hw _) (hw _)
  rw [map_sub,map_sub,←eq,←eq,←map_sub,←weave_diff,prefix_eq c hc,he]

def clock (t:G→*Multiplicative (Index h)) (σ:G) : ℕ := (t σ).toAdd.val

theorem scaled (t:G→*Multiplicative (Index h)) (d:Index h→Geom (m:k)) (a:ℕ) :
    Shift t (a•d) ↔ ∀σ i, a • charge (m:k) (clock t) h σ d i=0:=by
  have cond (σ:G) (i:Index h) :
      a • charge (m:k) (clock t) h σ d i=0 ↔
        act (m:k) σ ((a•d) (i-(t σ).toAdd))=(a•d) i:=by
    rw [←Pi.smul_apply,←map_nsmul]
    change act (m:k) σ ((a•d) (i-(t σ).toAdd.val))-(a•d) i=0 ↔ _
    rw [ZMod.natCast_zmod_val,sub_eq_zero]
  constructor
  · intro he σ i
    rw [cond,he,sub_add_cancel]
  intro he σ i
  simpa only [add_sub_cancel_right] using (cond σ (i+(t σ).toAdd)).mp (he σ _)

theorem supported (s:Sample K ε m)
    {V:Index h→Geom (m:k)} (hV:Shift t V) (hp:∀i,thin m (V i)) (e:ℕ) :
    ∃w:Index h→Geom (m:k),w∈paid m (clock t) h e ∧ (2:ℕ)^e • w=V:=by
  obtain ⟨hm,hl,_⟩:=data s
  have hm' : (m:k)≠0:=by exact_mod_cast hm
  have hl' : (m:k)≠1:=by exact_mod_cast hl
  let X:=ReciprocalSums.Selmer.geometric_half hm' hl'
  let w:=fun i=>CM.AxisPair.Integral.halves X (V i) e
  have he:(2:ℕ)^e • w=V:=funext fun i=>CM.AxisPair.Integral.many X (V i) e
  refine ⟨w,⟨(scaled t w _).mp (he.symm ▸ hV),?_⟩,he⟩
  intro K ε _ i
  rw [←Pi.smul_apply,he]
  exact hp i

theorem diff_smul (v:Index h→A) (j:ℕ) :
    j • diff v=diff (j • v):=by
  unfold diff
  rw [smul_sub,map_nsmul]

theorem diff_add (v w:Index h→A) : diff (v+w)=diff v+diff w:=by
  unfold diff
  rw [map_add]
  abel

theorem origin {d:Index h→Geom (m:k)} (hd:(2:ℕ)^e • d=0) (h0:∑i,d i=0) :
    ∃w:Index h→Geom (m:k),w∈paid m (clock t) h e ∧ diff w=d:=by
  have hn (i:Index h):(2:ℕ)^e • antiDiff d i=0:=by
    unfold antiDiff
    rw [smul_neg,Finset.smul_sum]
    simp only [←Pi.smul_apply,hd,Pi.zero_apply,sum_const_zero,neg_zero]
  refine ⟨antiDiff d,⟨?_,?_⟩,prefix_eq d h0⟩
  · intro σ i
    rw [←Pi.smul_apply,←map_nsmul,show (2:ℕ)^e • antiDiff d=0 from funext hn,map_zero]
    rfl
  intro K ε s i
  rw [hn]
  unfold thin
  rw [map_zero]
  exact Tube.zero_in (by norm_num)

theorem augmentation (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    {d:Index h→Geom (m:k)} (hd:d∈paid m (clock t) h e) (h0:∑i,d i=0) :
    ∃w:Index h→Geom (m:k),w∈paid m (clock t) h e ∧ diff w=d:=by
  have h0': ∑i, ((2:ℕ)^e • d) i=0:=by
    simp only [Pi.smul_apply,←Finset.smul_sum,h0,smul_zero]
  obtain ⟨W,hW,hw,he⟩:=neutral s hg ht hi hZ ((scaled t d _).mpr hd.1) (hd.2 s) h0'
  obtain ⟨w,hw',he'⟩:=supported s hW hw e
  have hy:(2:ℕ)^e • (d-diff w)=0:=by
    rw [smul_sub,diff_smul,he',he,sub_self]
  obtain ⟨u,hu,hu'⟩:=origin (t:=t) hy (by simp only [Pi.sub_apply,sum_sub_distrib,h0,sum_diff,sub_zero])
  exact ⟨u+w,(paid _ _ _ _).add_mem hu hw',by rw [diff_add,hu',sub_add_cancel]⟩

theorem base_lift (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) (e:ℕ) :
    ∃d:Index h→Geom (m:k),d∈paid m (clock t) h e ∧
      (∀σ,charge (m:k) (clock t) h σ d=0) ∧ ∑i,d i=(16:ℕ) • base (m:k) P:=by
  obtain ⟨V,hV,hp,he⟩:=ordinary_lift s hg h ht hi (clock_zero t g) hZ P
  have hz (σ:G):charge (m:k) (clock t) h σ V=0:=by
    funext i
    change act (m:k) σ (V (i-(t σ).toAdd.val))-V i=0
    rw [ZMod.natCast_zmod_val,hV,sub_add_cancel,sub_self]
  refine ⟨V,⟨?_,?_⟩,hz,he⟩
  · intro σ i
    rw [hz,Pi.zero_apply,smul_zero]
  intro K ε _ i
  exact thin_mul s (hp i) e


end ReciprocalSums.DescentCohomology.Bank.FiniteRow
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator
open FiniteRow ReciprocalSums.Frobenius
open scoped Classical
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {y:Row (m:k)}

theorem Native.head {t:G→ℕ} (hy:y∈Native m t h (n+1) e) :
    ∃P:Geom (m:k), ∀σ,y σ n=act (m:k) σ P-P:=by
  obtain ⟨d,_,rfl⟩:=hy
  exact ⟨∑i,d i,paint_top t n d⟩

theorem Native.tip_point {t:G→ℕ} (hy:y∈Native m t h (n+1) e) :
    ∃(P:Geom (m:k)) (Q:Points (m:k)), (2:ℕ)^e • P=base (m:k) Q ∧
      ∀σ,y σ n=act (m:k) σ P-P:=by
  obtain ⟨P,hP⟩:=Native.head hy
  have he (σ:G):act (m:k) σ ((2:ℕ)^e • P)=(2:ℕ)^e • P:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hP σ).symm,
      ←Pi.smul_apply,←Pi.smul_apply,Native.kill hy]
    rfl
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  exact ⟨P,Q,hQ.symm,hP⟩

theorem Native.drop (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Native m (clock t) h (n+1) e) (hz:∀σ,y σ n=0) :
    (16:ℕ) • y∈Native m (clock t) h n e:=by
  obtain ⟨d,hd,rfl⟩:=hy
  have hs:∀σ,act (m:k) σ (∑i,d i)=∑i,d i:=by
    intro σ
    exact sub_eq_zero.mp ((paint_top (clock t) n d σ).symm.trans (hz σ))
  obtain ⟨P,hP⟩:=(act_fixed _).mp hs
  obtain ⟨R,hR,hr,he⟩:=base_lift s hg ht hi hZ P e
  have hsum:∑i,((16:ℕ)•d-R) i=0:=by
    simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_sub_distrib,←Finset.smul_sum,he,hP,sub_self]
  obtain ⟨w,hw,eq⟩:=augmentation s hg ht hi hZ ((paid _ _ _ _).sub_mem
    ((paid _ _ _ _).nsmul_mem hd 16) hR) hsum
  have hz':paint (m:k) (clock t) h (n+1) R=0:=by
    funext σ
    change read (n+1) (FiniteRow.charge (m:k) (clock t) h σ R)=0
    rw [hr,map_zero]
  exact ⟨w,hw,by rw [←paint_diff hh hw.1,eq,map_sub,map_nsmul,hz',sub_zero]⟩

theorem Native.peel (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Native m (clock t) h (n+1) e)
    {u:Geom (m:k)} (hu:(2:ℕ)^e • u=0) (hz:∀σ,y σ n=act (m:k) σ u-u) :
    ∃z∈Walls (m:k) (clock t) (n+1) e,(16:ℕ) • (y-z)∈Native m (clock t) h n e:=by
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
  refine ⟨_,hw,Native.drop s hg ht hi hZ hh
    ((Native _ _ _ _ _).sub_mem hy (Native.wall m (clock t) hh hw)) ?_⟩
  intro σ
  rw [Pi.sub_apply,Pi.sub_apply,hz,edge_head _ hx,show x n=u by simp [x,tip_apply],sub_self]


theorem Native.lift_head (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (n:ℕ)
    {P:Geom (m:k)} {Q:Points (m:k)} (hp:(2:ℕ)^e • P=base (m:k) Q) :
    ∃z∈Native m (clock t) h (n+1) e, ∀σ,z σ n=(16:ℕ) • (act (m:k) σ P-P):=by
  obtain ⟨V,hV,hthin,he⟩:=ordinary_lift s hg h ht hi (clock_zero t g) hZ Q
  obtain ⟨w,_,hw⟩:=supported s hV hthin e
  let u:=(16:ℕ) • P - ∑i,w i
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
  have hh:d∈paid m (clock t) h e:=by
    refine ⟨(scaled t d _).mp (by rw [hd];exact hV),?_⟩
    intro _ _ _ i
    rw [←Pi.smul_apply,hd]
    exact hthin i
  have hsum:∑i,d i=(16:ℕ) • P:=by
    simp [d,Finset.sum_add_distrib,u,add_comm]
  refine ⟨paint (m:k) (clock t) h (n+1) d,⟨d,hh,rfl⟩,?_⟩
  intro σ
  rw [paint_top,hsum]
  change actHom (m:k) σ ((16:ℕ) • P)-_=_
  rw [map_nsmul,smul_sub]
  rfl

theorem Native.ordinary_step (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hy:y∈Native m (clock t) h (n+1) e)
    {P:Geom (m:k)} (hz:∀σ,y σ n=act (m:k) σ P-P) :
    ∃z∈Native m (clock t) h (n+1) e,
      (16:ℕ) • ((16:ℕ) • y-z)∈Native m (clock t) h n e ∧
      ∀σ,z σ n=(16:ℕ) • y σ n:=by
  have he (σ:G):act (m:k) σ ((2:ℕ)^e • P)=(2:ℕ)^e • P:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hz σ).symm,
      ←Pi.smul_apply,←Pi.smul_apply,Native.kill hy]
    rfl
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  obtain ⟨z,hz',he'⟩:=Native.lift_head s hg ht hi hZ n hQ.symm
  refine ⟨z,hz',?_,fun σ=>by rw [he',hz]⟩
  apply Native.drop s hg ht hi hZ hh
    ((Native _ _ _ _ _).sub_mem ((Native _ _ _ _ _).nsmul_mem hy 16) hz')
  intro σ
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,he',hz,sub_self]


end ReciprocalSums.DescentCohomology.Bank
end

/-! Fixed denominators when the window itself has lower exponent than
the table. In particular this is not a saturation assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer FiniteRow
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e r:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {y:Row (m:k)}

theorem Native.increase (m:ℚ) (u:G→ℕ) (h n:ℕ) (hr:r≤e) :
    Native m u h n r≤Native m u h n e:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le' hr
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨w,⟨?_,?_⟩,rfl⟩
  · intro σ i
    rw [pow_add,mul_smul,hw.1,smul_zero]
  intro _ _ s i
  rw [pow_add,mul_smul]
  exact thin_mul s (hw.2 s i) _

theorem Native.lower (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+n≤h) (hy:y∈Native m (clock t) h n e)
    (hr:r≤e) (hz:(2:ℕ)^r • y=0) :
    (2:ℕ)^(8*n) • y∈Native m (clock t) h n r:=by
  induction n generalizing y with
  | zero=>
    rw [show y=0 from funext fun σ=>funext fun i=>Native.tail hy σ i (Nat.zero_le i),smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih=>
    obtain ⟨P,hP⟩:=Native.head hy
    have he (σ:G):act (m:k) σ ((2:ℕ)^r • P)=(2:ℕ)^r • P:=by
      change actHom (m:k) σ _=_
      rw [map_nsmul,←sub_eq_zero,←smul_sub,show actHom (m:k) σ P-P=y σ n from (hP σ).symm,
        ←Pi.smul_apply,←Pi.smul_apply,hz]
      rfl
    obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
    obtain ⟨z,hz',he'⟩:=Native.lift_head s hg ht hi hZ n hQ.symm
    have hp:=Native.increase m (clock t) h (n+1) hr hz'
    have hu:=(Native _ _ _ _ _).sub_mem ((Native _ _ _ _ _).nsmul_mem hy 16) hp
    have hv:=Native.drop s hg ht hi hZ hh hu (by
      intro σ
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,he',hP,sub_self])
    have hw:=ih (by omega) hv (by
      rw [smul_comm ((2:ℕ)^r) (16:ℕ),smul_sub,Native.kill hz',
        smul_comm ((2:ℕ)^r) (16:ℕ),hz,smul_zero,sub_zero,smul_zero])
    rw [smul_sub,smul_sub] at hw
    have hi':=Native.rise m (clock t) (show r+(n+1)≤h by omega) hw
    have ha:=(Native _ _ _ _ _).add_mem hi'
      ((Native _ _ _ _ _).nsmul_mem ((Native _ _ _ _ _).nsmul_mem hz' 16) ((2:ℕ)^(8*n)))
    rw [sub_add_cancel] at ha
    rw [Nat.mul_succ,pow_add,mul_smul,show (2:ℕ)^8=16*16 by norm_num,mul_smul]
    exact ha

end ReciprocalSums.DescentCohomology.Bank
