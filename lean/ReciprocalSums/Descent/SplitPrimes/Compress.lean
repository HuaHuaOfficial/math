import Mathlib.Data.Nat.Log
import ReciprocalSums.Descent.SplitPrimes.Shorten
import ReciprocalSums.Descent.SplitPrimes.Resident

/-! Truncation of ordinary local classes before reading moments. The
full signed action is retained. A smaller address is sufficient and
the original height is not an additional denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Clocks ReciprocalSums.DescentCohomology.LocalTwo
open Filter ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

variable {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ} {hm:m≠0} {hl:m≠1}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}

variable {C:Type} [AddCommGroup C] [Fintype C] {k:ℕ}
  {G G':Type} [AddCommGroup G] [AddCommGroup G']


local notation "ℓ" => ℚ_[2]
local notation "cast₂" => Rat.castHom ℓ

theorem Tr_sub (p:B→+C) (Y:B→G) (v:B) (t:C) (φ:G→+G) :
    Tr p G (fun i=>φ (Y (i-v))-Y i) t=φ (Tr p G Y (t-p v))-Tr p G Y t := by
  rw [←Tr_move p Y v t,Tr_map]
  exact congrFun (map_sub (Tr p G) (fun i=>φ (Y (i-v))) Y) t

theorem short_law (hm:m≠0) (hl:m≠1) (d:C→+Grid k)
    (hd:Depth a b n k) (X Y Z:packet m C a) (σ:Γ ℚ) (v:C)
    (he:∀t,Z.val t=X.val t+actHom m σ (Y.val (t-v))) :
    beat hm hl d b n Z=beat hm hl d b n X+
      weight (d v) (σact σ (beat hm hl d b n Y)) := by
  rw [beat_sum,beat_sum,beat_sum,map_sum,map_sum]
  rw [←Equiv.sum_comp (Equiv.subRight v) (fun t:C=>
    (weight (d v):Ender m a b n) (σact σ ((weight (d t):Ender m a b n)
       (spike hm hl b n (Y.val t) (Y.property t)))))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [spike_sum hm hl b n (Z.val t) (X.property t) (Y.property (t-v))
    (Z.property t) σ (he t),map_add]
  apply congrArg ((weight (d t):Ender m a b n) (spike hm hl b n (X.val t) (X.property t))+·)
  let x:=spike hm hl b n (Y.val (t-v)) (Y.property (t-v))
  change (weight (d t):Ender m a b n) (σact σ x)=
    (weight (d v):Ender m a b n) (σact σ ((weight (d (t-v)):Ender m a b n) x))
  have hw: (weight (d t):Ender m a b n)=weight (d v)*weight (d (t-v)) := by
    rw [←two_agree _ _ hd,←map_add,show v+(t-v)=t by abel]
  rw [hw,mul_apply_eq_comp]
  exact congrArg ((weight (d v):Ender m a b n) ·) (DFunLike.congr_fun
    (show (weight (d (t-v)):Ender m a b n)*σact σ=σact σ*weight (d (t-v))
      from (weight_act σ (d (t-v))).symm.eq) x)

def short_scan (hm:m≠0) (hl:m≠1) (d:C→+Grid k) (hd:Depth a b n k) :
    packet m C a→+Carrier m a b n :=
  AddMonoidHom.mk' (beat hm hl d b n) (fun x y=>by
    have H:=short_law hm hl d hd x y (x+y) 1 0 (by
      intro t
      change x.val t+y.val t=x.val t+act m 1 (y.val (t-0))
      rw [sub_zero,act_one])
    rwa [map_zero,unit_clock] at H)

theorem transport (hm:m≠0) (hl:m≠1) (d:C→+Grid k)
    (hd:Depth a b n k)
    (x W z:packet m C a) (σ:Γ ℚ) (v:C)
    (he:∀s,x.val s=z.val s+(actHom m σ (W.val (s-v))-W.val s)) :
    beat hm hl d b n x=beat hm hl d b n z+
     (weight (d v) (σact σ (beat hm hl d b n W))-beat hm hl d b n W) := by
  let f:=short_scan hm hl d hd
  have hx:f x=f (z-W)+weight (d v) (σact σ (f W)):=by
    apply short_law hm hl d hd
    intro s
    rw [he]
    change z.val s+(actHom m σ (W.val (s-v))-W.val s)=
         z.val s-W.val s+actHom m σ (W.val (s-v))
    abel
  rw [map_sub f] at hx
  exact hx.trans (by
    change f z-f W+weight (d v) (σact σ (f W))=
      f z+(weight (d v) (σact σ (f W))-f W)
    abel)

theorem compressed (E:Integral.Entry hm hl u c X Y) {q:B→+Grid h}
    {p:B→+C} {d:C→+Grid k} (hc:SameClock k p q d) (hd:Depth a b n k)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (κ:B→ℤ)
    (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A)
    (V R:C→Geom (m:ℓ)) (hR:∀s,(2:ℕ)^a • R s=V s)
    (hp:LocalDiff a (charge (Tr p ℤ κ)
       (Tr p _ (fun s=>branchAt m A (Integral.pile c X s)))) V
      (fun σ=>p (u (t σ)).toAdd)) :
    ∃(W:packet m C a) (z:Γ ℓ→packet m C a),
      (∀σ s,branchAt m A ((z σ).val s)=
        actHom (m:ℓ) σ (R (s-p (u (t σ)).toAdd))-R s) ∧
      ∀σ,price q κ (extract E q a b n (t σ))=beat hm hl d b n (z σ)+
       (weight (q (u (t σ)).toAdd) (σact (t σ).val (beat hm hl d b n W))-beat hm hl d b n W) := by
  obtain ⟨-,R₀,z₀,hR₀,hz₀,hc₀⟩:=native E q κ hb hn A t ht
  obtain ⟨U,hU,hu⟩:=hp
  let P:=Tr p _ R₀
  have hP:(2:ℕ)^a • P=charge (Tr p ℤ κ)
       (Tr p _ (fun s=>branchAt m A (Integral.pile c X s))) := by
    unfold P
    rw [←map_nsmul,←Tr_charge]
    exact congrArg (Tr p _) (funext hR₀)
  let V':=fun s=>P s-U s-R s
  have hV':∀s,(2:ℕ)^a • V' s=0:=by
    intro s
    unfold V'
    rw [smul_sub,smul_sub,hR,hU,show (2:ℕ)^a • P s=_ from congrFun hP s]
    abel
  obtain ⟨W,hW⟩:=lift_local_torsion hm hl a A V' hV'
  let T:=fun (σ:Γ ℓ) (s:C)=>actHom m (t σ).val (W.val (s-p (u (t σ)).toAdd))-W.val s
  have hT (σ:Γ ℓ) (s:C):(2:ℕ)^a • T σ s=0:=by
    unfold T
    rw [smul_sub,←map_nsmul,W.property _,W.property _,map_zero,sub_zero]
  let z:=fun σ:Γ ℓ=>compact p (z₀ σ)-(⟨T σ,hT σ⟩:packet m C a)
  have hz (σ:Γ ℓ) (s:C):(z σ).val s=Tr p _ (z₀ σ).val s-T σ s:=rfl
  refine ⟨W,z,?_,?_⟩
  · intro σ s
    have hc' (s:C):branchAt m A (Tr p _ (z₀ σ).val s)=
        actHom (m:ℓ) σ (P (s-p (u (t σ)).toAdd))-P s:=by
      rw [Tr_map,funext (hz₀ σ)]
      exact Tr_sub p R₀ _ s (actHom (m:ℓ) σ)
    rw [hz,map_sub,hc']
    unfold T
    rw [map_sub,branch_move A σ _ (ht σ),hW,hW]
    unfold V'
    have he:actHom (m:ℓ) σ (U (s-p (u (t σ)).toAdd))=U s:=hu σ s
    simp only [map_sub,he]
    abel
  intro σ
  rw [hc₀,beat_compact hm hl hc hd,
    weight_agree _ _ (hc (u (t σ)).toAdd).1 (hc (u (t σ)).toAdd).2 hd]
  exact transport hm hl d hd _ W (z σ) (t σ).val (p (u (t σ)).toAdd)
    (fun s=>(sub_add_cancel (Tr p _ (z₀ σ).val s) (T σ s)).symm)

def shrink (hk:k≤h) : ZMod (2^h)→+ZMod (2^k) :=
  (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))).toAddMonoidHom

theorem shrink_val (hk:k≤h) (v:ZMod (2^h)) :
    v.val≡(shrink hk v).val [MOD 2^k] := by
  let f:=ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))
  rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  change (v.val:ZMod (2^k))=f v
  rw [←map_natCast f,ZMod.natCast_zmod_val]

def floorAddr (h:ℕ) : ZMod (2^h)→+Grid h :=
  (0:ZMod (2^h)→+ZMod (2^h)).prod (AddMonoidHom.id _)

def roofAddr (hk:k≤h) : Grid h→+Grid k :=
  (shrink hk).prodMap (shrink hk)

theorem same_floor (hk:k≤h) :
    SameClock k (shrink hk) (floorAddr h) (floorAddr k) := by
  intro s
  refine ⟨?_,shrink_val hk _⟩
  change (0:ZMod (2^h)).val≡(0:ZMod (2^k)).val [MOD 2^k]
  simp only [ZMod.val_zero,Nat.ModEq.refl]

theorem same_roof (hk:k≤h) :
    SameClock k (roofAddr hk) (AddMonoidHom.id (Grid h)) (AddMonoidHom.id (Grid k)) :=
  fun s=>⟨shrink_val hk s.1,shrink_val hk s.2⟩

theorem compressed_paid (E:Integral.Entry hm hl u c X Y) {q:B→+Grid h}
    {p:B→+C} {d:C→+Grid k} (hc:SameClock k p q d) (hd:Depth a b n k)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (κ:B→ℤ)
    (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A)
    (hp:LocalDiff a (charge (Tr p ℤ κ)
       (Tr p _ (fun s=>branchAt m A (Integral.pile c X s)))) 0
      (fun σ=>p (u (t σ)).toAdd)) :
    ∃w:Carrier m a b n,∀σ,price q κ (extract E q a b n (t σ))=
        weight (q (u (t σ)).toAdd) (σact (t σ).val w)-w := by
  obtain ⟨W,z,hz,H⟩:=compressed E hc hd hb hn κ A t ht 0 0 (fun _=>smul_zero _) hp
  have hin:Function.Injective (branchAt m A):=by
    intro x y he
    rw [←actual,←actual] at he
    exact onPoints_injective (branch A) (coordinates A m) he
  refine ⟨beat hm hl d b n W,fun σ=>?_⟩
  have hv:z σ=0:=by
    apply Subtype.ext
    funext s
    apply hin
    change branchAt m A ((z σ).val s)=branchAt m A 0
    rw [hz,Pi.zero_apply,Pi.zero_apply,map_zero,sub_zero,map_zero]
  have he:beat hm hl d b n (z σ)=0:=by
    change short_scan hm hl d hd (z σ)=0
    rw [hv,map_zero]
  rw [H σ,he,zero_add]

/-- One sufficient joint exponent at cutSize a. For a > 0 it is exactly
a + floor(log₂(16a)), with no dependence on the full r-1 precision. -/
def narrow (a:ℕ) := a+Nat.log 2 (16*a)

theorem narrow_depth (a b:ℕ) (hb:b≤16*a) : Depth a b (16*a) (narrow a) := by
  by_cases ha:a=0
  · subst a
    exact ⟨0,Nat.zero_le _,Nat.zero_le _,by simp [show b=0 by omega],by simp⟩
  have he:=Nat.lt_pow_succ_log_self (show 1<2 by decide) (16*a)
  unfold narrow
  exact ⟨(Nat.log 2 (16*a)).succ,by omega,by omega,by omega,he⟩

theorem narrow_le (ha:a+(16*a+1)≤h) : narrow a≤h :=
  by unfold narrow; have:=Nat.log_le_self 2 (16*a);omega


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
