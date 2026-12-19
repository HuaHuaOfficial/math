import ReciprocalSums.Descent.SplitPrimes.Division
import ReciprocalSums.Descent.SplitPrimes.Warm

/-! Integral convolution on the original finite Kummer array, including
charges which are not units. The moment action is over the *same* clock
and its augmentation is exactly the sum of the charges. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Clocks
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

variable {B:Type} [AddCommGroup B] [Fintype B] {m:ℚ} {a b n h:ℕ}
    {G G':Type} [AddCommGroup G] [AddCommGroup G']

def charge (κ:B→ℤ) (V:B→G) (s:B) := ∑v:B,κ v • V (s-v)

theorem charge_map (κ:B→ℤ) (f:G→+G') (V:B→G) (s:B) :
    f (charge κ V s)=charge κ (fun t=>f (V t)) s := by
  simp only [charge,map_sum,map_zsmul]

theorem charge_smul (κ:B→ℤ) (V:B→G) (s:B) (k:ℕ) :
    k • charge κ V s=charge κ (fun t=>k • V t) s := by
  simp only [charge,Finset.smul_sum,smul_comm k]

theorem charge_total (κ:B→ℤ) (V:B→G) :
    (∑s,charge κ V s)=(∑v,κ v) • ∑s,V s := by
  unfold charge
  rw [Finset.sum_comm,Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [←Finset.smul_sum]
  exact congrArg (κ v • ·) (Equiv.sum_comp (Equiv.subRight v) V)

def price (q:B→+Grid h) (κ:B→ℤ) : Ender m a b n :=
  ∑v:B,κ v • (weight (q v):Ender m a b n)

theorem price_value (q:B→+Grid h) (κ:B→ℤ) (x:Carrier m a b n) :
    price q κ x=∑v:B,κ v • (weight (q v):Ender m a b n) x := by
  simp only [price,LinearMap.sum_apply,LinearMap.smul_apply]

theorem price_top (q:B→+Grid h) (κ:B→ℤ) (x:Carrier m a b n) :
    view b n (price q κ x)=(∑v,κ v) • view b n x := by
  rw [price_value,map_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [map_zsmul,weight,mul_apply_eq_comp,top_S,top_W]

theorem price_comm (q:B→+Grid h) (κ:B→ℤ) (x:Carrier m a b n)
    (t:Grid h) (σ:Γ ℚ) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) :
    price q κ (weight t (σact σ x))=weight t (σact σ (price q κ x)) := by
  rw [price_value,price_value q κ x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [map_zsmul,map_zsmul]
  have hw:(weight (q i):Ender m a b n)*weight t=weight t*weight (q i):=by
    rw [←weight_add hb hn,←weight_add hb hn,add_comm]
  have he:(weight (q i):Ender m a b n) (σact σ x)=σact σ (weight (q i) x) :=
    DFunLike.congr_fun (weight_act σ (q i) (m:=m) (a:=a) (b:=b) (n:=n)).symm.eq x
  have hj:weight (q i) (weight t (σact σ x))=weight t (weight (q i) (σact σ x)):=
    DFunLike.congr_fun hw (σact σ x)
  rw [hj,he]

def packet (m:ℚ) (B:Type) (a:ℕ) : AddSubgroup (B→Geom m) where
  carrier:={x|∀i,(2:ℕ)^a • x i=0}
  zero_mem':=fun _=>smul_zero _
  add_mem':=fun hx hy i=>by rw [Pi.add_apply,smul_add,hx i,hy i,add_zero]
  neg_mem':=fun hx i=>by rw [Pi.neg_apply,smul_neg,hx i,neg_zero]

def beat (hm:m≠0) (hl:m≠1) (q:B→+Grid h) (b n:ℕ)
    (x:packet m B a) : Carrier m a b n := pulse hm hl b n q x.val x.property

theorem beat_law (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (X Y Z:packet m B a) (σ:Γ ℚ) (v:B)
    (he:∀t,Z.val t=X.val t+actHom m σ (Y.val (t-v))) :
    beat hm hl q b n Z=beat hm hl q b n X+
     weight (q v) (σact σ (beat hm hl q b n Y)) := by
  unfold beat pulse
  apply translate hm hl hb hn
  exact Clocks.commute q _ _ _ σ v he

theorem unit_clock (x:Carrier m a b n) :
    weight (0:Grid h) (σact 1 x)=x := by
  have he:σact 1 x=x:=Subtype.ext (funext fun i=>funext fun j=>ReciprocalSums.SelmerCompanions.act_one (x.val i j))
  rw [he]
  change (((1+S)^(0:ZMod (2^h)).val:Ender m a b n)
    (((1+W)^(0:ZMod (2^h)).val:Ender m a b n) x))=_
  rw [ZMod.val_zero,pow_zero,pow_zero]
  rfl

def scan (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) :
    packet m B a→+Carrier m a b n :=
  AddMonoidHom.mk' (beat hm hl q b n) (fun x y=>by
    have H:=beat_law hm hl q hb hn x y (x+y) 1 0 (by
      intro t
      change x.val t+y.val t=x.val t+act m 1 (y.val (t-0))
      rw [sub_zero,act_one])
    rwa [map_zero,unit_clock] at H)

def shiftRow (x:packet m B a) (v:B) : packet m B a :=
  ⟨fun t=>x.val (t-v),fun t=>x.property (t-v)⟩

theorem scan_turn (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (v:B) (x:packet m B a) :
    scan hm hl q hb hn (shiftRow x v) = weight (q v) (scan hm hl q hb hn x) := by
  let f:=scan hm hl q hb hn
  have he:σact 1 (f x)=f x:=
    Subtype.ext (funext fun i=>funext fun j=>ReciprocalSums.SelmerCompanions.act_one ((f x).val i j))
  have H: f (shiftRow x v)=f 0+weight (q v) (σact 1 (f x)):=
    beat_law hm hl q hb hn 0 x _ 1 v (by
      intro t
      change x.val (t-v)=0+act m 1 (x.val (t-v))
      rw [zero_add,act_one])
  rwa [map_zero,zero_add,he] at H

def composed (κ:B→ℤ) (x:packet m B a) : packet m B a :=
  ∑v:B,κ v • shiftRow x v

theorem composed_value (κ:B→ℤ) (x:packet m B a) (t:B) :
    (composed κ x).val t=charge κ x.val t := by
  let ev:packet m B a→+Geom m:=AddMonoidHom.mk' (fun x=>x.val t) (fun _ _=>rfl)
  change ev (∑v:B,κ v • shiftRow x v)=_
  rw [map_sum,charge]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [map_zsmul]
  rfl

theorem scan_charge (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (κ:B→ℤ) (x:packet m B a) :
    scan hm hl q hb hn (composed κ x)=price q κ (scan hm hl q hb hn x) := by
  rw [price_value,composed,map_sum]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [map_zsmul,scan_turn hm hl q hb hn]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving

/-! Integral local correction after convolution. The same global Kummer
representative is kept; only a local primitive after charging is used.
The equality holds on all moments including the constant one. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Clocks ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

variable {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ} {hm:m≠0} {hl:m≠1}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}

theorem charged_cob (R:B→Geom m) (κ:B→ℤ) (u:cutGroup χ→*Multiplicative B)
    (g:cutGroup χ) (s:B) :
    charge κ (Integral.cob (ordinary m) u R g) s=
      actHom m g.val (charge κ R (s-(u g).toAdd))-charge κ R s := by
  rw [charge_map,charge,charge,charge,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [←smul_sub,sub_right_comm s (u g).toAdd v]
  rfl

theorem local_pulse (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (κ:B→ℤ) (x W:packet m B a) (σ:Γ ℚ) (v:B)
    (he:∀s,charge κ x.val s=actHom m σ (W.val (s-v))-W.val s) :
    price q κ (beat hm hl q b n x)=
      weight (q v) (σact σ (beat hm hl q b n W))-beat hm hl q b n W := by
  have hx:scan hm hl q hb hn (composed κ x) =
      scan hm hl q hb hn (-W)+weight (q v) (σact σ (scan hm hl q hb hn W)) := by
    apply beat_law hm hl q hb hn
    intro s
    rw [composed_value,he,sub_eq_neg_add] <;> rfl
  rw [scan_charge,map_neg (scan hm hl q hb hn) W,←sub_eq_neg_add] at hx
  exact hx

theorem local_shift (E:Integral.Entry hm hl u c X Y)
    (q:B→+Grid h) (κ:B→ℤ) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (I:Type) (t:I→cutGroup χ) (U:B→Geom m)
    (hU:∀s,(2:ℕ)^a • U s=charge κ (Integral.pile c X) s)
    (hfixed:∀i s,act m (t i).val (U (s-(u (t i)).toAdd))=U s) :
    ∃w:Carrier m a b n,∀i,
      price q κ (extract E q a b n (t i))=
      weight (q (u (t i)).toAdd) (σact (t i).val w)-w := by
  let R:B→Geom m:=fun s=>Integral.halves (geometric_half hm hl) (Integral.pile c X s) a
  have hR (s:B):(2:ℕ)^a • R s=Integral.pile c X s:=Integral.many _ _ _
  have hw (s:B):(2:ℕ)^a • (charge κ R s-U s)=0:=by
    rw [smul_sub,hU,charge_smul,show (fun t=>(2:ℕ)^a • R t)=Integral.pile c X from funext hR,
      sub_self]
  let W:packet m B a:=⟨fun s=>charge κ R s-U s,hw⟩
  refine ⟨beat hm hl q b n W,fun i=>?_⟩
  let x:packet m B a:=⟨row hm hl u c X a (t i),E.1 a (t i)⟩
  apply local_pulse hm hl q hb hn κ x W (t i).val (u (t i)).toAdd
  intro s
  change charge κ (Integral.cob (ordinary m) u R (t i)) s=
    actHom m (t i).val (charge κ R (s-(u (t i)).toAdd)-U (s-(u (t i)).toAdd))-
      (charge κ R s-U s)
  rw [charged_cob,map_sub,show actHom m (t i).val (U (s-(u (t i)).toAdd))=U s from
    hfixed i s]
  abel

local notation "ℓ" => ℚ_[2]
local notation "cast₂" => Rat.castHom ℓ

def LocalPrice (a:ℕ) (A:Γ ℚ) (κ:B→ℤ) (c:J→B) (X:J→Geom m)
    (d:Γ ℓ→B) : Prop :=
  ∃Z:B→Geom (m:ℓ),
     (∀s,(2:ℕ)^a • Z s=charge κ (fun t=>branchAt m A (Integral.pile c X t)) s) ∧
     ∀σ:Γ ℓ,∀s,act (m:ℓ) σ (Z (s-d σ))=Z s

theorem paid (E:Integral.Entry hm hl u c X Y)
    (q:B→+Grid h) (κ:B→ℤ) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A)
    (hp:LocalPrice a A κ c X (fun σ=>(u (t σ)).toAdd)) :
    ∃w:Carrier m a b n,∀σ:Γ ℓ,
      price q κ (extract E q a b n (t σ))=
      weight (q (u (t σ)).toAdd) (σact (t σ).val w)-w := by
  obtain ⟨Z,hZ,hf⟩:=hp
  obtain ⟨U,hU,hfixed,-⟩:=local_branch hm hl a (charge κ (Integral.pile c X))
    A (fun σ=>(t σ).val) (fun σ=>(u (t σ)).toAdd) ht Z
    (fun s=>(hZ s).trans (charge_map κ (branchAt m A) _ s).symm) hf
  exact local_shift E q κ hb hn _ t U hU hfixed

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
