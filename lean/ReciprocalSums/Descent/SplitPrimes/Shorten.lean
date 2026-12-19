import ReciprocalSums.Descent.SplitPrimes.Convolution

/-! Changing the finite address BEFORE applying an Artin moment.
No choice of representatives, division by an orbit size, or comparison
of the point-wise primitive at two different addresses is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Clocks ReciprocalSums.DescentCohomology.LocalTwo
open Filter
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

variable {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ} {hm:m≠0} {hl:m≠1}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}

variable {C:Type} [AddCommGroup C] [Fintype C] {k:ℕ}
  {G G':Type} [AddCommGroup G] [AddCommGroup G']

def Tr (p:B→+C) (G:Type) [AddCommGroup G] : (B→G)→+(C→G) :=
  AddMonoidHom.mk' (Integral.pile p) (by
    intro x y
    funext t
    simp only [Integral.pile,Pi.add_apply,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _=>?_
    split_ifs <;> simp)

omit [Fintype C] in
theorem Tr_map (p:B→+C) (φ:G→+G') (V:B→G) (t:C) :
    φ (Tr p G V t)=Tr p G' (fun i=>φ (V i)) t := by
  change φ (Integral.pile p V t)=Integral.pile p _ t
  rw [Integral.pile,Integral.pile,map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs <;> simp

omit [Fintype C] in
theorem Tr_move (p:B→+C) (V:B→G) (v:B) (t:C) :
    Tr p G (fun i=>V (i-v)) t=Tr p G V (t-p v) := by
  change Integral.pile p (fun i=>V (i-v)) t=Integral.pile p V (t-p v)
  unfold Integral.pile
  conv_rhs => rw [←Equiv.sum_comp (Equiv.subRight v)]
  exact Finset.sum_congr rfl (fun i _=>by
    change (if p i=t then V (i-v) else 0)=(if p (i-v)=t-p v then V (i-v) else 0)
    rw [map_sub p,sub_left_inj])

theorem Tr_total (p:B→+C) (V:B→G) :
    ∑t,Tr p G V t=∑s,V s :=
  Integral.pile_sum p V

theorem Tr_charge (p:B→+C) (κ:B→ℤ) (V:B→G) :
    Tr p G (charge κ V)=charge (Tr p ℤ κ) (Tr p G V) := by
  funext t
  have he:charge κ V=∑v:B,κ v • (fun i=>V (i-v)):=by
    funext i
    simp only [charge,Finset.sum_apply,Pi.smul_apply]
  rw [he,map_sum]
  simp only [Finset.sum_apply,map_zsmul,Pi.smul_apply,Tr_move]
  change _=charge (Integral.pile p κ) (Tr p G V) t
  rw [charge]
  simp only [Integral.pile,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [Finset.sum_eq_single (p v)]
  · simp only [ite_true]
  · intro z _ hz
    rw [ite_eq_right (Ne.symm hz),zero_smul]
  · simp

theorem Tr_merge {D:Type} [AddCommGroup D] (p:B→+C) (d:C→+D) (V:B→G) :
    Integral.pile d (Tr p G V)=Integral.pile (d.comp p) V := by
  funext t
  change Integral.pile d (Integral.pile p V) t=_
  have hh : Integral.pile d (Integral.pile p V) t=
      ∑z:C,∑v:B,if d z=t then (if p v=z then V v else 0) else 0 :=
    Finset.sum_congr rfl (fun z _=>by by_cases hz:d z=t <;> simp [hz,Integral.pile])
  rw [hh]
  rw [Finset.sum_comm,Integral.pile]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [Finset.sum_eq_single (p v)]
  · by_cases h:d (p v)=t <;> simp [h]
  · intro z _ hz
    rw [ite_eq_right (Ne.symm hz)]
    simp
  · simp

def compact (p:B→+C) (x:packet m B a) : packet m C a :=
  ⟨Tr p _ x.val,fun t=>by
    rw [←Pi.smul_apply,←map_nsmul]
    have hx:(2:ℕ)^a • x.val=0:=funext x.property
    rw [hx,map_zero]
    rfl⟩

def SameClock (k:ℕ) (p:B→+C) (q:B→+Grid h) (d:C→+Grid k) : Prop :=
  ∀s:B, (q s).1.val≡(d (p s)).1.val [MOD 2^k] ∧
         (q s).2.val≡(d (p s)).2.val [MOD 2^k]

/-! The finite Artin clock can be read at logarithmic depth in
the largest coefficient index. This is useful even at full cutSize. -/
section Binary
variable {T:Type} [AddCommGroup T]

theorem bit (V:Module.End ℤ T) (s:ℕ) (x:T) (hx:(2:ℕ) • x=0) :
    ((1+V)^(2^s:ℕ)) x=x+(V^(2^s:ℕ)) x := by
  induction s generalizing x with
  | zero=>rw [pow_zero,pow_one,pow_one];rfl
  | succ s ih=>
    have he:(2:ℕ) • (V^(2^s:ℕ)) x=0:=by rw [←map_nsmul,hx,map_zero]
    rw [pow_succ (2:ℕ) s,pow_mul,pow_mul,pow_two,pow_two,mul_apply_eq_comp,
      mul_apply_eq_comp,ih x hx,map_add,ih x hx,ih _ he]
    rw [two_smul] at he
    rw [←add_assoc,add_assoc x,he,add_zero]

theorem sudden (V:Module.End ℤ T) {c s k:ℕ} (vc:∀x:T,(V^c) x=0) (hc:c≤2^s) (hk:s≤k)
    (x:T) (hx:(2:ℕ) • x=0) : ((1+V)^(2^k:ℕ)) x=x := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le (le_trans hc
    (Nat.pow_le_pow_right (by decide:0<2) hk))
  rw [bit V k x hx,hu,pow_add,mul_apply_eq_comp,vc,add_zero]

/-- At precision 2^a the logarithmic width is s plus a−1,
not the number of retained coefficients plus a. -/
theorem little_clock (V:Module.End ℤ T) {c s k a:ℕ} (vc:∀x:T,(V^c) x=0)
    (hc:c≤2^s) (hk:s≤k) (ha:a+s≤k+1) (x:T) (hx:(2:ℕ)^a • x=0) :
    ((1+V)^(2^k:ℕ)) x=x := by
  induction a generalizing k x with
  | zero=>
    rw [pow_zero,one_smul] at hx
    rw [hx,map_zero]
  | succ a ih=>
    cases a with
    | zero=> exact sudden V vc hc hk x (by simpa using hx)
    | succ a=>
      obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      let L:Module.End ℤ T:=(1+V)^(2^l:ℕ)
      have he:L ((2:ℕ) • x)=(2:ℕ) • x:=ih (k:=l) (by omega) (by omega) _
        (by rw [←mul_smul,←pow_succ];exact hx)
      have hh:(2:ℕ) • (L x-x)=0:=by rw [smul_sub,←map_nsmul,he,sub_self]
      have hs:L (L x-x)=L x-x:=sudden V vc hc (by omega:s≤l) _ hh
      rw [map_sub] at hs
      rw [pow_succ (2:ℕ) l,pow_mul,pow_two,mul_apply_eq_comp]
      change L (L x)=x
      rw [two_smul] at hh
      apply sub_eq_zero.mp
      calc
        L (L x)-x=(L (L x)-L x)+(L x-x) :=by abel
        _=0:=by rw [hs,hh]

theorem short_mod (V:Module.End ℤ T) {c s k a r l:ℕ} (vc:∀x:T,(V^c) x=0)
    (hc:c≤2^s) (hk:s≤k) (ha:a+s≤k+1) (x:T) (hx:(2:ℕ)^a • x=0)
    (he:r≡l [MOD 2^k]) : ((1+V)^r) x=((1+V)^l) x := by
  have aux (w:ℕ):((1+V)^w) x=((1+V)^(w%(2^k))) x:=by
    conv_lhs => rw [←Nat.mod_add_div w (2^k)]
    rw [pow_add,pow_mul,mul_apply_eq_comp,fixed_pow (little_clock V vc hc hk ha x hx)]
  exact (aux r).trans ((congrArg (fun i:ℕ=>((1+V)^i) x)
    (show r%(2^k)=l%(2^k) from he)).trans (aux l).symm)

end Binary

def Depth (a b n k:ℕ) : Prop :=
  ∃s:ℕ,s≤k ∧ a+s≤k+1 ∧ b+1≤2^s ∧ n+1≤2^s

theorem Depth.wide (hb:a+(b+1)≤k) (hn:a+(n+1)≤k) : Depth a b n k := by
  refine ⟨max b n,by omega,by omega,?_,?_⟩
  · exact Nat.le_trans (Nat.succ_le_succ (le_max_left _ _)) Nat.lt_two_pow_self
  exact Nat.le_trans (Nat.succ_le_succ (le_max_right _ _)) Nat.lt_two_pow_self

theorem two_agree (u v:Grid k) (hd:Depth a b n k) :
    (weight (u+v):Ender m a b n)=weight u*weight v := by
  obtain ⟨s,hk,ha,hb,hn⟩:=hd
  have aux {c:ℕ} (Y:Ender m a b n) (hv:∀x,(Y^c) x=0) (hc:c≤2^s) (x y:ZMod (2^k)) :
      (1+Y)^(x+y).val=(1+Y)^x.val*(1+Y)^y.val:=by
    rw [←pow_add]
    have he:(x+y).val≡x.val+y.val [MOD 2^k]:=by
      rw [←ZMod.natCast_eq_natCast_iff]
      simp only [Nat.cast_add,ZMod.natCast_zmod_val]
    exact LinearMap.ext fun z=>short_mod Y hv hc hk ha z (slot_kill z) he
  have hsw:Commute (W:Ender m a b n) S:=rfl
  have cs:=(((Commute.one_left _).add_left
      ((Commute.one_right _).add_right hsw)).pow_left u.2.val).pow_right v.1.val
  unfold weight
  rw [Prod.fst_add,Prod.snd_add,aux _ S_nil hb,aux _ W_nil hn]
  simp only [mul_assoc]
  rw [cs.left_comm]


theorem weight_agree (t:Grid h) (v:Grid k)
    (hs:t.1.val≡v.1.val [MOD 2^k]) (hw:t.2.val≡v.2.val [MOD 2^k])
    (hd:Depth a b n k) :
    (weight t:Ender m a b n)=weight v := by
  obtain ⟨s,hk,ha,hb,hn⟩:=hd
  unfold weight
  have he:((1+S)^t.1.val:Ender m a b n)=(1+S)^v.1.val:=
    LinearMap.ext (fun x=>short_mod S S_nil hb hk ha x (slot_kill x) hs)
  have hf:((1+W)^t.2.val:Ender m a b n)=(1+W)^v.2.val:=
    LinearMap.ext (fun x=>short_mod W W_nil hn hk ha x (slot_kill x) hw)
  rw [he,hf]

theorem beat_sum (hm:m≠0) (hl:m≠1) (q:B→+Grid h) (b n:ℕ) (x:packet m B a) :
    beat hm hl q b n x=
      ∑s:B,weight (q s) (spike hm hl b n (x.val s) (x.property s)) := by
  apply Subtype.ext
  funext i j
  by_cases hi:i≤b ∧ j≤n
  · change view i j (pulse hm hl b n q x.val x.property)=view i j (∑s:B,
      weight (q s) (spike hm hl b n (x.val s) (x.property s)))
    rw [pulse_value hm hl b n q x.val x.property i j hi.1 hi.2,map_sum]
    simp only [Integral.pile,map_sum,Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _=>?_
    rw [Finset.sum_eq_single (q s),point_value _ _ _ _ _ _ _ _ _ hi.1 hi.2]
    · simp only [ite_true]
    · intro z _ hz
      rw [ite_eq_right (Ne.symm hz),map_zero,smul_zero,smul_zero]
    · simp
  exact ((beat hm hl q b n x).property.2 i j (by omega)).trans
    ((∑s:B,weight (q s) (spike hm hl b n (x.val s) (x.property s))).property.2 i j
      (by omega)).symm

theorem beat_compact (hm:m≠0) (hl:m≠1) {p:B→+C} {q:B→+Grid h} {d:C→+Grid k}
    (hc:SameClock k p q d) (hd:Depth a b n k)
    (x:packet m B a) :
    beat hm hl q b n x=beat hm hl d b n (compact p x) := by
  trans beat hm hl (d.comp p) b n x
  · rw [beat_sum,beat_sum]
    exact Finset.sum_congr rfl fun i _=>congrArg (fun f:Ender m a b n=>
      f (spike hm hl b n (x.val i) (x.property i)))
      (weight_agree _ _ (hc i).1 (hc i).2 hd)
  unfold beat pulse
  exact (show ∀ (x y:Grid k→Geom m)
      (hx:∀s,(2:ℕ)^a • x s=0) (hy:∀s,(2:ℕ)^a • y s=0),x=y→
      projectRow hm hl b n x hx=projectRow hm hl b n y hy from by
    rintro x _ hx hy rfl
    rfl) _ _ _ _ (Tr_merge p d x.val).symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
