import ReciprocalSums.DescentCohomology.CTAction
import ReciprocalSums.Descent.SplitPrimes.Class
import ReciprocalSums.Arithmetic.IsoGeom

/-!
The honest primary Kummer row in the two finite Artin clocks.
The isogeny acts on each AA-point before the moment transform;
the shadow at the bottom degree is its actual geometric image.
There is no assertion of strict local vanishing.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

abbrev Grid (h:ℕ) := ZMod (2^h) × ZMod (2^h)
abbrev Carrier (m:ℚ) (a b n:ℕ) := Slot m (-1) a b n
abbrev Ender (m:ℚ) (a b n:ℕ) := EndSlot m (-1) a b n

variable {m:ℚ} {a b n h:ℕ}
    {x y:Geom m} {χ:Quad ℚ}

def link (hm:m≠0) (hl:m≠1) : Geom m →+ ReciprocalSums.SelmerCompanions.Geom m (-1) :=
  ReciprocalSums.IsogenyArithmetic.geo hm hl rfl

def spike (hm:m≠0) (hl:m≠1) (b n:ℕ) (x:Geom m) (hx:(2:ℕ)^a • x=0) :
    Carrier m a b n :=
  ⟨fun i j=>if i=b ∧ j=n then link hm hl x else 0,by
    constructor
    · intro i j
      change (2:ℕ)^a • (if i=b ∧ j=n then link hm hl x else 0)=0
      split_ifs
      · rw [←map_nsmul,hx,map_zero]
      simp
    intro i j he
    change (if i=b ∧ j=n then link hm hl x else 0)=0
    exact if_neg (by omega)⟩

theorem spike_sum (hm:m≠0) (hl:m≠1) (b n:ℕ) (v:Geom m)
    (hx:(2:ℕ)^a • x=0) (hy:(2:ℕ)^a • y=0) (hv:(2:ℕ)^a • v=0)
    (σ:Γ ℚ) (he:v=x+actHom m σ y) :
    spike hm hl b n v hv=spike hm hl b n x hx+σact σ (spike hm hl b n y hy) := by
  apply Subtype.ext
  funext i j
  change (if i=b ∧ j=n then link hm hl v else 0)=
    (if i=b ∧ j=n then link hm hl x else 0)+
      ReciprocalSums.SelmerCompanions.act m (-1) σ (if i=b ∧ j=n then link hm hl y else 0)
  split_ifs
  · rw [he,map_add]
    exact congrArg (link hm hl x+·) (ReciprocalSums.IsogenyArithmetic.geo_action hm hl rfl σ y)
  simp [ReciprocalSums.SelmerCompanions.act_zero]

def weight (t:Grid h) : Ender m a b n := (1+S)^t.1.val * (1+W)^t.2.val

theorem clock_add (Y:Ender m a b n) {c:ℕ}
    (hy:∀v:Carrier m a b n,(Y^c) v=0) (hc:a+c≤h) (u v:ZMod (2^h)) :
    (1+Y)^(u+v).val=(1+Y)^u.val*(1+Y)^v.val := by
  rw [←pow_add]
  have he:(u+v).val≡u.val+v.val [MOD (2^h)] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val]
  apply LinearMap.ext
  exact fun x=>clock_mod Y x hc (slot_kill x) (hy x) he

theorem weight_add (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (u v:Grid h) :
    (weight (u+v):Ender m a b n)=weight u*weight v := by
  have hsw:Commute (W:Ender m a b n) S:=rfl
  have cs:=(((Commute.one_left _).add_left
      ((Commute.one_right _).add_right hsw)).pow_left u.2.val).pow_right v.1.val
  unfold weight
  rw [Prod.fst_add,Prod.snd_add,clock_add _ S_nil hb,clock_add _ W_nil hn]
  simp only [mul_assoc]
  rw [cs.left_comm]

theorem weight_act (σ:Γ ℚ) (u:Grid h) :
    Commute (σact σ:Ender m a b n) (weight u) := by
  have hs:Commute (σact σ:Ender m a b n) S:=rfl
  have hw:Commute (σact σ:Ender m a b n) W:=rfl
  exact (((Commute.one_right _).add_right hs).pow_right _).mul_right
    (((Commute.one_right _).add_right hw).pow_right _)

theorem top_S (v:Carrier m a b n) (k:ℕ) :
    view b n (((1+S)^k:Ender m a b n) v) = view b n v := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pow_succ',mul_apply_eq_comp]
    let y:Carrier m a b n:=((1+S)^k:Ender m a b n) v
    change view b n (y+S y)=_
    rw [map_add,show view b n (S y)=0 from y.property.2 (b+1) (n+0) (Or.inl (by omega)),add_zero]
    exact ih

theorem top_W (v:Carrier m a b n) (k:ℕ) :
    view b n (((1+W)^k:Ender m a b n) v) = view b n v := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pow_succ',mul_apply_eq_comp]
    let y:Carrier m a b n:=((1+W)^k:Ender m a b n) v
    change view b n (y+W y)=_
    rw [map_add,show view b n (W y)=0 from y.property.2 (b+0) (n+1) (Or.inr (by omega)),add_zero]
    exact ih

def projectRow (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (Z:Grid h→Geom m) (hZ:∀t,(2:ℕ)^a • Z t=0) : Carrier m a b n :=
  ∑t,(weight t:Ender m a b n) (spike hm hl b n (Z t) (hZ t))

theorem constant (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (Z:Grid h→Geom m) (hZ:∀t,(2:ℕ)^a • Z t=0) :
    view b n (projectRow hm hl b n Z hZ)=link hm hl (∑t,Z t) := by
  rw [projectRow,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [weight,mul_apply_eq_comp,top_S,top_W]
  change (if b=b ∧ n=n then link hm hl (Z t) else 0)=_
  simp

theorem translate (hm:m≠0) (hl:m≠1) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (X Y Z:Grid h→Geom m)
    (hX:∀t,(2:ℕ)^a • X t=0) (hY:∀t,(2:ℕ)^a • Y t=0) (hZ:∀t,(2:ℕ)^a • Z t=0)
    (σ:Γ ℚ) (v:Grid h) (he:∀t,Z t=X t+actHom m σ (Y (t-v))) :
    projectRow hm hl b n Z hZ = projectRow hm hl b n X hX+
      weight v (σact σ (projectRow hm hl b n Y hY)) := by
  unfold projectRow
  rw [map_sum,map_sum]
  rw [←Equiv.sum_comp (Equiv.subRight v) (fun t:Grid h=>
    (weight v:Ender m a b n) (σact σ ((weight t:Ender m a b n)
       (spike hm hl b n (Y t) (hY t)))))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [spike_sum hm hl b n (Z t) (hX t) (hY (t-v)) (hZ t) σ (he t),map_add]
  apply congrArg ((weight t:Ender m a b n) (spike hm hl b n (X t) (hX t))+·)
  let x:=spike hm hl b n (Y (t-v)) (hY (t-v))
  change (weight t:Ender m a b n) (σact σ x)=
    (weight v:Ender m a b n) (σact σ ((weight (t-v):Ender m a b n) x))
  have hw: (weight t:Ender m a b n)=weight v*weight (t-v) := by
    rw [←weight_add hb hn,show v+(t-v)=t by abel]
  rw [hw,mul_apply_eq_comp]
  exact congrArg ((weight v:Ender m a b n) ·) (DFunLike.congr_fun
    (show (weight (t-v):Ender m a b n)*σact σ=σact σ*weight (t-v)
      from (weight_act σ (t-v)).symm.eq) x)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
