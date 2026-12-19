import ReciprocalSums.LocalOperators.Top
import Mathlib.GroupTheory.Nilpotent
import ReciprocalSums.RayClassGroups.Closure
import ReciprocalSums.Descent.QuadraticForms.Padic
import Mathlib.FieldTheory.Galois.Infinite

/-! In a continuous procyclic tower with four quadratic
characters at every open subgroup the stable vertical image in a
finite 2-group is cyclic. Only rank at finite open subgroups is used. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
abbrev Sign := Multiplicative (ZMod 2)
variable {G Q:Type} [Group G] [Group Q]

def sign (H:Subgroup Q) (h:H.index=2) : Q →* Sign where
  toFun x := if x∈H then 1 else ofAdd 1
  map_one' := ite_eq_left H.one_mem
  map_mul' x y := by
    by_cases hx:x∈H
    · have he:x*y∈H↔y∈H:=by
        constructor
        · intro h
          simpa using H.mul_mem (H.inv_mem hx) h
        exact H.mul_mem hx
      simp [hx,he]
    by_cases hy:y∈H
    · have he:x*y∉H:=by
        intro h
        apply hx
        simpa using H.mul_mem h (H.inv_mem hy)
      simp [hx,hy,he]
    obtain ⟨a,_,ha⟩:=Subgroup.index_eq_two_iff_exists_notMem_and.mp h
    have hxy:x*y∈H:=by
      have hi:y⁻¹∉H:=by simpa using hy
      simpa using H.mul_mem ((ha x).resolve_right hx)
        (H.inv_mem ((ha y⁻¹).resolve_right hi))
    rw [ite_eq_left hxy,ite_eq_right hx,ite_eq_right hy]
    decide

theorem sign_eq (H:Subgroup Q) (h:H.index=2) (x:Q) :
    sign H h x=1 ↔ x∈H := by
  change (if x∈H then (1:Sign) else ofAdd 1)=1 ↔ _
  by_cases hx:x∈H
  · simp [hx]
  simp [hx,show (ofAdd 1:Sign)≠1 by decide]

variable [TopologicalSpace G]

def voices (G:Type) [Group G] [TopologicalSpace G] : Set (G →* Sign) :=
  {f|Loc f}

def RankTwo (G:Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H:Subgroup G,IsOpen (H:Set G) → Nat.card (voices H)=4

theorem hear {p:G →* Q} (hp:Loc p) (H:Subgroup Q) (h:H.index=2) :
    (sign H h).comp p ∈ voices G := by
  intro x
  filter_upwards [hp x] with y hy
  exact congrArg (sign H h) hy

omit [TopologicalSpace G] in
theorem outside {H:Subgroup Q} (h:H.index=2) {p:G→*Q} {S:Subgroup G}
    (hs:∀x:Q,∃g∈S,p g=x) : ∃g∈S,((sign H h).comp p) g≠1 := by
  obtain ⟨x,hx,_⟩:=Subgroup.index_eq_two_iff_exists_notMem_and.mp h
  obtain ⟨g,hg,rfl⟩:=hs x
  exact ⟨g,hg,(sign_eq H h _).not.mpr hx⟩

theorem mul_voice {x y:G→*Sign} (hx:x∈voices G) (hy:y∈voices G) :
    x*y∈voices G := by
  intro g
  filter_upwards [hx g,hy g] with u hu hv
  exact congrArg₂ (· * ·) hu hv

theorem one_voice : (1:G→*Sign)∈voices G := fun _=>Eventually.of_forall (fun _=>rfl)

theorem four {a b:G→*Sign} (hr:Nat.card (voices G)=4) (ha:a∈voices G) (hb:b∈voices G)
    (ha':a≠1) (hb':b≠1) (hab:a≠b) {c:G→*Sign} (hc:c∈voices G) :
    c=1 ∨ c=a ∨ c=b ∨ c=a*b := by
  let W:Finset (G→*Sign):={1,a,b,a*b}
  have hsq:a*a=1:=by
    apply MonoidHom.ext
    intro x
    exact (show ∀t:Sign,t*t=1 by decide) _
  have hcon:a*b≠1:=by
    intro h
    apply hab
    calc a=a*1:= (mul_one _).symm
         _=a*(a*b):=by rw [h]
         _=b:=by rw [←mul_assoc,hsq,one_mul]
  have hn:a*b≠b:=fun h=>ha' (mul_right_cancel (h.trans (one_mul b).symm))
  have hm:a*b≠a:=fun h=>hb' (mul_left_cancel (h.trans (mul_one a).symm))
  have hcard:W.card=4:=by
    simp [W,Ne.symm ha',Ne.symm hb',hab,Ne.symm hcon,Ne.symm hn,Ne.symm hm]
  have hmem:(↑W:Set (G→*Sign)) ⊆ voices G:=by
    intro x hx
    simp only [Finset.mem_coe,W,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact one_voice
    · exact ha
    · exact hb
    exact mul_voice ha hb
  have hf:Finite (voices G):=Nat.finite_of_card_ne_zero (by omega)
  have hW:(↑W:Set (G→*Sign))=voices G:=by
    apply Set.eq_of_subset_of_ncard_le hmem _ (Set.toFinite _)
    change Nat.card (voices G) ≤ _
    rw [hr,Set.ncard_coe_finset,hcard]
  have hh:c∈(↑W:Set (G→*Sign)):=hW.symm ▸ hc
  simpa [W] using hh

theorem cyclic_under [Finite Q] (hq:IsPGroup 2 Q) (hr:Nat.card (voices G)=4)
    (a:G→*Sign) (ha:a∈voices G) (ha':a≠1)
    (p:G→*Q) (hp:Loc p) (hs:∀x:Q,∃g∈a.ker,p g=x) : IsCyclic Q := by
  have : Group.IsNilpotent Q:=hq.isNilpotent
  by_contra hq'
  obtain ⟨H,K,hne,hH,hK⟩:= (IsPGroup.not_isCyclic_iff_exists_ne_index_eq_prime hq).mp hq'
  let b:=(sign H hH).comp p
  let c:=(sign K hK).comp p
  obtain ⟨g,hg,hb⟩:=outside hH hs
  obtain ⟨t,ht,hc⟩:=outside hK hs
  have hb':b≠1:=fun h=>hb (congrArg (fun z:G→*Sign=>z g) h)
  have hab:a≠b:=fun h=>hb ((congrArg (fun z:G→*Sign=>z g) h.symm).trans hg)
  have hs':∀x∈a.ker,c x=b x:=by
    intro x hx
    rcases four hr ha (hear hp H hH) ha' hb' hab (hear hp K hK) with h|h|h|h
    · exact (hc (congrArg (fun z:G→*Sign=>z t) h)).elim
    · exact (hc ((congrArg (fun z:G→*Sign=>z t) h).trans ht)).elim
    · exact congrArg (fun z:G→*Sign=>z x) h
    change c=a*b at h
    rw [h,MonoidHom.mul_apply,show a x=1 from hx,one_mul]
  apply hne
  ext x
  obtain ⟨s,hs,rfl⟩:=hs x
  rw [←sign_eq H hH,←sign_eq K hK]
  change b s=1 ↔ c s=1
  rw [hs' s hs]


end ReciprocalSums.DescentCohomology.Tame
end

/-! Every open normal 2-quotient has eventually cyclic
images all along the 2-adic tower, with a common horizontal generator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]

structure Spiral (G:Type) [Group G] [TopologicalSpace G] where
  f:G
  digit:∀n:ℕ,G →* Multiplicative (ZMod (2^n))
  near:∀n,Loc (digit n)
  one:∀n,digit n f=ofAdd 1
  down:∀n m,n ≤ m → (digit m).ker ≤ (digit n).ker

namespace Spiral

variable (A:Spiral G) {n m:ℕ}

abbrev H (n:ℕ) := (A.digit n).ker

theorem h_open (n:ℕ) : IsOpen (A.H n:Set G):= by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [A.near n x] with y hy
  exact hy.trans hx

theorem hop (n:ℕ) (d:ℕ) : A.f^d∈A.H n ↔ (2:ℕ)^n∣d := by
  change A.digit n (A.f^d)=1 ↔ _
  rw [map_pow,A.one]
  rw [←ofAdd_nsmul,nsmul_one,←ofAdd_zero (α:=ZMod (2^n)),ofAdd.injective.eq_iff]
  exact ZMod.natCast_eq_zero_iff d (2^n)

theorem off (n:ℕ) : A.f^(2^n)∉A.H (n+1) := by
  rw [A.hop]
  exact Nat.not_dvd_of_pos_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))

theorem coarse (m:ℕ) (y:G) : ∃ e:ℕ,A.f^e*y∈A.H m := by
  let z:=-(A.digit m y).toAdd
  refine ⟨z.val,?_⟩
  change A.digit m _=1
  rw [map_mul,map_pow,A.one,←ofAdd_nsmul,nsmul_one,ZMod.natCast_zmod_val]
  exact inv_mul_cancel (A.digit m y)

theorem reach (h:n ≤ m) {y:G} (hy:y∈A.H n) :
    ∃ k:ℕ,(A.f^(2^n))^k*y∈A.H m := by
  obtain ⟨e,he⟩:=A.coarse m y
  obtain ⟨k,rfl⟩:2^n∣e:=(A.hop n e).mp (by
    simpa using (A.H n).mul_mem (A.down _ _ h he) ((A.H n).inv_mem hy))
  exact ⟨k,by rw [←pow_mul];exact he⟩

theorem digit_index (n:ℕ) : (A.H (n+1)).relIndex (A.H n)=2 := by
  apply Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mpr
  refine ⟨A.f^(2^n),(A.hop _ _).mpr dvd_rfl,A.off n,?_⟩
  intro y hy
  obtain ⟨k,hk⟩:=A.reach (Nat.le_succ n) hy
  have hf:(A.f^(2^n))^ (2:ℕ)∈A.H (n+1):=by
    rw [←pow_mul,←pow_succ]
    exact (A.hop _ _).mpr dvd_rfl
  rcases Nat.even_or_odd k with ⟨d,hd⟩|⟨d,hd⟩
  · right
    rw [hd,←two_mul,pow_mul] at hk
    simpa using (A.H _).mul_mem ((A.H _).inv_mem ((A.H _).pow_mem hf d)) hk
  left
  rw [hd,pow_succ,pow_mul,mul_assoc] at hk
  simpa using (A.H _).mul_mem ((A.H _).inv_mem ((A.H _).pow_mem hf d)) hk

theorem turn [IsTopologicalGroup G] (n:ℕ) :
    ∃a:(A.H n)→*Sign,a∈voices (A.H n) ∧ a≠1 ∧
      ∀x:A.H n, a x=1 ↔ x.val∈A.H (n+1) := by
  let W:Subgroup (A.H n):=(A.H (n+1)).subgroupOf (A.H n)
  let a:=sign W (A.digit_index n)
  have eq:∀x:A.H n, a x=1 ↔ x.val∈A.H (n+1):=sign_eq W _
  have hne:a≠1:=by
    intro h
    have h' := (eq ⟨A.f^(2^n),(A.hop _ _).mpr dvd_rfl⟩).mp
    exact A.off n (h' (by rw [h];rfl))
  refine ⟨a,?_,hne,eq⟩
  intro x
  filter_upwards [continuous_subtype_val.continuousAt (A.near (n+1) x.val)] with y hy
  have h1:a (y*x⁻¹)=1:=(eq _).mpr (by
    change A.digit (n+1) (y.val*x.val⁻¹)=1
    rw [map_mul,map_inv,hy,mul_inv_cancel])
  rw [map_mul,map_inv,mul_inv_eq_one] at h1
  exact h1

theorem eventually_constant [Finite Q] (p:G→*Q) :
    ∃ n:ℕ, ∀m≥n, (A.H m).map p=(A.H n).map p := by
  let F:=fun n:ℕ=>Nat.card ((A.H n).map p)
  have ex:∃i,∃l,F l=i:=⟨F 0,0,rfl⟩
  obtain ⟨n,hn⟩:=Nat.find_spec ex
  refine ⟨n,fun m hm=>?_⟩
  apply SetLike.coe_injective
  exact Set.eq_of_subset_of_ncard_le (Subgroup.map_mono (A.down _ _ hm))
    (show F n ≤ F m by rw [hn]; exact Nat.find_min' ex ⟨m,rfl⟩) (Set.toFinite _)

theorem stable [IsTopologicalGroup G] [Finite Q] (p:G→*Q) (hp:Loc p)
    (hq:IsPGroup 2 Q) (hr:RankTwo G)
    (he:(A.H (n+1)).map p=(A.H n).map p) : IsCyclic ((A.H n).map p) := by
  let R:=(A.H n).map p
  let π:(A.H n)→*R:={
    toFun:=fun g=>⟨p g.val,g.val,g.property,rfl⟩
    map_one':=Subtype.ext (map_one p)
    map_mul':=fun x y=>Subtype.ext (map_mul p _ _)}
  obtain ⟨a,ha,ha',h⟩:=A.turn n
  apply cyclic_under (hq.to_subgroup R) (hr (A.H n) (A.h_open n)) a ha ha' π
  · intro x
    filter_upwards [continuous_subtype_val.continuousAt (hp x.val)] with y hy
    exact Subtype.ext hy
  intro z
  have hz:z.val∈(A.H (n+1)).map p:=by rw [he];exact z.property
  obtain ⟨g,hg,he⟩:=hz
  exact ⟨⟨g,A.down n (n+1) (Nat.le_succ _) hg⟩,(h _).mpr hg,Subtype.ext he⟩


end Spiral
end ReciprocalSums.DescentCohomology.Tame
end

/-! Realize the single residual obstruction as the defect
of a lifted conjugation relation. All choices of cocycle use the same
group and lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology
variable {Q:Type} [Group Q]

structure Binary (Q:Type) [Group Q] where
  c:Q→Q→ZMod 2
  left:∀x,c 1 x=0
  right:∀x,c x 1=0
  law:∀x y z,c x y+c (x*y) z=c y z+c x (y*z)

namespace Binary

variable (C D:Binary Q)

def delta : Binary Q where
  c x y:=C.c x y-D.c x y
  left:=by simp [C.left,D.left]
  right:=by simp [C.right,D.right]
  law x y z:=by
    rw [sub_add_sub_comm,C.law,D.law,sub_add_sub_comm (C.c y z)]

@[ext] structure Total (C:Binary Q) where
  atQ:Q
  angle:ZMod 2

instance : Monoid C.Total where
  one:=⟨1,0⟩
  mul x y:=⟨x.atQ*y.atQ,x.angle+y.angle+C.c x.atQ y.atQ⟩
  one_mul x:=by
    change Total.mk (1*x.atQ) (0+x.angle+C.c 1 x.atQ)=x
    rw [one_mul,C.left,zero_add,add_zero]
  mul_one x:=by
    change Total.mk (x.atQ*1) (x.angle+0+C.c x.atQ 1)=x
    rw [mul_one,C.right,add_zero,add_zero]
  mul_assoc x y z:=by
    apply Total.ext
    · exact mul_assoc x.atQ y.atQ z.atQ
    change x.angle+y.angle+C.c x.atQ y.atQ+z.angle+C.c (x.atQ*y.atQ) z.atQ=
      x.angle+(y.angle+z.angle+C.c y.atQ z.atQ)+C.c x.atQ (y.atQ*z.atQ)
    linear_combination C.law x.atQ y.atQ z.atQ

def forget : C.Total→*Q where
  toFun:=Total.atQ
  map_one':=rfl
  map_mul' _ _:=rfl

def lift (x:Q) : C.Total:=⟨x,0⟩

theorem angular (x y:C.Total) : (x*y).angle=x.angle+y.angle+C.c x.atQ y.atQ:=rfl
theorem at_pow (x:Q) (n:ℕ) : (C.lift x^n).atQ=x^n:=map_pow C.forget (C.lift x) n

theorem absorb (x:Q) (m:ℕ) (h:2*orderOf x∣m) :
    C.lift x^m=1 := by
  obtain ⟨k,rfl⟩:=h
  rw [mul_comm 2, pow_mul,pow_mul,pow_two]
  let y:=C.lift x ^ orderOf x
  have he:y.atQ=1:=(C.at_pow _ _).trans (pow_orderOf_eq_one _)
  have hy:y*y=1:=by
    apply Total.ext
    · change y.atQ*y.atQ=1
      rw [he,one_mul]
    rw [angular,he,C.left,add_zero]
    exact (show ∀t:ZMod 2,t+t=0 by decide) _
  exact (congrArg (fun z:C.Total=>z^k) hy).trans (one_pow _)

theorem angular_delta (x:Q) (d:ℕ) :
    ((C.delta D).lift x ^ d).angle = (C.lift x^d).angle - (D.lift x^d).angle := by
  induction d with
  | zero=>simp only [pow_zero];exact (sub_zero (0:ZMod 2)).symm
  | succ d ih=>
    rw [pow_succ,pow_succ,pow_succ,angular,angular,angular,ih,at_pow,at_pow,at_pow]
    change _ + 0 + (C.c _ _ - D.c _ _) = _ + 0 + _ - (_ + 0 + _)
    abel

def defect (f t:Q) (d:ℕ) : ZMod 2 :=
  C.c f t - ((C.lift t^d).angle + C.c (t^d) f)

theorem defect_delta (f t:Q) (d:ℕ) :
    (C.delta D).defect f t d=C.defect f t d - D.defect f t d:=by
  unfold defect
  rw [angular_delta]
  simp only [delta]
  abel

theorem lift_move {f t:Q} {d:ℕ} (he:f*t=t^d*f) (hz:C.defect f t d=0) :
    C.lift f*C.lift t=C.lift t^d*C.lift f:=by
  apply Total.ext
  · change f*t=(C.lift t^d).atQ*f
    rw [at_pow,he]
  rw [angular,angular,at_pow]
  simpa [lift] using sub_eq_zero.mp hz

end Binary
end ReciprocalSums.DescentCohomology.Tame
end

/-! Put finitely many binary two-cocycles on the same
finite 2-quotient. The zero condition on topologically odd elements,
not mere local constancy, is used to ensure 2-power index. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Repair
open scoped Classical Topology
variable {G:Type} [Group G] [TopologicalSpace G]
  {Q:Type} [Group Q]

abbrev localWindow (G:Type) [Group G] [TopologicalSpace G] : Window G := ⟨TopOdd G,⊥⟩
abbrev Form (c:G→G→ZMod 2) := Two (localWindow G) (1:Action G (ZMod 2)) c
def Flat (U:Subgroup G) (c:G→G→ZMod 2):Prop := ∀x∈U,∀y,c x y=0 ∧ c y x=0

variable {c d:G→G→ZMod 2}

theorem odd_inv {x:G} (hx:x∈TopOdd G) : x⁻¹ ∈ TopOdd G:=by
  intro U
  obtain ⟨k,hk,h⟩:=hx U
  exact ⟨k,hk,by rw [inv_pow];exact U.inv_mem h⟩

theorem odd_unit : (1:G)∈TopOdd G := fun U=>⟨1,odd_one,by rw [one_pow];exact U.one_mem⟩

variable [IsTopologicalGroup G] [CompactSpace G]
theorem turn_form (hc:Form c) : Form (fun x y=>c y⁻¹ x⁻¹) := by
  constructor
  · intro p
    exact (show Continuous (fun z:G×G=>(z.2⁻¹,z.1⁻¹)) from
      continuous_snd.inv.prodMk continuous_fst.inv).continuousAt (hc.near _)
  · intro g hg h hh
    rw [show g=1 from hg,show h=1 from hh,inv_one]
    exact hc.strict _ (Subgroup.one_mem _) _ (Subgroup.one_mem _)
  · intro g hg h
    exact (hc.inert _ (odd_inv hg) _).symm
  intro s t u
  change c t⁻¹ s⁻¹+c u⁻¹ (s*t)⁻¹=c u⁻¹ t⁻¹+c (t*u)⁻¹ s⁻¹
  rw [mul_inv_rev,mul_inv_rev]
  exact (law hc u⁻¹ t⁻¹ s⁻¹).symm

theorem open_pair (hc:Form c) :
    ∃U:Subgroup G, IsOpen (U:Set G) ∧ U.Normal ∧ TopOdd G⊆U ∧ Flat U c := by
  obtain ⟨U,hu,hu',hup,up⟩:=open_split hc (by exact Set.Subset.rfl)
  obtain ⟨V,hv,hv',hvp,vp⟩:=open_split (turn_form hc) (by exact Set.Subset.rfl)
  let W:=U ⊓ V
  have huO:IsOpen (W:Set G):=hu.inter hv
  have huN:W.Normal:=inferInstance
  have huF:Flat W c:=by
    intro x hx y
    exact ⟨up x hx.1 y,by simpa using vp _ (V.inv_mem hx.2) y⁻¹⟩
  -- The kernels returned by open_split contain TopOdd by construction.
  -- Alternatively the same inclusion follows from their 2-power index.
  have htop (T:Subgroup G) [T.Normal] (ht:IsOpen (T:Set G)) (hd:∃k:ℕ,T.index=2^k) :
      TopOdd G⊆T:=by
    let H:OpenNormalSubgroup G:={toSubgroup:=T,isOpen':=ht,isNormal':=inferInstance}
    intro x hx
    obtain ⟨e,he⟩:=hd
    obtain ⟨d,ho,hm⟩:=hx H
    have hT: T.FiniteIndex:=finite_open_core ⟨T,ht⟩
    let p:=QuotientGroup.mk' T
    have h1:p x^d=1:=by rw [←map_pow];exact (QuotientGroup.eq_one_iff _).mpr hm
    have h2:p x^(2^e)=1:=by rw [←he,Subgroup.index_eq_card];exact pow_card_eq_one'
    have hx':p x=1:=by
      rw [←orderOf_eq_one_iff,←Nat.dvd_one,←((Nat.coprime_two_right.mpr ho).pow_right e).gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact (QuotientGroup.eq_one_iff _).mp hx'
  exact ⟨W,huO,huN,fun x hx=>⟨htop U hu hup hx,htop V hv hvp hx⟩,huF⟩

theorem joint (hc:Form c) (hd:Form d) :
    ∃U:Subgroup G, IsOpen (U:Set G) ∧ U.Normal ∧ TopOdd G⊆U ∧ Flat U c ∧ Flat U d:=by
  obtain ⟨U,ho,hn,hs,hf⟩:=open_pair hc
  obtain ⟨V,vo,vn,vs,vf⟩:=open_pair hd
  exact ⟨U⊓V,ho.inter vo,inferInstance,fun _ hx=>⟨hs hx,vs hx⟩,
    fun x hx=>hf x hx.1,fun x hx=>vf x hx.2⟩

end ReciprocalSums.DescentCohomology.Tame
end

/-! Descend to the actual finite quotient; continuous
splittings on that quotient pull back without changing the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


variable {c:G→G→ZMod 2} {U:Subgroup G}

theorem first_congr (hc:Form c) (ht:Flat U c) {x y z:G} (he:x*y⁻¹∈U) : c x z=c y z:=by
  have h:=law hc (x*y⁻¹) y z
  rw [(ht _ he _).1,(ht _ he _).1,zero_add,add_zero,inv_mul_cancel_right] at h
  exact h

theorem second_congr (hc:Form c) (ht:Flat U c) {x y z:G} (he:y⁻¹*x∈U) : c z x=c z y:=by
  have h:=law hc z y (y⁻¹*x)
  rw [(ht _ he _).2,(ht _ he _).2,zero_add,add_zero,mul_inv_cancel_left] at h
  exact h.symm

theorem descend (hc:Form c) {p:G→*Q} (hs:Function.Surjective p) (ht:Flat p.ker c) :
    ∃C:Binary Q,∀x y:G,C.c (p x) (p y)=c x y := by
  have hs' := hs
  choose l hl using hs'
  let b:=fun x y=>c (l x) (l y)
  have le (x y:G):b (p x) (p y)=c x y:=by
    unfold b
    exact (first_congr hc ht (y:=x) (by rw [MonoidHom.mem_ker,map_mul,map_inv,hl,mul_inv_cancel])).trans
      (second_congr hc ht (by rw [MonoidHom.mem_ker,map_mul,map_inv,hl,inv_mul_cancel]))
  refine ⟨⟨b,?_,?_,?_⟩,le⟩
  · intro x
    obtain ⟨x,rfl⟩:=hs x
    rw [←map_one p,le]
    exact (ht _ p.ker.one_mem _).1
  · intro x
    obtain ⟨x,rfl⟩:=hs x
    rw [←map_one p,le]
    exact (ht _ p.ker.one_mem _).2
  intro x y z
  obtain ⟨x,rfl⟩:=hs x
  obtain ⟨y,rfl⟩:=hs y
  obtain ⟨z,rfl⟩:=hs z
  rw [←map_mul,←map_mul,le,le,le,le]
  exact law hc x y z

theorem flat_mk [U.Normal] {d:G→G→ZMod 2} (hd:Flat U d) :
    Flat (QuotientGroup.mk' U).ker d:=
  fun x hx=>hd x ((QuotientGroup.eq_one_iff _).mp hx)

theorem mk_near [IsTopologicalGroup G] [U.Normal] (ho:IsOpen (U:Set G)) :
    Loc (QuotientGroup.mk' U) := by
  intro x
  have h:(fun y:G=>y*x⁻¹) x∈U:=by simp
  have hv:∀ᶠ y in 𝓝 x,y*x⁻¹∈U:=
    (continuous_id.mul continuous_const).continuousAt (ho.mem_nhds h)
  filter_upwards [hv] with y hy
  rw [←mul_inv_eq_one,←map_inv,←map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr hy

end ReciprocalSums.DescentCohomology.Tame
end

/-! Transport all four actual local square classes to
continuous characters on every open subgroup, including non-normal ones. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


open ReciprocalSums.Selmer IntermediateField
def speaker : Sign ≃* ℤˣ where
  toFun t:=if t=1 then 1 else -1
  invFun z:=if z=1 then 1 else ofAdd 1
  left_inv:=by decide
  right_inv:=by intro x;rcases Int.units_eq_one_or x with rfl|rfl <;> decide
  map_mul':=by decide

theorem voices_equiv [T2Space G] {L:Type} [Field L] [CharZero L] {e:Γ L→*G}
    (hc:Continuous e) (he:Function.Bijective e) : Nonempty (voices G ≃ Quad L) := by
  let f:=MulEquiv.ofBijective e he
  have h:Continuous f:=hc
  have hs:Continuous f.symm:=by
    let v:=Continuous.homeoOfEquivCompactToT2 (f:=f.toEquiv) h
    exact v.symm.continuous
  refine ⟨{toFun:=fun v=>{toMonoidHom:=speaker.toMonoidHom.comp (v.val.comp f.toMonoidHom),
                           continuous_toFun:=?_}
           invFun:=fun t=>⟨speaker.symm.toMonoidHom.comp (t.toMonoidHom.comp f.symm.toMonoidHom),?_⟩
           left_inv:=?_
           right_inv:=?_}⟩
  · apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h.continuousAt (v.property (f g))] with x hx
    exact congrArg speaker hx
  · intro x
    have hq:∀ᶠ y in 𝓝 x,t (f.symm y)=t (f.symm x):=
      ((t.continuous.comp hs).continuousAt.eventually ((isOpen_discrete ({t (f.symm x)} : Set ℤˣ)).eventually_mem (Set.mem_singleton _)))
    filter_upwards [hq] with y hy
    exact congrArg speaker.symm hy
  · intro v
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change speaker.symm (speaker (v.val (f (f.symm x))))=v.val x
    rw [MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
  intro t
  apply ContinuousMonoidHom.ext
  intro x
  change speaker (speaker.symm (t (f.symm (f x))))=t x
  rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]

variable {L:Type} [Field L] [CharZero L] {K : IntermediateField L (Ω L)}

def Intertwines (i : (Ω L) ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup) : Prop :=
  ∀ (σ : Γ K) (x : (Ω L)), i ((ρ σ).val x)=σ (i x)

theorem Intertwines.bijective {i : (Ω L) ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    (he : Intertwines i ρ) : Function.Bijective ρ := by
  constructor
  · intro s t h
    apply AlgEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := i.surjective z
    rw [←he,←he,h]
  intro g
  let σ : Γ K := (i.symm.trans (K.fixingSubgroupEquiv g)).trans i
  refine ⟨σ,Subtype.ext ?_⟩
  apply AlgEquiv.ext
  intro x
  apply i.injective
  rw [he]
  change i (g.val (i.symm (i x)))=i (g.val x)
  rw [i.symm_apply_apply]

theorem pull_absolute (K : IntermediateField L (Ω L)) :
    ∃ (i : (Ω L) ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
      Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ := by
  obtain ⟨i⟩ := ReciprocalSums.RayClassGroups.compare_generic K (Ω L)
  obtain ⟨j,hj,hj'⟩ := compatible (algebraMap L K)
  have hi (x : L) : i.toRingHom (ι L x)=ι K (algebraMap L K x) := by
    rw [←IsScalarTower.algebraMap_apply]
    exact (i.restrictScalars L).commutes x
  obtain ⟨a,ha⟩ := align_embeddings j i.toRingHom hj hi
  let b := resGal (algebraMap L K)
  let F : Γ K →* Γ L := (MulAut.conj a⁻¹).toMonoidHom.comp b.toMonoidHom
  have hf (σ : Γ K) (x : (Ω L)) : i (F σ x)=σ (i x) := by
    change i ((a⁻¹ * b σ * (a⁻¹)⁻¹) x)=σ (i x)
    rw [inv_inv]
    change i.toRingHom _=σ (i.toRingHom x)
    rw [←ha,←ha,←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply]
    exact hj' σ _
  have hm (σ : Γ K) : F σ∈K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply i.injective
    rw [hf]
    exact (congrArg σ (i.commutes ⟨x,hx⟩)).trans
      ((σ.commutes _).trans (i.commutes ⟨x,hx⟩).symm)
  let ρ := F.codRestrict K.fixingSubgroup hm
  have he : Intertwines i ρ := hf
  refine ⟨i,ρ,he,?_,he.bijective⟩
  apply Continuous.subtype_mk
  change Continuous (fun σ => a⁻¹*b σ*(a⁻¹)⁻¹)
  exact (continuous_const.mul b.continuous).mul continuous_const


open ReciprocalSums.EllipticCurves.Tower.Binary.Branch in
theorem true_rank (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [CharZero K] (ho:p≠2) : RankTwo (Γ K):=by
  intro U ou
  let H:OpenSubgroup (Γ K):=⟨U,ou⟩
  let C:ClosedSubgroup (Γ K):=⟨U,H.isClosed⟩
  let L:=IntermediateField.fixedField C.toSubgroup
  have hL:L.fixingSubgroup=U:=InfiniteGalois.fixingSubgroup_fixedField C
  have :FiniteDimensional K L:=(InfiniteGalois.isOpen_iff_finite L).mp (by rw [hL];exact ou)
  have :FiniteDimensional ℚ_[p] L:=FiniteDimensional.trans ℚ_[p] K L
  obtain ⟨i,e,_,he,hb⟩:=pull_absolute L
  obtain ⟨f⟩:=voices_equiv he hb
  rw [←hL,Nat.card_congr f,←Nat.card_congr (squareEquiv L).toEquiv]
  exact odd_count p L ho

end ReciprocalSums.DescentCohomology.Tame
end
