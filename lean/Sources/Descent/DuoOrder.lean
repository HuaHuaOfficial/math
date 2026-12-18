import ReceiverDuoStep
import DotsWeilScaled

/-! Finite one-sided local orthogonal counts without assuming
Tate duality or an Euler bound. The successive-index argument
uses *only* that classes of order at most two in H²(μ) have two labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil Descent
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
variable {A B:Type} [AddCommGroup A] [AddCommGroup B]
  {e:ℕ} {R:Mode A e} {S:Mode B e}

namespace Pair
variable (P:Pair R S) {x x':G→A} {y:G→B}

lemma cup_cycle (hx:One R x) (hy:One S y) :
    Cycle ⊤ (2^e) (fun g f=>(P.cup x y g f).toMul):=by
  constructor
  · intro p
    filter_upwards [hx.near.pre continuous_fst p,hy.near.pre continuous_snd p,
      S.near.pre continuous_fst p] with q a b u
    simp only [cup]
    rw [a,b,u]
  intro g _ f _
  refine ⟨congrArg Additive.toMul (P.torsion _ _),?_⟩
  intro i _
  have h:P.cup x y g f+P.cup x y (g*f) i=push g (P.cup x y f i)+P.cup x y g (f*i):=by
    rw [cup,cup,cup,cup,←P.commute,hx.add,hy.add,P.add,map_add,map_add,mul_run]
    abel
  exact congrArg Additive.toMul h

lemma cup_core (hx:One R x) (y:G→B) :
    Core ⊤ (fun g f=>(P.cup x y g f).toMul):=by
  obtain ⟨H,hH,hh⟩:=hx.level
  letI:=hH.stable
  let π: (⊤:Subgroup G)→*G:=(⊤:Subgroup G).subtype
  have hπ:Function.Surjective π:=fun g=>⟨⟨g,trivial⟩,rfl⟩
  have hπ':Continuous π:=continuous_subtype_val
  refine ⟨H.comap π,hH.visible.preimage hπ',inferInstance,?_,?_⟩
  · rw [H.index_comap_of_surjective hπ]
    exact hH.number
  intro g hg f _
  change (P.eval (x g.val) (S.run g.val (y f.val))).toMul=1
  rw [hh g.val hg,P.zero]
  rfl

lemma single_bit (hx:One R x) (hx':One R x') (hy:One S y)
    (ha:neutral e (P.cup x ((2:ℕ) • y)))
    (hb:neutral e (P.cup x' ((2:ℕ) • y)))
    (he:neutral e (P.cup x y) ↔ neutral e (P.cup x' y)) :
    neutral e (P.cup (x-x') y):=by
  have h (z:G→A) : P.cup z ((2:ℕ) • y)=(2:ℕ) • P.cup z y:=by
    funext g f
    simp only [cup,Pi.smul_apply,map_nsmul]
  rw [P.sub_left,neutral_iff]
  rw [h,neutral_iff] at ha hb
  rw [neutral_iff,neutral_iff] at he
  exact Dyadic.compare_bit_scaled Local.two_labels (P.cup_cycle hx hy)
    (P.cup_cycle hx' hy) (P.cup_core hx y) (P.cup_core hx' y) ha hb he

def ann (Y:AddSubgroup (G→B)) : AddSubgroup (G→A) where
  carrier:={x|One R x ∧ ∀y∈Y,neutral e (P.cup x y)}
  zero_mem':=⟨zero_one R,fun y _=>by
    rw [show P.cup 0 y=0 from funext fun g=>funext fun f=>P.zero _]
    exact neutral.zero _⟩
  add_mem':=fun {x z} hx hz=>⟨hx.1.added hz.1,fun y hy=>by
    rw [show P.cup (x+z) y=P.cup x y+P.cup z y from funext fun g=>funext fun f=>P.add _ _ _]
    exact (hx.2 y hy).add (hz.2 y hy)⟩
  neg_mem':=fun {x} hx=>⟨by simpa using (zero_one R).sub hx.1,fun y hy=>by
    rw [show P.cup (-x) y= -P.cup x y from funext fun g=>funext fun f=>P.neg _ _]
    exact (hx.2 y hy).neg⟩

theorem ann_mem {Y:AddSubgroup (G→B)} {z:G→A} :
    z∈P.ann Y ↔ One R z ∧ ∀y∈Y,neutral e (P.cup z y):=Iff.rfl

lemma ann_full [Finite A] [Finite B] : Nat.card (P.ann (cycles S))≤Nat.card A:=by
  let f:A→P.ann (cycles S):=fun a=>⟨point R a,from_point R a,
    fun _ hy=>P.exact_left ⟨a,fun _=>rfl⟩ hy⟩
  refine Nat.card_le_card_of_surjective f ?_
  intro z
  obtain ⟨h,h'⟩:=(P.ann_mem).mp z.property
  obtain ⟨a,ha⟩:=(actual P).1 z.val h h'
  exact ⟨a,Subtype.ext (funext ha).symm⟩
end Pair

lemma partition_card {J:Type} [Finite J] (Y Z:AddSubgroup A) [Finite Z]
    (t:Y→J) (ht:∀x y:Y,t x=t y→x.val-y.val∈Z) :
    Nat.card Y≤Nat.card J*Nat.card Z:=by
  choose r hr using (fun i:Set.range t=>i.property)
  let u:Y→Y:=fun y=>r ⟨t y,y,rfl⟩
  have hu (x:Y) : t (u x)=t x:=hr _
  let f:Y→J×Z:=fun y=>(t y,⟨y.val-(u y).val,ht y (u y) (hu y).symm⟩)
  have hin:Function.Injective f:=by
    intro y z h
    have he:t y=t z:=congrArg Prod.fst h
    have hv:u y=u z:=congrArg r (Subtype.ext he)
    have hz:y.val-(u y).val=z.val-(u z).val:=congrArg (fun w:J×Z=>w.2.val) h
    rw [hv] at hz
    exact Subtype.ext (sub_left_inj.mp hz)
  rw [←Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hin

lemma spread (X Y:AddSubgroup A) [Finite Y] (h:X<Y) :
    2*Nat.card X≤Nat.card Y:=by
  obtain ⟨y,hy,hx⟩:=Set.exists_of_ssubset (show (X:Set A) ⊂ (Y:Set A) from h)
  let f:Bool×X→Y:=fun p=>if p.1 then ⟨p.2.val+y,Y.add_mem (h.le p.2.property) hy⟩
    else ⟨p.2.val,h.le p.2.property⟩
  have hi:Function.Injective f:=by
    rintro ⟨i,a⟩ ⟨j,b⟩ w
    have h':=(congrArg Subtype.val w)
    cases i <;> cases j <;> simp only [f, Bool.false_eq_true,ite_false,ite_true] at h'
    · exact Prod.ext rfl (Subtype.ext h')
    · have hs:=X.sub_mem a.property b.property
      rw [h',add_sub_cancel_left] at hs
      exact (hx hs).elim
    · have hs:=X.sub_mem b.property a.property
      rw [←h',add_sub_cancel_left] at hs
      exact (hx hs).elim
    exact Prod.ext rfl (Subtype.ext (add_right_cancel h'))
  have hu:=Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hu

lemma half_out (X Y:AddSubgroup A) (hu:X<Y) (he:∀y∈Y,(2:ℕ)^e • y=0) :
    ∃y∈Y,y∉X ∧ (2:ℕ) • y∈X:=by
  obtain ⟨y,hy,hx⟩:=Set.exists_of_ssubset (show (X:Set A) ⊂ (Y:Set A) from hu)
  have h:∃k:ℕ,(2:ℕ)^k • y∈X:=⟨e,by rw [he y hy];exact X.zero_mem⟩
  have ht:=Nat.find_spec h
  have hn:Nat.find h≠0:=by intro eq;rw [eq,pow_zero,one_smul] at ht;exact hx ht
  have hm:Nat.find h-1<Nat.find h:=by omega
  refine ⟨_,Y.nsmul_mem hy ((2:ℕ)^(Nat.find h-1)),Nat.find_min h hm,?_⟩
  rw [←mul_smul,←pow_succ',Nat.sub_add_cancel (by omega:1≤Nat.find h)]
  exact ht

lemma sub_finite {X Y:AddSubgroup A} [Finite Y] (h:X≤Y) : Finite X:=
  Finite.of_injective (fun a:X=>(⟨a.val,h a.property⟩:Y))
    (fun _ _ he=>Subtype.ext (congrArg (fun v:Y=>v.val) he))

namespace Pair
variable (P:Pair R S) [Finite A] [Finite B]

def perp (x:G→A) : AddSubgroup (G→B) where
  carrier:={y|neutral e (P.cup x y)}
  zero_mem':=by
    change neutral e (P.cup x 0)
    rw [show P.cup x 0=0 from by funext g h;simp [cup]]
    exact neutral.zero _
  add_mem':=fun {y z} hy hz=>by
    change neutral e (P.cup x (y+z))
    rw [show P.cup x (y+z)=P.cup x y+P.cup x z from by
      funext g f;simp only [cup,Pi.add_apply,map_add]]
    exact neutral.add hy hz
  neg_mem':=fun {y} hy=>by
    change neutral e (P.cup x (-y))
    rw [show P.cup x (-y)= -P.cup x y from by
      funext g f;simp only [cup,Pi.neg_apply,map_neg]]
    exact neutral.neg hy

lemma enlarge (Y:AddSubgroup (G→B)) (y:G→B) (hy:One S y)
    (he:(2:ℕ) • y∈Y) :
    Nat.card (P.ann Y)≤2*Nat.card (P.ann (Y ⊔ AddSubgroup.zmultiples y)):=by
  letI:= (actual P).2.2.1
  let V:= Y ⊔ AddSubgroup.zmultiples y
  letI:Finite (P.ann V):=sub_finite (Y:=cycles R) (fun _ h=>h.1)
  let t:P.ann Y→Bool:=fun x=>decide (neutral e (P.cup x.val y))
  have h (x z:P.ann Y) (ht:t x=t z) : x.val-z.val ∈P.ann V:=by
    obtain ⟨hx,ha⟩:=P.ann_mem.mp x.property
    obtain ⟨hz,hb⟩:=P.ann_mem.mp z.property
    have hh:neutral e (P.cup x.val y) ↔ neutral e (P.cup z.val y):=by
      constructor
      · intro h
        exact of_decide_eq_true (ht.symm.trans (decide_eq_true h))
      intro h
      exact of_decide_eq_true (ht.trans (decide_eq_true h))
    refine ⟨hx.sub hz,?_⟩
    have hw:V≤P.perp (x.val-z.val):=by
      refine sup_le (fun j hj=>?_) (AddSubgroup.zmultiples_le.mpr ?_)
      · change neutral e (P.cup (x.val-z.val) j)
        rw [P.sub_left]
        exact (ha j hj).sub (hb j hj)
      exact P.single_bit hx hz hy (ha _ he) (hb _ he) hh
    exact fun _ hj=>hw hj
  simpa only [Nat.card_eq_fintype_card (α:=Bool), Fintype.card_bool] using
    partition_card _ _ t h

theorem volume (Y:AddSubgroup (G→B)) (h:Y≤cycles S) :
    Nat.card (P.ann Y)*Nat.card Y≤Nat.card A*Nat.card (cycles S):=by
  letI:Finite (cycles S):=(actual P.flip).2.2.1
  letI:Finite Y:=sub_finite h
  by_cases hY:Y=cycles S
  · subst Y
    exact Nat.mul_le_mul_right _ P.ann_full
  obtain ⟨y,hy,hn,he⟩:=half_out Y (cycles S) (lt_of_le_of_ne h hY)
    (e:=e) (fun y _=>funext fun g=>S.killed _)
  let V:=Y ⊔ AddSubgroup.zmultiples y
  have hv:V≤cycles S:=sup_le h (AddSubgroup.zmultiples_le.mpr hy)
  letI:Finite V:=sub_finite hv
  have hv':Y<V:=lt_of_le_not_ge le_sup_left (fun hp=>hn
    ((show AddSubgroup.zmultiples y≤V from le_sup_right).trans hp (AddSubgroup.mem_zmultiples y)))
  have hh:=spread Y V hv'
  have hj:=Nat.card_pos (α:=Y)
  have hs:Nat.card V≤Nat.card (cycles S):=Nat.card_le_card_of_injective
    (fun z:V=>(⟨z.val,hv z.property⟩:cycles S))
    (fun _ _ hw=>Subtype.ext (congrArg (fun v:cycles S=>v.val) hw))
  have drop : Nat.card (cycles S)-Nat.card V < Nat.card (cycles S)-Nat.card Y:=by omega
  calc
    _ ≤ (2*Nat.card (P.ann V))*Nat.card Y:=Nat.mul_le_mul_right _ (P.enlarge Y y hy he)
    _ = Nat.card (P.ann V)*(2*Nat.card Y):=by ring
    _ ≤ Nat.card (P.ann V)*Nat.card V:=Nat.mul_le_mul_left _ hh
    _ ≤ _:=volume V hv
termination_by Nat.card (cycles S)-Nat.card Y
decreasing_by exact drop

#print axioms cup_cycle
#print axioms single_bit
#print axioms ann_full
#print axioms enlarge
#print axioms volume
end Pair
end DotsCurve.Tower.Binary.Duo
