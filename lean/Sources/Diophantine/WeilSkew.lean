import DotsWeilActual
import DotsWeilBinary
import DotsCTCurb

/- Red 147 / DotsWeilTurn: static source joined before first elaboration. -/
/-! # Finite opposite clocks on the genuine dyadic pairing
Rows are functions supported on j<n; the shift takes x(j+1), not x(j-1).
The action on the other axis is contragredient for the antidiagonal,
not for the ordinary dot product. No assumption that a projection onto
a coefficient commutes with an action is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve Finset
open scoped Classical

structure Fit {A:Type} [AddCommGroup A] (n e:ℕ) (x:ℕ→A) : Prop where
  tail : ∀j,n≤j→x j=0
  kill : ∀j,(2:ℕ)^e • x j=0

variable {A:Type} [AddCommGroup A] {n e a b:ℕ} {x y:ℕ→A}

lemma Fit.zero : Fit n e (0:ℕ→A):=⟨fun _ _=>rfl,fun _=>smul_zero _⟩

lemma Fit.add (hx:Fit n e x) (hy:Fit n e y):Fit n e (x+y):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [Pi.add_apply,hx.tail j hj,hy.tail j hj,zero_add]
  rw [Pi.add_apply,smul_add,hx.kill,hy.kill,zero_add]

lemma Fit.sub (hx:Fit n e x) (hy:Fit n e y):Fit n e (x-y):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [Pi.sub_apply,hx.tail j hj,hy.tail j hj,sub_self]
  rw [Pi.sub_apply,smul_sub,hx.kill,hy.kill,sub_self]

def headStep (x:ℕ→A) (j:ℕ):A:=x (j+1)

lemma Fit.headStep (hx:Fit n e x):Fit n e (Clock.headStep x):=
  ⟨fun j hj=>hx.tail _ (by omega),fun _=>hx.kill _⟩

def turn (n a:ℕ) (x:ℕ→A) (j:ℕ):A:=∑ l∈range n,a.choose l • x (j+l)

lemma Fit.turn (hx:Fit n e x) (a:ℕ):Fit n e (Clock.turn n a x):=by
  refine ⟨fun j hj=>sum_eq_zero (fun i _=>?_),fun j=>?_⟩
  · rw [hx.tail (j+i) (by omega),smul_zero]
  rw [Clock.turn,Finset.smul_sum]
  exact sum_eq_zero fun i _=>by rw [smul_comm,hx.kill,smul_zero]

lemma turn_zero (hx:Fit n e x):turn n 0 x=x:=by
  funext j
  cases n with
  | zero=>rw [turn,range_zero,sum_empty,hx.tail _ (Nat.zero_le _)]
  | succ n=>
    rw [turn,sum_range_succ']
    simp

lemma turn_step (hx:Fit n e x) (a:ℕ) :
    turn n (a+1) x=turn n a x+headStep (turn n a x):=by
  funext j
  rw [Pi.add_apply,headStep]
  cases n with
  | zero=>simp [turn]
  | succ n=>
    have re (b:ℕ) :
        turn (n+1) b x j=(∑i∈range n,b.choose (i+1) • x (j+(i+1)))+x j:=by
      rw [turn,sum_range_succ',Nat.choose_zero_right,one_smul,add_zero]
    rw [re,re,turn,sum_range_succ,hx.tail (j+1+n) (by omega),smul_zero,add_zero]
    simp_rw [Nat.choose_succ_succ',add_smul,show ∀i:ℕ,j+1+i=j+(i+1) by intro i;omega]
    rw [sum_add_distrib]
    ac_rfl

theorem turn_add (hx:Fit n e x) (a b:ℕ) :
    turn n (a+b) x=turn n a (turn n b x):=by
  induction a with
  | zero=>rw [zero_add,turn_zero (hx.turn _)]
  | succ a ih=>rw [Nat.succ_add,turn_step hx,turn_step (hx.turn b),ih]

theorem clock_dvd (h:(2:ℕ)^(e+n)∣a) {j:ℕ} (hj:0<j) (hn:j<n) :
    (2:ℕ)^e ∣ a.choose j:=by
  by_cases hz:a.choose j=0
  · rw [hz];exact dvd_zero _
  have ha:(2:ℕ)^(e+n)∣a.choose j*j:=by
    cases a with
    | zero=>simp [Nat.choose_eq_zero_of_lt hj]
    | succ a=>
      cases j with
      | zero=>omega
      | succ j=>
        rw [←Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left h _
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hz hj.ne'),
    Nat.factorization_mul hz hj.ne',Finsupp.add_apply] at ha
  have h₂:=Nat.mul_factorization_le (n:=j) (p:=2)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hz]
  omega

theorem turn_period (hx:Fit n e x) (h:(2:ℕ)^(e+n)∣a) : turn n a x=x:=by
  funext j
  cases n with
  | zero=>rw [turn,range_zero,sum_empty,hx.tail _ (Nat.zero_le _)]
  | succ n=>
    rw [turn,sum_range_succ',Nat.choose_zero_right,one_smul,add_zero]
    rw [sum_eq_zero,zero_add]
    intro i hi
    obtain ⟨d,he⟩:=clock_dvd h (Nat.succ_pos i) (Nat.succ_lt_succ (mem_range.mp hi))
    rw [he,mul_comm,mul_smul,hx.kill,smul_zero]

theorem turn_mod (hx:Fit n e x) (h:a≡b [MOD 2^(e+n)]) : turn n a x=turn n b x:=by
  have f (u v:ℕ) (he:u≤v) (hm:u≡v [MOD 2^(e+n)]) : turn n u x=turn n v x:=by
    have hd:=(Nat.modEq_iff_dvd' he).mp hm
    rw [show v=u+(v-u) from (Nat.add_sub_of_le he).symm,turn_add hx,turn_period hx hd]
  exact (le_total a b).elim (fun t=>f _ _ t h) (fun t=>(f _ _ t h.symm).symm)


section
variable {K:Type} [Field K] [CharZero K] {m:K} (hm:m≠0) (hl:m≠1)
variable {x y z:ℕ→Geom m}

def twist (g:Γ K) (x:ℕ→Geom m) (j:ℕ):Geom m:=act m g (x j)

lemma Fit.twist (hx:Fit n e x) (g:Γ K):Fit n e (Clock.twist g x):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [Clock.twist,hx.tail j hj,act_zero]
  change ((2:ℕ)^e) • actHom m g (x j)=0
  rw [←map_nsmul,hx.kill,map_zero]

lemma twist_turn (g:Γ K) (n a:ℕ) (x:ℕ→Geom m) :
    twist g (turn n a x)=turn n a (twist g x):=by
  funext j
  change actHom m g (∑ l∈range n,a.choose l • x (j+l))=_
  rw [map_sum]
  exact sum_congr rfl fun _ _=>map_nsmul _ _ _

def form (n e:ℕ) (x y:ℕ→Geom m):UnitsAdd (Ω K):=
  ∑j∈range n,Additive.ofMul (pairing hm hl e (x j) (y (n-1-j)))

lemma form_root (hx:Fit n e x) (hy:Fit n e y) :
    ((2:ℕ)^e) • form hm hl n e x y=0:=by
  apply Additive.toMul.injective
  rw [times_nat,form,toMul_sum,← Finset.prod_pow]
  change ∏ j∈range n, (pairing hm hl e (x j) (y (n-1-j)))^((2:ℕ)^e)=1
  exact prod_eq_one fun j _=>root hm hl (hx.kill j) (hy.kill (n-1-j))

lemma form_left (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hm hl n e (x+y) z=form hm hl n e x z+form hm hl n e y z:=by
  unfold form
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (bi_left hm hl (hx.kill j) (hy.kill j) (hz.kill (n-1-j)))

lemma form_right (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hm hl n e x (y+z)=form hm hl n e x y+form hm hl n e x z:=by
  unfold form
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (bi_right hm hl (hx.kill j) (hy.kill (n-1-j)) (hz.kill (n-1-j)))

lemma form_flip (hx:Fit n e x) (hy:Fit n e y) :
    form hm hl n e (headStep x) y=form hm hl n e x (headStep y):=by
  let f (k:ℕ) := Additive.ofMul (pairing hm hl e (x k) (y (n-k)))
  have ef (k:ℕ) (h:x k=0 ∨ y (n-k)=0):f k=0:=by
    unfold f
    rcases h with h|h
    · rw [h,pairing_flip,pairing,Symbols.at_null];rfl
    rw [h,pairing,Symbols.at_null];rfl
  have hz:f 0=0:=ef _ (Or.inr (hy.tail _ (by omega)))
  have hn:f n=0:=ef _ (Or.inl (hx.tail _ le_rfl))
  have he:∑j∈range n,f (j+1)=∑j∈range n,f j:=by
    have h:=(sum_range_succ' f n).symm.trans (sum_range_succ f n)
    simpa only [hz,hn,add_zero] using h
  unfold form
  calc
    _=∑j∈range n,f (j+1):=by
      refine sum_congr rfl fun j _=>?_
      unfold f headStep
      rw [show n-1-j=n-(j+1) by omega]
    _=∑j∈range n,f j:=he
    _= _:=by
      refine sum_congr rfl fun j h=>?_
      have hj:=mem_range.mp h
      unfold f headStep
      rw [show n-1-j+1=n-j by omega]

theorem adjoint (hx:Fit n e x) (hy:Fit n e y) (a:ℕ) :
    form hm hl n e (turn n a x) y=form hm hl n e x (turn n a y):=by
  induction a generalizing y with
  | zero=>rw [turn_zero hx,turn_zero hy]
  | succ a ih=>
    rw [turn_step hx,turn_step hy,form_left hm hl (hx.turn a) (hx.turn a).headStep hy,
      form_right hm hl hx (hy.turn a) (hy.turn a).headStep,
      form_flip hm hl (hx.turn a) hy,ih hy,ih hy.headStep]
    have eq:turn n a (headStep y)=headStep (turn n a y):=by
      funext j
      unfold turn headStep
      refine sum_congr rfl fun l _=>?_
      rw [show j+l+1=j+1+l by omega]
    rw [eq]

theorem opposite (hx:Fit n e x) (hy:Fit n e y) (h:(2:ℕ)^(e+n)∣a+b) :
    form hm hl n e (turn n a x) (turn n b y)=form hm hl n e x y:=by
  rw [adjoint hm hl hx (hy.turn b),←turn_add hy,turn_period hy h]

lemma form_twist (g:Γ K) (n e:ℕ) (x y:ℕ→Geom m) :
    form hm hl n e (twist g x) (twist g y)=push g (form hm hl n e x y):=by
  unfold form
  rw [map_sum]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (equivariant hm hl g e (x j) (y (n-1-j))).symm

end
end DotsWeil.Clock
#print axioms DotsWeil.Clock.turn_add
#print axioms DotsWeil.Clock.clock_dvd
#print axioms DotsWeil.Clock.turn_mod
#print axioms DotsWeil.Clock.adjoint
#print axioms DotsWeil.Clock.opposite
#print axioms DotsWeil.Clock.form_twist
end

/- Red 148 / DotsWeilSkew: static source joined before first elaboration. -/
/-! # Cup products of finite clock rows
All conditions are on the occupied range with the same coefficient
precision. The symbols on the two sides are genuinely opposite.
The dyadic kernel is constructed by induction, not an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e:ℕ}
variable {x y:ℕ→Geom m} {C D:Row m}

structure Ready (H:Subgroup (Γ K)) (t:Γ K→ℕ) (n e:ℕ) (C:Row m) : Prop where
  support : ∀g∈H,Fit n e (C g)
  loc : ∀j,Loc (fun g=>C g j)
  law : ∀g∈H,∀h∈H,C (g*h)=skew m t n g (C h)+C g

structure Dual (H:Subgroup (Γ K)) (t s:Γ K→ℕ) (n e:ℕ) : Prop where
  loc : Loc s
  opp : ∀g∈H,2^(e+n)∣t g+s g
  comp : ∀g∈H,∀h∈H,s (g*h)≡s g+s h [MOD 2^(e+n)]


theorem dual_pair {h:ℕ} (u:Γ K→ZMod (2^h)) (hw:e+n≤h) (hu:Loc u)
    (ha:∀g∈H,∀f∈H,u (g*f)=u g+u f) :
    Dual H (fun g=>(u g).val) (fun g=>(-u g).val) n e:=by
  have hd:((2:ℕ)^(e+n))∣2^h:=pow_dvd_pow _ hw
  refine ⟨fun g=>(hu g).mono fun f z=>congrArg (fun x:ZMod (2^h)=>(-x).val) z,
    fun g _=>hd.trans ?_,fun g hg f hf=>Nat.ModEq.of_dvd hd ?_⟩
  · rw [←ZMod.natCast_eq_zero_iff, Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,add_neg_cancel]
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ha g hg f hf,neg_add]

lemma skew_turn (n:ℕ) (t:Γ K→ℕ) (g:Γ K) (x:ℕ→Geom m) :
    skew m t n g x=turn n (t g) (twist g x):=rfl

lemma Fit.skewed (hx:Fit n e x) (t:Γ K→ℕ) (g:Γ K) :
    Fit n e (skew m t n g x):=(hx.twist g).turn _

lemma Dual.multiply (h:Dual H t s n e) {g f:Γ K} (hg:g∈H) (hf:f∈H) (hx:Fit n e x) :
    skew m s n (g*f) x=skew m s n g (skew m s n f x):=by
  rw [skew_turn,skew_turn,skew_turn,twist_turn,←turn_add ((hx.twist f).twist g)]
  have eq:twist (g*f) x=twist g (twist f x):=funext fun _=>act_mul _ _ _
  rw [eq]
  exact turn_mod ((hx.twist f).twist g) (h.comp g hg f hf)

variable (hm:m≠0) (hl:m≠1)

theorem covariant (h:Dual H t s n e) {g:Γ K} (hg:g∈H) (hx:Fit n e x) (hy:Fit n e y) :
    form hm hl n e (skew m t n g x) (skew m s n g y)=push g (form hm hl n e x y):=by
  rw [skew_turn,skew_turn,opposite hm hl (hx.twist g) (hy.twist g) (h.opp g hg),form_twist]

section
variable {X:Type} [TopologicalSpace X]
lemma loc_sum {A:Type} [AddCommMonoid A] (n:ℕ) (u:ℕ→X→A) (hu:∀i,Loc (u i)) :
    Loc (fun a=>∑i∈range n,u i a):=by
  intro a
  induction n with
  | zero=>exact Eventually.of_forall fun _=>by simp
  | succ n ih=>
    filter_upwards [ih,hu n a] with b h e
    rw [sum_range_succ,sum_range_succ,h,e]

lemma loc_act (P:Geom m):Loc (fun g:Γ K=>act m g P):=by
  intro g
  filter_upwards [cocycle_locally_constant (AstraSelmer.boundary m P) g] with h e
  change act m h P-P=act m g P-P at e
  rw [←sub_add_cancel (act m h P) P,e,sub_add_cancel]

lemma loc_skew {g:X→Γ K} (hg:Continuous g) (hs:Loc s)
    {f:X→ℕ→Geom m} (hf:∀i,Loc (fun a=>f a i)) (n j:ℕ) :
    Loc (fun a=>skew m s n (g a) (f a) j):=by
  refine loc_sum n (fun l a=>(s (g a)).choose l • act m (g a) (f a (j+l))) ?_
  intro l a
  filter_upwards [(hs.pre hg) a,hf (j+l) a,((loc_act (f a (j+l))).pre hg) a] with b h e w
  change s (g b)=s (g a) at h
  change act m (g b) (f a (j+l))=act m (g a) (f a (j+l)) at w
  rw [h,e,w]

lemma loc_form {x y:X→ℕ→Geom m} (hx:∀i,Loc (fun a=>x a i))
    (hy:∀i,Loc (fun a=>y a i)) (n e:ℕ) :
    Loc (fun a=>form hm hl n e (x a) (y a)):=by
  refine loc_sum n (fun j a=>Additive.ofMul (pairing hm hl e (x a j) (y a (n-1-j)))) ?_
  intro j a
  filter_upwards [hx j a,hy (n-1-j) a] with b u v
  rw [u,v]

end

def mix (s:Γ K→ℕ) (n e:ℕ) (C D:Row m) (g h:Γ K) :=
  (form hm hl n e (C g) (skew m s n g (D h))).toMul

theorem mix_prod (s:Γ K→ℕ) (n e:ℕ) (C D:Row m) (g h:Γ K) :
    mix hm hl s n e C D g h=
      ∏ j∈range n,pairing hm hl e (C g j) (skew m s n g (D h) (n-1-j)):=by
  rw [mix,form,toMul_sum]
  rfl

theorem mix_cycle (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D) :
    Cycle H (2^e) (mix hm hl s n e C D):=by
  refine ⟨?_,fun g hg f hf=>⟨?_,fun k hk=>?_⟩⟩
  · have h:=loc_form hm hl (x:=fun p:Γ K×Γ K=>C p.1)
      (y:=fun p=>skew m s n p.1 (D p.2))
      (fun j=>(hc.loc j).pre continuous_fst)
      (loc_skew (f:=fun p=>D p.2) continuous_fst hs.loc
        (fun j=>(hd.loc j).pre continuous_snd) n) n e
    exact fun p=>(h p).mono fun q z=>congrArg Additive.toMul z
  · rw [mix,←times_nat,form_root hm hl (hc.support g hg) ((hd.support f hf).skewed _ _)]
    rfl
  let X:=skew m s n f (D k)
  have hX:Fit n e X:=(hd.support k hk).skewed _ _
  change (form hm hl n e (C g) (skew m s n g (D f))+
    form hm hl n e (C (g*f)) (skew m s n (g*f) (D k))).toMul=
    (push g (form hm hl n e (C f) X)+form hm hl n e (C g) (skew m s n g (D (f*k)))).toMul
  apply congrArg Additive.toMul
  rw [hc.law g hg f hf,hd.law f hf k hk,map_add,
    hs.multiply hg hf (hd.support k hk)]
  change form hm hl n e (C g) (skew m s n g (D f))+
    form hm hl n e (skew m t n g (C f)+C g) (skew m s n g X)=
    push g (form hm hl n e (C f) X)+
      form hm hl n e (C g) (skew m s n g X+skew m s n g (D f))
  rw [form_left hm hl ((hc.support f hf).skewed _ _) (hc.support g hg) (hX.skewed _ _),
    form_right hm hl (hc.support g hg) (hX.skewed _ _) ((hd.support f hf).skewed _ _),
    covariant hm hl hs hg (hc.support f hf) hX]
  ac_rfl

lemma Ready.double (hc:Ready H t n (e+1) C) :
    Ready H t n e (fun g=>(2:ℕ) • C g):=by
  refine ⟨fun g hg=>⟨fun j hj=>?_,fun j=>?_⟩,?_,?_⟩
  · change (2:ℕ) • C g j=0
    rw [(hc.support g hg).tail j hj,smul_zero]
  · change ((2:ℕ)^e) • ((2:ℕ) • C g j)=0
    rw [←mul_smul,←pow_succ]
    exact (hc.support g hg).kill j
  · intro j g
    exact (hc.loc j g).mono fun h he=>congrArg (fun P:Geom m=>(2:ℕ) • P) he
  intro g hg h hh
  rw [hc.law g hg h hh,smul_add,map_nsmul]

private def TailZero (H:Subgroup (Γ K)) (C:Row m) (j:ℕ) : Prop:=
  ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
    ∀g∈U,(∀ i,(2:ℕ) • C g.val i=0) ∧ (∀i,j ≤ i → C g.val i=0)

include hm hl in
private theorem extinguish (hH:IsClosed (H:Set (Γ K))) (hc:Ready H t n e C)
    {j:ℕ} (hj:j<n) (h:TailZero H C (j+1)) : TailZero H C j:=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨U,ho,hn,hi,hz⟩:=h
  have mul (g f:H) (hf:f∈U) : C (g*f).val j=C f.val j+C g.val j:=by
    change C (g.val*f.val) j=_
    rw [hc.law g.val g.property f.val f.property,Pi.add_apply,skew_apply,
      sum_eq_single (0:ℕ)]
    · rw [Nat.choose_zero_right,one_smul,add_zero,geom_fixed_of_two hm hl _
        ((two_smul ℕ _).symm.trans ((hz _ hf).1 j))]
    · intro l _ hl
      rw [(hz _ hf).2 (j+l) (by omega),act_zero,smul_zero]
    intro he
    exact False.elim (he (mem_range.mpr (by omega)))
  have h₁:C (1:H).val j=0:=by
    have d:=mul 1 1 U.one_mem
    rw [one_mul,←two_smul ℕ,(hz _ U.one_mem).1] at d
    exact d
  let W:Subgroup H:={
    carrier:={g|g∈U ∧ C g.val j=0}
    one_mem':=⟨U.one_mem,h₁⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      exact ⟨U.mul_mem hg hf,by rw [mul g f hf,ef,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨hg,eg⟩
      have d:=mul g⁻¹ g hg
      rw [inv_mul_cancel,h₁,eg,zero_add] at d
      exact ⟨U.inv_mem hg,d.symm⟩ }
  have wo:IsOpen (W:Set H):=by
    apply W.isOpen_of_mem_nhds (g:=1)
    have w:Loc (fun g:H=>C g.val j):=(hc.loc j).pre continuous_subtype_val
    filter_upwards [ho.mem_nhds U.one_mem,w 1] with g hg eg
    exact ⟨hg,eg.trans h₁⟩
  have wp (g:H) (hg:g∈U) : g^2∈W:=by
    rw [pow_two]
    exact ⟨U.mul_mem hg hg,(mul g g hg).trans
      ((two_smul ℕ _).symm.trans ((hz _ hg).1 j))⟩
  obtain ⟨ow,iw⟩:=dyadic_core U W hn hi wo wp
  refine ⟨W.normalCore,ow,inferInstance,iw,fun g hg=>?_⟩
  have hw:=W.normalCore_le hg
  refine ⟨(hz _ hw.1).1,fun i hi=>?_⟩
  rcases hi.eq_or_lt with rfl|h
  · exact hw.2
  exact (hz _ hw.1).2 _ h

include hm hl in
theorem zero_rows (hH:IsClosed (H:Set (Γ K))) (hc:Ready H t n e C) :
    ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀g∈U,C g.val=0:=by
  induction e generalizing C with
  | zero=>
    refine ⟨⊤,isOpen_univ,inferInstance,⟨0,by simp⟩,fun g _=>funext fun j=>?_⟩
    simpa only [pow_zero,one_smul,Pi.zero_apply] using (hc.support _ g.property).kill j
  | succ e ih=>
    obtain ⟨U,ho,hn,hi,hz⟩:=ih hc.double
    have hd (r:ℕ) : TailZero H C (n-r):=by
      induction r with
      | zero=>
        rw [tsub_zero]
        exact ⟨U,ho,hn,hi,fun g hg=>
          ⟨fun j=>congrFun (hz g hg) j,(hc.support _ g.property).tail⟩⟩
      | succ r ih=>
        by_cases h:r<n
        · exact extinguish hm hl hH hc (by omega) (by rwa [show n-(r+1)+1=n-r by omega])
        rwa [show n-(r+1)=n-r by omega]
    have h:=hd n
    rw [tsub_self] at h
    obtain ⟨V,vo,vn,vi,vz⟩:=h
    exact ⟨V,vo,vn,vi,fun g hg=>funext fun j=>(vz _ hg).2 j (Nat.zero_le _)⟩

theorem mix_core (hH:IsClosed (H:Set (Γ K))) (hd:Ready H s n e D) (C:Row m) :
    Core H (mix hm hl s n e C D):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=zero_rows hm hl hH hd
  refine ⟨U,ho,hn,hi,fun g _ j hj=>?_⟩
  rw [mix_prod,hz j hj,map_zero]
  refine prod_eq_one fun i _=>?_
  change pairing hm hl e (C g.val i) 0=1
  rw [pairing,Symbols.at_null]
  rfl


end DotsWeil.Clock

#print axioms DotsWeil.Clock.dual_pair
#print axioms DotsWeil.Clock.covariant
#print axioms DotsWeil.Clock.mix_prod
#print axioms DotsWeil.Clock.mix_cycle
#print axioms DotsWeil.Clock.zero_rows
#print axioms DotsWeil.Clock.mix_core
end
