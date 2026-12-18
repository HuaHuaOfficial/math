import DotsWeilPhase

/- Red 167 / DotsWeilStrip: static source joined before first elaboration. -/
/-! Primitive signed register as an honest finite additive group.
For the odd-prime rank argument we need an injective dual map on this
group: summing over the whole circle would incorrectly lose one bit.
Here we sum once per antipodal pair, with an arbitrary section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock.Ribbon
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT DotsCT.Bank DotsCT.OddBound
open Finset Filter Descent
open scoped Classical Topology
variable {G V W:Type} [Group G] [AddCommGroup V] [AddCommGroup W]
variable {d n e:ℕ}

theorem twice (d:ℕ) : (2:Circle d)^d+2^d=0:=by
  rw [←mul_two,←pow_succ]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(d+1))

theorem different (d:ℕ) : (2:Circle d)^d≠0:=by
  intro h
  have u:2^(d+1)∣(2:ℕ)^d:=by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_pow,Nat.cast_ofNat]
    exact h
  have hp:0<(2:ℕ)^d:=by positivity
  have w:=Nat.le_of_dvd hp u
  rw [pow_succ] at w
  omega

def signs (d:ℕ) : AddSubgroup (Circle d) where
  carrier:={i|i=0 ∨ i=2^d}
  zero_mem':=Or.inl rfl
  add_mem':=by
    rintro i j (rfl|rfl) (rfl|rfl)
    · exact Or.inl (zero_add _)
    · exact Or.inr (zero_add _)
    · exact Or.inr (add_zero _)
    · exact Or.inl (twice d)
  neg_mem':=by
    rintro i (rfl|rfl)
    · exact Or.inl neg_zero
    · exact Or.inr (neg_eq_of_add_eq_zero_left (twice d))

abbrev Arc (d:ℕ):=Circle d ⧸ signs d
abbrev line (d:ℕ):Circle d→+Arc d:=QuotientAddGroup.mk' (signs d)
def rep (u:Arc d) : Circle d:=(QuotientAddGroup.mk'_surjective (signs d) u).choose
lemma line_rep (u:Arc d) : line d (rep u)=u:=(QuotientAddGroup.mk'_surjective (signs d) u).choose_spec

lemma antipodal {i j:Circle d} (h:line d i=line d j) : i=j ∨ i=j+2^d:=by
  have hz:i-j∈signs d:=QuotientAddGroup.eq_iff_sub_mem.mp h
  rcases hz with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

def Strip (d:ℕ) (V:Type) [AddCommGroup V] : AddSubgroup (Circle d→V) where
  carrier:={x|∀j,x (j+2^d)= -x j}
  zero_mem':=fun j=>neg_zero.symm
  add_mem':=by
    intro x y hx hy j
    rw [Pi.add_apply,Pi.add_apply,hx j,hy j,neg_add]
  neg_mem':=by
    intro x hx j
    rw [Pi.neg_apply,Pi.neg_apply,hx j]

lemma flip (x:Strip d V) (j:Circle d) : x.val (j+2^d)= -x.val j:=x.property j

def probe (i:Circle d) (v:V) : Strip d V:=
  ⟨fun j=>(if j=i then v else 0)-(if j+2^d=i then v else 0),by
    intro j
    change ((if j+2^d=i then v else 0)-(if j+2^d+2^d=i then v else 0))= _
    rw [add_assoc,twice,add_zero,neg_sub]⟩

lemma probe_here (i:Circle d) (v:V) : (probe i v).val i=v:=by
  have h:i+2^d≠i:=fun e=>different d (add_left_cancel (e.trans (add_zero i).symm))
  simp [probe,h]

lemma probe_off {i j:Circle d} (v:V) (hne:line d j≠line d i) : (probe i v).val j=0:=by
  have h:j≠i:=fun e=>hne (congrArg (line d) e)
  have k:j+2^d≠i:=by
    intro e
    have hh:line d ((2:Circle d)^d)=0:=(QuotientAddGroup.eq_zero_iff _).mpr (Or.inr rfl)
    apply hne
    rw [←e,map_add,hh,add_zero]
  simp [probe,h,k]

local instance (d:ℕ) : Fintype (Arc d):=Fintype.ofFinite _

variable {U:Type} [AddCommGroup U]
variable (P:V→+U→+W)

def arcPair (d:ℕ) : Strip d V→+(Strip d U→+W) :=
  AddMonoidHom.mk' (fun x:Strip d V=>AddMonoidHom.mk'
    (fun y:Strip d U=>∑i:Arc d,P (x.val (rep i)) (y.val (rep i)))
    (fun y z=>by
      change (∑i:Arc d,P (x.val (rep i)) (y.val (rep i)+z.val (rep i)))=_
      simp only [map_add,sum_add_distrib]))
    (fun x y=>AddMonoidHom.ext (fun z=>by
      change (∑i:Arc d,P (x.val (rep i)+y.val (rep i)) (z.val (rep i)))=_
      simp only [map_add,AddMonoidHom.add_apply,sum_add_distrib]
      rfl))

lemma arcPair_apply (x:Strip d V) (y:Strip d U) :
    arcPair P d x y=∑i:Arc d,P (x.val (rep i)) (y.val (rep i)):=rfl

theorem arc_injective (hp:Function.Injective P) (d:ℕ) :
    Function.Injective (arcPair P d):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz (i:Arc d) : x.val (rep i)=0:=by
    apply hp
    rw [map_zero]
    apply AddMonoidHom.ext
    intro v
    have ha:arcPair P d x (probe (rep i) v)=0:=DFunLike.congr_fun hx _
    rw [arcPair_apply,sum_eq_single i] at ha
    · rw [probe_here] at ha
      exact ha
    · intro j _ h
      rw [probe_off _ (by rwa [line_rep,line_rep]),map_zero]
    · exact fun h=>False.elim (h (mem_univ _))
  apply Subtype.ext
  funext j
  have h:=hz (line d j)
  change x.val j=0
  rcases antipodal (line_rep (line d j)) with z|z
  · rwa [z] at h
  rwa [z,flip,neg_eq_zero] at h

theorem arc_shift (x:Strip d V) (y:Strip d U) (a:Circle d) :
    (∑i:Arc d,P (x.val (rep i+a)) (y.val (rep i+a)))=arcPair P d x y:=by
  rw [arcPair_apply]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (line d a))
    (fun i=>P (x.val (rep i)) (y.val (rep i))))
  refine sum_congr rfl fun i _=>?_
  change P (x.val (rep i+a)) (y.val (rep i+a))=
    P (x.val (rep (i+line d a))) (y.val (rep (i+line d a)))
  have hh:line d (rep i+a)=line d (rep (i+line d a)):=by rw [map_add,line_rep,line_rep]
  rcases antipodal hh with h|h
  · rw [h]
  rw [h,flip,flip,map_neg P,AddMonoidHom.neg_apply,map_neg,neg_neg]

theorem arc_right (hp:∀u:U,(∀v:V,P v u=0)→u=0)
    (y:Strip d U) (hy:∀x,arcPair P d x y=0) : y=0:=by
  have hz (i:Arc d) : y.val (rep i)=0:=by
    apply hp
    intro v
    have ha:=hy (probe (rep i) v)
    rw [arcPair_apply,sum_eq_single i] at ha
    · rwa [probe_here] at ha
    · intro j _ h
      rw [probe_off _ (by rwa [line_rep,line_rep]),map_zero]
      rfl
    · exact fun h=>False.elim (h (mem_univ _))
  apply Subtype.ext
  funext j
  have h:=hz (line d j)
  change y.val j=0
  rcases antipodal (line_rep (line d j)) with z|z
  · rwa [z] at h
  rwa [z,flip,neg_eq_zero] at h

theorem arc_map (x:Strip d V) (y:Strip d U) (a:Circle d)
    (x':Strip d V) (y':Strip d U) (φ:W→+W)
    (hp:∀j,P (x'.val j) (y'.val j)=φ (P (x.val (j+a)) (y.val (j+a)))) :
    arcPair P d x' y'=φ (arcPair P d x y):=by
  rw [arcPair_apply,←arc_shift P x y a,map_sum]
  exact sum_congr rfl fun i _=>hp _

end DotsWeil.Clock.Ribbon
#print axioms DotsWeil.Clock.Ribbon.antipodal
#print axioms DotsWeil.Clock.Ribbon.arc_injective
#print axioms DotsWeil.Clock.Ribbon.arc_shift
#print axioms DotsWeil.Clock.Ribbon.arc_right
#print axioms DotsWeil.Clock.Ribbon.arc_map
end

/- Red 168 / DotsWeilWheel: static source joined before first elaboration. -/
/-! Abstract U module with the signed T register.  The antipodal
involution forces all invariant vectors down to level two on the
same group, without choosing an eigenbasis or using a determinant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock.Ribbon
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT DotsCT.Bank DotsCT.OddBound
open Finset Filter Descent
open scoped Classical Topology
variable {G V W:Type} [Group G] [AddCommGroup V] [AddCommGroup W]
variable {d n e:ℕ}

variable (b:G→Circle d) (hb:∀g h,b (g*h)=b g+b h)
variable (ρ:G→*Multiplicative (AddAut V))

private lemma b_one : (∀g h,b (g*h)=b g+b h) → b 1=0:=by
  intro h
  have h':=h 1 1
  rw [one_mul] at h'
  exact add_left_cancel ((add_zero _).trans h').symm

include hb in
lemma b_pow (g:G) (i:ℕ) : b (g^i)=i • b g:=by
  induction i with
  | zero=>rw [pow_zero,b_one b hb,zero_smul]
  | succ i ih=>rw [pow_succ,hb,ih,add_smul,one_smul]

def roll (a:Circle d) (r:AddAut V) : Strip d V→+Strip d V:=
  AddMonoidHom.mk' (fun x:Strip d V=>⟨fun j=>r (x.val (j+a)),by
    intro j
    change r (x.val (j+2^d+a))= -r (x.val (j+a))
    rw [add_right_comm,flip,map_neg]⟩)
    (fun x y=>Subtype.ext (funext fun j=>map_add r (x.val (j+a)) (y.val (j+a))))

def wheel (hb:∀g h,b (g*h)=b g+b h) (ρ:G→*Multiplicative (AddAut V)) : G→*Multiplicative (AddAut (Strip d V)) where
  toFun g:=Multiplicative.ofAdd ({
    toFun:=roll (b g) (ρ g).toAdd
    invFun:=roll (b g⁻¹) (ρ g⁻¹).toAdd
    left_inv:=by
      intro x
      apply Subtype.ext
      funext j
      change (ρ g⁻¹).toAdd ((ρ g).toAdd (x.val (j+b g⁻¹+b g)))=x.val j
      rw [add_assoc,←hb,inv_mul_cancel,b_one b hb,add_zero,map_inv]
      exact (ρ g).toAdd.symm_apply_apply _
    right_inv:=by
      intro x
      apply Subtype.ext
      funext j
      change (ρ g).toAdd ((ρ g⁻¹).toAdd (x.val (j+b g+b g⁻¹)))=x.val j
      rw [add_assoc,←hb,mul_inv_cancel,b_one b hb,add_zero,map_inv]
      exact (ρ g).toAdd.apply_symm_apply _
    map_add':=map_add (roll (b g) (ρ g).toAdd) } : AddAut (Strip d V))
  map_one':=by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    funext j
    change (ρ 1).toAdd (x.val (j+b 1))=x.val j
    rw [b_one b hb,add_zero,map_one]
    rfl
  map_mul' g h:=by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    funext j
    change (ρ (g*h)).toAdd (x.val (j+b (g*h)))=(ρ g).toAdd ((ρ h).toAdd (x.val (j+b g+b h)))
    rw [hb,add_assoc,map_mul]
    rfl

lemma wheel_apply (g:G) (x:Strip d V) (j:Circle d) :
    ((wheel b hb ρ g).toAdd x).val j=(ρ g).toAdd (x.val (j+b g)):=rfl

lemma wheel_loc [TopologicalSpace G] (h:Loc b) (hr:Loc ρ) : Loc (wheel b hb ρ):=by
  intro g
  filter_upwards [h g,hr g] with f hf he
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  funext j
  rw [wheel_apply,wheel_apply,hf,he]

lemma wheel_index [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (h:Loc b) (hr:Loc ρ) (hi:∃a:ℕ,ρ.ker.index=2^a) :
    ∃c:ℕ,(wheel b hb ρ).ker.index=2^c:=by
  let U:=(wheel b hb ρ).ker
  have ho:IsOpen (U:Set G):=by
    apply U.isOpen_of_mem_nhds (g:=1)
    filter_upwards [wheel_loc b hb ρ h hr 1] with f he
    exact he.trans (map_one _)
  letI : Finite (G ⧸ U):=U.quotient_finite_of_isOpen ho
  change ∃c:ℕ,U.index=2^c
  obtain ⟨a,ha⟩:=hi
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  refine QuotientGroup.induction_on y (fun g=>⟨a+(d+1),?_⟩)
  rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff,pow_add (2:ℕ) a (d+1),pow_mul]
  have hg:ρ (g^(2^a:ℕ))=1:=by
    rw [←ha]
    exact ρ.ker.pow_index_mem g
  change wheel b hb ρ ((g^(2^a:ℕ))^(2^(d+1):ℕ))=1
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  funext j
  rw [wheel_apply,b_pow b hb,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero,
    map_pow,hg,one_pow]
  rfl

theorem odd_order {r:AddAut V} (hr:∀x:V,(2:ℕ) • x=0→ r x=x)
    {x:V} (hx:(2:ℕ)^e • x=0) (hs:r (r x)= -x) : (2:ℕ) • x=0:=by
  induction e generalizing x with
  | zero=>rw [pow_zero,one_smul] at hx;rw [hx,smul_zero]
  | succ e ih=>
    rw [pow_succ,mul_smul] at hx
    have hh:=ih hx (by rw [map_nsmul,map_nsmul,hs,smul_neg])
    have h₀:(2:ℕ) • (r x-x)=0:=by rw [smul_sub,←map_nsmul,hr _ hh,sub_self]
    have h₁:=hr _ h₀
    rw [map_sub,hs] at h₁
    rw [two_smul] at h₀ ⊢
    have ee : -x=x :=by
      calc
        -x= (-x-r x-(r x-x))+((r x-x)+(r x-x))+x:=by abel
        _=x:=by rw [h₁,sub_self,h₀,zero_add,zero_add]
    exact (neg_eq_iff_add_eq_zero.mp ee)

theorem fixed_two (he:∀x:V,(2:ℕ)^e • x=0) {g:G}
    (hp:b (g*g)=2^d) (hr:∀x:V,(2:ℕ) • x=0→ (ρ g).toAdd x=x)
    (x:Strip d V) (hx:∀f:G,(wheel b hb ρ f).toAdd x=x) : (2:ℕ) • x=0:=by
  apply Subtype.ext
  funext j
  apply odd_order hr (he (x.val j))
  have h:=congrFun (congrArg Subtype.val (hx (g*g))) j
  rw [wheel_apply,hp,flip,map_neg,map_mul] at h
  exact neg_eq_iff_eq_neg.mp h

variable {U:Type} [AddCommGroup U]
theorem wheel_pair (σ:G→*Multiplicative (AddAut U)) (P:V→+U→+W) (g:G) (φ:W→+W)
    (he:∀x y,P ((ρ g).toAdd x) ((σ g).toAdd y)=φ (P x y)) (x:Strip d V) (y:Strip d U) :
    arcPair P d ((wheel b hb ρ g).toAdd x) ((wheel b hb σ g).toAdd y)=φ (arcPair P d x y):=
  arc_map P x y (b g) _ _ φ (fun j=>he _ _)

end DotsWeil.Clock.Ribbon
#print axioms DotsWeil.Clock.Ribbon.wheel_apply
#print axioms DotsWeil.Clock.Ribbon.wheel_loc
#print axioms DotsWeil.Clock.Ribbon.wheel_index
#print axioms DotsWeil.Clock.Ribbon.fixed_two
#print axioms DotsWeil.Clock.Ribbon.wheel_pair
end
