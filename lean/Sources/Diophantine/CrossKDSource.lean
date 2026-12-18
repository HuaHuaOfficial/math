import ReceiverDuoSource
import DotsCrossKDTangent
import DotsCrossKDPermute

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsLift.CrossPrime.Triad.Duo
open AstraSelmer (Γ Ω ι emb_zero)
open DotsCurve.Tower (Loc)
open Filter
open scoped Classical Topology
open DotsCurve (layer)
open DotsWeil (push times_nat)
open DotsCT.Bank OddBound Finset
open DotsCurve.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open DotsCurve.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped DotsCT.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {α β:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype J] {a:I→V} {s t:G→I}

namespace Dial
variable (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)

def atom (y:V) (z:Vect α β e) : Tangent V α β e := AddMonoidHom.mk'
  (fun x:V=>M.coeff (x*y) • z) (by intro u v;rw [add_mul,map_add,add_smul])

lemma atom_at (y:V) (z:Vect α β e) (x:V) :
    (Dial.atom M) y z x=M.coeff (x*y) • z:=rfl

theorem row (f:Tangent V α β e) (x:V) :
    (∑j,M.coeff (x*M.c j) • f (M.b j))=f x:=by
  conv_rhs => rw [←M.b.sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [scalar_appr,M.coefficient]

theorem expand (f:Tangent V α β e) :
    (∑j,(Dial.atom M) (M.b j) (f (M.c j)))=f:=by
  apply AddMonoidHom.ext
  intro x
  rw [apply_sum_hom]
  exact (Dial.row M.flip) f x

lemma transfer (c:O) (x y:Vect α β e) :
    weil hα hm hl e (c • x) y=weil hα hm hl e x (c • y):=by
  rw [act_cap,act_cap,map_nsmul,AddMonoidHom.nsmul_apply,map_nsmul]

def chord (e:ℕ) : Tangent V α β e→+Tangent V α β e→+OmegaAdd:=
  AddMonoidHom.mk' (fun f:Tangent V α β e=>AddMonoidHom.mk'
    (fun g:Tangent V α β e=>∑j,weil hα hm hl e (f (M.b j)) (g (M.c j)))
    (by intro x y;simp only [AddMonoidHom.add_apply,map_add,sum_add_distrib]))
    (by
      intro x y
      apply AddMonoidHom.ext;intro z
      change (∑j,weil hα hm hl e ((x+y) (M.b j)) (z (M.c j)))=
        (∑j,weil hα hm hl e (x (M.b j)) (z (M.c j)))+
        (∑j,weil hα hm hl e (y (M.b j)) (z (M.c j)))
      simp only [AddMonoidHom.add_apply,map_add,sum_add_distrib])

lemma chord_value (f g:Tangent V α β e) :
    (Dial.chord M) hα hm hl e f g=∑j,weil hα hm hl e (f (M.b j)) (g (M.c j)):=rfl

theorem right_atom (f:Tangent V α β e) (y:V) (z:Vect α β e) :
    (Dial.chord M) hα hm hl e f ((Dial.atom M) y z)=weil hα hm hl e (f y) z:=by
  rw [(Dial.chord_value M)]
  simp only [atom_at,mul_comm _ y,←transfer hα hm hl]
  conv_rhs => rw [←(Dial.row M) f y,map_sum,apply_sum_hom]
  try rfl

theorem left_atom (f:Tangent V α β e) (y:V) (z:Vect α β e) :
    (Dial.chord M) hα hm hl e ((Dial.atom M) y z) f=weil hα hm hl e z (f y):=by
  rw [(Dial.chord_value M)]
  simp only [atom_at,mul_comm _ y,transfer hα hm hl]
  conv_rhs => rw [←(Dial.row M.flip) f y,map_sum]
  rfl

theorem separate_left (f:Tangent V α β e) (h:∀g,(Dial.chord M) hα hm hl e f g=0):f=0:=by
  apply AddMonoidHom.ext;intro y
  change f y=0
  apply weil_injective hα hm hl e
  rw [map_zero]
  apply AddMonoidHom.ext;intro z
  exact ((Dial.right_atom M) hα hm hl f y z).symm.trans (h _)

theorem separate_right (f:Tangent V α β e) (h:∀g,(Dial.chord M) hα hm hl e g f=0):f=0:=by
  apply AddMonoidHom.ext;intro y
  change f y=0
  apply weil_injective hα hm hl e
  rw [map_zero]
  apply AddMonoidHom.ext;intro z
  have h':=congrArg Additive.toMul (((Dial.left_atom M) hα hm hl f y z).symm.trans (h _))
  apply Additive.toMul.injective
  change pairing hα hm hl e (f y).val z.val=1
  rw [pairing_flip,show pairing hα hm hl e z.val (f y).val=1 from h',inv_one]

def pre (c:V) : Tangent V α β e→+Tangent V α β e :=
  AddMonoidHom.mk' (fun f:Tangent V α β e=>f.comp (AddMonoidHom.mulLeft c))
    (fun _ _=>AddMonoidHom.ext fun _=>rfl)

lemma pre_atom (c y:V) (z:Vect α β e) : pre c ((Dial.atom M) y z)=(Dial.atom M) (c*y) z:=by
  apply AddMonoidHom.ext;intro x
  change (Dial.atom M) y z (c*x)=_
  rw [atom_at,atom_at,mul_comm c x,mul_assoc]

theorem balance (f g:Tangent V α β e) (c:V) :
    (Dial.chord M) hα hm hl e (pre c f) g=(Dial.chord M) hα hm hl e f (pre c g):=by
  rw [←(Dial.expand M) g,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [(Dial.pre_atom M),(Dial.right_atom M),(Dial.right_atom M)]
  rfl

lemma chord_shift (ha:Wave e a) (h:∀g,s g+t g=0) (f g:Tangent V α β e) (γ:G) :
    (Dial.chord M) hα hm hl e (spin a s α β e γ f) (spin a t α β e γ g)=
      push γ ((Dial.chord M) hα hm hl e f g):=by
  have hp:pre (a (s γ)) (pre (a (t γ)) g)=g:=by
    apply AddMonoidHom.ext;intro x
    change g (a (t γ)*(a (s γ)*x))=g x
    apply residue
    rw [mul_left_comm,←mul_assoc]
    have hh:=ha.shift (s γ) (t γ)
    rw [h,ha.origin] at hh
    have hk : (2:V)^e ∣ x-a (s γ)*a (t γ)*x:=by
      simpa only [sub_mul,one_mul] using dvd_mul_of_dvd_left hh x
    simpa only [neg_sub] using (dvd_neg.mpr hk)
  have h':(Dial.chord M) hα hm hl e (pre (a (s γ)) f) (pre (a (t γ)) g)=(Dial.chord M) hα hm hl e f g:=by
    rw [(Dial.balance M),hp]
  rw [←h',(Dial.chord_value M),(Dial.chord_value M),map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  exact congrArg Additive.ofMul (equivariant hα hm hl γ e _ _).symm

def pair (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0) :
    Pair (rotor hα hm hl ha hs) (rotor hα hm hl ha ht) where
  eval:=(Dial.chord M) hα hm hl e
  commute:=fun γ f g=>(Dial.chord_shift M) hα hm hl ha ho f g γ
  left:=(Dial.separate_left M) hα hm hl
  right:=(Dial.separate_right M) hα hm hl

#print axioms expand
#print axioms left_atom
#print axioms right_atom
#print axioms balance
#print axioms pair
end Dial
def shifted (α β:k) (s:G→I) (D:I→Geom α β) (g:G) (i:I) :=
  G5.CTSk.act (stable α β) g (D (i-s g))-D i

def Board (α β:k) (s:G→I) (e:ℕ) : AddSubgroup (I→Geom α β) where
  carrier:={D|∀g i,(2:ℕ)^e • shifted α β s D g i=0}
  zero_mem':=by
    intro g i
    change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) g 0-0)=0
    rw [map_zero,sub_zero,nsmul_zero]
  add_mem':=by
    intro D E hD hE g i
    have h:shifted α β s (D+E) g i=shifted α β s D g i+shifted α β s E g i:=by
      change G5.CTSk.actHom (stable α β) g (D (i-s g)+E (i-s g))-(D i+E i)=_
      rw [map_add,add_sub_add_comm];rfl
    rw [h,nsmul_add,hD,hE,zero_add]
  neg_mem':=by
    intro D hD g i
    have h:shifted α β s (-D) g i= -shifted α β s D g i:=by
      change G5.CTSk.actHom (stable α β) g (-D (i-s g))- -D i= -(G5.CTSk.actHom (stable α β) g (D (i-s g))-D i)
      rw [map_neg,neg_sub_neg,neg_sub]
    rw [h,←zero_sub,nsmul_sub,nsmul_zero,hD,sub_zero]

lemma into_board (D:I→Geom α β) (P:I→Geom α β) (hD:∀i,(2:ℕ)^e • D i=P i)
    (hp:∀g i,G5.CTSk.act (stable α β) g (P i)=P (i+s g)) : D∈Board α β s e:=by
  intro g i
  change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) g (D (i-s g))-D i)=0
  rw [nsmul_sub,←map_nsmul,hD,hD]
  exact sub_eq_zero.mpr ((hp g _).trans (congrArg P (sub_add_cancel i (s g))))

def flux (D:Board α β s e) (g:G) (i:I) : Vect α β e:=
  ⟨shifted α β s D.val g i,D.property g i⟩

lemma flux_add (D:Board α β s e) (hs:Hand s) (g u:G) (i:I) :
    flux D (g*u) i=flux D g i+vectors α β e g (flux D u (i-s g)):=by
  apply Subtype.ext
  change G5.CTSk.act (stable α β) (g*u) (D.val (i-s (g*u)))-D.val i=
    G5.CTSk.act (stable α β) g (D.val (i-s g))-D.val i+
    G5.CTSk.actHom (stable α β) g (G5.CTSk.act (stable α β) u (D.val (i-s g-s u))-D.val (i-s g))
  rw [hs.add,←sub_sub,G5.CTSk.act_mul,map_sub]
  change G5.CTSk.actHom (stable α β) g (G5.CTSk.act (stable α β) u (D.val (i-s g-s u)))-D.val i=
    G5.CTSk.actHom (stable α β) g (D.val (i-s g))-D.val i+_
  abel

lemma flux_near (D:Board α β s e) (hs:Hand s) (i:I) : Loc (fun g=>flux D g i):=by
  intro g
  filter_upwards [hs.near g,loc_move (D.val (i-s g)) g] with f hf he
  apply Subtype.ext
  change shifted α β s D.val f i=shifted α β s D.val g i
  rw [shifted,shifted,hf,he]

lemma flux_linear (D E:Board α β s e) (g:G) (i:I) :
    flux (D+E) g i=flux D g i+flux E g i:=by
  apply Subtype.ext
  change G5.CTSk.actHom (stable α β) g (D.val (i-s g)+E.val (i-s g))-(D.val i+E.val i)=_
  rw [map_add,add_sub_add_comm];rfl

namespace Dial
variable (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)

lemma atom_linear (y:V) (x z:Vect α β e) :
    (Dial.atom M) y (x+z)=(Dial.atom M) y x+(Dial.atom M) y z:=by
  apply AddMonoidHom.ext;intro v
  rw [AddMonoidHom.add_apply,atom_at,atom_at,atom_at,smul_add]

lemma atom_equiv (ha:Wave e a) (c:V) (i:I) (z:Vect α β e) (g:G) :
    spin a s α β e g ((Dial.atom M) (c*a i) z)=(Dial.atom M) (c*a (i+s g)) (vectors α β e g z):=by
  apply AddMonoidHom.ext;intro v
  rw [spin_at,atom_at,atom_at,act_cap,map_nsmul,←act_cap]
  have h:(2:V)^e ∣ (a (s g)*v)*(c*a i)-v*(c*a (i+s g)):=by
    have hh:=dvd_mul_of_dvd_right (dvd_neg.mpr (ha.shift i (s g))) (v*c)
    convert hh using 1
    ring
  let τ:V→+Vect α β e:=AddMonoidHom.mk'
    (fun u=>M.coeff u • vectors α β e g z) (fun _ _=>by rw [map_add,add_smul])
  exact residue τ h

variable [Fintype I]

def source (a:I→V) (c:V) (D:Board α β s e) (g:G) : Tangent V α β e:=
  ∑i,(Dial.atom M) (c*a i) (flux D g i)

lemma source_value (c:V) (D:Board α β s e) (g:G) (v:V) :
    ((Dial.source M) a c D g v).val=∑i,(PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val •
      shifted α β s D.val g i:=by
  rw [source,apply_sum_hom]
  change (layer (Geom α β) e).subtype _=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [atom_at,act_cap,map_nsmul]
  rfl

lemma source_added (a:I→V) (c:V) (D E:Board α β s e) :
    (Dial.source M) a c (D+E)=(Dial.source M) a c D+(Dial.source M) a c E:=by
  funext g
  simp only [source,flux_linear,(Dial.atom_linear M),Finset.sum_add_distrib,Pi.add_apply]

lemma source_scaled (a:I→V) (c u:V) (D:Board α β s e) :
    (Dial.source M) a (c+u) D=(Dial.source M) a c D+(Dial.source M) a u D:=by
  funext g;apply AddMonoidHom.ext;intro v
  simp only [source,apply_sum_hom,AddMonoidHom.add_apply,atom_at,Pi.add_apply,
    add_mul,mul_add,map_add,add_smul,sum_add_distrib]

theorem source_one (ha:Wave e a) (hs:Hand s) (c:V) (D:Board α β s e) :
    DotsCurve.Tower.Binary.Duo.One (rotor hα hm hl ha hs) ((Dial.source M) a c D):=by
  constructor
  · intro g
    filter_upwards [eventually_all.mpr fun i:I=>flux_near D hs i g] with u h
    exact Finset.sum_congr rfl fun i _=>congrArg ((Dial.atom M) (c*a i)) (h i)
  intro g f
  change (Dial.source M) a c D _=_+spin a s α β e g _
  simp only [source,flux_add _ hs,atom_linear,Finset.sum_add_distrib,map_sum,
    (Dial.atom_equiv M) ha]
  congr 1
  rw [←Equiv.sum_comp (Equiv.addRight (s g))
    (fun i=>(Dial.atom M) (c*a i) (vectors α β e g (flux D f (i-s g))))]
  exact Finset.sum_congr rfl fun i _=>by simp

lemma spin_source (ha:Wave e a) (d:V) (D:Board α β t e) (g h:G) :
    spin a t α β e g ((Dial.source M) a d D h)=
      ∑j,(Dial.atom M) (d*a j) (vectors α β e g (flux D h (j-t g))):=by
  simp only [source,map_sum,(Dial.atom_equiv M) ha]
  rw [←Equiv.sum_comp (Equiv.addRight (t g))
    (fun i=>(Dial.atom M) (d*a i) (vectors α β e g (flux D h (i-t g))))]
  exact Finset.sum_congr rfl fun i _=>by simp

lemma extract_atom (ha:Wave e a) (c d:V) (i j:I) (z:Vect α β e) :
    (Dial.atom M) (d*a j) z (c*a i)=M.tariff a e c d (i,j) • z:=by
  have h:(2:V)^e∣(c*a i)*(d*a j)-a (i+j)*(c*d):=by
    convert dvd_mul_of_dvd_left (dvd_neg.mpr (ha.shift i j)) (c*d) using 1
    ring
  let E:V→+Vect α β e:=AddMonoidHom.mk' (fun v=>M.coeff v • z)
    (fun _ _=>by rw [map_add,add_smul])
  exact (residue E h).trans (act_cap z _)

lemma field_pair (ha:Wave e a) (c d:V) (i j:I) (x y:Vect α β e) (g:G) :
    ((Dial.chord M) hα hm hl e ((Dial.atom M) (c*a i) x)
      ((Dial.atom M) (d*a j) (vectors α β e g y))).toMul=
    pairing hα hm hl e x.val (G5.CTSk.act (stable α β) g y.val)^(M.tariff a e c d (i,j)):=by
  rw [(Dial.left_atom M),(Dial.extract_atom M) ha,map_nsmul,times_nat]
  rfl

theorem source_eval (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (D:Board α β s e) (E:Board α β t e) (g h:G) :
    (((Dial.pair M) hα hm hl ha hs ht ho).cup ((Dial.source M) a c D) ((Dial.source M) a d E) g h).toMul=
    ∏p:I×I,pairing hα hm hl e (shifted α β s D.val g p.1)
      (G5.CTSk.act (stable α β) g (shifted α β t E.val h (p.2-t g)))^(M.tariff a e c d p):=by
  change ((Dial.chord M) hα hm hl e ((Dial.source M) a c D g)
    (spin a t α β e g ((Dial.source M) a d E h))).toMul=_
  rw [(Dial.spin_source M) ha,source,map_sum ((Dial.chord M) hα hm hl e),apply_sum_hom,toMul_sum,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun j _=>(Dial.field_pair M) hα hm hl ha c d i j _ _ g

theorem source_neutral (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (D:Board α β s e) (E:Board α β t e) :
    neutral e (((Dial.pair M) hα hm hl ha hs ht ho).cup ((Dial.source M) a c D) ((Dial.source M) a d E)):=by
  rw [neutral_iff]
  simp_rw [(Dial.source_eval M) hα hm hl ha hs ht ho]
  have hL:Loc (stepper s t):=by
    intro g
    filter_upwards [hs.near g,ht.near g] with u hu hv
    rw [stepper,stepper,hu,hv]
  have hstep (g h:G) (p:I×I):stepper s t (g*h) p=stepper s t h (stepper s t g p):=by
    change p+ -(s (g*h),t (g*h))=p+ -(s g,t g)+ -(s h,t h)
    rw [hs.add,ht.add,show (s g+s h,t g+t h)=(s g,t g)+(s h,t h) from rfl,neg_add,add_assoc]
  have hw (g:G) (p:I×I):M.tariff a e c d (stepper s t g p)≡M.tariff a e c d p [MOD (2:ℕ)^e]:=by
    have he:(stepper s t g p).1+(stepper s t g p).2=p.1+p.2:=by
      change p.1+ -s g+(p.2+ -t g)=p.1+p.2
      rw [add_add_add_comm,←neg_add,ho,neg_zero,add_zero]
    rw [tariff,tariff,he]
  have key (g:G) (p:I×I):stepper s t g p=(p.1-s g,p.2-t g):=by
    simp only [sub_eq_add_neg]
    rfl
  have h:=permuted_cup hα hm hl (stepper s t) hL hstep e
    (M.tariff a e c d) hw (fun p=>D.val p.1) (fun p=>E.val p.2)
    (fun g p=>by rw [key];exact D.property g p.1) (fun g p=>by rw [key];exact E.property g p.2)
  simp only [key] at h
  exact h

#print axioms source_eval
#print axioms source_neutral
#print axioms into_board
#print axioms source_value
#print axioms source_added
#print axioms source_scaled
#print axioms source_one
end Dial

end DotsLift.CrossPrime.Triad.Duo
end
