import ReciprocalSums.WeilPairing.Low
import ReciprocalSums.Descent.QuadraticPairs.Tangent

/-! Fourier contraction in the finite free ring. The horizontal and vertical
clocks cancel as ring elements before passing to the elliptic coordinates.
This does not require a splitting of the polynomial of the test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {m:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype J] {a:I→V} {s t:G→I}

structure Dial (J V:Type) [CommRing V] [Algebra O V] where
  coeff:V→ₗ[O]O
  b:Module.Basis J O V
  c:Module.Basis J O V
  dual:∀i j,coeff (b i*c j)=if i=j then 1 else 0

namespace Dial
variable (M:Dial J V) (hm:m≠0) (hl:m≠1)

def flip : Dial J V where
  coeff:=M.coeff
  b:=M.c
  c:=M.b
  dual i j:=by
    rw [mul_comm,M.dual]
    by_cases h:i=j
    · simp [h]
    simp [h,Ne.symm h]

def atom (y:V) (z:Vect m e) : Tangent V m e := AddMonoidHom.mk'
  (fun x:V=>M.coeff (x*y) • z) (by intro u v;rw [add_mul,map_add,add_smul])

lemma atom_at (y:V) (z:Vect m e) (x:V) :
    M.atom y z x=M.coeff (x*y) • z:=rfl

lemma coefficient (v:V) (j:J) : M.coeff (v*M.c j)=M.b.repr v j:=by
  have h:=congrArg (fun x=>M.coeff (x*M.c j)) (M.b.sum_repr v)
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,M.dual,smul_eq_mul,
    mul_ite,mul_one,mul_zero] at h
  simpa using h.symm

theorem row (f:Tangent V m e) (x:V) :
    (∑j,M.coeff (x*M.c j) • f (M.b j))=f x:=by
  conv_rhs => rw [←M.b.sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [scalar_appr,M.coefficient]

lemma apply_sum_hom {A B T:Type} [AddCommGroup A] [AddCommGroup B] [Fintype T]
    (f:T→A→+B) (x:A) : (∑i,f i) x=∑i,f i x:=by
  let u:(A→+B)→+B:=AddMonoidHom.mk' (fun g:A→+B=>g x) (fun _ _=>rfl)
  exact map_sum u f Finset.univ

theorem expand (f:Tangent V m e) :
    (∑j,M.atom (M.b j) (f (M.c j)))=f:=by
  apply AddMonoidHom.ext
  intro x
  rw [apply_sum_hom]
  exact M.flip.row f x

lemma transfer (c:O) (x y:Vect m e) :
    weil hm hl e (c • x) y=weil hm hl e x (c • y):=by
  rw [act_cap,act_cap,map_nsmul,AddMonoidHom.nsmul_apply,map_nsmul]

def chord (e:ℕ) : Tangent V m e→+Tangent V m e→+OmegaAdd:=
  AddMonoidHom.mk' (fun f:Tangent V m e=>AddMonoidHom.mk'
    (fun g:Tangent V m e=>∑j,weil hm hl e (f (M.b j)) (g (M.c j)))
    (by intro x y;simp only [AddMonoidHom.add_apply,map_add,sum_add_distrib]))
    (by
      intro x y
      apply AddMonoidHom.ext;intro z
      change (∑j,weil hm hl e ((x+y) (M.b j)) (z (M.c j)))=
        (∑j,weil hm hl e (x (M.b j)) (z (M.c j)))+
        (∑j,weil hm hl e (y (M.b j)) (z (M.c j)))
      simp only [AddMonoidHom.add_apply,map_add,sum_add_distrib])

lemma chord_value (f g:Tangent V m e) :
    M.chord hm hl e f g=∑j,weil hm hl e (f (M.b j)) (g (M.c j)):=rfl

theorem right_atom (f:Tangent V m e) (y:V) (z:Vect m e) :
    M.chord hm hl e f (M.atom y z)=weil hm hl e (f y) z:=by
  rw [M.chord_value]
  simp only [atom_at,mul_comm _ y,←transfer hm hl]
  conv_rhs => rw [←M.row f y,map_sum,apply_sum_hom]
  try rfl

theorem left_atom (f:Tangent V m e) (y:V) (z:Vect m e) :
    M.chord hm hl e (M.atom y z) f=weil hm hl e z (f y):=by
  rw [M.chord_value]
  simp only [atom_at,mul_comm _ y,transfer hm hl]
  conv_rhs => rw [←M.flip.row f y,map_sum]
  rfl

theorem separate_left (f:Tangent V m e) (h:∀g,M.chord hm hl e f g=0):f=0:=by
  apply AddMonoidHom.ext;intro y
  change f y=0
  apply weil_injective hm hl e
  rw [map_zero]
  apply AddMonoidHom.ext;intro z
  exact (M.right_atom hm hl f y z).symm.trans (h _)

theorem separate_right (f:Tangent V m e) (h:∀g,M.chord hm hl e g f=0):f=0:=by
  apply AddMonoidHom.ext;intro y
  change f y=0
  apply weil_injective hm hl e
  rw [map_zero]
  apply AddMonoidHom.ext;intro z
  have h':=congrArg Additive.toMul ((M.left_atom hm hl f y z).symm.trans (h _))
  apply Additive.toMul.injective
  change pairing hm hl e (f y).val z.val=1
  rw [pairing_flip,show pairing hm hl e z.val (f y).val=1 from h',inv_one]

def pre (c:V) : Tangent V m e→+Tangent V m e :=
  AddMonoidHom.mk' (fun f:Tangent V m e=>f.comp (AddMonoidHom.mulLeft c))
    (fun _ _=>AddMonoidHom.ext fun _=>rfl)

lemma pre_atom (c y:V) (z:Vect m e) : pre c (M.atom y z)=M.atom (c*y) z:=by
  apply AddMonoidHom.ext;intro x
  change M.atom y z (c*x)=_
  rw [atom_at,atom_at,mul_comm c x,mul_assoc]

theorem balance (f g:Tangent V m e) (c:V) :
    M.chord hm hl e (pre c f) g=M.chord hm hl e f (pre c g):=by
  rw [←M.expand g,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [M.pre_atom,M.right_atom,M.right_atom]
  rfl

lemma chord_shift (ha:Wave e a) (h:∀g,s g+t g=0) (f g:Tangent V m e) (γ:G) :
    M.chord hm hl e (spin a s m e γ f) (spin a t m e γ g)=
      push γ (M.chord hm hl e f g):=by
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
  have h':M.chord hm hl e (pre (a (s γ)) f) (pre (a (t γ)) g)=M.chord hm hl e f g:=by
    rw [M.balance,hp]
  rw [←h',M.chord_value,M.chord_value,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  exact congrArg Additive.ofMul (equivariant hm hl γ e _ _).symm

def pair (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0) :
    Pair (rotor hm hl ha hs) (rotor hm hl ha ht) where
  eval:=M.chord hm hl e
  commute:=fun γ f g=>M.chord_shift hm hl ha ho f g γ
  left:=M.separate_left hm hl
  right:=M.separate_right hm hl

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end


/-! Primitive, unramified or combined clocks are all allowed here.
The point family is geometric, not an array of putative cohomology ranks.
The cocycle identity and the weighted orthogonality use the same
division points, in the original ground-field embedding. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {m:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype J] {a:I→V} {s t:G→I}

def shifted (m:k) (s:G→I) (D:I→Geom m) (g:G) (i:I) :=
  act m g (D (i-s g))-D i

def Board (m:k) (s:G→I) (e:ℕ) : AddSubgroup (I→Geom m) where
  carrier:={D|∀g i,(2:ℕ)^e • shifted m s D g i=0}
  zero_mem':=by
    intro g i
    change (2:ℕ)^e • (actHom m g 0-0)=0
    rw [map_zero,sub_zero,smul_zero]
  add_mem':=by
    intro D E hD hE g i
    have h:shifted m s (D+E) g i=shifted m s D g i+shifted m s E g i:=by
      change actHom m g (D (i-s g)+E (i-s g))-(D i+E i)=_
      rw [map_add,add_sub_add_comm];rfl
    rw [h,nsmul_add,hD,hE,zero_add]
  neg_mem':=by
    intro D hD g i
    have h:shifted m s (-D) g i= -shifted m s D g i:=by
      change actHom m g (-D (i-s g))- -D i= -(actHom m g (D (i-s g))-D i)
      rw [map_neg,neg_sub_neg,neg_sub]
    rw [h,smul_neg,hD,neg_zero]

lemma into_board (D:I→Geom m) (P:I→Geom m) (hD:∀i,(2:ℕ)^e • D i=P i)
    (hp:∀g i,act m g (P i)=P (i+s g)) : D∈Board m s e:=by
  intro g i
  change (2:ℕ)^e • (actHom m g (D (i-s g))-D i)=0
  rw [smul_sub,←map_nsmul,hD,hD]
  exact sub_eq_zero.mpr ((hp g _).trans (congrArg P (sub_add_cancel i (s g))))

def flux (D:Board m s e) (g:G) (i:I) : Vect m e:=
  ⟨shifted m s D.val g i,D.property g i⟩

lemma flux_add (D:Board m s e) (hs:Hand s) (g u:G) (i:I) :
    flux D (g*u) i=flux D g i+vectors m e g (flux D u (i-s g)):=by
  apply Subtype.ext
  change act m (g*u) (D.val (i-s (g*u)))-D.val i=
    act m g (D.val (i-s g))-D.val i+
    actHom m g (act m u (D.val (i-s g-s u))-D.val (i-s g))
  rw [hs.add,←sub_sub,act_mul,map_sub]
  change actHom m g (act m u (D.val (i-s g-s u)))-D.val i=
    actHom m g (D.val (i-s g))-D.val i+_
  abel

lemma flux_near (D:Board m s e) (hs:Hand s) (i:I) : Loc (fun g=>flux D g i):=by
  intro g
  filter_upwards [hs.near g,cocycle_locally_constant
    (ReciprocalSums.Selmer.boundary m (D.val (i-s g))) g] with f hf he
  change act m f (D.val (i-s g))-D.val (i-s g)=
    act m g (D.val (i-s g))-D.val (i-s g) at he
  apply Subtype.ext
  change shifted m s D.val f i=shifted m s D.val g i
  rw [shifted,shifted,hf,sub_left_inj.mp he]

lemma flux_linear (D E:Board m s e) (g:G) (i:I) :
    flux (D+E) g i=flux D g i+flux E g i:=by
  apply Subtype.ext
  change actHom m g (D.val (i-s g)+E.val (i-s g))-(D.val i+E.val i)=_
  rw [map_add,add_sub_add_comm];rfl

namespace Dial
variable (M:Dial J V) (hm:m≠0) (hl:m≠1)

lemma atom_linear (y:V) (x z:Vect m e) :
    M.atom y (x+z)=M.atom y x+M.atom y z:=by
  apply AddMonoidHom.ext;intro v
  rw [AddMonoidHom.add_apply,atom_at,atom_at,atom_at,smul_add]

lemma atom_equiv (ha:Wave e a) (c:V) (i:I) (z:Vect m e) (g:G) :
    spin a s m e g (M.atom (c*a i) z)=M.atom (c*a (i+s g)) (vectors m e g z):=by
  apply AddMonoidHom.ext;intro v
  rw [spin_at,atom_at,atom_at,act_cap,map_nsmul,←act_cap]
  have h:(2:V)^e ∣ (a (s g)*v)*(c*a i)-v*(c*a (i+s g)):=by
    have hh:=dvd_mul_of_dvd_right (dvd_neg.mpr (ha.shift i (s g))) (v*c)
    convert hh using 1
    ring
  let τ:V→+Vect m e:=AddMonoidHom.mk'
    (fun u=>M.coeff u • vectors m e g z) (fun _ _=>by rw [map_add,add_smul])
  exact residue τ h

variable [Fintype I]

def source (a:I→V) (c:V) (D:Board m s e) (g:G) : Tangent V m e:=
  ∑i,M.atom (c*a i) (flux D g i)

lemma source_value (c:V) (D:Board m s e) (g:G) (v:V) :
    (M.source a c D g v).val=∑i,(PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val •
      shifted m s D.val g i:=by
  rw [source,apply_sum_hom]
  change (layer (Geom m) e).subtype _=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [atom_at,act_cap,map_nsmul]
  rfl

lemma source_added (a:I→V) (c:V) (D E:Board m s e) :
    M.source a c (D+E)=M.source a c D+M.source a c E:=by
  funext g
  simp only [source,flux_linear,M.atom_linear,Finset.sum_add_distrib,Pi.add_apply]

lemma source_scaled (a:I→V) (c u:V) (D:Board m s e) :
    M.source a (c+u) D=M.source a c D+M.source a u D:=by
  funext g;apply AddMonoidHom.ext;intro v
  simp only [source,apply_sum_hom,AddMonoidHom.add_apply,atom_at,Pi.add_apply,
    add_mul,mul_add,map_add,add_smul,sum_add_distrib]

theorem source_one (ha:Wave e a) (hs:Hand s) (c:V) (D:Board m s e) :
    One (rotor hm hl ha hs) (M.source a c D):=by
  constructor
  · intro g
    filter_upwards [eventually_all.mpr fun i:I=>flux_near D hs i g] with u h
    exact Finset.sum_congr rfl fun i _=>congrArg (M.atom (c*a i)) (h i)
  intro g f
  change M.source a c D _=_+spin a s m e g _
  simp only [source,flux_add _ hs,atom_linear,Finset.sum_add_distrib,map_sum,
    M.atom_equiv ha]
  congr 1
  rw [←Equiv.sum_comp (Equiv.addRight (s g))
    (fun i=>M.atom (c*a i) (vectors m e g (flux D f (i-s g))))]
  exact Finset.sum_congr rfl fun i _=>by simp

lemma spin_source (ha:Wave e a) (d:V) (D:Board m t e) (g h:G) :
    spin a t m e g (M.source a d D h)=
      ∑j,M.atom (d*a j) (vectors m e g (flux D h (j-t g))):=by
  simp only [source,map_sum,M.atom_equiv ha]
  rw [←Equiv.sum_comp (Equiv.addRight (t g))
    (fun i=>M.atom (d*a i) (vectors m e g (flux D h (i-t g))))]
  exact Finset.sum_congr rfl fun i _=>by simp

def tariff (a:I→V) (e:ℕ) (c d:V) (p:I×I) : ℕ:=
  (PadicInt.toZModPow e (M.coeff (a (p.1+p.2)*(c*d)))).val

lemma extract_atom (ha:Wave e a) (c d:V) (i j:I) (z:Vect m e) :
    M.atom (d*a j) z (c*a i)=M.tariff a e c d (i,j) • z:=by
  have h:(2:V)^e∣(c*a i)*(d*a j)-a (i+j)*(c*d):=by
    convert dvd_mul_of_dvd_left (dvd_neg.mpr (ha.shift i j)) (c*d) using 1
    ring
  let E:V→+Vect m e:=AddMonoidHom.mk' (fun v=>M.coeff v • z)
    (fun _ _=>by rw [map_add,add_smul])
  exact (residue E h).trans (act_cap z _)

lemma field_pair (ha:Wave e a) (c d:V) (i j:I) (x y:Vect m e) (g:G) :
    (M.chord hm hl e (M.atom (c*a i) x)
      (M.atom (d*a j) (vectors m e g y))).toMul=
    pairing hm hl e x.val (act m g y.val)^(M.tariff a e c d (i,j)):=by
  rw [M.left_atom,M.extract_atom ha,map_nsmul,times_nat]
  rfl

def stepper (s t:G→I) (g:G) : Equiv.Perm (I×I):=
  Equiv.addRight (-(s g,t g))

theorem source_eval (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (D:Board m s e) (E:Board m t e) (g h:G) :
    ((M.pair hm hl ha hs ht ho).cup (M.source a c D) (M.source a d E) g h).toMul=
    ∏p:I×I,pairing hm hl e (shifted m s D.val g p.1)
      (act m g (shifted m t E.val h (p.2-t g)))^(M.tariff a e c d p):=by
  change (M.chord hm hl e (M.source a c D g)
    (spin a t m e g (M.source a d E h))).toMul=_
  rw [M.spin_source ha,source,map_sum (M.chord hm hl e),apply_sum_hom,toMul_sum,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun j _=>M.field_pair hm hl ha c d i j _ _ g

theorem source_neutral (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (D:Board m s e) (E:Board m t e) :
    neutral e ((M.pair hm hl ha hs ht ho).cup (M.source a c D) (M.source a d E)):=by
  rw [neutral_iff]
  simp_rw [M.source_eval hm hl ha hs ht ho]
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
  have h:=Permutations.permuted_cup hm hl (stepper s t) hL hstep e
    (M.tariff a e c d) hw (fun p=>D.val p.1) (fun p=>E.val p.2)
    (fun g p=>by rw [key];exact D.property g p.1) (fun g p=>by rw [key];exact E.property g p.2)
  simp only [key] at h
  exact h

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
