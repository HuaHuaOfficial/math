import DotsPulseRibbon
import DotsWeilWheel

/-! CP3056–3093. Perfect integral duality for a tower of monic clocks.
No discriminant or trace factor is inverted, even on repeated fibres. -/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Pass
open Module
open scoped Classical
variable {R S:Type} [CommRing R] [CommRing S] [Algebra R S]

def top (b:PowerBasis R S) (h:0<b.dim) : S→ₗ[R]R:=
  b.basis.coord ⟨b.dim-1,by omega⟩

theorem top_pow (b:PowerBasis R S) (h:0<b.dim) (i:ℕ) (hi:i<b.dim):
    top b h (b.gen^i)=if i=b.dim-1 then 1 else 0:=by
  have hb:b.basis ⟨i,hi⟩=b.gen^i:=b.basis_eq_pow _
  rw [←hb,top,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp only [Fin.mk.injEq]

def Pair (L:S→ₗ[R]R) : S→ₗ[R]Module.Dual R S where
  toFun y:={toFun x:=L (x*y)
            map_add' x z:=by rw [add_mul,map_add]
            map_smul' c x:=by simp only [smul_mul_assoc,map_smul,RingHom.id_apply]}
  map_add' y z:=by ext;exact (congrArg L (mul_add _ y z)).trans (map_add _ _ _)
  map_smul' c y:=by
    apply LinearMap.ext
    intro x
    change L (x*(c • y))=c • L (x*y)
    rw [mul_smul_comm,map_smul]

theorem triangular (b:PowerBasis R S) (h:0<b.dim) (f:S→ₗ[R]R)
    (k:ℕ) (hk:k≤b.dim):
    ∃y:S,∀i:ℕ,i<k→top b h (b.gen^i*y)=f (b.gen^i):=by
  induction k with
  | zero=>exact ⟨0,fun i hi=>False.elim (by omega)⟩
  | succ k ih=>
    obtain ⟨y,hy⟩:=ih (by omega)
    let a:=f (b.gen^k)-top b h (b.gen^k*y)
    refine ⟨y+a • b.gen^(b.dim-1-k),fun i hi=>?_⟩
    rw [mul_add,mul_smul_comm,←pow_add,map_add,map_smul,top_pow _ _ _ (by omega)]
    by_cases he:i=k
    · subst i
      rw [ite_eq_left (by omega),smul_eq_mul,mul_one]
      dsimp only [a]
      abel
    · rw [ite_eq_right (by omega),smul_zero,add_zero]
      exact hy i (by omega)

theorem perfect (b:PowerBasis R S) (h:0<b.dim) :
    Function.Bijective (Pair (top b h)):=by
  have hs:Function.Surjective (Pair (top b h)):=by
    intro f
    obtain ⟨y,hy⟩:=triangular b h f b.dim le_rfl
    refine ⟨y,b.basis.ext fun i=>?_⟩
    rw [b.basis_eq_pow]
    exact hy _ i.isLt
  refine ⟨fun x y hxy=>?_,hs⟩
  apply b.basis.repr.injective
  ext i
  obtain ⟨a,ha⟩:=hs (b.basis.coord i)
  rw [←Basis.coord_apply,←Basis.coord_apply,←ha]
  change top b h (x*a)=top b h (y*a)
  rw [mul_comm x,mul_comm y]
  exact LinearMap.congr_fun hxy a

variable {U:Type} [CommRing U] [Algebra S U] [Algebra R U] [IsScalarTower R S U]

def double (L:S→ₗ[R]R) (M:U→ₗ[S]S): U→ₗ[R]R:=L.comp (M.restrictScalars R)

theorem double_perfect (L:S→ₗ[R]R) (M:U→ₗ[S]S)
    (hL:Function.Bijective (Pair L)) (hM:Function.Bijective (Pair M)):
    Function.Bijective (Pair (double L M)):=by
  constructor
  · intro x y hxy
    apply hM.1
    apply LinearMap.ext
    intro z
    apply hL.1
    apply LinearMap.ext
    intro t
    have hh:=LinearMap.congr_fun hxy (t • z)
    change L (M ((t • z)*x))=L (M ((t • z)*y)) at hh
    rw [smul_mul_assoc,smul_mul_assoc,map_smul M,map_smul M,smul_eq_mul,smul_eq_mul] at hh
    exact hh
  · intro f
    let E:=LinearEquiv.ofBijective (Pair L) hL
    let e:U→Module.Dual R S:=fun x=>{
      toFun:=fun t=>f (t • x)
      map_add':=by intro a t;rw [add_smul,map_add]
      map_smul':=by intro a t; simp only [smul_assoc,map_smul,RingHom.id_apply] }
    have he (x:U) (t:S): L (t*E.symm (e x))=f (t • x):=by
      exact LinearMap.congr_fun (E.apply_symm_apply (e x)) t
    let g:U→ₗ[S]S:={
      toFun:=fun x=>E.symm (e x)
      map_add':=by
        intro x y
        apply hL.1
        apply LinearMap.ext
        intro t
        change L (t*E.symm (e (x+y)))=L (t*(E.symm (e x)+E.symm (e y)))
        rw [he,smul_add,map_add,mul_add,map_add,he,he]
      map_smul':=by
        intro a x
        apply hL.1
        apply LinearMap.ext
        intro t
        change L (t*E.symm (e (a • x)))=L (t*(a*E.symm (e x)))
        rw [he,←mul_assoc,he,mul_smul] }
    obtain ⟨z,hz⟩:=hM.2 g
    refine ⟨z,?_⟩
    apply LinearMap.ext
    intro x
    change L (M (x*z))=f x
    have hh:M (x*z)=g x:=LinearMap.congr_fun hz x
    rw [hh]
    change L (E.symm (e x))=f x
    simpa only [one_mul,one_smul] using he x 1

#print axioms top_pow
#print axioms triangular
#print axioms perfect
#print axioms double_perfect
end DotsCT.Pass
end

/-! CP3094–3122. Exact signed subquotients of the integral wheel. The
only scalar in projection/reinclusion is 2^d, independent of the tame
window, the prime, and the depth. -/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Wire
open DotsWeil.Clock DotsWeil.Clock.Ribbon
open DotsCT.Movement DotsCurve.Horizontal Finset
open scoped Classical
variable {G V U W:Type} [Group G] [AddCommGroup V] [AddCommGroup U] [AddCommGroup W] {d:ℕ}
local instance (d:ℕ) : Fintype (Arc d):=Fintype.ofFinite _

theorem arc_size (d:ℕ):Fintype.card (Arc d)=2^d:=by
  let f:Arc d × Bool→Circle d:=fun z=>rep z.1+if z.2 then 2^d else 0
  have ha (z:Arc d × Bool):line d (f z)=z.1:=by
    have hd:line d (2^d)=0:= (QuotientAddGroup.eq_zero_iff _).mpr (Or.inr rfl)
    simp only [f,map_add,line_rep,apply_ite (line d),hd,map_zero,ite_self,add_zero]
  have hi:Function.Injective f:=by
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    have hij:i=j:=(ha (i,r)).symm.trans ((congrArg (line d) h).trans (ha (j,s)))
    subst j
    cases r <;> cases s <;> simp [f,different,Ne.symm (different d)] at h ⊢
  have hs:Function.Surjective f:=by
    intro j
    rcases antipodal (i:=j) (line_rep (line d j)).symm with h|h
    · exact ⟨(line d j,false),by simpa [f] using h.symm⟩
    · exact ⟨(line d j,true),by simpa [f] using h.symm⟩
  have hh:=Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Fintype.card_prod,Fintype.card_bool,ZMod.card,pow_succ] at hh
  omega

structure Turn (d:ℕ) (V:Type) [AddCommGroup V] where
  run:Circle d→V→+V
  zero:∀x,run 0 x=x
  add:∀i j x,run (i+j) x=run i (run j x)
  neg:∀x,run (2^d) x= -x

namespace Turn
variable (A:Turn d V)

def emit:V→+Strip d V:=AddMonoidHom.mk'
  (fun x=>⟨fun j=>A.run j x,fun j=>by change A.run (j+2^d) x= -A.run j x; rw [A.add,A.neg,map_neg]⟩)
  (fun x y=>Subtype.ext (funext fun j=>map_add (A.run j) x y))

def take:Strip d V→+V:=AddMonoidHom.mk'
  (fun y=>∑j:Arc d,A.run (-rep j) (y.val (rep j)))
  (fun x y=>by
    change (∑j:Arc d,A.run (-rep j) (x.val (rep j)+y.val (rep j)))=_
    simp only [map_add,sum_add_distrib])

theorem injective:Function.Injective A.emit:=by
  intro x y h
  have he:A.run 0 x=A.run 0 y:=congrFun (congrArg Subtype.val h) 0
  rwa [A.zero,A.zero] at he

theorem take_emit (x:V):A.take (A.emit x)=(2:ℕ)^d • x:=by
  change (∑j:Arc d,A.run (-rep j) (A.run (rep j) x))=_
  simp only [←A.add,neg_add_cancel,A.zero,sum_const,card_univ,arc_size]

theorem emits (a:Circle d) (r:AddAut V) (hr:∀i x,r (A.run i x)=A.run i (r x)) (x:V):
    roll a r (A.emit x)=A.emit (A.run a (r x)):=by
  apply Subtype.ext
  funext i
  change r (A.run (i+a) x)=A.run i (A.run a (r x))
  rw [hr,A.add]

theorem takes (a:Circle d) (r:AddAut V) (hr:∀i x,r (A.run i x)=A.run i (r x))
    (x:Strip d V):A.take (roll a r x)=A.run a (r (A.take x)):=by
  change (∑j:Arc d,A.run (-rep j) (r (x.val (rep j+a))))=
    A.run a (r (∑j:Arc d,A.run (-rep j) (x.val (rep j))))
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (line d a))
    (fun i=>A.run a (r (A.run (-rep i) (x.val (rep i))))))
  refine sum_congr rfl fun i _=>?_
  change A.run (-rep i) (r (x.val (rep i+a)))=
    A.run a (r (A.run (-rep (i+line d a)) (x.val (rep (i+line d a)))))
  have hl:line d (rep (i+line d a))=line d (rep i+a):=by rw [line_rep,map_add,line_rep]
  rw [hr,←A.add]
  rcases antipodal hl with h|h
  · rw [h,show a+ -(rep i+a)= -rep i by abel]
  rw [h,DotsWeil.Clock.Ribbon.flip,map_neg,map_neg,show a+ -(rep i+a+2^d)= -rep i+2^d by
      have hh:=twice d
      calc
        a+ -(rep i+a+2^d)= -rep i+ -(2^d):=by abel
        _= -rep i+2^d:=by rw [neg_eq_of_add_eq_zero_left hh]]
  rw [A.add,A.neg,map_neg,neg_neg]

theorem arc (B:Turn d U) (P:V→+U→+W)
    (hp:∀i x y,P (A.run i x) (B.run i y)=P x y) (x:V) (y:U):
    arcPair P d (A.emit x) (B.emit y)=(2:ℕ)^d • P x y:=by
  change (∑i:Arc d,P (A.run (rep i) x) (B.run (rep i) y))=_
  simp only [hp,sum_const,card_univ,arc_size]

end Turn

def ray (j:Circle d):Store d:=character ℤ_[2] d ^ j.val

theorem ray_zero (d:ℕ):ray (0:Circle d)=1:=by simp [ray]

theorem ray_add (i j:Circle d):ray (i+j)=ray i*ray j:=by
  rw [ray,ray,ray,ZMod.val_add,←pow_add]
  conv_rhs => rw [←Nat.mod_add_div (i.val+j.val) (2^(d+1))]
  rw [pow_add (character ℤ_[2] d),pow_mul (character ℤ_[2] d) (2^(d+1)),(character_primitive ℤ_[2] d).pow_eq_one,one_pow,mul_one]

theorem ray_mid (d:ℕ):ray ((2:Circle d)^d)= -1:=by
  have hl:(2:ℕ)^d<2^(d+1):=by
    rw [pow_succ]
    have:0<(2:ℕ)^d:=by positivity
    omega
  have hh:ray (((2:ℕ)^d:ℕ):Circle d)= -1:=by
    rw [ray,ZMod.val_natCast_of_lt hl,half_period]
  simpa using hh

def turn (d:ℕ) (V:Type) [AddCommGroup V] [Module (Store d) V]:Turn d V where
  run i:=AddMonoidHom.mk' (fun x=>ray i • x) (fun x y=>smul_add _ x y)
  zero x:=by change ray (0:Circle d) • x=x;rw [ray_zero,one_smul]
  add i j x:=by change ray (i+j) • x=ray i • ray j • x;rw [ray_add,mul_smul]
  neg x:=by change ray ((2:Circle d)^d) • x= -x;rw [ray_mid,neg_one_smul]

def Turn.opposite (A:Turn d V):Turn d V where
  run i:=A.run (-i)
  zero x:=by rw [neg_zero,A.zero]
  add i j x:=by rw [neg_add,A.add]
  neg x:=by rw [neg_eq_of_add_eq_zero_left (twice d),A.neg]

theorem match_pair [Module (Store d) V] [Module (Store d) U]
    (P:V→+U→+W) (hb:∀a:Store d,∀x y,P (a • x) y=P x (a • y))
    (x:V) (y:U):
    arcPair P d ((turn d V).emit x) ((turn d U).opposite.emit y)=(2:ℕ)^d • P x y:=by
  refine Turn.arc _ _ _ (fun i x y=>?_) _ _
  change P (ray i • x) (ray (-i) • y)=P x y
  rw [hb,←mul_smul,←ray_add,add_neg_cancel,ray_zero,one_smul]

#print axioms ray_add
#print axioms ray_mid
#print axioms match_pair

#print axioms arc_size
#print axioms Turn.injective
#print axioms Turn.take_emit
#print axioms Turn.emits
#print axioms Turn.takes
#print axioms Turn.arc
end DotsCT.Wire
end

/-! CP3123–3174. Descending a two-clock cochain along a polynomial
annihilator without assuming a ring action on the ambient point group. -/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Pass
open Module Polynomial
open scoped Polynomial
variable {R M:Type} [CommRing R] [AddCommGroup M] (U:Module.End ℤ M)
    (W:R→+M) {p:Polynomial R}

def decode : R[X]→+M := AddMonoidHom.mk'
  (fun q:R[X]=>q.sum (fun j t=>(U^j) (W t)))
  (fun q r=>Polynomial.sum_add_index q r (fun j t=>(U^j) (W t)) (fun i=>by simp) (fun i a b=>by simp))

theorem decode_sum (q:R[X]):
    decode U W q=∑j∈Finset.range (q.natDegree+1), (U^j) (W (q.coeff j)) :=
  Polynomial.sum_over_range q (f:=fun i x=>(U^i) (W x)) (fun _=>by simp)

theorem decode_mono (i:ℕ) (x:R):
    decode U W (monomial i x)=(U^i) (W x) :=
  sum_monomial_index (n:=i) x (fun j t=>(U^j) (W t)) (by simp)

theorem decode_C (x:R):decode U W (C x)=W x:=by
  rw [←monomial_zero_left,decode_mono,pow_zero,one_apply_eq_self]

theorem decode_X (q:R[X]):decode U W (X*q)=U (decode U W q):=by
  induction q using Polynomial.induction_on' with
  | add f g hf hg=>rw [mul_add,map_add,hf,hg,map_add,map_add]
  | monomial i x=>
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_succ',C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    rw [decode_mono,decode_mono,pow_succ',mul_apply_eq_comp]

theorem decode_Xpow (k:ℕ) (q:R[X]):decode U W (X^k*q)=(U^k) (decode U W q):=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ',mul_assoc,decode_X,ih,pow_succ',mul_apply_eq_comp]

theorem decode_scaled (q:R[X]) (z:R):
    decode U W (q*C z)=
      ∑j∈Finset.range (q.natDegree+1),(U^j) (W (q.coeff j*z)):=by
  induction q using Polynomial.induction_on' with
  | add f g hf hg=>
    let V:R→+M:=W.comp (AddMonoidHom.mulRight z)
    have h (r:R[X]):
        (∑j∈Finset.range (r.natDegree+1),(U^j) (W (r.coeff j*z)))=decode U V r:=
      (decode_sum U V r).symm
    rw [add_mul,map_add,hf,hg,h,h,h,map_add]
  | monomial i a=>
    let V:R→+M:=W.comp (AddMonoidHom.mulRight z)
    have h (r:R[X]):
        (∑j∈Finset.range (r.natDegree+1),(U^j) (W (r.coeff j*z)))=decode U V r:=
      (decode_sum U V r).symm
    rw [h,←C_mul_X_pow_eq_monomial,mul_right_comm,←map_mul,C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial,decode_mono,decode_mono]
    rfl

structure Descent (p:Polynomial R) (F:AdjoinRoot p→+M) : Prop where
  read : ∀q, F (AdjoinRoot.mk p q)=decode U W q

variable {U W}

theorem Descent.first {F:AdjoinRoot p→+M} (h:Descent U W p F) (x:R):
    F (AdjoinRoot.of p x)=W x:=by
  exact (h.read (C x)).trans (decode_C _ _ _)

theorem Descent.step {F:AdjoinRoot p→+M} (h:Descent U W p F) (x:AdjoinRoot p):
    F (AdjoinRoot.root p*x)=U (F x):=by
  obtain ⟨q,rfl⟩:=AdjoinRoot.mk_surjective x
  rw [←AdjoinRoot.mk_X,←map_mul,h.read,decode_X,h.read]

theorem descend (ha:∀z:R,decode U W (p*C z)=0) :
    ∃F:AdjoinRoot p→+M,Descent U W p F:=by
  have hz (q:R[X]):decode U W (p*q)=0:=by
    induction q using Polynomial.induction_on' with
    | add f g hf hg=>rw [mul_add,map_add,hf,hg,add_zero]
    | monomial i x=>
      rw [←C_mul_X_pow_eq_monomial,←mul_assoc,mul_comm,decode_Xpow,ha,map_zero]
  choose q hq using fun x:AdjoinRoot p=>AdjoinRoot.mk_surjective x
  let V:=fun x=>decode U W (q x)
  have he (r:R[X]):V (AdjoinRoot.mk p r)=decode U W r:=by
    obtain ⟨y,hy⟩:=AdjoinRoot.mk_eq_mk.mp (hq (AdjoinRoot.mk p r))
    unfold V
    rw [←sub_eq_zero,←map_sub,hy,hz]
  refine ⟨AddMonoidHom.mk' V ?_,⟨he⟩⟩
  intro x y
  obtain ⟨u,rfl⟩:=AdjoinRoot.mk_surjective x
  obtain ⟨v,rfl⟩:=AdjoinRoot.mk_surjective y
  rw [←map_add,he,he,he,map_add]

variable {F:AdjoinRoot p→+M}

theorem Descent.rise (h:Descent U W p F) (x:AdjoinRoot p) (j:ℕ):
    F (AdjoinRoot.root p^j*x)=(U^j) (F x):=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [pow_succ',mul_assoc,h.step,ih,pow_succ',mul_apply_eq_comp]

theorem Descent.left (h:Descent U W p F) (Y:Module.End ℤ M) (t:R)
    (hy:∀j:ℕ,∀x:R,Y ((U^j) (W x))=(U^j) (W (t*x))) (z:AdjoinRoot p):
    Y (F z)=F (AdjoinRoot.of p t*z):=by
  obtain ⟨q,rfl⟩:=AdjoinRoot.mk_surjective z
  rw [show AdjoinRoot.of p t=AdjoinRoot.mk p (C t) from rfl,
    mul_comm (AdjoinRoot.mk p (C t)),←map_mul,h.read,h.read,decode_scaled,decode_sum,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [hy,mul_comm t]

theorem Descent.torsion (h:Descent U W p F) (a:ℕ)
    (hw:∀x:R,a • W x=0) (z:AdjoinRoot p): a • F z=0:=by
  obtain ⟨q,rfl⟩:=AdjoinRoot.mk_surjective z
  rw [h.read,decode_sum,Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _=>by rw [←map_nsmul,hw,map_zero]

theorem Descent.only (h:Descent U W p F) {G:AdjoinRoot p→+M} (g:Descent U W p G):F=G:=by
  ext x
  obtain ⟨q,rfl⟩:=AdjoinRoot.mk_surjective x
  rw [h.read,g.read]

#print axioms Descent.rise
#print axioms Descent.left
#print axioms Descent.torsion
#print axioms Descent.only

#print axioms decode_sum
#print axioms decode_mono
#print axioms decode_C
#print axioms decode_X
#print axioms decode_Xpow
#print axioms decode_scaled
#print axioms Descent.first
#print axioms Descent.step
#print axioms descend
end DotsCT.Pass
end
