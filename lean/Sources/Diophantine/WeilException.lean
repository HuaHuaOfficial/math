import DotsWeilOrthogonal
import DotsCTLogLine

/- Red 143 / DotsWeilIndex: static source joined before first elaboration. -/
/-! # Uniform index of a single genuine rational dyadic test point
The loss is j+3 if the point has logarithm of norm at least 2⁻ʲ.
There is one factor of two from bounding the logarithm of an arbitrary
point, and a factor of four for the entire 2-primary torsion kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsWeil.Dyadic
open DotsCurve DotsCurve.Tower AstraSelmer DotsWeil.Descent Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
variable {n:ℕ} {c d:ZOne m} {P Q:Geom m}


open DotsCT.LocalTwo DotsCurve.Center AddCommGroup Module
local notation "O" => ℤ_[2]
variable {L:Points m →+ F}

lemma log_multiple (h4:(1-m).valuation=4) (hL:IsQLog L)
    {U V:Points m} (a:O) (h:L V=(a:F)*L U) :
    linePoint hm hl V=a • linePoint hm hl U:=by
  obtain ⟨S,hs⟩:=exists_odd hm hl h4
  have hn:L S≠0:=by
    intro e
    apply hs
    rw [←AddMonoidHom.mem_ker,pull_ker hm hl h4]
    exact AddSubgroup.mem_sup_left ((hL.norm hm hl h4 S).2.2.mp e)
  obtain ⟨e,he⟩:=line_integral hm hl h4 hs
  have hu (R:Points m) : L R=(e (linePoint hm hl R):F)*L S:=by
    apply hL.linear hm hl h4
    apply e.injective
    rw [map_smul,he,smul_eq_mul,mul_one]
  apply e.injective
  rw [map_smul,smul_eq_mul]
  apply Subtype.ext
  change (e (linePoint hm hl V):F)=((a*e (linePoint hm hl U):O):F)
  apply mul_right_cancel₀ hn
  rw [PadicInt.coe_mul,mul_assoc,←hu,←hu,h]

lemma line_saturation (h4:(1-m).valuation=4) {U V:Points m} {a:O}
    (he:linePoint hm hl V=a • linePoint hm hl U) (n:ℕ) :
    ∃ T:Points m,(4:ℕ) • V=(4*a.appr n:ℕ) • U+((2:ℕ)^n) • T:=by
  let z:=dyadicModuleEquiv (denominator n)
  have hz:(2:ℕ)^n • z=0:=by
    rw [show z=dyadicModuleEquiv (denominator n) from rfl,←map_nsmul,denominator_killed,map_zero]
  have hz':(2:ℕ)^n • linePoint hm hl U z=0:=by rw [←map_nsmul,hz,map_zero]
  have hx:linePoint hm hl (V-a.appr n • U) z=0:=by
    rw [map_sub,map_nsmul,he]
    change a • linePoint hm hl U z-a.appr n • linePoint hm hl U z=0
    rw [smul_at a hz',sub_self]
  obtain ⟨T,hT⟩:=(Term.zero_iff hm hl h4 (line_term hm hl (V-a.appr n • U) n)).mp hx
  refine ⟨(4:ℕ) • T,?_⟩
  rw [smul_sub,smul_sub,smul_comm (4:ℕ) ((2:ℕ)^n)] at hT
  rw [mul_smul]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hT) |>.trans (add_comm _ _)

include hm hl in
theorem index_bound (h4:(1-m).valuation=4) (hL:IsQLog L)
    {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖) (V:Points m) (n:ℕ) :
    ∃ (k:ℕ) (T:Points m), ((2:ℕ)^(j+3)) • V=k • U+((2:ℕ)^n) • T:=by
  have hp:0<‖L U‖:=lt_of_lt_of_le (by positivity) hj
  have hn:L U≠0:=norm_pos_iff.mp hp
  let W:=((2:ℕ)^(j+1)) • V
  have hw:‖L W/L U‖≤1:=by
    rw [norm_div,div_le_one hp]
    unfold W
    rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,FiveTermTwo.norm_two]
    refine le_trans (mul_le_mul_of_nonneg_left (hL.norm hm hl h4 V).2.1 (by positivity)) ?_
    rw [pow_succ]
    linarith
  let a:O:=⟨L W/L U,hw⟩
  have ha:L W=(a:F)*L U:=(div_mul_cancel₀ _ hn).symm
  obtain ⟨T,hT⟩:=line_saturation hm hl h4 (log_multiple hm hl h4 hL a ha) n
  refine ⟨4*a.appr n,T,?_⟩
  rw [show (2:ℕ)^(j+3)=4*2^(j+1) by rw [show j+3=2+(j+1) by omega,pow_add];rfl,
    mul_smul]
  exact hT

end DotsWeil.Dyadic
#print axioms DotsWeil.Dyadic.log_multiple
#print axioms DotsWeil.Dyadic.line_saturation
#print axioms DotsWeil.Dyadic.index_bound
end

/- Red 144 / DotsWeilSingle: static source joined before first elaboration. -/
/-! # One genuine dyadic Kummer point is enough, up to fixed loss
The correction for changing a division point is an explicit locally
constant cochain in μ_(2^n), not a chosen scalar convention. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsWeil.Dyadic
open DotsCurve DotsCurve.Tower AstraSelmer DotsWeil.Descent Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
variable {n:ℕ} {c d:ZOne m} {P Q:Geom m}


lemma act_killed (g:Γ F) (hp:((2:ℕ)^n) • P=0) :
    ((2:ℕ)^n) • act m g P=0:=by
  change ((2:ℕ)^n) • actHom m g P=0
  rw [←map_nsmul,hp,map_zero]

lemma act_multiple (g:Γ F) (k:ℕ) (P:Geom m) :
    act m g (k • P)=k • act m g P:=map_nsmul (actHom m g) _ _

lemma moving (P:Geom m) : Loc (fun g:Γ F=>act m g P):=by
  intro g
  filter_upwards [cocycle_locally_constant (AstraSelmer.boundary m P) g] with h he
  change act m h P-P=act m g P-P at he
  simpa only [sub_add_cancel] using congrArg (fun X:Geom m=>X+P) he

lemma shifted_test (hc:Killed n c) (hP:((2:ℕ)^n) • P=0) : Tested hm hl n c P:=by
  let f:Γ F→(Ω F)ˣ:=fun g=>pairing hm hl n (c.val g) (act m g P)
  have hF:Loc f:=by
    intro g
    filter_upwards [cocycle_locally_constant c g,moving P g] with j he hj
    change pairing hm hl n (c.val j) (act m j P)=_
    rw [he,show act m j P=act m g P from hj]
  refine ⟨fun g=>(f g)⁻¹,fun g=>(hF g).mono fun j e=>congrArg Inv.inv e,
    fun g _=>⟨?_,fun j _=>?_⟩⟩
  · rw [inv_pow,show f g ^ (2^n:ℕ)=1 from root hm hl (hc g) (act_killed g hP),inv_one]
  have hp:Stable n P:=by intro t;rw [hP,act_zero]
  have h₁:=bi_right hm hl (hc g) (pushed hp g j) (act_killed g hP)
  rw [←act_add,sub_add_cancel] at h₁
  have h₂:f (g*j)=actU g (f j)*pairing hm hl n (c.val g) (act m g (act m j P)):=by
    unfold f
    rw [cocycle,act_mul,bi_left hm hl (act_killed g (hc j)) (hc g)
      (act_killed g (act_killed j hP))]
    exact congrArg (fun x=>x*pairing hm hl n (c.val g) (act m g (act m j P)))
      (equivariant hm hl g n (c.val j) (act m j P)).symm
  rw [Descent.boundary,map_inv,←mul_inv,inv_div_inv,h₂,mul_comm (f g),mul_div_mul_left_eq_div]
  exact (eq_div_iff_mul_eq').mpr h₁.symm

lemma Stable.plus (hp:Stable n P) (hq:Stable n Q):Stable n (P+Q):=by
  intro g
  rw [smul_add,act_add,hp g,hq g]

lemma Stable.times (hp:Stable n P) (k:ℕ):Stable n (k • P):=by
  intro g
  rw [smul_comm ((2:ℕ)^n) k,act_multiple,hp g]

lemma add_test (hc:Killed n c) (hp:Stable n P) (hq:Stable n Q)
    (ht:Tested hm hl n c P) (hu:Tested hm hl n c Q) :
    Tested hm hl n c (P+Q):=by
  obtain ⟨b,hb,eb⟩:=ht
  obtain ⟨d,hd,ed⟩:=hu
  refine ⟨fun g=>b g*d g,?_,fun g hg=>⟨?_,fun j hj=>?_⟩⟩
  · intro g
    filter_upwards [hb g,hd g] with j ej hj
    rw [ej,hj]
  · rw [mul_pow,(eb g hg).1,(ed g hg).1,one_mul]
  · have e₁:=(eb g hg).2 j hj
    have e₂:=(ed g hg).2 j hj
    dsimp only at e₁ e₂ ⊢
    rw [act_add,show act m j P+act m j Q-(P+Q)=(act m j P-P)+(act m j Q-Q) by abel,
      act_add,bi_right hm hl (hc g) (pushed hp g j) (pushed hq g j),
      e₁,e₂,d_mul]

lemma nsmul_test (hc:Killed n c) (hp:Stable n P) (ht:Tested hm hl n c P) (k:ℕ) :
    Tested hm hl n c (k • P):=by
  induction k with
  | zero=>rw [zero_smul];exact shifted_test hm hl hc (smul_zero _)
  | succ k ih=>rw [succ_nsmul];exact add_test hm hl hc (hp.times k) hp ih ht

lemma pull_pair (hp:((2:ℕ)^n) • P=0) (hq:((2:ℕ)^n) • Q=0) (k:ℕ):
    pairing hm hl n (k • P) Q=pairing hm hl n P Q^k∧
    pairing hm hl n P (k • Q)=pairing hm hl n P Q^k:=by
  induction k with
  | zero=>
    rw [zero_smul,zero_smul,pow_zero,pairing_flip]
    have hz (X:Geom m):pairing hm hl n X 0=1:=
      congrArg Additive.toMul ((native hm hl).at_null _ X)
    rw [hz,hz,inv_one]
    <;> exact ⟨rfl,rfl⟩
  | succ k ih=>
    have e (X:Geom m) (h:((2:ℕ)^n) • X=0):((2:ℕ)^n) • (k • X)=0:=by
      rw [smul_comm,h,smul_zero]
    rw [succ_nsmul,succ_nsmul,bi_left hm hl (e P hp) hp hq,bi_right hm hl hp (e Q hq) hq,
      ih.1,ih.2,pow_succ]
    exact ⟨rfl,rfl⟩

lemma pull_test (hc:Killed n c) (hp:Stable n P) (k:ℕ) (h:Tested hm hl n c (k • P)):
    Tested hm hl n (k • c) P:=by
  obtain ⟨b,hb,eb⟩:=h
  refine ⟨b,hb,fun g hg=>⟨(eb g hg).1,fun j hj=>?_⟩⟩
  change pairing hm hl n (k • c.val g) _=_
  obtain ⟨hl₁,hl₂⟩:=pull_pair hm hl (hc g) (pushed hp g j) k
  have eb':=(eb g hg).2 j hj
  dsimp only at eb'
  rw [hl₁,←hl₂,←eb',act_multiple,←smul_sub,act_multiple]

open DotsCT.LocalTwo

/-- Change lifts only through an actual rational point and a killed correction. -/
lemma congruent_test (hc:Killed n c) (hp:Stable n P) (ht:Tested hm hl n c P)
    (k:ℕ) (T:Points m) (he:((2:ℕ)^n) • Q=
      ((2:ℕ)^n) • (k • P)+((2:ℕ)^n) • base m T) :
    Tested hm hl n c Q:=by
  let A:=k • P+base m T
  let U:=Q-A
  have hu:((2:ℕ)^n) • U=0:=by unfold U A;rw [smul_sub,smul_add,he,sub_self]
  have hs:Stable n (base m T):=by intro g;rw [act_multiple,act_base]
  have hA:Tested hm hl n c A:=by
    obtain ⟨b,hb,eb⟩:=nsmul_test hm hl hc hp ht k
    refine ⟨b,hb,fun g hg=>⟨(eb g hg).1,fun j hj=>?_⟩⟩
    dsimp only [A]
    rw [act_add,act_base,add_sub_add_right_eq_sub]
    exact (eb g hg).2 j hj
  have e:A+U=Q:=by unfold U;abel
  rw [←e]
  exact add_test hm hl hc ((hp.times k).plus hs) (by intro g;rw [hu,act_zero]) hA
    (shifted_test hm hl hc hu)

/-- One test point with logarithm bounded below. The loss j+3 does not
depend on the level n or the choice of the division point P. -/
theorem single (h4:(1-m).valuation=4) {L:Points m→+F} (hL:IsQLog L)
    (hc:Killed n c) {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖)
    (he:((2:ℕ)^n) • P=base m U) (ht:Tested hm hl n c P) :
    ∃R:Geom m,AstraSelmer.boundary m R=((2:ℕ)^(j+3)) • c:=by
  have hp:Stable n P:=by intro g;rw [he,act_base]
  let d:ℕ:=2^(j+3)
  have hd:Killed n (d • c):=by
    rw [killed_iff,smul_comm,killed_iff.mp hc,smul_zero]
  apply sufficient hm hl h4 hd
  intro Q hq
  obtain ⟨V,hV⟩:=(act_fixed (((2:ℕ)^n) • Q)).mp hq
  obtain ⟨k,T,hT⟩:=index_bound hm hl h4 hL hj V n
  apply pull_test hm hl hc hq d
  apply congruent_test hm hl hc hp ht k T
  rw [smul_comm ((2:ℕ)^n) d,smul_comm ((2:ℕ)^n) k,he,←hV]
  let f:Points m→+Geom m:=pointHom (ι F) rfl
  change d • f V=k • f U+((2:ℕ)^n) • f T
  rw [←map_nsmul,←map_nsmul,←map_nsmul,←map_add]
  exact congrArg f hT

end DotsWeil.Dyadic
#print axioms DotsWeil.Dyadic.shifted_test
#print axioms DotsWeil.Dyadic.congruent_test
#print axioms DotsWeil.Dyadic.single
end

/- Red 145 / DotsWeilException: static source joined before first elaboration. -/
/-! # A single split dyadic exception
All places use the same global H, cocycles and degree. The distinguished
conjugation a is arbitrary; the only arithmetic input remaining here is
the original quadratic one-exception condition Binary D H. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace DotsWeil.Descent
open DotsCurve DotsCurve.Tower AstraSelmer DotsWeil.Dyadic DotsCT.LocalTwo Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
abbrev placeTwo:Site:=some ⟨2,Nat.prime_two⟩
variable {D:Site→G→Prop} {H:Subgroup G} {m:ℚ} (hm:m≠0) (hl:m≠1)
variable {n:ℕ} {c d:G→Geom m} {a:G}

def entry (m:ℚ) (a:G) (c:G→Geom m) (g:Γ F) : Geom (m:F):=
  twistedPoint placeTwo a m (c (twistedRes placeTwo a g))

private lemma t_law (v:Site) (g t:Γ (atSite v)) (hg:twistedRes v a g∈H)
    (ht:twistedRes v a t∈H) (hc:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g) :
    twistedPoint v a m (c (twistedRes v a (g*t)))=
      act (placeMap v m) g (twistedPoint v a m (c (twistedRes v a t)))+
      twistedPoint v a m (c (twistedRes v a g)):=by
  rw [map_mul,hc _ hg _ ht,map_add,twisted_action]

private lemma t_kill (v:Site) (a:G) (P:Geom m) (hp:((2:ℕ)^n) • P=0) :
    ((2:ℕ)^n) • twistedPoint v a m P=0:=by
  rw [←map_nsmul,hp,map_zero]

private lemma t_cup (v:Site) (a:G) (g j:Γ (atSite v))
    (ht:placeMap v m≠0) (hu:placeMap v m≠1) (n:ℕ) (c d:G→Geom m) :
    Units.map (twistedMap v a).toMonoidHom
      (cup hm hl n c d (twistedRes v a g) (twistedRes v a j))=
      pairing ht hu n (twistedPoint v a m (c (twistedRes v a g)))
        (act (placeMap v m) g (twistedPoint v a m (d (twistedRes v a j)))):=by
  rw [cup,twisted_pair hm hl v a ht hu,twisted_action]

theorem entry_cycle (ha:∀g:Γ F,twistedRes placeTwo a g∈H)
    (h₁:Loc c) (hc:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g) :
    ∃x:ZOne (m:F),∀g,x.val g=entry m a c g:=by
  let f:=twistedRes placeTwo a
  have ec (g t:Γ F) :
      entry m a c (g*t)=act (m:F) g (entry m a c t)+entry m a c g:=by
    exact t_law placeTwo g t (ha g) (ha t) hc
  refine ⟨⟨entry m a c,ec,?_⟩,fun _=>rfl⟩
  have he:entry m a c 1=0:=by
    have h:=ec 1 1
    rw [mul_one,act_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  filter_upwards [(h₁.pre f.continuous) 1] with t et
  change c (f t)=c (f 1) at et
  exact (congrArg (twistedPoint placeTwo a m) et).trans he

theorem entry_test (ha:∀g:Γ F,twistedRes placeTwo a g∈H)
    (ht:(m:F)≠0) (hu:(m:F)≠1) (hs:Split H (2^n) (cup hm hl n c d))
    {x:ZOne (m:F)} (hx:∀g,x.val g=entry m a c g)
    {P:Geom (m:F)} (hP:∀g,entry m a d g=act (m:F) g P-P) :
    Tested ht hu n x P:=by
  obtain ⟨b,hb,eb⟩:=everywhere hs placeTwo a
  refine ⟨b,hb,fun g _=>⟨(eb g (ha g)).1,fun j _=>?_⟩⟩
  have e:=(eb g (ha g)).2 j (ha j)
  dsimp only
  rw [hx,←hP]
  exact (t_cup hm hl placeTwo a g j ht hu n c d).symm.trans e

include hm hl in
theorem one_exception (hH:IsClosed (H:Set G)) (hb:Binary D H)
    (h₁:Loc c) (h₂:Loc d)
    (hn:∀g∈H,((2:ℕ)^n) • c g=0 ∧ ((2:ℕ)^n) • d g=0)
    (hc:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g)
    (hd:∀g∈H,∀h∈H,d (g*h)=act m g (d h)+d g)
    (hs:∀(v:Site) (u:G),¬D v u → ∃P Q:Geom (placeMap v m),
      (∀g:Γ (atSite v),twistedRes v u g∈H→
       twistedPoint v u m (c (twistedRes v u g))=act (placeMap v m) g P-P) ∧
      ∀g:Γ (atSite v),twistedRes v u g∈H→
       twistedPoint v u m (d (twistedRes v u g))=act (placeMap v m) g Q-Q)
    (ha:∀g:Γ F,twistedRes placeTwo a g∈H)
    (h4:(1-(m:F)).valuation=4) {L:Points (m:F)→+F} (hL:IsQLog L)
    {j:ℕ} {U:Points (m:F)} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom (m:F)} (he:((2:ℕ)^n) • P=base (m:F) U)
    (hP:∀g:Γ F,entry m a d g=act (m:F) g P-P) :
    ∃ R:Geom (m:F),∀g:Γ F,((2:ℕ)^(j+3)) • entry m a c g=act (m:F) g R-R:=by
  have ht:(m:F)≠0:=by exact_mod_cast hm
  have hu:(m:F)≠1:=by exact_mod_cast hl
  obtain ⟨x,hx⟩:=entry_cycle ha h₁ hc
  have hk:Killed n x:=by
    intro g
    rw [hx]
    exact t_kill placeTwo a _ (hn _ (ha g)).1
  have h:=reciprocity hm hl hH (of_binary hb) h₁ h₂ hn hc hd hs
  obtain ⟨R,hR⟩:=single ht hu h4 hL hk hj he (entry_test hm hl ha ht hu h hx hP)
  refine ⟨R,fun g=>?_⟩
  rw [←hx]
  exact (congrFun (congrArg Subtype.val hR) g).symm

end DotsWeil.Descent
#print axioms DotsWeil.Descent.entry_cycle
#print axioms DotsWeil.Descent.entry_test
#print axioms DotsWeil.Descent.one_exception
end
