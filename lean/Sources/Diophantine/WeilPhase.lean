import DotsWeilCircle
import AstraOneDigits

/- Red 164 / DotsWeilWalls: static source joined before first elaboration. -/
/-! Opposite binomial clocks, one and the same signed circle.  The
coboundary is assembled before the second register is specialized. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {d n e:ℕ}
variable {b:Γ K→Circle d} {C D:Circle d→Row m}

variable {x y:Circle d→ℕ→Geom m}
variable (hm:m≠0) (hl:m≠1)

private lemma joint_of_add {B:Circle d→Γ K→UnitsAdd (Ω K)}
    (hB:∀j,Loc (B j)) (hpow:∀j,∀g∈H,(2:ℕ)^e • B j g=0)
    (he:∀j,∀g∈H,∀f∈H,
      form hm hl n e (C j g) (skew m s n g (D (j+b g) f))=
      B j g+push g (B (j+b g) f)-B j (g*f)) :
    Split H (2^e) (joint hm hl b s n e C D):=by
  refine ⟨fun g=>(∑j,B j g).toMul,
    fun g=>(loc_register hB g).mono fun f hf=>congrArg Additive.toMul hf,
    fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · change (∑j,B j g).toMul^((2:ℕ)^e)=1
    rw [toMul_sum,←Finset.prod_pow]
    refine prod_eq_one fun j _=>?_
    rw [←times_nat,hpow j g hg]
    rfl
  · rw [joint_sum]
    have ht:= Equiv.sum_comp (Equiv.addRight (b g)) (fun j=>B j f)
    have h : (∑j,form hm hl n e (C j g) (skew m s n g (D (j+b g) f)))=
        (∑j,B j g)+push g (∑j,B j f)-(∑j,B j (g*f)):=by
      rw [←ht,map_sum,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _=>he j g hg f hf
    exact congrArg Additive.toMul h

theorem joint_left (hs:Dual H t s n e) (hd:Active H b s n e D)
    (hx:∀j,Fit n e (x j)) (he:∀j,∀g∈H,C j g=skew m t n g (x (j+b g))-x j) :
    Split H (2^e) (joint hm hl b s n e C D):=by
  refine joint_of_add hm hl (B:=fun j g=>form hm hl n e (x j) (D j g))
    (fun j=>loc_form hm hl (x:=fun _=>x j) (y:=D j)
      (fun _ _=>Eventually.of_forall fun _=>rfl) (hd.loc j) n e)
    (fun j g hg=>form_root hm hl (hx j) (hd.support j g hg)) ?_
  intro j g hg f hf
  have hf':=hd.support (j+b g) f hf
  rw [he j g hg,hd.law j g hg f hf,
    form_sub_left hm hl ((hx _).skewed t g) (hx _) (hf'.skewed s g),
    form_right hm hl (hx _) (hf'.skewed s g) (hd.support j g hg),
    covariant hm hl hs hg (hx _) hf']
  abel

theorem joint_right (hb:Sweep H b) (hs:Dual H t s n e) (hc:Active H b t n e C)
    (hy:∀j,Fit n e (y j)) (he:∀j,∀g∈H,D j g=skew m s n g (y (j+b g))-y j) :
    Split H (2^e) (joint hm hl b s n e C D):=by
  refine joint_of_add hm hl
    (B:=fun j g=> -form hm hl n e (C j g) (skew m s n g (y (j+b g)))) ?_ ?_ ?_
  · intro j
    have w (i:ℕ) : Loc (fun g=>y (j+b g) i):=
      fun g=>(hb.loc g).mono fun f hf=>congrArg (fun u=>y (j+u) i) hf
    have hz:=loc_form hm hl (x:=C j) (y:=fun g=>skew m s n g (y (j+b g))) (hc.loc j)
      (loc_skew (g:=fun g=>g) (f:=fun g=>y (j+b g)) continuous_id hs.loc w n) n e
    exact fun g=>(hz g).mono fun _ h=>congrArg Neg.neg h
  · intro j g hg
    rw [←zero_sub,nsmul_sub,nsmul_zero,form_root hm hl (hc.support j g hg)
      ((hy _).skewed s g),sub_zero]
  intro j g hg f hf
  have hf':=hc.support (j+b g) f hf
  have hy':=(hy ((j+b g)+b f)).skewed s f
  rw [he _ f hf,map_sub,hc.law j g hg f hf,hb.comp g hg f hf,←add_assoc j (b g) (b f),
    hs.multiply hg hf (hy _),
    form_sub_right hm hl (hc.support _ g hg) (hy'.skewed s g) ((hy _).skewed s g),
    form_left hm hl (hf'.skewed t g) (hc.support _ g hg) (hy'.skewed s g),
    covariant hm hl hs hg hf' hy',map_neg]
  abel

end DotsWeil.Clock
#print axioms DotsWeil.Clock.joint_left
#print axioms DotsWeil.Clock.joint_right
end

/- Red 165 / DotsWeilBill: static source joined before first elaboration. -/
/-! A cost on a single signed row propagates to length n with multiplier
n, not to the width of the address modulus or to the arithmetic precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {d n e:ℕ}
variable {b:Γ K→Circle d} {C D:Circle d→Row m}

variable {x:Circle d→ℕ→Geom m} {a:ℕ}

def Bill (m:K) (H:Subgroup (Γ K)) (b:Γ K→Circle d) (e a:ℕ) : Prop :=
  ∀z:Circle d→Γ K→Geom m, (∀j,∀g∈H,∀f∈H,z j (g*f)=z j g+act m g (z (j+b g) f)) →
    (∀j,∀g∈H,(2:ℕ)^e • z j g=0) → (∀j,Loc (z j)) →
    (∀j,∀g∈H,z (j+2^d) g= -z j g) →
    ∃P:Circle d→Geom m,(∀j,(2:ℕ)^e • P j=0) ∧ (∀j,P (j+2^d)= -P j) ∧
      ∀j,∀g∈H,act m g (P (j+b g))-P j=(2:ℕ)^a • z j g

def slopeRow (b:Γ K→Circle d) (s:Γ K→ℕ) (n:ℕ) (x:Circle d→ℕ→Geom m)
    (j:Circle d) (g:Γ K) :=skew m s n g (x (j+b g))-x j

lemma Active.subtract (hc:Active H b s n e C) (hd:Active H b s n e D) :
    Active H b s n e (C-D):=by
  refine ⟨fun j g hg=>(hc.support j g hg).sub (hd.support j g hg),
    fun j i g=>?_,fun j g hg f hf=>?_,fun j g hg=>?_⟩
  · filter_upwards [hc.loc j i g,hd.loc j i g] with _ h k
    exact congrArg₂ (·-·) h k
  · simp only [Pi.sub_apply,hc.law j g hg f hf,hd.law j g hg f hf,map_sub]
    abel
  simp only [Pi.sub_apply,hc.anti j g hg,hd.anti j g hg]
  abel

lemma Dual.active_edge (hs:Dual H t s n e) (hb:Sweep H b)
    (hx:∀j,Fit n e (x j)) (hsign:∀j,x (j+2^d)= -x j) :
    Active H b s n e (slopeRow b s n x):=by
  refine ⟨fun j g _=>((hx _).skewed s g).sub (hx j),
    fun j i g=>?_,fun j g hg f hf=>?_,fun j g hg=>?_⟩
  · have w (i:ℕ):Loc (fun g=>x (j+b g) i):=
      fun g=>(hb.loc g).mono fun f hf=>congrArg (fun u=>x (j+u) i) hf
    have hl:=loc_skew (g:=fun g=>g) (f:=fun g=>x (j+b g)) continuous_id hs.loc w n i
    exact (hl g).mono fun _ h=>congrArg (fun z=>z-x j i) h
  · unfold slopeRow
    rw [hb.comp g hg f hf,←add_assoc j (b g) (b f),hs.multiply hg hf (hx _),map_sub]
    abel
  unfold slopeRow
  rw [add_right_comm j (2^d) (b g),hsign,hsign,map_neg]
  abel

private theorem lone {l:ℕ} {u:ℕ→Geom m} (hn:l<n) (hx:∀i,l < i → u i=0)
    (s:Γ K→ℕ) (g:Γ K) (j:ℕ) (hj:l≤j) :
    skew m s n g u j=act m g (u j):=by
  rw [skew_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Nat.choose_zero_right,one_smul,add_zero]
  intro i _ hi
  rw [hx (j+i) (by omega),act_zero,smul_zero]

private theorem reduce_length (hs:Dual H t s n e) (hb:Sweep H b) (hd:Active H b s n e D)
    (ha:Bill m H b e a) {l:ℕ} (hl:l<n)
    (hz:∀j,∀g∈H,∀i,l < i → D j g i=0) :
    ∃x:Circle d→ℕ→Geom m,(∀j,Fit n e (x j)) ∧
      Active H b s n e (((2:ℕ)^a) • D-slopeRow b s n x) ∧
      ∀j,∀g∈H,∀i,l ≤ i → (((2:ℕ)^a) • D-slopeRow b s n x) j g i=0:=by
  have hv (j:Circle d) (g:Γ K) (hg:g∈H) (f:Γ K) (hf:f∈H) :
      D j (g*f) l=D j g l+act m g (D (j+b g) f l):=by
    rw [hd.law j g hg f hf,Pi.add_apply,lone hl (hz _ f hf) s g l le_rfl,add_comm]
  obtain ⟨P,hp,hπ,eq⟩:=ha (fun j g=>D j g l) hv
    (fun j g hg=>(hd.support j g hg).kill l) (fun j=>hd.loc j l)
    (fun j g hg=>congrFun (hd.anti j g hg) l)
  let y:Circle d→ℕ→Geom m:=fun j i=>if i=l then P j else 0
  have hy (j:Circle d) (i:ℕ) (hi:l < i) : y j i=0:=if_neg hi.ne'
  have hfy (j:Circle d):Fit n e (y j):=by
    refine ⟨fun i hi=>hy j i (by omega),fun i=>?_⟩
    by_cases h:i=l
    · simpa only [y,if_pos h] using hp j
    rw [show y j i=0 from if_neg h,smul_zero]
  have hsy (j:Circle d):y (j+2^d)= -y j:=by
    funext i
    by_cases h:i=l <;> simp [y,h,hπ]
  refine ⟨y,hfy,(hd.scale _).subtract (hs.active_edge hb hfy hsy),fun j g hg i hi=>?_⟩
  change (2:ℕ)^a • D j g i- (skew m s n g (y (j+b g)) i-y j i)=0
  rw [lone hl (hy _) s g i hi]
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [show y (j+b g) l=P (j+b g) from if_pos rfl,show y j l=P j from if_pos rfl,
      eq j g hg,sub_self]
  rw [hy _ i h,hy _ i h,hz j g hg i h,smul_zero,act_zero,sub_zero,sub_zero]

theorem signed_row (hs:Dual H t s n e) (hb:Sweep H b) (ha:Bill m H b e a)
    {l:ℕ} (hl:l≤n) (hd:Active H b s n e D)
    (hz:∀j,∀g∈H,∀i,l ≤ i → D j g i=0) :
    ∃x:Circle d→ℕ→Geom m,(∀j,Fit n e (x j)) ∧
      ∀j,∀g∈H,skew m s n g (x (j+b g))-x j=((2:ℕ)^(l*a)) • D j g:=by
  induction l generalizing D with
  | zero=>
    refine ⟨0,fun _=>Fit.zero,fun j g hg=>?_⟩
    have hy:D j g=0:=funext fun i=>hz j g hg i (Nat.zero_le _)
    simp only [Pi.zero_apply,hy,smul_zero,map_zero,sub_zero]
  | succ l ih=>
    obtain ⟨x,hx,hw,hw'⟩:=reduce_length hs hb hd ha (show l<n from hl) hz
    obtain ⟨y,hy,eq⟩:=ih (by omega) hw hw'
    refine ⟨fun j=>y j+((2:ℕ)^(l*a)) • x j,
      fun j=>(hy j).add ((hx j).scale _),fun j g hg=>?_⟩
    have H':=eq j g hg
    change skew m s n g (y (j+b g))-y j=
      (2:ℕ)^(l*a) • (((2:ℕ)^a) • D j g-(skew m s n g (x (j+b g))-x j)) at H'
    change skew m s n g (y (j+b g)+(2:ℕ)^(l*a) • x (j+b g))-
      (y j+(2:ℕ)^(l*a) • x j)=(2:ℕ)^(l.succ*a) • D j g
    rw [Nat.succ_mul,pow_add (2:ℕ) (l*a) a,mul_smul,map_add,map_nsmul]
    rw [smul_sub,smul_sub] at H'
    calc
      _=skew m s n g (y (j+b g))-y j+
        ((2:ℕ)^(l*a) • skew m s n g (x (j+b g))-(2:ℕ)^(l*a) • x j):=by abel
      _=_:=by rw [H',sub_add_cancel]

theorem bill_cup (hm:m≠0) (hl:m≠1) (hb:Sweep H b) (hs:Dual H t s n e)
    (hc:Active H b t n e C) (hd:Active H b s n e D)
    (ha:Bill m H b e a) {r:ℕ} (hr:n*a≤r) :
    Split H (2^e) (joint hm hl b s n e C (((2:ℕ)^r) • D)):=by
  obtain ⟨x,hx,h⟩:=signed_row hs hb ha le_rfl hd (fun j g hg=>(hd.support j g hg).tail)
  apply joint_right hm hl hb hs hc (y:=fun j=>(2:ℕ)^(r-n*a) • x j)
    (fun j=>(hx j).scale _)
  intro j g hg
  change ((2:ℕ)^r) • D j g=_
  rw [map_nsmul,←smul_sub,h j g hg,←mul_smul,←pow_add,Nat.sub_add_cancel hr]

end DotsWeil.Clock
#print axioms DotsWeil.Clock.Dual.active_edge
#print axioms DotsWeil.Clock.signed_row
#print axioms DotsWeil.Clock.bill_cup
end

/- Red 166 / DotsWeilPhase: static source joined before first elaboration. -/
/-! Concrete horizontal character, and zero of the full two-register
product off the ramified set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {d n e:ℕ}
open G5.AstraFrob G5.AstraOnePlace AstraRay AstraResidual DotsCT.Tame DotsCT.Repair

def phase (θ:H→*G5.AstraOnePlace.Dyadic) (d:ℕ) (g:Γ K) : Circle d:=
  if h:g∈H then (shave (d+1) (θ ⟨g,h⟩)).toAdd else 0

theorem phase_on (θ:H→*G5.AstraOnePlace.Dyadic) (d:ℕ) {g:Γ K} (h:g∈H) :
    phase θ d g=(shave (d+1) (θ ⟨g,h⟩)).toAdd:=dif_pos h

theorem phase_rule (oh:IsOpen (H:Set (Γ K))) (θ:H→*G5.AstraOnePlace.Dyadic) (hθ:Continuous θ) (d:ℕ) :
    Sweep H (phase θ d):=by
  refine ⟨fun g=>?_,fun g hg f hf=>?_⟩
  · by_cases hg:g∈H
    · let w:H→G5.AstraOnePlace.Digit (d+1):=fun u=>shave (d+1) (θ u)
      have hw:Continuous w:=(shave_cont _).comp hθ
      have ho:IsOpen (w ⁻¹' {w ⟨g,hg⟩}):=(isOpen_discrete _).preimage hw
      have h:=oh.isOpenMap_subtype_val _ ho
      filter_upwards [h.mem_nhds (show g∈_ from ⟨⟨g,hg⟩,rfl,rfl⟩)] with f hf
      obtain ⟨⟨f,hf⟩,he,rfl⟩:=hf
      rw [phase_on θ d hf,phase_on θ d hg]
      exact congrArg Multiplicative.toAdd (show w ⟨f,hf⟩=w ⟨g,hg⟩ from he)
    filter_upwards [(H.isClosed_of_isOpen oh).isOpen_compl.mem_nhds hg] with f hf
    rw [phase,phase,dif_neg (show f∉H from hf),dif_neg hg]
  rw [phase_on θ d (H.mul_mem hg hf),phase_on θ d hg,phase_on θ d hf]
  change (shave (d+1) (θ (⟨g,hg⟩*⟨f,hf⟩))).toAdd=_
  rw [map_mul,map_mul]
  rfl

theorem joint_flat (hm:m≠0) (hl:m≠1) (b:Γ K→Circle d) (s:Γ K→ℕ)
    (n e:ℕ) (C D:Circle d→Row m) {g:Γ K} (hg:∀j,C j g=0) (hf:∀j,D j g=0)
    (f:Γ K) : joint hm hl b s n e C D g f=1 ∧ joint hm hl b s n e C D f g=1:=by
  unfold joint
  exact ⟨prod_eq_one fun j _=>(Unramified.mix_flat hm hl s n e (C j) (D (j+b g))
      (hg j) (hf _) f).1,
    prod_eq_one fun j _=>(Unramified.mix_flat hm hl s n e (C j) (D (j+b f))
      (hg j) (hf _) f).2⟩

theorem joint_unramified (p:ℕ) [Fact p.Prime] (ho:p≠2)
    {L:Subgroup G} (oh:IsOpen (L:Set G)) (a:GI)
    {m:ℚ} (hm:placeMap (vertex p) m≠0) (hl:placeMap (vertex p) m≠1)
    {b:G→Circle d} {t s:G→ℕ} {C D:Circle d→Row m}
    (hb:Sweep L b) (hs:Dual L t s n e) (hc:Active L b t n e C) (hd:Active L b s n e D)
    (hz:∀g∈L,AtInertia p g→∀j,C j g=0 ∧ D j g=0) :
    Split (L.comap (twistedRes (vertex p) a).toMonoidHom) (2^e)
      (joint hm hl (b ∘ twistedRes (vertex p) a) (s ∘ twistedRes (vertex p) a) n e
        (fun j=>pass (vertex p) a (C j)) (fun j=>pass (vertex p) a (D j))):=by
  let U:Subgroup (Γ ℚ_[p]):=L.comap (atVertex p a).toMonoidHom
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p a).continuous
  refine Unramified.away_odd p ho U ou a (joint_cycle hm hl (hb.at_place (vertex p) a)
    (hs.at_place (vertex p) a) (hc.at_place (vertex p) a) (hd.at_place (vertex p) a)) ?_
  intro g hg he f _
  have hz' (x:Row m) (hx:x (twistedRes (vertex p) a g)=0) : pass (vertex p) a x g=0:=by
    funext j
    change twistedPoint (vertex p) a m (x (twistedRes (vertex p) a g) j)=0
    rw [hx,Pi.zero_apply,map_zero]
  exact joint_flat hm hl _ _ n e _ _
    (fun j=>hz' _ (hz (atVertex p a g) hg he j).1)
    (fun j=>hz' _ (hz (atVertex p a g) hg he j).2) f

end DotsWeil.Clock
#print axioms DotsWeil.Clock.phase_on
#print axioms DotsWeil.Clock.phase_rule
#print axioms DotsWeil.Clock.joint_flat
#print axioms DotsWeil.Clock.joint_unramified
end
