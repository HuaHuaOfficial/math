import DotsWeilSkew
import DotsWeilRaise
import DotsWeilException

/- Red 149 / DotsWeilWalls: static source joined before first elaboration. -/
/-! # Exact rows annihilate the finite-clock cup
The cochain is defined on the entire group even for a relative wall.
Descent at a twisted place uses the fixed closure map on the same curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology

section
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e:ℕ}
variable {x y z:ℕ→Geom m} {C D:Row m}
variable (hm:m≠0) (hl:m≠1)

lemma form_sub_left (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hm hl n e (x-y) z=form hm hl n e x z-form hm hl n e y z:=by
  apply eq_sub_iff_add_eq.mpr
  rw [←form_left hm hl (hx.sub hy) hy hz,sub_add_cancel]

lemma form_sub_right (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hm hl n e x (y-z)=form hm hl n e x y-form hm hl n e x z:=by
  apply eq_sub_iff_add_eq.mpr
  rw [←form_right hm hl hx (hy.sub hz) hz,sub_add_cancel]

private lemma split_of_add {B:Γ K→UnitsAdd (Ω K)}
    (hB:Loc B) (hpow:∀g∈H,(2:ℕ)^e • B g=0)
    (he:∀g∈H,∀f∈H, form hm hl n e (C g) (skew m s n g (D f))=
      B g+push g (B f)-B (g*f)) :
    Split H (2^e) (mix hm hl s n e C D):=by
  refine ⟨fun g=>(B g).toMul,fun g=>(hB g).mono fun j k=>congrArg Additive.toMul k,
    fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · rw [←times_nat,hpow g hg]
    rfl
  · exact congrArg Additive.toMul (he g hg f hf)

theorem wall_left (hs:Dual H t s n e) (hd:Ready H s n e D)
    (hx:Fit n e x) (he:∀g∈H,C g=skew m t n g x-x) :
    Split H (2^e) (mix hm hl s n e C D):=by
  refine split_of_add hm hl (B:=fun g=>form hm hl n e x (D g))
    (loc_form hm hl (x:=fun _=>x) (y:=D)
      (fun _ _=>Eventually.of_forall fun _=>rfl) hd.loc n e)
    (fun g hg=>form_root hm hl hx (hd.support g hg)) ?_
  intro g hg f hf
  have hf':=hd.support f hf
  rw [he g hg,hd.law g hg f hf,
    form_sub_left hm hl (hx.skewed t g) hx (hf'.skewed s g),
    form_right hm hl hx (hf'.skewed s g) (hd.support g hg),
    covariant hm hl hs hg hx hf']
  abel

theorem wall_right (hs:Dual H t s n e) (hc:Ready H t n e C)
    (hy:Fit n e y) (he:∀g∈H,D g=skew m s n g y-y) :
    Split H (2^e) (mix hm hl s n e C D):=by
  refine split_of_add hm hl (B:=fun g=> -form hm hl n e (C g) (skew m s n g y)) ?_ ?_ ?_
  · have b:=loc_form hm hl (x:=C) (y:=fun g=>skew m s n g y) hc.loc
      (loc_skew (g:=fun g=>g) (f:=fun _=>y) continuous_id hs.loc
        (fun _ _=>Eventually.of_forall fun _=>rfl) n) n e
    exact fun g=>(b g).mono fun j hj=>congrArg Neg.neg hj
  · intro g hg
    rw [←zero_sub,nsmul_sub,nsmul_zero,form_root hm hl (hc.support g hg) (hy.skewed s g),sub_zero]
  · intro g hg f hf
    have hf':=hc.support f hf
    have hy':=hy.skewed s f
    rw [he f hf,map_sub,hc.law g hg f hf,hs.multiply hg hf hy,
      form_sub_right hm hl (hc.support g hg) (hy'.skewed s g) (hy.skewed s g),
      form_left hm hl (hf'.skewed t g) (hc.support g hg) (hy'.skewed s g),
      covariant hm hl hs hg hf' hy',map_neg]
    abel

theorem walls (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D)
    (hw:C∈Walls m t n e ∨ D∈Walls m s n e) :
    Split H (2^e) (mix hm hl s n e C D):=by
  rcases hw with ⟨x,hx,bx,rfl⟩ | ⟨y,hy,by',rfl⟩
  · exact wall_left hm hl hs hd (x:=x) ⟨hx,bx⟩ (fun _ _=>rfl)
  · exact wall_right hm hl hs hc (y:=y) ⟨hy,by'⟩ (fun _ _=>rfl)

end

section
variable {m:ℚ} (hm:m≠0) (hl:m≠1)
variable {H:Subgroup (Γ ℚ)} {t s:Γ ℚ→ℕ} {n e:ℕ}
variable {C D:Row m}

def pass (v:Site) (a:Γ ℚ) (C:Row m) : Row (placeMap v m) :=
  fun g j=>twistedPoint v a m (C (twistedRes v a g) j)

theorem transport (v:Site) (a:Γ ℚ) (g:Γ (atSite v)) (u:ℕ→Geom m)
    (t:Γ ℚ→ℕ) (n:ℕ) (j:ℕ) :
    twistedPoint v a m (skew m t n (twistedRes v a g) u j)=
    skew (placeMap v m) (t ∘ twistedRes v a) n g (twistedPoint v a m ∘ u) j:=by
  rw [skew_apply,map_sum,skew_apply]
  refine sum_congr rfl fun l _=>?_
  rw [map_nsmul,twisted_action]
  rfl

theorem Ready.at_place (hc:Ready H t n e C) (v:Site) (a:Γ ℚ) :
    Ready (H.comap (twistedRes v a).toMonoidHom) (t ∘ twistedRes v a) n e (pass v a C):=by
  refine ⟨fun g hg=>?_,fun j g=>?_,fun g hg f hf=>?_⟩
  · have h:=hc.support (twistedRes v a g) hg
    exact ⟨fun j hj=>by rw [pass,h.tail j hj,map_zero],
      fun j=>by rw [pass,←map_nsmul,h.kill j,map_zero]⟩
  · exact (((hc.loc j).pre (twistedRes v a).continuous) g).mono
      fun f h=>congrArg (twistedPoint v a m) h
  · funext j
    rw [pass,map_mul,hc.law (twistedRes v a g) hg (twistedRes v a f) hf,
      Pi.add_apply,map_add,transport]
    rfl

theorem Dual.at_place (hs:Dual H t s n e) (v:Site) (a:Γ ℚ) :
    Dual (H.comap (twistedRes v a).toMonoidHom) (t ∘ twistedRes v a)
      (s ∘ twistedRes v a) n e:=by
  refine ⟨hs.loc.pre (twistedRes v a).continuous,
    fun g hg=>hs.opp (twistedRes v a g) hg,fun g hg f hf=>?_⟩
  simp only [Function.comp_apply,map_mul]
  exact hs.comp (twistedRes v a g) hg (twistedRes v a f) hf

theorem mix_twisted (v:Site) (a:Γ ℚ) (ht:placeMap v m≠0) (hu:placeMap v m≠1)
    (s:Γ ℚ→ℕ) (n e:ℕ) (C D:Row m) (g f:Γ (atSite v)) :
    Units.map (twistedMap v a).toMonoidHom
      (mix hm hl s n e C D (twistedRes v a g) (twistedRes v a f))=
      mix ht hu (s ∘ twistedRes v a) n e (pass v a C) (pass v a D) g f:=by
  rw [mix_prod,map_prod,mix_prod]
  refine prod_congr rfl fun j _=>?_
  rw [twisted_pair hm hl v a ht hu,transport]
  rfl

theorem mix_reciprocity {B:Site→Γ ℚ→Prop}
    (hH:IsClosed (H:Set (Γ ℚ))) (hb:Binary B H)
    (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D)
    (away_case:∀(v:Site) (a:Γ ℚ), ¬B v a →
      Split (H.comap (twistedRes v a).toMonoidHom) (2^e)
        (mix (show placeMap v m≠0 from fun h=>hm ((placeMap v).injective (h.trans (map_zero _).symm)))
          (show placeMap v m≠1 from fun h=>hl ((placeMap v).injective (h.trans (map_one _).symm)))
          (s ∘ twistedRes v a) n e (pass v a C) (pass v a D))) :
    Split H (2^e) (mix hm hl s n e C D):=by
  apply binary_powers hH hb e _ (mix_cycle hm hl hs hc hd) (mix_core hm hl hH hd C)
  intro v a hv
  have ht:placeMap v m≠0:=fun h=>hm ((placeMap v).injective (h.trans (map_zero _).symm))
  have hu:placeMap v m≠1:=fun h=>hl ((placeMap v).injective (h.trans (map_one _).symm))
  simp only [mix_twisted hm hl v a ht hu]
  exact away_case v a hv

end
end DotsWeil.Clock

#print axioms DotsWeil.Clock.wall_left
#print axioms DotsWeil.Clock.wall_right
#print axioms DotsWeil.Clock.walls
#print axioms DotsWeil.Clock.Ready.at_place
#print axioms DotsWeil.Clock.Dual.at_place
#print axioms DotsWeil.Clock.mix_twisted
#print axioms DotsWeil.Clock.mix_reciprocity
end

/- Red 150 / DotsWeilPermuted: static source joined before first elaboration. -/
/-! # The cup of two Kummer rows with a common permuted address
The primitive is a single cochain on the full group.  No transfer,
field-degree multiplier, or division by the number of addresses occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DotsWeil.Permutations
open DotsCurve DotsCurve.Tower AstraSelmer Descent Finset Filter
open scoped Classical Topology

variable {K:Type} [Field K] [CharZero K] {m:K}
variable {I:Type} [Fintype I]
variable {k:Γ K→Equiv.Perm I} {w:I→ℕ} {P Q:I→Geom m}
variable {N:ℕ}

private theorem nsmul_congr {A:Type} [AddCommGroup A] {x:A} {a b:ℕ}
    (hx:N • x=0) (he:a≡b [MOD N]) : a • x=b • x:=by
  have aux (u v:ℕ) (h:u≤v) (hd:u≡v [MOD N]) : u • x=v • x:=by
    obtain ⟨c,hc⟩:=(Nat.modEq_iff_dvd' h).mp hd
    rw [show v=u+(v-u) from (Nat.add_sub_of_le h).symm,add_smul,hc,
      Nat.mul_comm,mul_smul,hx,smul_zero,add_zero]
  exact (le_total a b).elim (fun h=>aux _ _ h he) (fun h=>(aux _ _ h he.symm).symm)

lemma weighted {B:Γ K→I→UnitsAdd (Ω K)}
    (hb:∀g i,N • B g i=0) (hw:∀g i,w (k g i)≡w i [MOD N]) (g f:Γ K) :
    ∑ i,w i • push g (B f (k g i))=push g (∑ i,w i • B f i):=by
  rw [map_sum,←Equiv.sum_comp (k g) (fun i=>push g (w i • B f i))]
  refine sum_congr rfl fun i _=>?_
  rw [←map_nsmul,nsmul_congr (hb f (k g i)) (hw g i)]

theorem sum_split {B:Γ K→I→UnitsAdd (Ω K)}
    {r:Γ K→Γ K→I→UnitsAdd (Ω K)}
    (hb:∀g i,N • B g i=0) (hc:∀i,Loc (fun g=>B g i))
    (hw:∀g i,w (k g i)≡w i [MOD N])
    (hd:∀g h i,r g h i=B g i+push g (B h (k g i))-B (g*h) i) :
    Split ⊤ N (fun g h=>∏ i,(r g h i).toMul^(w i)):=by
  refine ⟨fun g=>(∑ i,w i • B g i).toMul,?_,fun g _=>⟨?_,fun h _=>?_⟩⟩
  · intro g
    have he:∀ᶠ f:Γ K in 𝓝 g, ∀i,B f i=B g i:=
      eventually_all.mpr fun i=>hc i g
    exact he.mono fun f h=>congrArg Additive.toMul
      (sum_congr rfl fun i _=>congrArg (fun z=>w i • z) (h i))
  · change (∑ i,w i • B g i).toMul^N=1
    rw [toMul_sum,←Finset.prod_pow]
    refine prod_eq_one fun i _=>?_
    rw [←times_nat,←mul_nsmul,Nat.mul_comm,mul_nsmul,hb,nsmul_zero]
    rfl
  · have he:∑ i,w i • r g h i=(∑ i,w i • B g i)+
        push g (∑ i,w i • B h i)-(∑ i,w i • B (g*h) i):=by
      simp only [hd,nsmul_sub,nsmul_add,sum_sub_distrib,sum_add_distrib]
      rw [weighted hb hw g h]
    calc
      _=(∑ i,w i • r g h i).toMul:=by
        rw [toMul_sum]
        exact prod_congr rfl fun i _=>(times_nat _ _).symm
      _=_:=congrArg Additive.toMul he

variable (hm:m≠0) (hl:m≠1)

def fiber (N:ℕ) (P Q:I→Geom m) (r:I→UnitsAdd (Ω K)) (k:Γ K→Equiv.Perm I)
    (g:Γ K) (i:I) :=
  (native hm hl).aux N (P i) (Q i) (actHom m g (P (k g i))) (actHom m g (Q (k g i)))+
    r i-push g (r (k g i))

variable {r:I→UnitsAdd (Ω K)}

lemma fiber_loc (hL:Loc k) (P Q:I→Geom m) (N:ℕ) (r:I→UnitsAdd (Ω K)) (i:I) :
    Loc (fun g=>fiber hm hl N P Q r k g i):=by
  intro g
  have hp (x:Geom m) : ∀ᶠ f:Γ K in 𝓝 g,actHom m f x=actHom m g x:=by
    filter_upwards [cocycle_locally_constant (AstraSelmer.boundary m x) g] with f hf
    change actHom m f x-x=actHom m g x-x at hf
    exact sub_left_inj.mp hf
  have hr:∀ᶠ f:Γ K in 𝓝 g,push f (r (k g i))=push g (r (k g i)):=
    (constant_scalar (r (k g i)).toMul g).mono fun _ h=>congrArg Additive.ofMul h
  filter_upwards [hL g,hp (P (k g i)),hp (Q (k g i)),hr] with f hk ep eq er
  simp only [fiber,hk,ep,eq,er]

lemma fiber_killed (hn:Even N) (hr:∀i,N • r i=(native hm hl).prim N (P i) (Q i))
    (hp:∀g i,N • actHom m g (P (k g i))=N • P i)
    (hq:∀g i,N • actHom m g (Q (k g i))=N • Q i)
    (g:Γ K) (i:I) : N • fiber hm hl N P Q r k g i=0:=by
  rw [fiber,nsmul_sub,nsmul_add,Symbols.aux_pow _ hn (hp g i) (hq g i),←map_nsmul,
    hr,hr,(natural_act hm hl g).prim]
  abel

lemma fiber_delta (hn:Even N)
    (hk:∀g h i,k (g*h) i=k h (k g i))
    (hp:∀g i,N • actHom m g (P (k g i))=N • P i)
    (hq:∀g i,N • actHom m g (Q (k g i))=N • Q i)
    (r:I→UnitsAdd (Ω K)) (g h:Γ K) (i:I) :
    (native hm hl).pair N (act m g (P (k g i))-P i)
        (act m g (act m h (Q (k h (k g i)))-Q (k g i)))=
      fiber hm hl N P Q r k g i+push g (fiber hm hl N P Q r k h (k g i))-
        fiber hm hl N P Q r k (g*h) i:=by
  have hq':N • actHom m g (actHom m h (Q (k h (k g i))))=N • actHom m g (Q (k g i)):=by
    rw [←map_nsmul,hq,map_nsmul]
  have ea (T:Geom m):actHom m (g*h) T=actHom m g (actHom m h T):=act_mul _ _ _
  have ep (x:UnitsAdd (Ω K)):push (g*h) x=push g (push h x):=by
    apply scalar_inj
    rfl
  change (native hm hl).pair N (actHom m g (P (k g i))-P i)
        (actHom m g (actHom m h (Q (k h (k g i)))-Q (k g i)))=_
  rw [map_sub,←(native hm hl).aux_delta (p'':=actHom m g (actHom m h (P (k h (k g i)))))
    (q:=Q i) hn (hp g i) hq']
  simp only [fiber,hk,ea,ep,map_sub,map_add,(natural_act hm hl g).aux]
  abel

theorem permuted_cup (k:Γ K→Equiv.Perm I) (hL:Loc k)
    (hk:∀g h i,k (g*h) i=k h (k g i))
    (e:ℕ) (w:I→ℕ) (hw:∀g i,w (k g i)≡w i [MOD (2:ℕ)^e])
    (P Q:I→Geom m)
    (hp:∀g i,(2:ℕ)^e • (act m g (P (k g i))-P i)=0)
    (hq:∀g i,(2:ℕ)^e • (act m g (Q (k g i))-Q i)=0) :
    Split ⊤ (2^e) (fun g h=>∏ i,pairing hm hl e
        (act m g (P (k g i))-P i) (act m g (act m h (Q (k h (k g i)))-Q (k g i)))^(w i)):=by
  cases e with
  | zero=>
    exact ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun _ _=>⟨by simp,
      fun _ _=>by simp [Descent.boundary]⟩⟩
  | succ e=>
    let N:ℕ:=2^(e+1)
    have hn:Even N:=dyadic_even e
    choose r hr using fun i:I=>unit_divides (show 0<N from pow_pos (by decide) _)
      ((native hm hl).prim N (P i) (Q i))
    have p (g:Γ K) (i:I):N • actHom m g (P (k g i))=N • P i:=
      sub_eq_zero.mp ((smul_sub _ _ _).symm.trans (hp g i))
    have q (g:Γ K) (i:I):N • actHom m g (Q (k g i))=N • Q i:=
      sub_eq_zero.mp ((smul_sub _ _ _).symm.trans (hq g i))
    exact sum_split (r:=fun g h i=>(native hm hl).pair N
        (act m g (P (k g i))-P i) (act m g (act m h (Q (k h (k g i)))-Q (k g i))))
      (fiber_killed hm hl hn hr p q) (fiber_loc hm hl hL P Q N r) hw
      (fiber_delta hm hl hn hk p q r)

end DotsWeil.Permutations

#print axioms DotsWeil.Permutations.sum_split
#print axioms DotsWeil.Permutations.fiber_killed
#print axioms DotsWeil.Permutations.fiber_delta
#print axioms DotsWeil.Permutations.permuted_cup
end

/- Red 151 / DotsWeilLow: static source joined before first elaboration. -/
/-! # The lower end of a clock convolution, without any further loss
Only the indices 1,...,n of C vanish.  The other row D can have
arbitrary lower coefficients; its top is the genuine Kummer test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent Dyadic
open DotsCT.LocalTwo
open scoped Classical Topology
local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
variable {t s:Γ F→ℕ} {e n:ℕ} {C D:Row m}

theorem low_cycle (hc:Ready ⊤ t (n+1) e C)
    (hz:∀g i,0 < i → i ≤ n → C g i=0) :
    ∃x:ZOne m, (∀g,x.val g=C g 0) ∧ Killed e x:=by
  have ec (g f:Γ F):C (g*f) 0=act m g (C f 0)+C g 0:=by
    rw [hc.law g trivial f trivial,Pi.add_apply,skew_apply,
      sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [Nat.choose_zero_right,one_smul,zero_add]
    intro i hi ht
    rw [zero_add,hz f i (Nat.pos_of_ne_zero ht) (Nat.le_of_lt_succ (mem_range.mp hi)),
      act_zero,smul_zero]
  refine ⟨⟨fun g=>C g 0,ec,?_⟩,fun g=>rfl,fun g=>(hc.support g trivial).kill 0⟩
  have h:=ec 1 1
  rw [one_mul,act_one] at h
  have h₀:C 1 0=0:=add_left_cancel (h.symm.trans (add_zero _).symm)
  exact (hc.loc 0 1).mono fun g hg=>hg.trans h₀

theorem low_mix (hd:Ready ⊤ s (n+1) e D)
    (hz:∀g i,0 < i → i ≤ n → C g i=0) (g f:Γ F) :
    mix hm hl s (n+1) e C D g f=pairing hm hl e (C g 0) (act m g (D f n)):=by
  rw [mix_prod,prod_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [show n+1-1-0=n by omega,skew_head s (hd.support f trivial).tail]
  intro i hi ht
  rw [hz g i (Nat.pos_of_ne_zero ht) (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [pairing_flip,pairing,Symbols.at_null]
  change (1:(Ω F)ˣ)⁻¹=1
  exact inv_one

theorem low_single (hc:Ready ⊤ t (n+1) e C) (hd:Ready ⊤ s (n+1) e D)
    (hz:∀g i,0 < i → i ≤ n → C g i=0) (hs:Split ⊤ (2^e) (mix hm hl s (n+1) e C D))
    (h4:(1-m).valuation=4) {L:Points m→+F} (hL:IsQLog L)
    {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom m} (he:((2:ℕ)^e) • P=base m U) (hP:∀g,D g n=act m g P-P) :
    ∃ R:Geom m,∀g,((2:ℕ)^(j+3)) • C g 0=act m g R-R:=by
  obtain ⟨x,hx,hk⟩:=low_cycle hc hz
  have ht:Tested hm hl e x P:=by
    have eq:mix hm hl s (n+1) e C D=
        (fun g f=>pairing hm hl e (x.val g) (act m g (act m f P-P))):=by
      funext g f
      rw [low_mix hm hl hd hz,hx,hP]
    rw [eq] at hs
    exact hs
  obtain ⟨R,hR⟩:=Dyadic.single hm hl h4 hL hk hj he ht
  refine ⟨R,fun g=>?_⟩
  rw [←hx]
  exact (congrFun (congrArg Subtype.val hR) g).symm

end DotsWeil.Clock

#print axioms DotsWeil.Clock.low_cycle
#print axioms DotsWeil.Clock.low_mix
#print axioms DotsWeil.Clock.low_single
end
