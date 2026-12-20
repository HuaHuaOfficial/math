import ReciprocalSums.Descent.LocalAugment
import ReciprocalSums.WeilPairing.Low

/-! The antidiagonal Weil form is the genuine permutation pairing
weighted by the sum of the two addresses, not a formal convolution
with arbitrary Kummer entries.  Both roots live in the same closure. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer Finset
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.Permutations
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} {n e h:ℕ}
variable {x y:ℕ→Geom m} {P Q:Geom m}

lemma fit_tip (n:ℕ) (hp:(2:ℕ)^e • P=0) : Fit n e (tip n P):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [tip_apply,if_neg (by omega)]
  rw [←Pi.smul_apply,←map_nsmul,hp,map_zero]
  rfl

lemma fit_atom (n a:ℕ) (hp:(2:ℕ)^e • P=0) : Fit n e (atom n a P):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [atom_at,if_neg (not_lt.mpr hj)]
  rw [←Pi.smul_apply,←map_nsmul,hp,map_zero]
  rfl

lemma fit_sum {I:Type} (S:Finset I) (u:I→ℕ→Geom m) (hu:∀i,Fit n e (u i)) :
    Fit n e (∑i∈S,u i):=by
  induction S using Finset.induction_on with
  | empty=>rw [sum_empty];exact Fit.zero
  | @insert i S hi ih=>rw [sum_insert hi];exact (hu i).add ih

lemma turn_power (hx:Fit (n+1) e x) (a:ℕ) :
    turn (n+1) a x=((1+shift (Geom m))^a) x:=by
  have ht:((shift (Geom m))^(n+1)) x = 0 := by
    funext j
    rw [shifted,hx.tail _ (by omega)]
    rfl
  rw [Artin.clip _ _ ht _]
  funext j
  rw [turn,Finset.sum_apply]
  simp only [Pi.smul_apply,shifted]

variable (hm:m≠0) (hl:m≠1)

lemma pair_times (hp:(2:ℕ)^e • P=0) (hq:(2:ℕ)^e • Q=0) (a:ℕ) :
    pairing hm hl e P (a • Q)=pairing hm hl e P Q^a:=by
  induction a with
  | zero=>rw [zero_smul,pow_zero,pairing,Symbols.at_null];rfl
  | succ a ih=>
    rw [succ_nsmul,bi_right hm hl (a:=e) hp (by rw [smul_comm,hq,smul_zero]) hq,
      ih,pow_succ]

lemma pair_atom (hh:e+(n+1)≤h) (i j:Index h) (hp:(2:ℕ)^e • P=0)
    (hq:(2:ℕ)^e • Q=0) :
    (form hm hl (n+1) e (atom (n+1) i.val P) (atom (n+1) j.val Q)).toMul=
      pairing hm hl e P Q^((i+j).val.choose n):=by
  have hp':atom (n+1) i.val P=turn (n+1) i.val (tip (n+1) P):=
    (turn_power (fit_tip _ hp) _).symm
  have he:turn (n+1) i.val (atom (n+1) j.val Q)=atom (n+1) (i+j).val Q:=by
    rw [turn_power (fit_atom _ _ hq),←atom_reindex hh hq j i.val,
      ZMod.natCast_zmod_val,add_comm j i]
  rw [hp',adjoint hm hl (fit_tip _ hp) (fit_atom _ _ hq),he,form,
    sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp only [tip_apply,↓reduceIte,Nat.add_sub_cancel,tsub_self,atom_at,Nat.succ_pos,Nat.lt_succ_self,tsub_zero]
    exact pair_times hm hl hp hq _
  intro t _ ht
  rw [tip_apply,if_neg (by omega),pairing_flip,pairing,Symbols.at_null]
  simp

lemma left_sum {I:Type} (S:Finset I) (u:I→ℕ→Geom m) (hu:∀i,Fit n e (u i)) (hy:Fit n e y) :
    form hm hl n e (∑i∈S,u i) y=∑i∈S,form hm hl n e (u i) y:=by
  induction S using Finset.induction_on with
  | empty=>
    rw [sum_empty,sum_empty]
    have he:=form_left hm hl Fit.zero Fit.zero hy
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero _).trans he)).symm
  | @insert i S hi ih=>
    rw [sum_insert hi,sum_insert hi,form_left hm hl (hu i) (fit_sum S u hu) hy,ih]

lemma right_sum {I:Type} (S:Finset I) (u:I→ℕ→Geom m) (hu:∀i,Fit n e (u i)) (hx:Fit n e x) :
    form hm hl n e x (∑i∈S,u i)=∑i∈S,form hm hl n e x (u i):=by
  induction S using Finset.induction_on with
  | empty=>
    rw [sum_empty,sum_empty]
    have he:=form_right hm hl hx Fit.zero Fit.zero
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero _).trans he)).symm
  | @insert i S hi ih=>
    rw [sum_insert hi,sum_insert hi,form_right hm hl hx (hu i) (fit_sum S u hu),ih]

theorem form_read (hh:e+(n+1)≤h) (v w:Index h→Geom m) (hv:∀i,(2:ℕ)^e • v i=0)
    (hw:∀i,(2:ℕ)^e • w i=0) :
    (form hm hl (n+1) e (read (n+1) v) (read (n+1) w)).toMul=
      ∏i:Index h×Index h,pairing hm hl e (v i.1) (w i.2)^((i.1+i.2).val.choose n):=by
  let u:=fun i:Index h=>atom (n+1) i.val (v i)
  let z:=fun i:Index h=>atom (n+1) i.val (w i)
  have hu:∀i,Fit (n+1) e (u i):=fun i=>fit_atom _ _ (hv i)
  have hz:∀i,Fit (n+1) e (z i):=fun i=>fit_atom _ _ (hw i)
  change (form hm hl (n+1) e (∑i,u i) (∑j,z j)).toMul=_
  rw [left_sum hm hl univ u hu (fit_sum univ z hz),toMul_sum,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _=>?_
  rw [right_sum hm hl univ z hz (hu i),toMul_sum]
  exact prod_congr rfl fun j _=>pair_atom hm hl hh i j (hv i) (hw j)

theorem skew_read (s:Γ K→ℕ) (σ:Γ K) (hh:e+n≤h) {v:Index h→Geom m}
    (hv:∀i,(2:ℕ)^e • v i=0) :
    skew m s n σ (read n v)=read n (pull (s σ:Index h) (actHom m σ ∘ v)):=by
  have hs:∀i,(2:ℕ)^e • (actHom m σ ∘ v) i=0:=by
    intro i
    rw [Function.comp_apply,←map_nsmul,hv,map_zero]
  rw [read_pull hh hs,read_map,change_clock s n σ (fun _ hj=>read_limit v hj)]

theorem mix_paint (hh:e+(n+1)≤h) (t s:Γ K→ℕ)
    (ht:Loc t) (hs:Loc s)
    (ht':∀g f:Γ K,(t (g*f):Index h)=t g+t f)
    (hs':∀g f:Γ K,(s (g*f):Index h)=s g+s f)
    (ho:∀g:Γ K,(t g:Index h)+s g=0)
    {P Q:Index h→Geom m}
    (hp:∀g i,(2:ℕ)^e • charge m t h g P i=0)
    (hq:∀g i,(2:ℕ)^e • charge m s h g Q i=0) :
    Split ⊤ (2^e) (mix hm hl s (n+1) e (paint m t h (n+1) P) (paint m s h (n+1) Q)):=by
  let I:=Index h×Index h
  let k:=fun g:Γ K=>Equiv.prodCongr (Equiv.subRight (t g:Index h)) (Equiv.subRight (s g:Index h))
  have hL:Loc k:=by
    intro g
    filter_upwards [ht g,hs g] with f h1 h2
    unfold k
    rw [h1,h2]
  have hk:∀g f i,k (g*f) i=k f (k g i):=by
    intro g f i
    change (i.1-(t (g*f):Index h), i.2-(s (g*f):Index h))=(_, _)
    rw [ht',hs',←sub_sub,←sub_sub]
    rfl
  let w:=fun i:I=>(i.1+i.2).val.choose n
  have hw:∀g i,w (k g i)≡w i [MOD (2:ℕ)^e]:=by
    intro g i
    have eq:i.1-(t g:Index h)+(i.2-(s g:Index h))=i.1+i.2:=by
      rw [sub_add_sub_comm,ho,sub_zero]
    rw [show w (k g i)=w i from congrArg (fun j:Index h=>j.val.choose n) eq]
  have hr:=permuted_cup hm hl k hL hk e w hw
    (fun i=>P i.1) (fun i=>Q i.2) (fun g i=>hp g i.1) (fun g i=>hq g i.2)
  convert hr using 1
  funext g f
  let v:=charge m t h g P
  let u:=charge m s h f Q
  let y:=pull (s g:Index h) (actHom m g ∘ u)
  have hy:∀i,(2:ℕ)^e • y i=0:=by
    intro i
    change (2:ℕ)^e • actHom m g (charge m s h f Q (i-s g))=0
    rw [←map_nsmul,hq,map_zero]
  change (form hm hl (n+1) e (read (n+1) v)
    (skew m s (n+1) g (read (n+1) u))).toMul=_
  rw [skew_read s g hh (hq f)]
  exact form_read hm hl hh v y (hp g) hy

end ReciprocalSums.DescentCohomology.Bank.FiniteRow

namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer FiniteRow Filter
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {e h n:ℕ} {t s:G→*Multiplicative (Index h)} {x y:Row (m:k)}

theorem clock_loc (ht:IsLocallyConstant t) : Loc (clock t):=by
  intro g
  have h0:∀ᶠf in 𝓝 g,t f=t g:=(ht.isOpen_fiber (t g)).mem_nhds rfl
  exact h0.mono fun f e=>congrArg (fun z:Multiplicative (Index h)=>z.toAdd.val) e

theorem clock_sum (t:G→*Multiplicative (Index h)) (g f:G) :
    (clock t (g*f):Index h)=clock t g+clock t f:=by
  simp only [clock,ZMod.natCast_zmod_val,map_mul]
  rfl

theorem Native.orthogonal (hm:(m:k)≠0) (hl:(m:k)≠1) (hh:e+(n+1)≤h)
    (ht:IsLocallyConstant t) (hs:IsLocallyConstant s)
    (ho:∀g,(t g).toAdd+(s g).toAdd=0)
    (hx:x∈Native m (clock t) h (n+1) e) (hy:y∈Native m (clock s) h (n+1) e) :
    Split ⊤ (2^e) (mix hm hl (clock s) (n+1) e x y):=by
  obtain ⟨P,hP,rfl⟩:=hx
  obtain ⟨Q,hQ,rfl⟩:=hy
  refine mix_paint hm hl hh _ _ (clock_loc ht) (clock_loc hs) (clock_sum t) (clock_sum s) ?_ hP.1 hQ.1
  intro g
  simpa only [clock,ZMod.natCast_zmod_val] using ho g

end ReciprocalSums.DescentCohomology.Bank
end

/-! Local testing of a full opposite-clock row.  A receipt at one
width is paid by a fixed power of two independent of precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer Finset Filter
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology

variable {K:Type} [Field K] [CharZero K] {m:K} {n e h b:ℕ}
variable {t s:Γ K→ℕ} {C D:Row m}

lemma fit_read (n:ℕ) {u:Index h→Geom m} (hu:∀i,(2:ℕ)^e • u i=0) :
    Fit n e (read n u):=by
  refine ⟨fun _ h=>read_limit u h,fun j=>?_⟩
  rw [←Pi.smul_apply,←map_nsmul,show (2:ℕ)^e • u=0 from funext hu,map_zero]
  rfl

theorem ready_paint (hh:e+n≤h) (ht:Loc t)
    (ht':∀g f:Γ K,(t (g*f):Index h)=t g+t f)
    {P:Index h→Geom m} (hp:∀g i,(2:ℕ)^e • charge m t h g P i=0) :
    Ready ⊤ t n e (paint m t h n P):=by
  refine ⟨fun g _=>fit_read n (hp g),?_,?_⟩
  · intro j g
    have hL:∀ᶠ f in 𝓝 g,∀i:Index h, act m f (P i)=act m g (P i):=
      eventually_all.mpr (fun i=>loc_act (P i) g)
    filter_upwards [ht g,hL] with f he hl
    have hv:charge m t h f P=charge m t h g P:=by
      funext i
      change act m f (P (i-t f))-P i=act m g (P (i-t g))-P i
      rw [he,hl]
    exact congrArg (fun v=>read n v j) hv
  intro g _ f _
  change read n (charge m t h (g*f) P)=
    skew m t n g (read n (charge m t h f P))+read n (charge m t h g P)
  rw [skew_read t g hh (hp f),←map_add]
  congr 1
  funext i
  change act m (g*f) (P (i-t (g*f)))-P i=
    actHom m g (act m f (P (i-t g-t f))-P (i-t g))+
      (act m g (P (i-t g))-P i)
  rw [ht',←sub_sub,map_sub,act_mul]
  change _=(act m g (act m f (P (i-t g-t f)))-act m g (P (i-t g)))+_
  abel

lemma scaled_ready (hc:Ready ⊤ t n e C) (l:ℕ) : Ready ⊤ t n e (l • C):=by
  refine ⟨fun g hg=>⟨fun i hi=>?_,fun i=>?_⟩,?_,?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,(hc.support g hg).tail _ hi,smul_zero]
  · rw [Pi.smul_apply,Pi.smul_apply,smul_comm,(hc.support g hg).kill,smul_zero]
  · exact fun i g=>(hc.loc i g).mono fun f h=>congrArg (fun y=>l • y) h
  intro g hg f hf
  rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,hc.law g hg f hf,smul_add,map_nsmul]

lemma minus_ready (hc:Ready ⊤ t n e C) (hd:Ready ⊤ t n e D) :
    Ready ⊤ t n e (C-D):=by
  refine ⟨fun g hg=>(hc.support g hg).sub (hd.support g hg),?_,?_⟩
  · intro i g
    filter_upwards [hc.loc i g,hd.loc i g] with f h h'
    exact congrArg₂ (·-·) h h'
  intro g hg f hf
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hc.law g hg f hf,hd.law g hg f hf,map_sub]
  abel

lemma moved_ready (hc:Ready ⊤ t n e C) (a:ℕ) :
    Ready ⊤ t n e (move m a C):=by
  refine ⟨fun g hg=>⟨fun i hi=>(hc.support g hg).tail _ (by omega),
    fun i=>(hc.support g hg).kill (i+a)⟩,fun i=>hc.loc (i+a),?_⟩
  intro g hg f hf
  funext i
  change C (g*f) (i+a)=skew m t n g (fun j=>C f (j+a)) i+C g (i+a)
  rw [hc.law g hg f hf,Pi.add_apply]
  simp only [skew_apply,add_right_comm i a]

lemma test_power {F:Γ K→Γ K→(Ω K)ˣ} (hF:Split ⊤ (2^e) F) (a:ℕ) :
    Split ⊤ (2^e) (fun g f=>F g f^a):=by
  obtain ⟨b,hb,he⟩:=hF
  refine ⟨fun g=>b g^a,fun g=>(hb g).mono fun f h=>congrArg (fun z:(Ω K)ˣ=>z^a) h,
    fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · rw [←pow_mul,mul_comm,pow_mul,(he g hg).1,one_pow]
  dsimp only
  rw [(he g hg).2 f hf,d_pow]

lemma test_div {F R:Γ K→Γ K→(Ω K)ˣ} (hF:Split ⊤ (2^e) F) (hR:Split ⊤ (2^e) R) :
    Split ⊤ (2^e) (fun g f=>F g f/R g f):=by
  obtain ⟨b,hb,he⟩:=hF
  obtain ⟨a,ha,h'⟩:=hR
  refine ⟨fun g=>b g/a g,?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · intro g
    filter_upwards [hb g,ha g] with f h k
    exact congrArg₂ (·/·) h k
  · rw [div_pow,(he g hg).1,(h' g hg).1,div_one]
  dsimp only
  rw [(he g hg).2 f hf,(h' g hg).2 f hf,d_div]

variable (hm:m≠0) (hl:m≠1)

def Against (s:Γ K→ℕ) (n e:ℕ) (D C:Row m) : Prop :=
  ∀ b:ℕ,Split ⊤ (2^e) (mix hm hl s n e (move m b C) D)

lemma scaled_test (hc:Ready ⊤ t n e C) (hd:Ready ⊤ s n e D)
    (hx:Against hm hl s n e D C) (l:ℕ) : Against hm hl s n e D (l • C):=by
  intro b
  induction l with
  | zero =>
    rw [zero_smul,map_zero]
    have hz:mix hm hl s n e 0 D=(fun g f=>(mix hm hl s n e (move m b C) D g f)^0):=by
      funext g f
      rw [mix,Pi.zero_apply,pow_zero,form,sum_eq_zero]
      · rfl
      intro i _
      rw [Pi.zero_apply,pairing_flip,pairing,Symbols.at_null]
      simp
    rw [hz]
    exact test_power (hx b) 0
  | succ l ih =>
    have hp:mix hm hl s n e (move m b ((l+1) • C)) D=
        (fun g f=>mix hm hl s n e (move m b (l • C)) D g f * mix hm hl s n e (move m b C) D g f):=by
      funext g f
      rw [succ_nsmul,map_add,mix,Pi.add_apply,
        form_left hm hl ((moved_ready (scaled_ready hc l) b).support g trivial)
          ((moved_ready hc b).support g trivial) ((hd.support f trivial).skewed s g)]
      rfl
    rw [hp]
    obtain ⟨v,hv,hv'⟩:=ih
    obtain ⟨u,hu,hu'⟩:=hx b
    refine ⟨fun g=>v g*u g,?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
    · intro g
      filter_upwards [hv g,hu g] with f h k
      exact congrArg₂ (·*·) h k
    · rw [mul_pow,(hv' g hg).1,(hu' g hg).1,mul_one]
    dsimp only
    rw [(hv' g hg).2 f hf,(hu' g hg).2 f hf,d_mul]

lemma minus_test {X:Row m} (hc:Ready ⊤ t n e C) (hx:Ready ⊤ t n e X)
    (hd:Ready ⊤ s n e D) (hC:Against hm hl s n e D C) (hX:Against hm hl s n e D X) :
    Against hm hl s n e D (C-X):=by
  intro b
  have he:mix hm hl s n e (move m b (C-X)) D=
      (fun g f=>mix hm hl s n e (move m b C) D g f/mix hm hl s n e (move m b X) D g f):=by
    funext g f
    rw [map_sub,mix,Pi.sub_apply,form_sub_left hm hl ((moved_ready hc b).support g trivial)
      ((moved_ready hx b).support g trivial) ((hd.support f trivial).skewed s g)]
    rfl
  rw [he]
  exact test_div (hC b) (hX b)

end ReciprocalSums.DescentCohomology.Bank.FiniteRow

namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent FiniteRow
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K n e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {C D:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)

theorem Native.ready (hh:e+n≤h) (ht:IsLocallyConstant t) (hy:C∈Native m (clock t) h n e) :
    Ready ⊤ (clock t) n e C:=by
  obtain ⟨P,hp,rfl⟩:=hy
  exact ready_paint hh (clock_loc ht) (clock_sum t) hp.1

theorem Native.tests (hh:e+(n+1)≤h) (ht:IsLocallyConstant t) (hu:IsLocallyConstant u)
    (ho:∀g,(t g).toAdd+(u g).toAdd=0)
    (hx:C∈Native m (clock t) h (n+1) e) (hy:D∈Native m (clock u) h (n+1) e) :
    Against hm hl (clock u) (n+1) e D C:=
  fun b=>Native.orthogonal hm hl hh ht hu ho (Native.step hx hh b) hy

/-- The only required lower bound is on the top entry of the test row.
After clearing it, the next obstruction is represented by a strictly
shorter row. Charge at most 2^(j+7) per occupied coefficient. -/
theorem Native.recognize (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hc:Ready ⊤ (clock t) (n+1) e C) (hd:D∈Native m (clock u) h (n+1) e)
    (hx:Against hm hl (clock u) (n+1) e D C)
    (h4:(1-(m:k)).valuation=4) {L:Points (m:k)→+k} (hL:IsQLog L)
    {U:Points (m:k)} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom (m:k)} (he:((2:ℕ)^e) • P=base (m:k) U)
    (hP:∀g,D g n=act (m:k) g P-P)
    (b:ℕ) (hb:b≤n+1) (hc':∀σ i,b ≤ i→C σ i=0) :
    (2:ℕ)^((j+7)*b) • C∈Native m (clock t) h (n+1) e:=by
  have hD:=Native.ready hh hu hd
  induction b generalizing C with
  | zero =>
    rw [show C=0 from funext fun σ=>funext fun i=>hc' σ i (by omega),smul_zero]
    exact AddSubgroup.zero_mem _
  | succ b ih =>
    obtain ⟨R,hR⟩:=low_single hm hl (moved_ready hc b) hD
      (fun σ i hi _=>hc' σ (i+b) (by omega)) (hx b) h4 hL hj he hP
    have hq:∀σ,act (m:k) σ ((2:ℕ)^e • R)=(2:ℕ)^e • R:=by
      intro σ
      change actHom (m:k) σ _=_
      rw [map_nsmul,←sub_eq_zero,←smul_sub,
        show actHom (m:k) σ R-R=(2:ℕ)^(j+3) • move (m:k) b C σ 0 from (hR σ).symm,
        smul_comm,((moved_ready hc b).support σ trivial).kill,smul_zero]
    obtain ⟨Q,hQ⟩:=(act_fixed _).mp hq
    obtain ⟨Y,hY,hY'⟩:=Native.lift_head s hg ht hi hZ b hQ.symm
    have H:=Native.mono m (clock t) hb hh hY
    let p:ℕ:=2^(j+7)
    have hz:∀σ i,b ≤ i→(p • C-Y) σ i=0:=by
      intro σ i hi'
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
      rcases hi'.eq_or_lt with he'|h'
      · subst i
        rw [hY',←hR,show move (m:k) b C σ 0=C σ b by
            change C σ (0+b)=_;rw [zero_add],←mul_smul,
            show 16*(2:ℕ)^(j+3)=p from by unfold p;rw [show j+7=4+(j+3) by omega,pow_add (2:ℕ) 4 (j+3)] <;> rfl,
            sub_self]
      rw [hc' σ _ h',smul_zero,Native.tail hY σ i h',sub_zero]
    have HY:=Native.ready hh ht H
    have Hx:=minus_test hm hl (scaled_ready hc p) HY hD (scaled_test hm hl hc hD hx p)
      (Native.tests hm hl hh ht hu ho H hd)
    have hq':=ih (minus_ready (scaled_ready hc p) HY) Hx (by omega) hz
    rw [smul_sub] at hq'
    rw [Nat.mul_succ,pow_add,mul_smul]
    have finish:=(Native _ _ _ _ _).add_mem hq'
      ((Native _ _ _ _ _).nsmul_mem H ((2:ℕ)^((j+7)*b)))
    rw [sub_add_cancel] at finish
    exact finish

end ReciprocalSums.DescentCohomology.Bank
