import ReciprocalSums.Descent.LocalOrthogonal
import ReciprocalSums.Descent.LocalTransfer
import ReciprocalSums.WeilPairing.Labels

/-! A single generator of the genuine dyadic Kummer line suffices
at all precisions. Thus the number of singular classes at width b
is at most 2^(e*b), after a fixed cost 2^(6*b) independent of e
and independent of the height of the clock. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer Finset Filter
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.Dyadic LocalTwo
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:k} {n b e h:ℕ} {t:G→ℕ}

theorem four_labels (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    {I:Type} (x:I→ZOne m) (hx:∀i,Killed e (x i)) :
    ∃φ:I→Fin (2^e),∀i j,φ i=φ j→
      ∃R:Geom m, ReciprocalSums.Selmer.boundary m R=(4:ℕ) • (x i-x j):=by
  obtain ⟨U,hU⟩:=exists_odd hm hl h4
  obtain ⟨l,hl'⟩:=line_integral hm hl h4 hU
  let X:=geometric_half hm hl
  let P:=Receiver.CM.AxisPair.Integral.halves X (base m U) e
  have he:((2:ℕ)^e) • P=base m U:=Receiver.CM.AxisPair.Integral.many X _ e
  have hp:Stable e P:=by intro g;rw [he,act_base]
  obtain ⟨φ,hφ⟩:=fixed_labels hm hl Binary.Local.two_labels x hx hp
  refine ⟨φ,fun i j h=>?_⟩
  have hc:Killed e (x i-x j):=by rw [killed_iff,smul_sub,killed_iff.mp (hx i),killed_iff.mp (hx j),sub_self]
  have hd:Killed e ((4:ℕ) • (x i-x j)):=by
    rw [killed_iff,smul_comm,killed_iff.mp hc,smul_zero]
  apply sufficient hm hl h4 hd
  intro Q hq
  obtain ⟨V,hV⟩:=(act_fixed (((2:ℕ)^e) • Q)).mp hq
  let a:=l (linePoint hm hl V)
  have ha:linePoint hm hl V=a • linePoint hm hl U:=by
    apply l.injective
    rw [map_smul,hl',smul_eq_mul,mul_one]
  obtain ⟨T,hT⟩:=line_saturation hm hl h4 ha e
  apply pull_test hm hl hc hq (4:ℕ)
  apply congruent_test hm hl hc hp (hφ i j h) (4*a.appr e) T
  rw [smul_comm ((2:ℕ)^e) (4:ℕ),smul_comm ((2:ℕ)^e) (4*a.appr e),he,←hV]
  let f:Points m→+Geom m:=pointHom (ι k) rfl
  change (4:ℕ) • f V=(4*a.appr e) • f U+((2:ℕ)^e) • f T
  rw [←map_nsmul,←map_nsmul,←map_nsmul,←map_add]
  exact congrArg f hT

theorem mark_top (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    {ι:Type} (X:ι→Row m) (hx:∀i,Ready ⊤ t (n+1) e (X i)) :
    ∃φ:ι→Fin (2^e),∀i j,φ i=φ j→
      ∃R:Geom m,∀g,(4:ℕ) • ((X i-X j) g n)=act m g R-R:=by
  have ht (i:ι) : ∃x:ZOne m, (∀g,x.val g=X i g n) ∧ Killed e x:=by
    obtain ⟨x,hx,hk⟩:=low_cycle (moved_ready (hx i) n)
        (fun g j hj _=>(hx i).support g trivial |>.tail (j+n) (by omega))
    refine ⟨x,fun g=>?_,hk⟩
    rw [hx]
    change X i g (0+n)=X i g n
    rw [zero_add]
  choose x he hk using ht
  obtain ⟨φ,hφ⟩:=four_labels hm hl h4 x hk
  refine ⟨φ,fun i j hij=>?_⟩
  obtain ⟨R,hR⟩:=hφ i j hij
  refine ⟨R,fun g=>?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,←he i g,←he j g]
  exact (congrFun (congrArg Subtype.val hR) g).symm

theorem narrow (C:Row m) (hx:Ready ⊤ t (n+b) e C) (hz:move m n C=0) :
    Ready ⊤ t n e C:=by
  have he (g:G) (j:ℕ) (hj:n≤j) : C g j=0:=by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le' hj
    exact congrFun (congrFun hz g) i
  refine ⟨fun g hg=>⟨he g,(hx.support g hg).kill⟩,hx.loc,?_⟩
  intro g hg f hf
  rw [skew_raise t (he f) (show n≤n+b by omega)]
  exact hx.law g hg f hf

end ReciprocalSums.DescentCohomology.Bank.FiniteRow

namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent FiniteRow
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K n e h b d:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t:G→*Multiplicative (Index h)} {I:Type}

theorem Native.restore (b:ℕ) {u:G→ℕ} {D:Row (m:k)} (hd:D∈Native m u h n e) :
    ∃Y∈Native m u h (n+b) e,move (m:k) b Y=D:=by
  obtain ⟨w,hw,rfl⟩:=hd
  exact ⟨_,⟨w,hw,rfl⟩,paint_shift u n b w⟩

theorem Native.payment (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) {C:Row (m:k)} (hc:Ready ⊤ (clock t) (n+1) e C)
    {R:Geom (m:k)} (hR:∀g,(4:ℕ) • (C g n)=act (m:k) g R-R) :
    ∃Y∈Native m (clock t) h (n+1) e,Ready ⊤ (clock t) n e ((64:ℕ) • C-Y):=by
  have he:∀σ,act (m:k) σ ((2:ℕ)^e • R)=(2:ℕ)^e • R:=by
    intro σ
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,
      show actHom (m:k) σ R-R=(4:ℕ) • C σ n from (hR σ).symm,
      smul_comm,(hc.support σ trivial).kill,smul_zero]
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  obtain ⟨Y,hY,hY'⟩:=Native.lift_head s hg ht hi hZ n hQ.symm
  have H:=minus_ready (scaled_ready hc 64) (Native.ready hh ht hY)
  refine ⟨Y,hY,narrow _ H ?_⟩
  funext σ i
  by_cases h:i=0
  · subst i
    change (64:ℕ) • C σ (0+n)-Y σ (0+n)=0
    rw [zero_add,hY',←hR,←mul_smul,show (16:ℕ)*4=64 by norm_num,sub_self]
  exact (H.support σ trivial).tail (i+n) (by omega)

theorem Native.mark (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+b≤h) (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) b e (X i)) :
    ∃φ:I→Fin (2^(e*b)),∀i j,φ i=φ j→
      (2:ℕ)^(6*b) • (X i-X j)∈Native m (clock t) h b e:=by
  obtain ⟨hm,hl,h4⟩:=LocalTwo.data s
  induction b generalizing X with
  | zero=>
    refine ⟨fun _=>⟨0,by positivity⟩,fun i j _=>?_⟩
    have he (i:I):X i=0:=funext fun g=>funext fun j=>((hc i).support g trivial).tail j (Nat.zero_le _)
    rw [he i,he j,sub_self,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ b ih=>
    obtain ⟨φ,hφ⟩:=mark_top hm hl h4 X hc
    let rep:Set.range φ→I:=fun x=>Classical.choose x.property
    let p:I→I:=fun i=>rep ⟨φ i,i,rfl⟩
    have hp (i:I):φ (p i)=φ i:=Classical.choose_spec (show ∃j,φ j=φ i from ⟨i,rfl⟩)
    have hpi (i j:I) (he:φ i=φ j):p i=p j:=congrArg rep (Subtype.ext he)
    have ht' (i:I):∃Y∈Native m (clock t) h (b+1) e,
        Ready ⊤ (clock t) b e ((64:ℕ) • (X i-X (p i))-Y):=by
      obtain ⟨R,hR⟩:=hφ i (p i) (hp i).symm
      exact Native.payment s hg ht hi hZ hh (minus_ready (hc i) (hc _)) hR
    choose Y hY hX using ht'
    obtain ⟨ψ,hψ⟩:=ih (by omega) _ hX
    let E:Fin (2^(e*b))×Fin (2^e)≃Fin (2^(e*(b+1))):=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        Nat.mul_succ,pow_add])
    refine ⟨fun i=>E (ψ i,φ i),fun i j hij=>?_⟩
    have hp':=E.injective hij
    change (ψ i,φ i)=(ψ j,φ j) at hp'
    have ha:=hψ i j (congrArg Prod.fst hp')
    rw [hpi i j (congrArg Prod.snd hp'),sub_sub_sub_comm,←smul_sub,sub_sub_sub_cancel_right,smul_sub] at ha
    have hb:=Native.rise m (clock t) hh ha
    rw [Nat.mul_succ,pow_add,mul_smul,show (2:ℕ)^6=64 by norm_num]
    have he:=(Native m (clock t) h (b+1) e).add_mem hb
      ((Native m (clock t) h (b+1) e).nsmul_mem
        ((Native m (clock t) h (b+1) e).sub_mem (hY i) (hY j)) ((2:ℕ)^(6*b)))
    rw [sub_add_cancel] at he
    exact he

/-- A finite quotient bound before passing to any limit or taking
rational coefficients. Input positions above b are assumed ordinary
with a common cost d; the remaining b positions cost 6 b more. -/
theorem Native.rate (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+b)≤h) (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) (n+b) e (X i))
    (hd:∀i,(2:ℕ)^d • move (m:k) b (X i)∈Native m (clock t) h n e) :
    ∃φ:I→Fin (2^(e*b)),∀i j,φ i=φ j→
      (2:ℕ)^(d+6*b) • (X i-X j)∈Native m (clock t) h (n+b) e:=by
  choose Y hY he using fun i=>Native.restore b (hd i)
  have hV (i:I):Ready ⊤ (clock t) b e ((2:ℕ)^d • X i-Y i):=by
    have hr:=minus_ready (scaled_ready (hc i) (2^d)) (Native.ready hh ht (hY i))
    rw [add_comm n b] at hr
    apply narrow _ hr
    rw [map_sub,map_nsmul,he,sub_self]
  obtain ⟨φ,hφ⟩:=Native.mark s hg ht hi hZ (by omega) _ hV
  refine ⟨φ,fun i j hij=>?_⟩
  have ha:=hφ i j hij
  rw [sub_sub_sub_comm,←smul_sub,smul_sub] at ha
  have hb:=Native.mono m (clock t) (show b≤n+b by omega) hh ha
  rw [add_comm d _,pow_add,mul_smul]
  have hq:=(Native m (clock t) h (n+b) e).add_mem hb
    ((Native m (clock t) h (n+b) e).nsmul_mem
      ((Native m (clock t) h (n+b) e).sub_mem (hY i) (hY j)) ((2:ℕ)^(6*b)))
  rw [sub_add_cancel] at hq
  exact hq

end ReciprocalSums.DescentCohomology.Bank
end

/-! Peel a torsion boundary on the testing side before dropping the
first column of the unknown side. This is an identity at fixed
precision, including a possibly nontrivial unramified clock. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer Finset Filter
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology

variable {K:Type} [Field K] [CharZero K] {m:K} {n e h b:ℕ}
variable {t s:Γ K→ℕ} {C D:Row m}

lemma moved_down (hc:Ready ⊤ t (n+1) e C) :
    Ready ⊤ t n e (move m 1 C):=by
  have H:=moved_ready hc 1
  have he (g:Γ K) : ∀i,n ≤ i→move m 1 C g i=0:=
    fun i hi=>(hc.support g trivial).tail (i+1) (by omega)
  refine ⟨fun g hg=>⟨he g,(H.support g hg).kill⟩,H.loc,?_⟩
  intro g hg f hf
  rw [skew_raise t (he f) (Nat.le_succ _) g]
  exact H.law g hg f hf

variable (hm:m≠0) (hl:m≠1)

lemma retreat_mix (hd:Ready ⊤ s n e D) (C:Row m) :
    mix hm hl s (n+1) e C D=mix hm hl s n e (move m 1 C) D:=by
  funext g f
  rw [mix_prod,mix_prod,←skew_raise s (hd.support f trivial).tail (Nat.le_succ _) g,
    prod_range_succ',show n+1-1-0=n by omega,
    ((hd.support f trivial).skewed s g).tail n le_rfl,
    show pairing hm hl e (C g 0) 0=1 from by rw [pairing,Symbols.at_null];rfl,mul_one]
  apply prod_congr rfl
  intro i _
  rw [show n+1-1-(i+1)=n-1-i by omega]
  rfl

lemma retreat_width (hd:Ready ⊤ s n e D) (hx:Against hm hl s (n+1) e D C) :
    Against hm hl s n e D (move m 1 C):=by
  intro b
  have he:move m b (move m 1 C)=move m 1 (move m b C):=by
    funext g j
    exact congrArg (C g) (add_right_comm j b 1)
  rw [he,←retreat_mix hm hl hd]
  exact hx b

lemma scale_mix {l:ℕ} (hc:Ready ⊤ t n e C) (hd:Ready ⊤ s n e D) :
    mix hm hl s n e C (l • D)=(fun g f=>mix hm hl s n e C D g f^l):=by
  induction l with
  | zero=>
    rw [zero_smul]
    funext g f
    rw [mix_prod,pow_zero,Pi.zero_apply,map_zero,prod_eq_one]
    intro i _
    rw [Pi.zero_apply,pairing,Symbols.at_null]
    rfl
  | succ l ih=>
    have h:mix hm hl s n e C ((l+1) • D)=
        (fun g f=>mix hm hl s n e C (l • D) g f*mix hm hl s n e C D g f):=by
      funext g f
      rw [succ_nsmul,mix,Pi.add_apply,map_add,form_right hm hl (hc.support g trivial)
        (((scaled_ready hd l).support f trivial).skewed s g) ((hd.support f trivial).skewed s g)]
      rfl
    rw [h,ih]
    funext g f
    exact (pow_succ _ _).symm

lemma clear_test {Y:Row m} (hs:Dual ⊤ t s n e) (hc:Ready ⊤ t n e C)
    (hd:Ready ⊤ s n e D) (hy:Ready ⊤ s n e Y)
    (hx:Against hm hl s n e D C) (hw:Y∈Walls m s n e) (l:ℕ) :
    Against hm hl s n e (l • (D-Y)) C:=by
  intro b
  have hv:=moved_ready hc b
  rw [scale_mix hm hl hv (minus_ready hd hy)]
  apply test_power
  have he:mix hm hl s n e (move m b C) (D-Y)=
      (fun g f=>mix hm hl s n e (move m b C) D g f/mix hm hl s n e (move m b C) Y g f):=by
    funext g f
    rw [mix,Pi.sub_apply,map_sub,form_sub_right hm hl (hv.support g trivial)
      ((hd.support f trivial).skewed s g) ((hy.support f trivial).skewed s g)]
    rfl
  rw [he]
  apply test_div (hx b)
  obtain ⟨u,hu,hz,rfl⟩:=hw
  exact wall_right hm hl hs hv ⟨hu,hz⟩ (fun _ _=>rfl)

theorem move_wall (hy:move m n D∈Walls m s b e) :
    ∃Y∈Walls m s (n+b) e,move m n (D-Y)=0:=by
  obtain ⟨x,hx,hz,he⟩:=hy
  let y:ℕ→Geom m:=fun i=>if n ≤ i then x (i-n) else 0
  have hy:∀j,n+b≤j→y j=0:=by
    intro j hj
    dsimp only [y]
    rw [if_pos (by omega),hx _ (by omega)]
  have he':∀j,(2:ℕ)^e • y j=0:=by
    intro j
    dsimp only [y]
    split
    · exact hz _
    rw [smul_zero]
  refine ⟨edge m s (n+b) y,⟨y,hy,he',rfl⟩,?_⟩
  rw [map_sub,sub_eq_zero,←he,add_comm n b,edge_shift s (x:=y) (by rwa [add_comm b n])]
  congr 1
  funext i
  rw [show y (i+n)=x i from by simp [y]]

theorem move_rotate (hc:Ready ⊤ t (n+b) e C) :
    Ready ⊤ t n e (move m b C):=by
  induction b generalizing n with
  | zero=>
    rw [show move m 0 C=C from funext fun g=>funext fun j=>congrArg (C g) (Nat.add_zero j)]
    exact hc
  | succ b ih=>
    have hn:Ready ⊤ t (n+1+b) e C:=by rwa [show n+1+b=n+(b+1) by omega]
    rw [show move m (b+1) C=move m 1 (move m b C) from funext fun g=>funext fun j=>
        congrArg (C g) (show j+(b+1)=j+1+b by omega)]
    exact moved_down (ih hn)

theorem rotate_width (hd:Ready ⊤ s n e D) (hx:Against hm hl s (n+b) e D C) :
    Against hm hl s n e D (move m b C):=by
  induction b generalizing C with
  | zero=>
    rw [show move m 0 C=C from funext fun g=>funext fun j=>congrArg (C g) (Nat.add_zero j)]
    exact hx
  | succ b ih=>
    have h':Ready ⊤ s (n+b) e D:=by
      refine ⟨fun g hg=>⟨fun i hi=>(hd.support g hg).tail i (by omega),
        (hd.support g hg).kill⟩,hd.loc,?_⟩
      intro g hg f hf
      rw [←skew_raise s (hd.support f hf).tail (show n≤n+b by omega)]
      exact hd.law g hg f hf
    rw [show move m (b+1) C=move m b (move m 1 C) from funext fun g=>funext fun j=>
        congrArg (C g) (show j+(b+1)=j+b+1 by omega)]
    exact ih (retreat_width hm hl h' hx)

end ReciprocalSums.DescentCohomology.Bank.FiniteRow

namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent FiniteRow
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K n b e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {C D:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)


theorem clocks (ht:IsLocallyConstant t) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0) (hh:e+n≤h) :
    Dual ⊤ (clock t) (clock u) n e:=by
  have hl:Loc (fun σ=>(t σ).toAdd):=by
    intro σ
    have h0:∀ᶠf in 𝓝 σ,t f=t σ:=(ht.isOpen_fiber (t σ)).mem_nhds rfl
    exact h0.mono fun f he=>congrArg Multiplicative.toAdd he
  rw [show clock u=(fun σ=>(-(t σ).toAdd).val) from funext fun σ=>
      congrArg ZMod.val (eq_neg_of_add_eq_zero_right (ho σ))]
  apply dual_pair (fun σ=>(t σ).toAdd) hh hl
  intro g _ f _
  rw [map_mul]
  rfl

theorem Native.reduce_rows (s:Sample K ε m) (hg:cyclo 2 g) (hu:IsLocallyConstant u)
    (hi:∀σ∈inertia,u σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+b)≤h)
    (hd:D∈Native m (clock u) h (n+b) e) (hy:move (m:k) n D=0) :
    (16:ℕ)^b • D∈Native m (clock u) h n e:=by
  induction b generalizing D with
  | zero=>rw [pow_zero,one_smul];exact hd
  | succ b ih=>
    have hz:∀σ,D σ (n+b)=0:=by
      intro σ
      rw [add_comm]
      exact congrFun (congrFun hy σ) b
    have hd':=Native.drop s hg hu hi hZ (n:=n+b) hh hd hz
    rw [pow_succ,mul_smul]
    exact ih (by omega) hd' (by rw [map_nsmul,hy,smul_zero])

/-- Simultaneous pressure on the original opposite clocks. Clearance
of b positions of the test row costs at most 16^b and rotates the tested
row by exactly b positions. -/
theorem Native.retreat_to (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,u σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+b)≤h)
    (hc:Ready ⊤ (clock t) (n+b) e C) (hd:D∈Native m (clock u) h (n+b) e)
    (hx:Against hm hl (clock u) (n+b) e D C)
    {Y:Row (m:k)} (hw:Y∈Walls (m:k) (clock u) (n+b) e)
    (hz:move (m:k) n (D-Y)=0) :
    (16:ℕ)^b • (D-Y)∈Native m (clock u) h n e ∧
      Against hm hl (clock u) n e ((16:ℕ)^b • (D-Y)) (move (m:k) b C):=by
  have hy:=Native.wall m (clock u) hh hw
  have hV:=Native.reduce_rows s hg hu hi hZ hh ((Native _ _ _ _ _).sub_mem hd hy) hz
  have hX:=clear_test hm hl (clocks ht ho hh) hc (Native.ready hh hu hd)
    (Native.ready hh hu hy) hx hw (16^b)
  exact ⟨hV,rotate_width hm hl (Native.ready (by omega) hu hV) hX⟩

theorem Native.retreat (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,u σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+b)≤h)
    (hc:Ready ⊤ (clock t) (n+b) e C) (hd:D∈Native m (clock u) h (n+b) e)
    (hx:Against hm hl (clock u) (n+b) e D C)
    (hw:move (m:k) n D∈Walls (m:k) (clock u) b e) :
    ∃Y∈Walls (m:k) (clock u) (n+b) e,move (m:k) n (D-Y)=0 ∧
      (16:ℕ)^b • (D-Y)∈Native m (clock u) h n e ∧
      Against hm hl (clock u) n e ((16:ℕ)^b • (D-Y)) (move (m:k) b C):=by
  obtain ⟨Y,hY,hz⟩:=move_wall hw
  exact ⟨Y,hY,hz,Native.retreat_to hm hl s hg ht hu ho hi hZ hh hc hd hx hY hz⟩

end ReciprocalSums.DescentCohomology.Bank
end

/-! A finite local bill. The same test row and the same cleared
representative are used for the entire family, so that counting
uncontrolled entries never costs more than e*b bits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent FiniteRow
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K n b e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {D Y:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)

/-- Only the b entries to the right of the last paid Kummer
coefficient can contribute to the size of the singular quotient. -/
theorem Native.compare (s:Sample K ε m) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+1+b)≤h)
    (hd:D∈Native m (clock u) h (n+1+b) e)
    (hw:Y∈Walls (m:k) (clock u) (n+1+b) e) (hz:move (m:k) (n+1) (D-Y)=0)
    (h4:(1-(m:k)).valuation=4) {L:Points (m:k)→+k} (hL:IsQLog L)
    {U:Points (m:k)} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom (m:k)} (he:((2:ℕ)^e) • P=base (m:k) U)
    (hP:∀σ,((16:ℕ)^b • (D-Y)) σ n=act (m:k) σ P-P)
    {I:Type} (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) (n+1+b) e (X i))
    (hx:∀i,Against hm hl (clock u) (n+1+b) e D (X i)) :
    ∃φ:I→Fin (2^(e*b)),∀i l,φ i=φ l→
      (2:ℕ)^((j+7)*(n+1)+6*b) • (X i-X l)∈Native m (clock t) h (n+1+b) e:=by
  have hi' (σ:G) (hσ:σ∈inertia) : u σ=1:=by
    have h' := ho σ
    rw [hi σ hσ] at h'
    change 0+(u σ).toAdd=0 at h'
    rw [zero_add] at h'
    exact congrArg Multiplicative.ofAdd h'
  apply Native.rate s hg ht hi hZ hh X hc
  intro i
  obtain ⟨hV,hX⟩:=Native.retreat_to hm hl s hg ht hu ho hi' hZ hh (hc i) hd (hx i) hw hz
  have hC:=move_rotate (n:=n+1) (b:=b) (hc i)
  exact Native.recognize hm hl s hg ht hi hZ (by omega) hu ho hC hV hX
    h4 hL hj he hP (n+1) le_rfl (fun σ=>(hC.support σ trivial).tail)

end ReciprocalSums.DescentCohomology.Bank
