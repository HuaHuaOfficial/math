import DotsWeilOrthogonal

/-! # The number of labels for a fixed local Kummer test
The sole arithmetic input in this file is a two-class bound at the
quadratic level, restricted to continuous classes with a dyadic core.
No finiteness of the input family or auxiliary split at a larger
coefficient ring is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsWeil.Dyadic
open DotsCurve DotsCurve.Tower AstraSelmer DotsWeil.Descent Filter
open scoped Classical Topology
local notation "F" => ℚ_[2]
local notation "GG" => Γ ℚ_[2]
local notation "MU" => (Ω ℚ_[2])ˣ
abbrev Raw := GG → GG → MU
abbrev Bit := GG → GG → ZMod 2

def Admits (c:Bit) : Prop :=
  Loc (fun p:GG×GG=>c p.1 p.2) ∧
    (∀σ τ υ,c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ)) ∧
    ∃U:Subgroup GG,IsOpen (U:Set GG) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀σ∈U,∀τ∈U,c σ τ=0

def TwoLabels : Prop := ∀ c d:Bit,Admits c→Admits d→
    ¬SplitOn ⊤ c→¬SplitOn ⊤ d→SplitOn ⊤ (fun g h=>c g h-d g h)

variable {c d:Raw} {N:ℕ}

private theorem admits (hc:Cycle ⊤ 2 c) (hp:Core ⊤ c) :
    Admits (fun g h=>decode (c g h)):=by
  have he (g h:GG):encode F (decode (c g h))=c g h:=
    encode_decode (hc.2 g trivial h trivial).1
  refine ⟨fun p=>(hc.1 p).mono fun q e=>congrArg decode e,?_,?_⟩
  · intro g h k
    apply injective_encode F
    rw [encode_add,encode_add,he,he,he,he,(hc.2 g trivial h trivial).2 k trivial,
      fixed_two (hc.2 h trivial k trivial).1]
  obtain ⟨U,ho,hn,hi,hu⟩:=hp
  let f:GG →* (⊤:Subgroup GG):={
    toFun:=fun g=>⟨g,trivial⟩
    map_one':=rfl
    map_mul':=fun _ _=>rfl }
  have hf:Function.Surjective f:=fun g=>⟨g.val,Subtype.ext rfl⟩
  have tf:Continuous f:=continuous_id.subtype_mk (fun _=>trivial)
  refine ⟨U.comap f,ho.preimage tf,inferInstance,?_,?_⟩
  · rw [U.index_comap_of_surjective hf]
    exact hi
  intro g hg j hj
  have e:c g j=1:=hu (f g) hg (f j) hj
  simp only [e,decode,ite_true]

private theorem split_bit (hc:Cycle ⊤ 2 c)
    (hs:SplitOn ⊤ (fun g h=>decode (c g h))) : Split ⊤ 2 c:=by
  obtain ⟨b,hb,eb⟩:=hs
  refine ⟨fun g=>encode F (b g),fun g=>(hb g).mono fun i e=>congrArg (encode F) e,
    fun g hg=>⟨encode_order _,fun j hj=>?_⟩⟩
  have e:=eb g hg j hj
  dsimp only at e
  rw [←encode_decode (hc.2 g hg j hj).1,e,
    encode_sub,encode_add,Descent.boundary,fixed_two (encode_order _)]

private theorem split_quot (hs:Split ⊤ N c) (ht:Split ⊤ N d) :
    Split ⊤ N (fun g h=>c g h/d g h):=by
  obtain ⟨x,hx,ex⟩:=hs
  obtain ⟨y,hy,ey⟩:=ht
  refine ⟨fun g=>x g/y g,?_,fun g hg=>⟨?_,fun j hj=>?_⟩⟩
  · intro g
    filter_upwards [hx g,hy g] with h h₁ h₂
    rw [h₁,h₂]
  · rw [div_pow,(ex g hg).1,(ey g hg).1,div_one]
  · dsimp only
    rw [d_div,(ex g hg).2 j hj,(ey g hg).2 j hj]

theorem compare_bit (ht:TwoLabels) (hc:Cycle ⊤ 2 c) (hd:Cycle ⊤ 2 d)
    (hp:Core ⊤ c) (hq:Core ⊤ d) (he:Split ⊤ 2 c ↔ Split ⊤ 2 d) :
    Split ⊤ 2 (fun g h=>c g h/d g h):=by
  by_cases hs:Split ⊤ 2 c
  · exact split_quot hs (he.mp hs)
  obtain ⟨b,hb,eb⟩:=ht _ _ (admits hc hp) (admits hd hq)
    (fun h=>hs (split_bit hc h)) (fun h=>hs (he.mpr (split_bit hd h)))
  refine ⟨fun g=>encode F (b g),fun g=>(hb g).mono fun i e=>congrArg (encode F) e,
    fun g hg=>⟨encode_order _,fun j hj=>?_⟩⟩
  have e:=congrArg (encode F) (eb g hg j hj)
  rw [encode_sub,encode_decode (hc.2 g hg j hj).1,encode_decode (hd.2 g hg j hj).1,
    encode_sub,encode_add] at e
  dsimp only
  rw [e,Descent.boundary,fixed_two (encode_order _)]

private theorem quot_core (hp:Core ⊤ c) (hq:Core ⊤ d) :
    Core ⊤ (fun g h=>c g h/d g h):=by
  obtain ⟨U,ho,hn,⟨a,ha⟩,hu⟩:=hp
  obtain ⟨V,ht,hm,⟨b,hb⟩,hv⟩:=hq
  refine ⟨U ⊓ V,ho.inter ht,inferInstance,?_,?_⟩
  · have hr:U.relIndex V∣2^a:=ha ▸ U.relIndex_dvd_index_of_normal V
    obtain ⟨k,_,e⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hr
    exact ⟨k+b,by rw [Subgroup.index_inf,e,hb,pow_add]⟩
  intro g hg j hj
  dsimp only
  rw [hu g hg.1 j hj.1,hv g hg.2 j hj.2,div_one]

private theorem quot_cycle (hc:Cycle ⊤ N c) (hd:Cycle ⊤ N d) :
    Cycle ⊤ N (fun g h=>c g h/d g h):=by
  refine ⟨?_,fun g hg j hj=>⟨?_,fun t ht=>?_⟩⟩
  · intro p
    filter_upwards [hc.1 p,hd.1 p] with q f e
    rw [f,e]
  · rw [div_pow,(hc.2 g hg j hj).1,(hd.2 g hg j hj).1,div_one]
  rw [map_div,div_mul_div_comm,div_mul_div_comm,(hc.2 g hg j hj).2 t ht,
    (hd.2 g hg j hj).2 t ht]

private theorem step (hN:0<N) (hc:Cycle ⊤ (N*2) c) (hp:Core ⊤ c)
    (hs:Split ⊤ 2 (fun g h=>c g h ^ N)) :
    ∃b:GG→MU,Loc b ∧ (∀g,b g^(N*2)=1) ∧
      Cycle ⊤ N (fun g h=>c g h/Descent.boundary b g h) ∧
      Core ⊤ (fun g h=>c g h/Descent.boundary b g h):=by
  obtain ⟨t,ht,et⟩:=hs
  obtain ⟨b,hb,eb,bt⟩:=rooted hN ht
  exact ⟨b,hb,fun g=>by rw [pow_mul,eb,(et g trivial).1],reduced hc hb eb et,
    core_step isClosed_univ hp ht et bt⟩

private theorem step_back {u v:GG→MU} {w:Raw}
    (hu:Loc u) (hv:Loc v) (hu':∀g,u g^(N*2)=1) (hv':∀g,v g^(N*2)=1)
    (h:Split ⊤ N (fun g j=>(c g j/w g j/Descent.boundary u g j)/
      (d g j/w g j/Descent.boundary v g j))) :
    Split ⊤ (N*2) (fun g j=>c g j/d g j):=by
  have hl:Loc (fun g=>u g/v g):=by
    intro g
    filter_upwards [hu g,hv g] with j hj ej
    rw [hj,ej]
  have hp (g:GG) (_:g∈(⊤:Subgroup GG)):(u g/v g)^(N*2)=1:=by
    rw [div_pow,hu',hv',div_one]
  refine restore (c:=fun g j=>c g j/d g j) (b:=fun g=>u g/v g) ?_ hl hp
  have e (g j:GG) :
      (c g j/w g j/Descent.boundary u g j)/(d g j/w g j/Descent.boundary v g j)=
        c g j/d g j/Descent.boundary (fun g=>u g/v g) g j:=by
    rw [d_div,div_div_div_comm]
    congr 1
    rw [div_div_div_comm,show w g j/w g j=1 from div_eq_one.mpr rfl,div_one]
  simp_rw [e] at h
  exact h

theorem labels (ht:TwoLabels) {ι:Type} (n:ℕ) (f:ι→Raw)
    (hc:∀i,Cycle ⊤ (2^n) (f i)) (hp:∀i,Core ⊤ (f i)) :
    ∃ φ:ι→Fin (2^n),∀i j,φ i=φ j→Split ⊤ (2^n) (fun g a=>f i g a/f j g a):=by
  induction n generalizing f with
  | zero=>
    simp only [pow_zero] at hc ⊢
    refine ⟨fun _=>0,fun i j _=>⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,
      fun g hg=>⟨one_pow _,fun a ha=>?_⟩⟩⟩
    have e (i:ι):f i g a=1:=by simpa only [pow_one] using ((hc i).2 g hg a ha).1
    simp only [e,Descent.boundary,map_one,mul_one,div_one]
  | succ n ih=>
    rw [pow_succ] at hc ⊢
    let top (i:ι):Raw:=fun g h=>f i g h^(2^n:ℕ)
    let tag (i:ι):Fin 2:=if Split ⊤ 2 (top i) then 0 else 1
    have cmp (i j:ι) (e:tag i=tag j) : Split ⊤ 2 (top i) ↔ Split ⊤ 2 (top j):=by
      by_cases x:Split ⊤ 2 (top i) <;> by_cases y:Split ⊤ 2 (top j) <;>
        simp [tag,x,y] at e ⊢
    have rep:∀a:Set.range tag,∃i,tag i=a.val:=fun a=>a.2
    choose r hr using rep
    let t (i:ι):Set.range tag:=⟨tag i,i,rfl⟩
    let l (i:ι):=r (t i)
    have e (i:ι):tag i=tag (l i):=(hr (t i)).symm
    have split (i:ι):Split ⊤ 2 (fun g h=>(f i g h/f (l i) g h)^(2^n:ℕ)):=by
      simp only [div_pow]
      exact compare_bit ht (top_cycle (hc i)) (top_cycle (hc (l i)))
        (top_core _ (hp i)) (top_core _ (hp (l i))) (cmp _ _ (e i))
    choose b hb eb cb pb using fun i=>step (by positivity)
      (quot_cycle (hc i) (hc (l i))) (quot_core (hp i) (hp (l i))) (split i)
    obtain ⟨ψ,hψ⟩:=ih (fun i g h=>f i g h/f (l i) g h/Descent.boundary (b i) g h) cb pb
    refine ⟨fun i=>finProdFinEquiv (ψ i,tag i),?_⟩
    intro i j he
    obtain ⟨h₁,h₂⟩:=Prod.mk.inj (finProdFinEquiv.injective he)
    have h₃:l j=l i:=congrArg r (show t j=t i from Subtype.ext h₂.symm)
    have hs:=hψ i j h₁
    rw [h₃] at hs
    exact step_back (w:=f (l i)) (hb i) (hb j) (eb i) (eb j) hs

variable {m:F} (hm:m≠0) (hl:m≠1) {n:ℕ} {P:Geom m}

def reading (n:ℕ) (x y:ZOne m) : Raw :=
  fun g h=>pairing hm hl n (x.val g) (act m g (y.val h))

theorem reading_cycle {x y:ZOne m} (hx:Killed n x) (hy:Killed n y) :
    Cycle ⊤ (2^n) (reading hm hl n x y):=by
  have ka (g:GG) {u:Geom m} (hu:((2:ℕ)^n) • u=0):((2:ℕ)^n) • act m g u=0:=by
    change ((2:ℕ)^n) • actHom m g u=0
    rw [←map_nsmul,hu,map_zero]
  refine ⟨?_,fun g _ h _=>⟨root hm hl (hx g) (ka g (hy h)),fun u _=>?_⟩⟩
  · rintro ⟨g,h⟩
    have e:∀ᶠ j:GG in 𝓝 g,act m j (y.val h)=act m g (y.val h):=by
      have hc:Tendsto (fun j:GG=>g⁻¹*j) (𝓝 g) (𝓝 1):=by
        have H:Continuous (fun j:GG=>g⁻¹*j):=by fun_prop
        simpa only [ContinuousAt,inv_mul_cancel] using H.continuousAt (x:=g)
      filter_upwards [hc.eventually (act_stabilizer (y.val h))] with j hj
      have H:=act_mul g (g⁻¹*j) (y.val h)
      rw [mul_inv_cancel_left,hj] at H
      exact H
    have p:Tendsto (Prod.fst:GG×GG→GG) (𝓝 (g,h)) (𝓝 g):=continuous_fst.tendsto _
    have q:Tendsto (Prod.snd:GG×GG→GG) (𝓝 (g,h)) (𝓝 h):=continuous_snd.tendsto _
    filter_upwards [p.eventually (cocycle_locally_constant x g),
      q.eventually (cocycle_locally_constant y h),p.eventually e] with t ht hu he
    change reading hm hl n x y t.1 t.2=reading hm hl n x y g h
    rw [reading,reading,ht,hu,he]
  have H:=ka g (ka h (hy u))
  unfold reading
  rw [cocycle x g h,cocycle y h u,act_mul,act_add,
    bi_left hm hl (ka g (hx h)) (hx g) H,equivariant,
    bi_right hm hl (hx g) H (ka g (hy h))]
  rw [mul_comm (pairing hm hl n (x.val g) (act m g (y.val h))),mul_assoc]

theorem reading_core (x:ZOne m) {y:ZOne m} (hy:Killed n y) :
    Core ⊤ (reading hm hl n x y):=by
  obtain ⟨U,ho,hn,hi,h⟩:=zero_region hm hl (H:=⊤) (n:=n) (c:=y.val)
    isClosed_univ (cocycle_locally_constant y) (fun g _=>hy g) (fun g _ j _=>cocycle y g j)
  refine ⟨U,ho,hn,hi,fun g _ j hj=>?_⟩
  rw [reading,h j hj,act_zero,pairing,Symbols.at_null]
  rfl

theorem fixed_labels (ht:TwoLabels) {ι:Type} (x:ι→ZOne m)
    (hx:∀i,Killed n (x i)) (hp:Stable n P) :
    ∃φ:ι→Fin (2^n),∀i j,φ i=φ j→Tested hm hl n (x i-x j) P:=by
  let y:=AstraSelmer.boundary m P
  have hy:Killed n y:=stable_iff.mp hp
  obtain ⟨φ,hφ⟩:=labels ht n (fun i=>reading hm hl n (x i) y)
    (fun i=>reading_cycle hm hl (hx i) hy) (fun i=>reading_core hm hl (x i) hy)
  refine ⟨φ,fun i j he=>?_⟩
  have e (g h:GG) :
      reading hm hl n (x i) y g h/reading hm hl n (x j) y g h=
      pairing hm hl n ((x i-x j).val g) (act m g (act m h P-P)):=by
    have hk:((2:ℕ)^n) • ((x i).val g-(x j).val g)=0:=by
      rw [smul_sub,hx i g,hx j g,sub_self]
    change pairing hm hl n ((x i).val g) (act m g (act m h P-P)) /
      pairing hm hl n ((x j).val g) (act m g (act m h P-P))=
      pairing hm hl n ((x i).val g-(x j).val g) (act m g (act m h P-P))
    rw [div_eq_iff_eq_mul,←bi_left hm hl hk (hx j g) (pushed hp g h),sub_add_cancel]
  have H:=hφ i j he
  simp_rw [e] at H
  exact H
end DotsWeil.Dyadic
#print axioms DotsWeil.Dyadic.compare_bit
#print axioms DotsWeil.Dyadic.labels
#print axioms DotsWeil.Dyadic.reading_cycle
#print axioms DotsWeil.Dyadic.reading_core
#print axioms DotsWeil.Dyadic.fixed_labels
