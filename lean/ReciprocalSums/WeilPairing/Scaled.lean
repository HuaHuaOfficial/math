import ReciprocalSums.WeilPairing.Labels

/-! A local two-label criterion at the original coefficient level, assuming
only the squares are coboundaries. The intermediate trim is essential:
a root of unity coboundary at level 2^{e+1} cannot be naively treated
as a level 2^e witness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology
local notation "F" => ℚ_[2]
local notation "GG" => Γ ℚ_[2]
local notation "MU" => (Ω ℚ_[2])ˣ
variable {c d:Raw} {N:ℕ}

private theorem scaled_quot (hs:Split ⊤ N c) (ht:Split ⊤ N d) :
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

private theorem scaled_step (hN:0<N) (hc:Cycle ⊤ (N*2) c) (hp:Core ⊤ c)
    (hs:Split ⊤ 2 (fun g h=>c g h ^ N)) :
    ∃b:GG→MU,Loc b ∧ (∀g,b g^(N*2)=1) ∧
      Cycle ⊤ N (fun g h=>c g h/Descent.boundary b g h) ∧
      Core ⊤ (fun g h=>c g h/Descent.boundary b g h):=by
  obtain ⟨t,ht,et⟩:=hs
  obtain ⟨b,hb,eb,bt⟩:=rooted hN ht
  exact ⟨b,hb,fun g=>by rw [pow_mul,eb,(et g trivial).1],reduced hc hb eb et,
    core_step isClosed_univ hp ht et bt⟩

private theorem scaled_back {u v:GG→MU}
    (hu:Loc u) (hv:Loc v) (hu':∀g,u g^(N*2)=1) (hv':∀g,v g^(N*2)=1)
    (h:Split ⊤ N (fun g j=>(c g j/Descent.boundary u g j)/
      (d g j/Descent.boundary v g j))) :
    Split ⊤ (N*2) (fun g j=>c g j/d g j):=by
  have hl:Loc (fun g=>u g/v g):=by
    intro g
    filter_upwards [hu g,hv g] with j hj ej
    rw [hj,ej]
  have hp (g:GG) (_:g∈(⊤:Subgroup GG)):(u g/v g)^(N*2)=1:=by
    rw [div_pow,hu',hv',div_one]
  refine restore (c:=fun g j=>c g j/d g j) (b:=fun g=>u g/v g) ?_ hl hp
  have e (g j:GG) :
      (c g j/Descent.boundary u g j)/(d g j/Descent.boundary v g j)=
        c g j/d g j/Descent.boundary (fun g=>u g/v g) g j:=by
    rw [d_div,div_div_div_comm]
  simp_rw [e] at h
  exact h

private lemma scaled_reduce (hN:0<N) (hc:Cycle ⊤ (N*2*2) c) (hp:Core ⊤ c)
    (hs:Split ⊤ (N*2*2) (fun g h=>c g h^2)) :
    ∃b:GG→MU,Loc b ∧ (∀g,b g^(N*2*2)=1) ∧
      Cycle ⊤ (N*2) (fun g h=>c g h/Descent.boundary b g h) ∧
      Core ⊤ (fun g h=>c g h/Descent.boundary b g h) ∧
      Split ⊤ (N*2) (fun g h=>(c g h/Descent.boundary b g h)^2):=by
  have h : Split ⊤ (N*2) (fun g h=>c g h^2):=by
    refine trim isClosed_univ (by positivity) (fun g hg j hj=>?_) hs
    rw [←pow_mul,Nat.mul_comm 2 (N*2)]
    exact (hc.2 g hg j hj).1
  have hh : Split ⊤ 2 (fun g h=>c g h^(N*2)):=by
    have e:=top_split (N:=N) h
    simpa only [←pow_mul,Nat.mul_comm 2 N] using e
  obtain ⟨b,hb,eb,hc',hp'⟩:=scaled_step (N:=N*2) (by positivity) hc hp hh
  refine ⟨b,hb,eb,hc',hp',?_⟩
  have hb' : Split ⊤ (N*2) (fun g j=>Descent.boundary b g j^2):=by
    refine ⟨fun g=>b g^2,fun g=>(hb g).mono fun i e=>congrArg (fun y:MU=>y^2) e,
      fun g _=>⟨?_,fun j _=>d_pow b 2 g j⟩⟩
    rw [←pow_mul,Nat.mul_comm 2 (N*2),eb]
  simp only [div_pow]
  exact scaled_quot h hb'

theorem compare_bit_scaled {e:ℕ} (ht:TwoLabels)
    (hc:Cycle ⊤ (2^e) c) (hd:Cycle ⊤ (2^e) d)
    (hp:Core ⊤ c) (hq:Core ⊤ d)
    (hs:Split ⊤ (2^e) (fun g h=>c g h^2))
    (ht':Split ⊤ (2^e) (fun g h=>d g h^2))
    (he:Split ⊤ (2^e) c ↔ Split ⊤ (2^e) d) :
    Split ⊤ (2^e) (fun g h=>c g h/d g h):=by
  induction e generalizing c d with
  | zero=>
    have hs' : Split ⊤ (2^0) c:=by
      refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,
        fun g hg=>⟨one_pow _,fun a ha=>?_⟩⟩
      have e:c g a=1:=by simpa only [pow_zero,pow_one] using (hc.2 g hg a ha).1
      simp only [e,Descent.boundary,map_one,mul_one,div_one]
    exact scaled_quot hs' (he.mp hs')
  | succ e ih=>
    cases e with
    | zero=>exact compare_bit ht hc hd hp hq he
    | succ e=>
      by_cases h:Split ⊤ (2^(e+1+1)) c
      · exact scaled_quot h (he.mp h)
      have k:¬Split ⊤ (2^(e+1+1)) d:=fun a=>h (he.mpr a)
      rw [pow_succ (2:ℕ) (e+1),pow_succ] at hc hd hs ht' h k ⊢
      obtain ⟨u,hu,eu,cu,pu,su⟩:=scaled_reduce (N:=2^e) (by positivity) hc hp hs
      obtain ⟨v,hv,ev,cv,pv,sv⟩:=scaled_reduce (N:=2^e) (by positivity) hd hq ht'
      refine scaled_back hu hv eu ev ?_
      rw [pow_succ] at ih
      refine ih cu cv pu pv su sv ⟨fun a=>?_,fun a=>?_⟩
      · exact (h (restore a hu fun g _=>eu g)).elim
      · exact (k (restore a hv fun g _=>ev g)).elim

end ReciprocalSums.WeilPairing.Dyadic
