import ReciprocalSums.PrimeSelection.CrossPWall
import ReciprocalSums.WeilPairing.Open

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.EllipticCurves.Tower Finset Filter
open ReciprocalSums.WeilPairing.Clock (Fit Dual turn turn_mod turn_add turn_zero loc_sum)
open Artin (act act_zero act_add act_mul act_stabilizer)
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e:ℕ}
section
variable {x y:ℕ→Geom α β} {C D:Row α β}

structure Ready (H:Subgroup (Γ K)) (t:Γ K→ℕ) (n e:ℕ) (C:Row α β) : Prop where
  support : ∀g∈H,Fit n e (C g)
  loc : ∀j,Loc (fun g=>C g j)
  law : ∀g∈H,∀h∈H,C (g*h)=skew α β t n g (C h)+C g


def twist (g:Γ K) (x:ℕ→Geom α β) (j:ℕ):Geom α β:=act α β g (x j)

lemma fit_twist (hx:Fit n e x) (g:Γ K):Fit n e (twist g x):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · rw [twist,hx.tail j hj,act_zero]
  change ((2:ℕ)^e) • G5.CTSk.actHom (stable α β) g (x j)=0
  rw [←map_nsmul,hx.kill,map_zero]

lemma twist_turn (g:Γ K) (n a:ℕ) (x:ℕ→Geom α β) :
    twist g (turn n a x)=turn n a (twist g x):=by
  funext j
  change G5.CTSk.actHom (stable α β) g (∑ l∈range n,a.choose l • x (j+l))=_
  rw [map_sum]
  exact sum_congr rfl fun _ _=>map_nsmul _ _ _


lemma skew_turn (n:ℕ) (t:Γ K→ℕ) (g:Γ K) (x:ℕ→Geom α β) :
    skew α β t n g x=turn n (t g) (twist g x):=rfl

lemma fit_skewed (hx:Fit n e x) (t:Γ K→ℕ) (g:Γ K) :
    Fit n e (skew α β t n g x):=(fit_twist hx g).turn _

lemma dual_multiply (h:Dual H t s n e) {g f:Γ K} (hg:g∈H) (hf:f∈H) (hx:Fit n e x) :
    skew α β s n (g*f) x=skew α β s n g (skew α β s n f x):=by
  rw [skew_turn,skew_turn,skew_turn,twist_turn,←turn_add (fit_twist (fit_twist hx f) g)]
  have eq:twist (g*f) x=twist g (twist f x):=funext fun _=>act_mul _ _ _
  rw [eq]
  exact turn_mod (fit_twist (fit_twist hx f) g) (h.comp g hg f hf)


lemma loc_act (P:Geom α β):Loc (fun g:Γ K=>act α β g P):=by
  intro σ
  have hc : Tendsto (fun τ : Γ K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ K => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (act_stabilizer P)] with τ hτ
  have hh := act_mul σ (σ⁻¹ * τ) P
  rw [mul_inv_cancel_left,hτ] at hh
  exact hh

variable {X:Type} [TopologicalSpace X]
lemma loc_skew {g:X→Γ K} (hg:Continuous g) (hs:Loc s)
    {f:X→ℕ→Geom α β} (hf:∀i,Loc (fun a=>f a i)) (n j:ℕ) :
    Loc (fun a=>skew α β s n (g a) (f a) j):=by
  refine loc_sum n (fun l a=>(s (g a)).choose l • act α β (g a) (f a (j+l))) ?_
  intro l a
  filter_upwards [(hs.pre hg) a,hf (j+l) a,((loc_act (f a (j+l))).pre hg) a] with b h e w
  change s (g b)=s (g a) at h
  change act α β (g b) (f a (j+l))=act α β (g a) (f a (j+l)) at w
  rw [h,e,w]


lemma Ready.scale (hd:Ready H s n e D) (b:ℕ) : Ready H s n e (b • D):=by
  refine ⟨fun g hg=>(hd.support g hg).scale b,fun i g=>?_,fun g hg f hf=>?_⟩
  · exact (hd.loc i g).mono fun _ h=>congrArg (fun p:Geom α β=>b • p) h
  change b • D (g*f)=skew α β s n g (b • D f)+b • D g
  rw [hd.law g hg f hf,smul_add,map_nsmul]

lemma Ready.subtract (hc:Ready H s n e C) (hd:Ready H s n e D) :
    Ready H s n e (C-D):=by
  refine ⟨fun g hg=>(hc.support g hg).sub (hd.support g hg),fun i g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hc.loc i g,hd.loc i g] with _ h k
    exact congrArg₂ (·-·) h k
  change C (g*f)-D (g*f)=skew α β s n g (C f-D f)+(C g-D g)
  rw [hc.law g hg f hf,hd.law g hg f hf,map_sub]
  abel

lemma ready_edge (hs:Dual H t s n e) (hx:Fit n e x):
    Ready H s n e (edge α β s n x):=by
  refine ⟨fun g _=>(fit_skewed hx s g).sub hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · have hl:=loc_skew (g:=fun g=>g) (f:=fun _=>x) continuous_id hs.loc
      (fun _ _=>Eventually.of_forall fun _=>rfl) n j
    exact (hl g).mono fun _ h=>congrArg (fun z=>z-x j) h
  rw [edge_apply,edge_apply,edge_apply,dual_multiply hs hg hf hx,map_sub]
  abel


end
section
variable {I:Set (Γ K)} {x y:Row α β}
structure Pledge (I:Set (Γ K)) (t:Γ K→ℕ) (n e:ℕ) (x:Row α β) : Prop where
  ready : Ready ⊤ t n e x
  clean : ∀g∈I,x g=0

lemma Pledge.scale (hx:Pledge I t n e x) (b:ℕ) : Pledge I t n e (b • x):=
  ⟨hx.ready.scale _,fun g hg=>by rw [Pi.smul_apply,hx.clean g hg,smul_zero]⟩

lemma Pledge.sub (hx:Pledge I t n e x) (hy:Pledge I t n e y) : Pledge I t n e (x-y):=
  ⟨hx.ready.subtract hy.ready,fun g hg=>by rw [Pi.sub_apply,hx.clean g hg,hy.clean g hg,sub_self]⟩

lemma Pledge.slide (hx:Pledge I t (n+1) e x) (hz:∀g,x g n=0) : Pledge I t n e x:=by
  have ht (g:Γ K) : ∀j,n≤j→x g j=0:=by
    intro j hj
    rcases hj.eq_or_lt with rfl|h
    · exact hz g
    exact (hx.ready.support g trivial).tail j h
  refine ⟨⟨fun g hg=>⟨ht g,(hx.ready.support g hg).kill⟩,hx.ready.loc,fun g hg f hf=>?_⟩,
    hx.clean⟩
  rw [hx.ready.law g hg f hf,skew_raise t (ht f) (Nat.le_succ _) g]

lemma Pledge.top (hx:Pledge I t (n+1) e x) (g f:Γ K) :
    x (g*f) n=act α β g (x f n)+x g n:=by
  rw [hx.ready.law g trivial f trivial,Pi.add_apply,
    skew_head t (hx.ready.support f trivial).tail]

def quiet (α β:K) (I:Set (Γ K)) (t:Γ K→ℕ) (e:ℕ):Prop:=
  ∀g∈I, t g=0 ∧ ∀Q:Geom α β, (2:ℕ)^e • Q=0→act α β g Q=Q

lemma quiet.wall (hq:quiet α β I t e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t n e)
    (hx:x∈Walls α β t n e) : Pledge I t n e x:=by
  obtain ⟨q,ht,hq',rfl⟩:=hx
  have h:Fit n e q:=⟨ht,hq'⟩
  refine ⟨ready_edge hd h,fun g hg=>?_⟩
  rw [edge_apply,skew_turn,(hq g hg).1,ReciprocalSums.WeilPairing.Clock.turn_zero (fit_twist h g),sub_eq_zero]
  funext j
  exact (hq g hg).2 _ (hq' j)

lemma quiet.pulse (hq:quiet α β I t e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t (n+1) e)
    {P:Geom α β} (hp:(2:ℕ)^e • P=0)
    (hx:Pledge I t (n+1) e x) (hz:∀σ,act α β σ P-P=x σ n) :
    ∃y:Row α β,y∈Walls α β t (n+1) e ∧ Pledge I t n e (x-y):=by
  let q:ℕ→Geom α β:=fun j=>if j=n then P else 0
  have ht:∀j,n+1≤j→q j=0:=fun j hj=>ite_eq_right (by omega)
  have hw:edge α β t (n+1) q∈Walls α β t (n+1) e:=by
    refine ⟨q,ht,fun j=>?_,rfl⟩
    dsimp [q];split
    · exact hp
    · simp
  refine ⟨_,hw,(hx.sub (hq.wall hd hw)).slide ?_⟩
  intro g
  rw [Pi.sub_apply,Pi.sub_apply,edge_head t ht,show q n=P from ite_eq_left rfl,hz,sub_self]


lemma Pledge.add (hx:Pledge I t n e x) (hy:Pledge I t n e y) : Pledge I t n e (x+y):=by
  have hn:=hy.sub (hy.scale 2)
  rw [two_smul,show y-(y+y)= -y by abel] at hn
  simpa only [sub_neg_eq_add] using hx.sub hn

lemma Pledge.step (hx:Pledge I t n e x) (q:ℕ) :
    Pledge I t n e (move α β q x):=by
  refine ⟨⟨fun g hg=>⟨fun i hi=>(hx.ready.support g hg).tail (i+q) (by omega),
    fun i=>(hx.ready.support g hg).kill (i+q)⟩,
    fun j=>hx.ready.loc (j+q),?_⟩,?_⟩
  · intro g hg h hh
    funext i
    change x (g*h) (i+q)=skew α β t n g (fun j=>x h (j+q)) i+x g (i+q)
    rw [hx.ready.law g hg h hh,Pi.add_apply,skew_apply,skew_apply]
    simp only [add_right_comm i q]
  intro g hg
  funext i
  exact congrFun (hx.clean g hg) (i+q)


end
end ReciprocalSums.CrossPrime.Triad.Bank
end
