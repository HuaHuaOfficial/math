import ReciprocalSums.WeilPairing.Open
import ReciprocalSums.DescentCohomology.CTQuay

/-!
# Keeping the full cocycle conditions through a drop of width
Use a single lifted wall to remove the last occupied entry. The
moving address stays in the same cut field with the same clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing.Clock
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
    {I:Set (Γ K)} {t s:Γ K→ℕ} {x y:Row m} {n e b c d:ℕ}

structure Pledge (I:Set (Γ K)) (t:Γ K→ℕ) (n e:ℕ) (x:Row m) : Prop where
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
    x (g*f) n=act m g (x f n)+x g n:=by
  rw [hx.ready.law g trivial f trivial,Pi.add_apply,
    skew_head t (hx.ready.support f trivial).tail]

def quiet (m:K) (I:Set (Γ K)) (t:Γ K→ℕ) (e:ℕ):Prop:=
  ∀g∈I, t g=0 ∧ ∀Q:Geom m, (2:ℕ)^e • Q=0→act m g Q=Q

lemma quiet.wall (hq:quiet m I t e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t n e)
    (hx:x∈Walls m t n e) : Pledge I t n e x:=by
  obtain ⟨q,ht,hq',rfl⟩:=hx
  have h:Fit n e q:=⟨ht,hq'⟩
  refine ⟨hd.ready_edge h,fun g hg=>?_⟩
  rw [edge_apply,skew_turn,(hq g hg).1,ReciprocalSums.WeilPairing.Clock.turn_zero (h.twist g),sub_eq_zero]
  funext j
  exact (hq g hg).2 _ (hq' j)

lemma quiet.pulse (hq:quiet m I t e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t (n+1) e)
    {P:Geom m} (hp:(2:ℕ)^e • P=0)
    (hx:Pledge I t (n+1) e x) (hz:∀σ,act m σ P-P=x σ n) :
    ∃y:Row m,y∈Walls m t (n+1) e ∧ Pledge I t n e (x-y):=by
  let q:ℕ→Geom m:=fun j=>if j=n then P else 0
  have ht:∀j,n+1≤j→q j=0:=fun j hj=>ite_eq_right (by omega)
  have hw:edge m t (n+1) q∈Walls m t (n+1) e:=by
    refine ⟨q,ht,fun j=>?_,rfl⟩
    dsimp [q];split
    · exact hp
    · exact smul_zero _
  refine ⟨_,hw,(hx.sub (hq.wall hd hw)).slide ?_⟩
  intro g
  rw [Pi.sub_apply,Pi.sub_apply,edge_head t ht,show q n=P from ite_eq_left rfl,hz,sub_self]

theorem collapse {A B:Type} (u:A→B) :
    ∃p:A→A,(∀i,u i=u (p i)) ∧ ∀i j,u i=u j→p i=p j:=by
  let Q:=Setoid.ker u
  let p:A→A:=fun i=>Quotient.out (Quotient.mk Q i)
  refine ⟨p,fun i=>?_,fun i j h=>?_⟩
  · exact (show u (p i)=u i from Quotient.exact (Quotient.out_eq (Quotient.mk Q i))).symm
  exact congrArg Quotient.out (show Quotient.mk Q i=Quotient.mk Q j from Quotient.sound h)

def combine {A:Type} (u:A→Fin (2^e)) (v:A→Fin (2^b)) (h:e+b=c):
    A→Fin (2^c):=fun i=>
  Fin.cast (show 2^e*2^b=2^c by rw [←pow_add,h]) (finProdFinEquiv (u i,v i))

theorem split_eq {A:Type} (u:A→Fin (2^e)) (v:A→Fin (2^b)) (h:e+b=c)
    {i j:A} (he:combine u v h i=combine u v h j):u i=u j ∧ v i=v j:=by
  have hh : (u i,v i)=(u j,v j):=finProdFinEquiv.injective (Fin.ext (congrArg (fun x:Fin (2^c)=>x.val) he))
  exact Prod.mk.inj hh

lemma dual_shrink (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t n e) (hb:b≤n) :
    ReciprocalSums.WeilPairing.Clock.Dual ⊤ s t b e:=by
  refine ⟨hd.loc,fun σ hσ=>dvd_trans (pow_dvd_pow 2 (Nat.add_le_add_left hb e)) (hd.opp σ hσ),
    fun σ hσ τ hτ=>?_⟩
  exact (hd.comp σ hσ τ hτ).of_dvd (pow_dvd_pow 2 (Nat.add_le_add_left hb e))

lemma zero_rate (x:Row m) (hx:Pledge I t 0 e x) : x=0:=by
  funext g j
  exact (hx.ready.support g trivial).tail j (Nat.zero_le _)

end ReciprocalSums.DescentCohomology.Bank
end
