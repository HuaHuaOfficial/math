import DotsCTRaw

/-!
# Exact finite labels on coherent cochain towers

A label count 2^(e*b) forces rank at most b in the rational limit, as
long as the same fixed price works at each precision and the ordinary
subgroups admit lowering with bounded cost. No topological hypothesis
on the pointwise labels is needed. Primitivity is preserved before
passing to an ultrafilter.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCT.Bank
open AstraSelmer DotsCurve Filter
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {J K:Type} [Field K] {m:K} {V:Ultrafilter ℕ} {e b c d k r:ℕ}

def Fresh (v:J→O) : Prop := ∃j,PadicInt.toZModPow 1 (v j)≠0

theorem no_read (k:ℕ) (x:O) : PadicInt.toZModPow k x=0 ↔ (2:O)^k ∣ x := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,Nat.cast_ofNat]

theorem peel_read (v:J→O) (h:∃j, PadicInt.toZModPow k (v j)≠0) :
    ∃s < k, ∃w:J→O,Fresh w ∧ v=(2:ℕ)^s • w := by
  induction k generalizing v with
  | zero =>
    obtain ⟨j,hj⟩:=h
    exact (hj ((no_read 0 _).mpr (by simp))).elim
  | succ k ih =>
    by_cases hf:Fresh v
    · exact ⟨0,by omega,v,hf,by rw [pow_zero,one_smul]⟩
    simp only [Fresh,not_exists,not_not] at hf
    have he:∀j,∃w:O,v j=2*w:=by
      intro j
      obtain ⟨w,hw⟩:=(no_read 1 _).mp (hf j)
      exact ⟨w,by rwa [pow_one] at hw⟩
    choose u hu using he
    obtain ⟨j,hj⟩:=h
    obtain ⟨s,hs,w,hw,heq⟩:=ih u ⟨j,fun hh=>hj ((no_read _ _).mpr (by
      rw [hu,pow_succ']
      exact mul_dvd_mul_left _ ((no_read _ _).mp hh)))⟩
    refine ⟨s+1,by omega,w,hw,?_⟩
    rw [pow_succ',mul_smul,←heq]
    funext i
    rw [hu,Pi.smul_apply,two_smul,two_mul]


variable [Fintype J]

def scalarLift (k:ℕ) (v:J→ZMod (2^k)) (j:J) : O := ((v j).val:O)

omit [Fintype J] in
theorem lift_read (v:J→ZMod (2^k)) (j:J) :
    PadicInt.toZModPow k (scalarLift k v j)=v j := by
  rw [scalarLift,map_natCast,ZMod.natCast_zmod_val]

theorem count_names (h:b<Fintype.card J) (r d:ℕ) :
    ∃k:ℕ, ((r+d+k)*b)<k*Fintype.card J := by
  let k:=(r+d)*b+1
  have hr:k*(b+1) ≤ k*Fintype.card J:=Nat.mul_le_mul_left k h
  refine ⟨k,lt_of_lt_of_le ?_ hr⟩
  rw [add_mul,mul_add,mul_one]
  unfold k
  omega

theorem collide (φ:(J→O)→Fin (2^e)) (h:e < k*Fintype.card J) :
    ∃u w:J→O, φ u=φ w ∧ ∃s < k, ∃v:J→O,Fresh v ∧ u-w=(2:ℕ)^s • v := by
  have hc:Fintype.card (Fin (2^e)) < Fintype.card (J→ZMod (2^k)):=by
    rw [Fintype.card_fin,Fintype.card_fun,ZMod.card,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) h
  obtain ⟨u,w,hn,he⟩:=Fintype.exists_ne_map_eq_of_card_lt (fun v=>φ (scalarLift k v)) hc
  refine ⟨_,_,he,peel_read _ ?_⟩
  by_contra! hb
  apply hn
  funext j
  have h₀:=hb j
  rwa [Pi.sub_apply,map_sub,lift_read,lift_read,sub_eq_zero] at h₀

omit [Fintype J] in
theorem same_read {x y:J→O} (h:∀j,PadicInt.toZModPow e (x j)=PadicInt.toZModPow e (y j)) :
    ∃w:J→O,x-y=(2:ℕ)^e • w := by
  have hu (j:J):∃u:O,x j-y j=(2:O)^e*u:=
    (no_read e _).mp (by rw [map_sub,h j,sub_self])
  choose w hw using hu
  exact ⟨w,by funext j;rw [Pi.sub_apply,hw,Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]⟩

variable (X:(J→O)→ₗ[O]Raw m)

theorem agree_rows {x y:J→O} {r:ℕ}
    (h:∀j,PadicInt.toZModPow e (x j)=PadicInt.toZModPow e (y j)) (hr:r ≤ e) :
    X x r=X y r := by
  obtain ⟨w,hw⟩:=same_read h
  have he:(2:ℕ)^e • X w r=0:=by
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hr
    rw [pow_add,mul_comm,mul_smul,stop,smul_zero]
  have hz:=congrArg (fun f:Raw m=>f r) (congrArg X hw)
  rw [map_sub,map_nsmul] at hz
  exact sub_eq_zero.mp (hz.trans he)

theorem slab {x:Raw m} (hx:x∈coherent m V) (hr:r ≤ e) :
    ∀ᶠ i in V,(2:ℕ)^(e-r) • (x e).val i=(x r).val i := by
  induction e,hr using Nat.le_induction with
  | base=>exact Eventually.of_forall fun _=>by rw [Nat.sub_self,pow_zero,one_smul]
  | succ e he ih=>
    filter_upwards [ih,hx e] with i hi hh
    rw [show e+1-r=e-r+1 by omega,pow_succ,mul_smul,hh,hi]

theorem slab_all (hx:∀v,X v∈coherent m V) (hr:r ≤ e) :
    ∀ᶠ i in V,∀u,(2:ℕ)^(e-r) • (X u e).val i=(X u r).val i := by
  filter_upwards [eventually_all.mpr (fun z:J→ZMod (2^e)=>
    slab (hx (scalarLift e z)) hr)] with i hi
  intro u
  let z:J→ZMod (2^e):=fun j=>PadicInt.toZModPow e (u j)
  have hh (j:J):PadicInt.toZModPow e (u j)=PadicInt.toZModPow e (scalarLift e z j):=
    (lift_read z j).symm
  rw [agree_rows X hh le_rfl,agree_rows X hh hr]
  exact hi z


def Rate (V:Ultrafilter ℕ) (P:ℕ→ℕ→AddSubgroup (Row m)) (b d:ℕ) : Prop :=
  ∀e:ℕ,∀ᶠ i in V,∃φ:(J→O)→Fin (2^(e*b)),∀u w,φ u=φ w →
       (2:ℕ)^d • (X (u-w) e).val i∈P e i

def Refund (V:Ultrafilter ℕ) (P:ℕ→ℕ→AddSubgroup (Row m)) (c:ℕ) : Prop :=
  ∀e:ℕ,∀ᶠ i in V,∀r ≤ e,∀y∈P e i,(2:ℕ)^r • y=0→(2:ℕ)^c • y∈P r i

variable {P:ℕ→ℕ→AddSubgroup (Row m)}

theorem refund_coefficient (h:b<Fintype.card J) (hx:∀v,X v∈coherent m V)
    (hr:Rate X V P b d) (hp:Refund V P c) (r:ℕ) :
    ∀ᶠ i in V,∃v:J→O,Fresh v ∧ ∀t ≤ r,(2:ℕ)^c • (X v t).val i∈P t i := by
  obtain ⟨k,hk⟩:=count_names h r d
  let e:=r+d+k
  have hh:∀ᶠ i in V,∀t:Fin (r+1),∀u,(2:ℕ)^(e-t.val) • (X u e).val i=(X u t.val).val i :=
    eventually_all.mpr fun t=>slab_all X hx (by unfold e;omega)
  filter_upwards [hr e,hp e,hh] with i hi hl hd
  obtain ⟨φ,hφ⟩:=hi
  obtain ⟨u,w,he,s,hs,v,hv,huw⟩:=collide φ hk
  have h₀:=hφ u w he
  rw [huw,map_nsmul] at h₀
  change (2:ℕ)^d • ((2:ℕ)^s • (X v e).val i)∈_ at h₀
  rw [←mul_smul,←pow_add] at h₀
  refine ⟨v,hv,fun t ht=>hl t (by unfold e;omega) _ ?_ ?_⟩
  · have htt:=hd (⟨t,by omega⟩:Fin (r+1)) v
    change (2:ℕ)^(e-t) • (X v e).val i=(X v t).val i at htt
    rw [←htt,show e-t=e-t-(d+s)+(d+s) by unfold e;omega,pow_add,mul_smul]
    exact (P e i).nsmul_mem h₀ _
  · funext σ j
    exact value (X v) t i σ j

theorem single_window (h:b<Fintype.card J) (hx:∀v,X v∈coherent m V)
    (hr:Rate X V P b d) (hp:Refund V P c) (r:ℕ) :
    ∃v:J→O,Fresh v ∧ ∀ᶠ i in V,∀t ≤ r,(2:ℕ)^c • (X v t).val i∈P t i := by
  have hz:∀ᶠ i in V,∃z:J→ZMod (2^(r+1)),
      Fresh (scalarLift (r+1) z) ∧
      ∀t ≤ r,(2:ℕ)^c • (X (scalarLift (r+1) z) t).val i∈P t i:=by
    filter_upwards [refund_coefficient X h hx hr hp r] with i hi
    obtain ⟨v,⟨j,hj⟩,hv⟩:=hi
    let z:J→ZMod (2^(r+1)):=fun k=>PadicInt.toZModPow (r+1) (v k)
    have eq (k:J):PadicInt.toZModPow (r+1) (scalarLift (r+1) z k)=
        PadicInt.toZModPow (r+1) (v k):=lift_read z k
    refine ⟨z,⟨j,?_⟩,fun t ht=>?_⟩
    · rw [←PadicInt.cast_toZModPow (p:=2) 1 (r+1) (by omega),eq,
        PadicInt.cast_toZModPow (p:=2) 1 (r+1) (by omega)]
      exact hj
    rw [agree_rows X eq (show t ≤ r+1 by omega)]
    exact hv t ht
  obtain ⟨z,hz'⟩:=Ultrafilter.eventually_exists_iff.mp hz
  exact ⟨scalarLift (r+1) z,hz'.exists.choose_spec.1,hz'.mono (fun _ h=>h.2)⟩

theorem fixed_entries {A:ℕ→J→O} {B:J→O} (hh:Tendsto A V (𝓝 B)) (e:ℕ) :
    ∀ᶠ i in V,∀j:J,PadicInt.toZModPow e (A i j)=PadicInt.toZModPow e (B j) := by
  refine eventually_all.mpr fun j=>?_
  have ht:=tendsto_pi_nhds.mp hh j
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _
    (by positivity : 0<((2:ℕ):ℝ)^(-(e:ℤ))))] with i hi
  have he:=hi.le
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero] at he
  exact he

theorem rational_dependence (h:b<Fintype.card J) (hV:(V:Filter ℕ)≤atTop)
    (hx:∀v,X v∈coherent m V) (hr:Rate X V P b d) (hp:Refund V P c) :
    ∃v:J→O,Fresh v ∧ (2:ℕ)^c • X v∈every m V P := by
  choose A hA he using single_window X h hx hr hp
  let v:=(V.map A).lim
  have ht:Tendsto A V (𝓝 v):=(V.map A).le_nhds_lim
  obtain ⟨k,hk⟩:=(fixed_entries ht 1).exists
  obtain ⟨j,hj⟩:=hA k
  refine ⟨v,⟨j,(hk j) ▸ hj⟩,?_⟩
  intro e
  obtain ⟨i,hi,hi'⟩:=((fixed_entries ht e).and
    ((eventually_ge_atTop e).filter_mono hV)).exists
  filter_upwards [he i] with l hl
  have hh:=hl e hi'
  rw [agree_rows X hi le_rfl] at hh
  exact hh

#print axioms peel_read
#print axioms collide
#print axioms agree_rows
#print axioms slab_all
#print axioms refund_coefficient
#print axioms single_window
#print axioms rational_dependence
end DotsCT.Bank
end