import ReciprocalSums.LocalOperators.Step
import ReciprocalSums.LocalOperators.Loss

/-! Lift one actual residual row across every joint (2,T)-diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} [CharZero K] {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  (g:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠1) (hd:D≠0)
  {h7:1+(7+1)≤h} (u:First R (micro m D ξ ζ h7))

include g hm hl hd in
theorem initial (hs:7≤n) :
    ∃f:Γ K→Slot m D a b n,
      Block.One R f ∧ (∀σ,Shallow 7 (f σ)) ∧
      (∀σ τ,Veiled 1 (delta (orbit ξ ζ ht hn) f σ τ)) ∧
      ∀σ j,(2:ℕ)^(a-1) • (f σ).val b j = (u.val σ).val 0 j := by
  have ha:=g.ha
  obtain ⟨f,hf,hw,hv,he⟩:=raise_rows hm hl hd a b 0 n hs (fun _=>u.val) (fun _=>u.property.1)
  have hi:Active a b 0 b := by unfold Active;omega
  refine ⟨f,hf,hw,?_,?_⟩
  · intro σ τ i j
    by_cases hb:i=b
    · subst i
      rw [←active_delta hv hi (he b hi le_rfl) hs ht hn h7 σ τ j,u.property.2]
      rfl
    by_cases hlt:i<b
    · rw [show depth a b 1 i=a by unfold depth;omega]
      exact (delta (orbit ξ ζ ht hn) f σ τ).property.1 i j
    rw [(delta (orbit ξ ζ ht hn) f σ τ).property.2 i j (Or.inl (by omega)),smul_zero]
  intro σ j
  rw [he b hi le_rfl,show depth a b (0+1) b = a-1 by unfold depth;omega]

include g hm hl hd in
theorem diagonals (d:ℕ) (hd':0<d) (hs:8*d≤n+1) :
    ∃f:Γ K→Slot m D a b n,
      Block.One R f ∧ (∀σ,Shallow (8*d-1) (f σ)) ∧
      (∀σ τ,Veiled d (delta (orbit ξ ζ ht hn) f σ τ)) ∧
      ∀σ j,(2:ℕ)^(a-1) • (f σ).val b j = (u.val σ).val 0 j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd₀:d=0
    · subst d
      exact initial g hm hl hd u (by omega)
    obtain ⟨f,hf,hw,hv,he⟩:=ih (by omega) (by omega)
    obtain ⟨z,hz,hz',ht',h⟩:=advance g hm hl hd (by omega:d>0) hs hf hw hv
    exact ⟨z,hz,hz',ht',fun σ j=>(h σ j).trans (he σ j)⟩

include g hm hl hd in
theorem full_lift (hs:8*(a+b)≤n+1) :
    ∃x:Cell m D (project ξ) (project ζ) I F a b n,
      ∀σ j,(2:ℕ)^(a-1) • x.val σ b j = (u.val σ).val 0 j := by
  have ha:=g.ha
  obtain ⟨f,hf,_,hv,he⟩:=diagonals g hm hl hd u (a+b) (by omega) hs
  have hz:delta (orbit ξ ζ ht hn) f=0:=by
    funext σ τ
    apply Subtype.ext
    funext i j
    have h:=hv σ τ i j
    rw [show depth a b (a+b) i=0 by unfold depth;omega,pow_zero,one_smul] at h
    exact h
  let v:First R (orbit ξ ζ ht hn) := ⟨f,hf,hz⟩
  refine ⟨⟨fun σ=>(v.val σ).val,fun σ=>(v.val σ).property.1,
    fun σ=>(v.val σ).property.2,fun i j σ=>?_,fun σ h=>?_,fun σ=>?_,fun σ τ=>?_⟩,he⟩
  · filter_upwards [hf.near σ] with τ heq
    exact congrArg (fun x:Slot m D a b n=>x.val i j) heq
  · have heq:=congrArg Subtype.val (hf.vanish (g.hi h))
    exact heq
  · have heq:=congrArg Subtype.val (hf.strict _ (g.hf σ))
    exact heq
  dsimp only
  rw [first_eqn v σ τ,AddSubgroup.coe_add,orbit_apply]

end ReciprocalSums.DescentCohomology.Repair
end

/-! A true (2,T)-socle point lifts to the furthest possible corner. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  (G:Guard m D ξ ζ R I F ht hn)
  (x:Soc m D (project ξ) (project ζ) I F a b n)

theorem reduce_t {v:Board m D} (σ:Γ K) {s u:Γ K→ℕ} (b n:ℕ)
    (ht:∀i j,0 < i→v i j=0) : wave s u 0 n σ v=wave s u b n σ v := by
  funext i j
  rw [wave_apply,wave_apply,Finset.sum_range_one]
  symm
  apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))
  intro k _ hk
  have h (l:ℕ) : act m D σ (v (i+k) (j+l))=0:=by
    rw [ht _ _ (by omega),act_zero]
  simp only [h,smul_zero,Finset.sum_const_zero]

include G in
theorem from_socle (hl:8≤n) (hs:∀g∈R.strict,x.val.val g=0)
    (ho:∀g∈R.outside,x.val.val g=0) (h7:1+(7+1)≤h) :
    ∃u:First R (micro m D ξ ζ h7),∀σ,(u.val σ).val=x.val.val σ := by
  obtain ⟨_,_,loc,_,_,hc⟩:=x.val.property
  let f:Γ K→Beam m D 7:=fun σ=>⟨x.val.val σ,
    fun i j=>by rw [pow_one,two_smul];exact two x σ i j,by
      rintro i j (e|e)
      · exact upper x σ e j
      by_cases hi:i=0
      · subst i; exact short x hl G.drop σ j e
      exact upper x σ (by omega) j⟩
  have he (σ τ:Γ K) : f (σ*τ)=f σ+micro m D ξ ζ h7 σ (f τ) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add,micro_apply,wave_eq σ (by omega:7≤n)
      (fun i j hj=>(f τ).property.2 _ _ (Or.inr hj)),
      reduce_t σ b n (fun i j hi=>(f τ).property.2 _ _ (Or.inl hi))]
    exact hc σ τ
  refine ⟨⟨f,⟨ReciprocalSums.DescentCohomology.Relative.near loc,fun g hg=>Subtype.ext (hs g hg),?_⟩,?_⟩,fun _=>rfl⟩
  · intro g hg t
    have hz:f g=0:=Subtype.ext (ho g hg)
    rw [he g t,he t g,hz,zero_add,map_zero,add_zero,(G.low 7 h7).fixed g hg]
    exact ⟨rfl,rfl⟩
  funext σ τ
  rw [delta_apply,he,sub_self]
  rfl

include G in
theorem raise_socle [CharZero K] (hm:m≠0) (hl:m≠1) (hd:D≠0)
    (h8:8≤n) (hw:8*(a+b)≤n+1) (hs:∀g∈R.strict,x.val.val g=0)
    (ho:∀g∈R.outside,x.val.val g=0) :
    ∃y:Cell m D (project ξ) (project ζ) I F a b n,(2:ℕ)^(a-1) • ((Artin.T^b) y)=x.val := by
  obtain ⟨u,hu⟩:=from_socle G x h8 hs ho (by omega)
  obtain ⟨y,hy⟩:=full_lift G hm hl hd u hw
  refine ⟨y,Subtype.ext ?_⟩
  funext σ i j
  change (2:ℕ)^(a-1) • ((Artin.T^b) y).val σ i j=_
  rw [t_power]
  by_cases hi:i=0
  · subst i
    rw [zero_add,hy,hu]
  rw [upper x σ (by omega) j,y.property.2.1 _ _ _ (Or.inl (by omega)),smul_zero]

end ReciprocalSums.DescentCohomology.Repair
end

/-! Digit stacks over a nilpotent endomorphism; no linear
choice of lifts is required. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open scoped Classical
open ReciprocalSums.DescentCohomology.Dual
variable {M V:Type} [AddCommGroup M]

def stack (A:Module.End ℤ M) (z:V→M) (q:ℕ) (f:Fin q→V) :=
  ∑i:Fin q,(A^i.val) (z (f i))

theorem stack_inj (A:Module.End ℤ M) (z:V→M) (q:ℕ)
    (hz:A^q=0) (hi:Function.Injective (fun v=> (A^(q-1)) (z v))) :
    Function.Injective (stack A z q) := by
  intro f g h
  by_contra hn
  let S:=Finset.univ.filter (fun i=>f i≠g i)
  have hs:S.Nonempty:=by
    obtain ⟨i,hh⟩:=Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
  let i:=S.min' hs
  have hfg:f i≠g i:=(Finset.mem_filter.mp (S.min'_mem hs)).2
  let t:=q-1-i.val
  have he: (A^t) (stack A z q f-stack A z q g)=0:=by rw [h,sub_self,map_zero]
  unfold stack at he
  rw [←Finset.sum_sub_distrib,map_sum] at he
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
  · rw [map_sub,←mul_apply_eq_comp,←mul_apply_eq_comp,←pow_add,
      show t+i.val=q-1 by unfold t;omega] at he
    exact hfg (hi (sub_eq_zero.mp he))
  intro j _ hj
  by_cases heq:f j=g j
  · rw [heq,sub_self,map_zero]
  have hle:i≤j:=Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
  have hlt:i<j:=lt_of_le_of_ne hle (Ne.symm hj)
  have hq:q≤t+j.val:=by unfold t;omega
  have hu:A^(t+j.val)=0:=by
    rw [←Nat.sub_add_cancel hq,pow_add,hz,mul_zero]
  rw [map_sub,←mul_apply_eq_comp,←mul_apply_eq_comp,←pow_add,hu]
  exact sub_self (0:M)

def doubleMap (M:Type) [AddCommGroup M] : Module.End ℤ M := (2:ℕ) • 1

theorem double_power (q:ℕ) (x:M) : (doubleMap M^q) x=(2:ℕ)^q • x:=by
  induction q with
  | zero => rw [pow_zero,pow_zero,one_smul];rfl
  | succ q ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul]
    rfl

theorem stack_bound (T:Module.End ℤ M) (z:V→M) (a b:ℕ)
    (hz:T^(b+1)=0) (hk:∀x:M,(2:ℕ)^a • x=0)
    (hi:Function.Injective (fun v=>(2:ℕ)^(a-1) • (T^b) (z v)))
    [Finite M] [Finite V] :
    (Nat.card V ^ a)^(b+1) ≤ Nat.card M := by
  have hf:doubleMap M^a=0:=by
    apply LinearMap.ext
    intro x
    rw [double_power,hk]
    rfl
  have he:=stack_inj (doubleMap M) (fun v=>(T^b) (z v)) a hf
    (by simp only [double_power];exact hi)
  have ht:Function.Injective (fun w=> (T^(b+1-1)) (stack (doubleMap M) z a w)) := by
    intro f g h
    apply he
    simpa only [stack,Nat.add_sub_cancel,map_sum,double_power,map_nsmul] using h
  let _:=Fintype.ofFinite V
  let _:=Fintype.ofFinite M
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (stack_inj T (stack (doubleMap M) z a) (b+1) hz ht)

end ReciprocalSums.DescentCohomology.Repair
end

/-! Untruncated cardinal lower bound at every actual stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  {w z:Γ K→ℕ}

theorem probe_bound (l:Fin d→Dual.Char (Cell m D w z I F a b n))
    (hp:Function.Injective (probes T l (b+1))) :
    Finite (Cell m D w z I F a b n) ∧
    Nat.card (Cell m D w z I F a b n)≤(2^a)^(d*(b+1)) := by
  have hu (x:Cell m D w z I F a b n) (v:Fin d × Fin (b+1)) :
      (2:ℕ)^a • probes T l (b+1) x v=0 := by
    change ((2:ℕ)^a • (probes T l (b+1) x)) v=0
    rw [←map_nsmul,killed,map_zero]
    rfl
  choose r hr using fun x v=>packed _ (hu x v)
  have hi:Function.Injective r:=by
    intro x y e
    apply hp
    funext v
    rw [←hr x v,←hr y v,e]
  let : Fintype (Cell m D w z I F a b n):=Fintype.ofInjective r hi
  refine ⟨inferInstance,?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    using Fintype.card_le_of_injective _ hi

theorem exact_size [CharZero K] (G:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠1) (hd:D≠0)
    (h8:8≤n) (hw:8*(a+b)≤n+1)
    (hs:∀x:Soc m D (project ξ) (project ζ) I F a b n,∀g∈R.strict,x.val.val g=0)
    (ho:∀x:Soc m D (project ξ) (project ζ) I F a b n,∀g∈R.outside,x.val.val g=0)
    (e:(Fin d→ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern (project ζ)) I F 8)
    (l:Fin d→Dual.Char (Cell m D (project ξ) (project ζ) I F a b n))
    (hp:Function.Injective (probes T l (b+1))) :
    Nat.card (Cell m D (project ξ) (project ζ) I F a b n)=(2^a)^(d*(b+1)) := by
  obtain ⟨hfin,hmax⟩:=probe_bound l hp
  let Y:(Fin d→ZMod 2) ≃ Soc m D (project ξ) (project ζ) I F a b n:=
    e.toEquiv.trans (leaf_equiv G.ha h8 G.drop).symm.toEquiv
  choose y hy using fun t=>raise_socle G (Y t) hm hl hd h8 hw (hs _) (ho _)
  have hi:Function.Injective (fun t=>(2:ℕ)^(a-1) • (Artin.T^b) (y t)):=by
    intro t u he
    exact Y.injective (Subtype.ext ((hy t).symm.trans (he.trans (hy u))))
  have hg:=stack_bound Artin.T y a b t_zero killed hi
  have hcard:Nat.card (Fin d→ZMod 2)=2^d:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [hcard,←pow_mul,←pow_mul,mul_left_comm d a (b+1),pow_mul (2:ℕ) a (d*(b+1))] at hg
  exact le_antisymm hmax hg

end ReciprocalSums.DescentCohomology.Repair
end
