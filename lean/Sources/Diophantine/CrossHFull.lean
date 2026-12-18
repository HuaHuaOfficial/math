import DotsCrossHGuard

/-! CP1628–1641. Lift one actual residual row across every joint (2,T)-diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} [CharZero K] {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  (g:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠D) (hd:D≠0)
  {h7:1+(7+1)≤h} (u:First R (micro m D ξ ζ h7))

include g hm hl hd in
theorem initial (hs:7≤n) :
    ∃f:Γ K→Artin.Slot m D a b n,
      DotsCT.Block.One R f ∧ (∀σ,Shallow 7 (f σ)) ∧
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
    rw [(delta (orbit ξ ζ ht hn) f σ τ).property.2 i j (Or.inl (by omega)),nsmul_zero]
  intro σ j
  rw [he b hi le_rfl,show depth a b (0+1) b = a-1 by unfold depth;omega]

include g hm hl hd in
theorem diagonals (d:ℕ) (hd':0<d) (hs:8*d≤n+1) :
    ∃f:Γ K→Artin.Slot m D a b n,
      DotsCT.Block.One R f ∧ (∀σ,Shallow (8*d-1) (f σ)) ∧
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
    exact congrArg (fun x:Artin.Slot m D a b n=>x.val i j) heq
  · have heq:=congrArg Subtype.val (hf.vanish (g.hi h))
    exact heq
  · have heq:=congrArg Subtype.val (hf.strict _ (g.hf σ))
    exact heq
  dsimp only
  rw [first_eqn v σ τ,AddSubgroup.coe_add,orbit_apply]

#print axioms DotsLift.CrossPrime.Triad.Repair.initial
#print axioms DotsLift.CrossPrime.Triad.Repair.diagonals
#print axioms DotsLift.CrossPrime.Triad.Repair.full_lift
end DotsLift.CrossPrime.Triad.Repair
end

/-! CP1642–1657. A true (2,T)-socle point lifts to the furthest possible corner. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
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
  simp only [h,nsmul_zero,Finset.sum_const_zero]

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
  refine ⟨⟨f,⟨DotsLift.CrossPrime.Triad.Relative.near loc,fun g hg=>Subtype.ext (hs g hg),?_⟩,?_⟩,fun _=>rfl⟩
  · intro g hg t
    have hz:f g=0:=Subtype.ext (ho g hg)
    rw [he g t,he t g,hz,zero_add,map_zero,add_zero,(G.low 7 h7).fixed g hg]
    exact ⟨rfl,rfl⟩
  funext σ τ
  rw [delta_apply,he,sub_self]
  rfl

include G in
theorem raise_socle [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0)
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
  rw [upper x σ (by omega) j,y.property.2.1 _ _ _ (Or.inl (by omega)),nsmul_zero]

#print axioms DotsLift.CrossPrime.Triad.Repair.reduce_t
#print axioms DotsLift.CrossPrime.Triad.Repair.from_socle
#print axioms DotsLift.CrossPrime.Triad.Repair.raise_socle
end DotsLift.CrossPrime.Triad.Repair
end
