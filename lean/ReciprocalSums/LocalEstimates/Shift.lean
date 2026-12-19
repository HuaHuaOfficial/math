import ReciprocalSums.LocalEstimates.Split

/-! Lift a *change* of split label (not only a stabilizer) through any inert
product. The correcting inertia word may depend on the label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {B B' a:ℕ} {ε:ℚ} {γ τ:Γ ℚ} {U:Axes (Geom m)}
  {I J':Type*} [DecidableEq I] [CommGroup J'] {v:I→Derivative.Place χ}
  {y z:A} {d:ℤ} {Δ:Distribution χ J'} [NeZero N]

omit [DecidableEq I] in
theorem Active.repair_cross {l:Derivative.Place χ} (hv:Active m r N B l)
    (h:Transit o π ιc χ n B' H) (h':Transit o π ιc χ n B' J) (hb:B'≤B)
    (hk:0<k) (hp:Pool N l.q k) (hy:Primitive H y (l.q*k)) (hz:Primitive J z (l.q*k))
    {g:cutGroup χ}
    (he:g.val (liftJ ιc (point π o (ladder H y k)) 0)=
      liftJ ιc (point π o (ladder J z k)) 0) :
    ∃a:ℕ,a<l.q+1 ∧ ((l.inertia^a)⁻¹*g).val.toRingHom ∘
      liftJ ιc (point π o (ladder H y (l.q*k))) =
      liftJ ιc (point π o (ladder J z (l.q*k))) := by
  let _ : Fact l.q.Prime := ⟨hv.prime⟩
  obtain ⟨K,hK,hc,ha,ρ,f,σ,hσ,hu,_,_⟩ := hv.datum
  rw [←hσ]
  have hb' := hb.trans_lt hv.large
  obtain ⟨J₁,w,hJ,hw,ht⟩ := h.all g (Nat.mul_pos hv.prime.pos hk) hy
  have hd : k∣l.q*k := dvd_mul_left _ _
  have h₀ := (h'.base l.q hb' hv.cop K ρ).along hv.odd hk hp (hz.restrict hd)
  have h₁ := (hJ l.q hb' hv.cop K ρ).along hv.odd hk hp (hw.restrict hd)
  obtain ⟨a,ha',hs⟩ := h₀.correct h₁ (hz.step Fact.out) (hw.step Fact.out)
    hv.odd hv.cop hv.inert hu (he.symm.trans (congrFun (ht k hd) 0))
  refine ⟨a,ha',?_⟩
  funext i
  change (σ.val^a).val.symm (g.val _) = _
  exact (σ.val^a).val.symm_apply_eq.mpr
    ((congrFun (ht _ dvd_rfl) i).trans (congrFun hs i).symm)

theorem Transit.cross_word (h:Transit o π ιc χ n B' H) (h':Transit o π ιc χ n B' J)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k) (hz:∀k,Primitive J z k)
    {g:cutGroup χ} (hg:g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder J z q))) (s:Finset I) :
    ∃w∈Subgroup.closure {u | ∃i∈s,(v i).inertia=u},
       (w⁻¹*g).val.toRingHom ∘ liftJ ιc (point π o (ladder H y (code v s * q))) =
         liftJ ιc (point π o (ladder J z (code v s * q))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,Subgroup.one_mem _,?_⟩
    rw [code_empty,one_mul,inv_one,one_mul]
    exact hg
  | @insert i s hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨a,_,ht⟩ := (ha i).repair_cross h h' hB (Nat.mul_pos (code_pos ha s) hq) ((code_pool ha hs hi).append_split (hp i))
      (hy _) (hz _) (g:=w⁻¹*g) (congrFun he 0)
    let P : Subgroup (cutGroup χ) :=
      Subgroup.closure {u | ∃j∈insert i s,(v j).inertia=u}
    have hw' : w∈P := by
      apply Subgroup.closure_mono _ hw
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨j,Finset.mem_insert_of_mem hj,rfl⟩
    have hi' : (v i).inertia∈P :=
      Subgroup.subset_closure ⟨i,Finset.mem_insert_self _ _,rfl⟩
    refine ⟨w*(v i).inertia^a,P.mul_mem hw' (P.pow_mem hi' a),?_⟩
    rw [code_add v hi,mul_assoc,mul_inv_rev,mul_assoc]
    exact ht

omit [DecidableEq I] [NeZero N] in
theorem correctable_word {P:Finset I→Geom m} (c:Cube U τ r a Δ v P) (s:Finset I) :
    Subgroup.closure {g | ∃i∈s,(v i).inertia=g} ≤ correctable χ (derived v P s) a := by
  rw [Subgroup.closure_le]
  rintro g ⟨i,hi,rfl⟩
  have he : s=insert i (s.erase i) := (Finset.insert_erase hi).symm
  have ha := c.edges (s.erase i) i (Finset.notMem_erase _ _)
  rw [←he] at ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hy⟩ := ha
  obtain ⟨b,hq⟩ := c.aux i
  obtain ⟨A,hA⟩ := counted_correction hq hy.old hy.new hy.period hy.norm
  have hj : v i ∈ indices v s := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
  obtain ⟨t,ht,-⟩ := move_to_front (c.abel s) hj
  unfold derived
  rw [ht]
  exact ⟨_,Corrects.product ((c.abel s).derivative _ _) hA t⟩

theorem Transit.derive_cross (h:Transit o π ιc χ n B' H) (h':Transit o π ιc χ n B' J)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k) (hz:∀k,Primitive J z k)
    {g:cutGroup χ} (hg:g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder J z q)))
    (c:Cube U τ r a Δ v (splitSource q o π ιc M m d H y v))
    (c':Cube U τ r a Δ v (splitSource q o π ιc M m d J z v))
    (s:Finset I) :
    ∃x,AbelianAt χ x ∧ (2^a:ℕ) • x =
      move m g (derived v (splitSource q o π ιc M m d H y v) s) -
        derived v (splitSource q o π ιc M m d J z v) s := by
  obtain ⟨w,hw,he⟩:=h.cross_word h' hq hp hB ha hs hy hz hg s
  have he' : move m (w⁻¹*g) (splitSource q o π ιc M m d H y v s)=
      splitSource q o π ιc M m d J z v s := by
    unfold splitSource readAt
    rw [map_zsmul]
    exact congrArg (fun Z:Geom m=>d • Z) (move_value M m he)
  have hm : move m (w⁻¹*g) (derived v (splitSource q o π ιc M m d H y v) s)=
      derived v (splitSource q o π ιc M m d J z v) s := by
    unfold derived
    rw [(c.abel s).product_move,he']
  obtain ⟨x,hx,hv⟩:=correctable_word c' s hw
  refine ⟨x,hx,?_⟩
  rw [hv,←hm,←move_mul,mul_inv_cancel_left]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
