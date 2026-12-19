import ReciprocalSums.CMForms.CMActualCube

/-! Relative inert products above a prescribed odd split conductor.
The old splitting line is part of the initial face and is not another
inert derivative.  Only the new places contribute to the correction. -/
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
  {I J':Type*} [DecidableEq I] [Group J'] {v:I→Derivative.Place χ}
  {y:A} {d:ℤ} {Δ:Distribution χ J'} [NeZero N]

omit [DecidableEq I] in
theorem probe_budget {K:ℕ} (s:Sample K ε m) (hr:RealBase m U χ τ)
    (hr₀:0<r) (hχ:Cuts (-(r:ℚ)) χ) (hQ:q.Prime) (hQ₂:2<q) (hQN:¬q∣N)
    (v:I→Derivative.Place χ) [Fintype I] (ha:2≤a) :
    ∃ b,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a b ℓ g →
      ∃σ:cutGroup χ,let z : Derivative.Place χ := ⟨ℓ,σ,g⟩;
        Active m r N B z ∧ Pool N ℓ q ∧ (∀i,(v i).q<ℓ) ∧
        ∃c,Counted U χ τ r a c ℓ g := by
  let T := max (max (max B N) (max q m.den)) (Finset.univ.sup fun i=>(v i).q)
  obtain ⟨b,hb⟩:=hr.real.count_bound s (a-1) T
  refine ⟨b,?_⟩
  intro ℓ g hg
  have h:=@hb U χ r ℓ g
  rw [Nat.sub_add_cancel (show 1≤a by omega)] at h
  have hc:=h hg
  have ht:T<ℓ:=hc.fresh
  have hx:= (max_lt_iff.mp ht).1
  have hn:¬ℓ∣N:=Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (max_lt_iff.mp (max_lt_iff.mp hx).1).2
  have hq:= (max_lt_iff.mp (max_lt_iff.mp hx).2).1
  obtain ⟨σ,hσ⟩:=activate s hc hr₀ hχ hn
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  refine ⟨σ,hσ.below (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),?_,?_,T,hc⟩
  · intro z hzp hzd
    have he: z=q:=(Nat.prime_dvd_prime_iff_eq hzp hQ).mp hzd
    subst z
    exact ⟨hQ₂,hQN,Nat.not_dvd_of_pos_of_lt hQ.pos hq⟩
  · exact fun i=>(Finset.le_sup (f:=fun i=>(v i).q) (Finset.mem_univ i)).trans_lt (max_lt_iff.mp ht).2


theorem Pool.append_split {Q N k q:ℕ} (h:Pool N Q k) (hv:Pool N Q q) :
    Pool N Q (k*q) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (h p hp) (hv p hp)

def splitSource (q:ℕ) (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (m:ℚ) (d:ℤ) (H:AddSubgroup A) (y:A)
    (v:I→Derivative.Place χ) (s:Finset I) : Geom m :=
  readAt M m d ιc π o (ladder H y (code v s * q))

theorem Transit.split_word (h:Transit o π ιc χ n B' H)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    {g:cutGroup χ} (hg:g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder H y q))) (s:Finset I) :
    ∃w∈Subgroup.closure {u | ∃i∈s,(v i).inertia=u},
       (w⁻¹*g).val.toRingHom ∘ liftJ ιc (point π o (ladder H y (code v s * q))) =
         liftJ ιc (point π o (ladder H y (code v s * q))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,Subgroup.one_mem _,?_⟩
    rw [code_empty,one_mul,inv_one,one_mul]
    exact hg
  | @insert i s hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨a,_,ht⟩ := (ha i).repair h hB (Nat.mul_pos (code_pos ha s) hq) ((code_pool ha hs hi).append_split (hp i))
      (hy _) (g:=w⁻¹*g) (congrFun he 0)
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

theorem Transit.split_generate (h:Transit o π ιc χ n B' H)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder H y q))) (M:Model) (d:ℤ) (s:Finset I) :
    Δ.π.ker ≤ Subgroup.closure {g |
      move m g (splitSource q o π ιc M m d H y v s)=splitSource q o π ιc M m d H y v s ∨
      ∃i∈s,(v i).inertia=g} := by
  intro g hg'
  obtain ⟨w,hw,he⟩ := h.split_word hq hp hB ha hs hy (hg g hg') s
  let P : Subgroup (cutGroup χ) := Subgroup.closure {u |
      move m u (splitSource q o π ιc M m d H y v s)=splitSource q o π ιc M m d H y v s ∨
      ∃i∈s,(v i).inertia=u}
  have hw' : w∈P := Subgroup.closure_mono (fun _ hh=>Or.inr hh) hw
  have h₀ : w⁻¹*g∈P := by
    apply Subgroup.subset_closure
    left
    unfold splitSource readAt
    rw [map_zsmul]
    exact congrArg (fun Z:Geom m=>d • Z) (move_value M m he)
  have he' := P.mul_mem hw' h₀
  rwa [mul_inv_cancel_left] at he'

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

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
variable {B B' a t:ℕ} {ε:ℚ} {γ τ:Γ ℚ} {U:Axes (Geom m)}
  {I J':Type*} [CommGroup J'] {v:I→Derivative.Place χ}
  {y:A} {d:ℤ} {Δ:Distribution χ J'} [NeZero N]
  [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

theorem Transit.split_cube (h:Transit o π ιc χ n B' H)
    (hq₀:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hH:Contains H t) (ht:0<t) (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder H y q)))
    (hc:∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob)
    (hq:∀i,Quiet Δ (v i).q)
    {B₀:ℕ} (hU:Uniform o ιc M m d n B₀) (hb₀:B₀≤B) :
    Cube U τ r a Δ v (splitSource q o π ιc M m d H y v) := by
  refine ⟨?_,?_,h.split_generate hq₀ hp hB ha hs hy hg M d,hc,hq,?_⟩
  · intro s
    exact (hH.ladder y _).abelian (Nat.mul_pos (Nat.mul_pos (code_pos ha s) hq₀) ht) o δ ho hχ M m d ιc
  · intro s g hγ
    exact (hH.ladder y _).reversed (Nat.mul_pos (Nat.mul_pos (code_pos ha s) hq₀) ht) o δ ho hχ M m d ιc hγ
  intro s i hi
  unfold splitSource
  rw [code_add v hi,mul_assoc]
  exact (ha i).adjacent h hB hH ht δ ho hχ (Nat.mul_pos (code_pos ha s) hq₀) ((code_pool ha hs hi).append_split (hp i)) (hy _)
    hU hb₀

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
