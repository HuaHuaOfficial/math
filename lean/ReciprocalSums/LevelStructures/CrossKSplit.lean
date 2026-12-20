import ReciprocalSums.LevelStructures.CrossKActive
import ReciprocalSums.PrimeSelection.CrossPCoupled
import ReciprocalSums.Cohomology.CrossMCube

/-! Preserve the original split prime throughout the input line.
Only added inert primes contribute derivative directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
  {B B' a b:ℕ} {γ τ:Γ ℚ} {U:Axes (Geom α β)}
  {y:A} {d:ℤ}

theorem Active.adjacent {v:ReciprocalSums.EllipticCurves.Derivative.Place χ} [NeZero N] [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] (hv:Active α β r N B v)
    (h:Transit o π ιc χ n B' H) (hb:B'≤B) {t:ℕ} (hH:Contains H t) (ht:0<t)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hk:0<k) (hp:Pool N v.q k) (hy:Primitive H y (v.q*k))
    {B₀:ℕ} (hU:Uniform o ιc M α β d n B₀) (hb₀:B₀≤B) :
    Adjacent v (readAt M α β d ιc π o (ladder H y k))
      (readAt M α β d ιc π o (ladder H y (v.q*k))) := by
  let _ : Fact v.q.Prime := ⟨hv.prime⟩
  obtain ⟨k',hk',hc,ha,ρ,f,σ,hσ,hu,hd,red⟩ := hv.datum
  obtain ⟨h₀,h₁⟩ := transit_coupled h hH ht δ ho hχ hv.odd (hb.trans_lt hv.large)
    hv.cop hv.inert hu hk hp hy hU (hb₀.trans_lt hv.large) hd red
  refine ⟨?_,inferInstance,k',hk',hc,ha,ρ,f,red,?_,?_⟩
  · rwa [hσ] at h₀
  · rw [←hσ]
    exact σ.property
  rwa [hσ] at h₁


section Word
variable {I J':Type*} [DecidableEq I] [Group J'] {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ}
  {Δ:Distribution χ J'} [NeZero N]

theorem pool_append {Q N k q:ℕ} (h:Pool N Q k) (hv:Pool N Q q) :
    Pool N Q (k*q) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (h p hp) (hv p hp)

def splitSource (q:ℕ) (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (α β:ℚ) (d:ℤ) (H:AddSubgroup A) (y:A)
    (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) (s:Finset I) : Geom α β :=
  readAt M α β d ιc π o (ladder H y (code v s * q))

theorem split_word (h:Transit o π ιc χ n B' H)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active α β r N B (v i))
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
    obtain ⟨a,_,ht⟩ := (ha i).repair h hB (Nat.mul_pos (code_pos ha s) hq) (pool_append (code_pool ha hs hi) (hp i))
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

theorem split_generate (h:Transit o π ιc χ n B' H)
    (hq:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active α β r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder H y q))) (M:Model) (d:ℤ) (s:Finset I) :
    Δ.π.ker ≤ Subgroup.closure {g |
      move α β g (splitSource q o π ιc M α β d H y v s)=splitSource q o π ιc M α β d H y v s ∨
      ∃i∈s,(v i).inertia=g} := by
  intro g hg'
  obtain ⟨w,hw,he⟩ := split_word h hq hp hB ha hs hy (hg g hg') s
  let P : Subgroup (cutGroup χ) := Subgroup.closure {u |
      move α β u (splitSource q o π ιc M α β d H y v s)=splitSource q o π ιc M α β d H y v s ∨
      ∃i∈s,(v i).inertia=u}
  have hw' : w∈P := Subgroup.closure_mono (fun _ hh=>Or.inr hh) hw
  have h₀ : w⁻¹*g∈P := by
    apply Subgroup.subset_closure
    left
    unfold splitSource readAt
    rw [map_zsmul]
    exact congrArg (fun Z:Geom α β=>d • Z) (move_value M α β he)
  have he' := P.mul_mem hw' h₀
  rwa [mul_inv_cancel_left] at he'


end Word

section Cube
variable {I J':Type*} [CommGroup J'] {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ}
  {Δ:Distribution χ J'} [NeZero N] {t:ℕ}
  [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

theorem split_cube (h:Transit o π ιc χ n B' H)
    (hq₀:0<q) (hp:∀i,Pool N (v i).q q)
    (hB:B'≤B) (ha:∀i,Active α β r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hH:Contains H t) (ht:0<t) (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o (ladder H y q)) =
      liftJ ιc (point π o (ladder H y q)))
    (hc:∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob)
    (hq:∀i,Quiet Δ (v i).q)
    {B₀:ℕ} (hU:Uniform o ιc M α β d n B₀) (hb₀:B₀≤B) :
    Cube U τ r a Δ v (splitSource q o π ιc M α β d H y v) := by
  refine ⟨?_,?_,split_generate h hq₀ hp hB ha hs hy hg M d,hc,hq,?_⟩
  · intro s
    exact contains_abelian (hH.ladder y _) (Nat.mul_pos (Nat.mul_pos (code_pos ha s) hq₀) ht) o δ ho hχ M α β d ιc
  · intro s g hγ
    exact contains_reversed (hH.ladder y _) (Nat.mul_pos (Nat.mul_pos (code_pos ha s) hq₀) ht) o δ ho hχ M α β d ιc hγ
  intro s i hi
  unfold splitSource
  rw [code_add v hi,mul_assoc]
  exact (ha i).adjacent h hB hH ht δ ho hχ (Nat.mul_pos (code_pos ha s) hq₀) (pool_append (code_pool ha hs hi) (hp i)) (hy _)
    hU hb₀


end Cube
end ReciprocalSums.CrossPrime.Triad
end
