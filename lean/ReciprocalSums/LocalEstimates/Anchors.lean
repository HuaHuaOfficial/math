import ReciprocalSums.LocalEstimates.Panel
import ReciprocalSums.LocalEstimates.Mirror
import ReciprocalSums.Diophantine.Coupled

/-! inline. -/
/-! Append one actual inert place to the old finite history, preserving
every old face, not merely an isomorphic or re-chosen correction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.DescentCohomology.Braid
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] {r n N q:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {χ:Quad ℚ}
  {τ:Γ ℚ} {U:Axes (Geom m)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact q.Prime]
  {δ:DyadicAt r π} {D:Fibre δ.e o (n+1)} {R:Reps A N q} {P:Split A q}
  {K:Type} [CommGroup K] {Δ:Distribution χ K} {I:Type} {v:I→Derivative.Place χ}

local notation "Labels₀" => Disk A (n+1)×(ZMod q)ˣ

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}


variable {J:Type} {w:J→Derivative.Place χ}

theorem indices_preserved (e:I↪J) (h:∀i,w (e i)=v i) (s:Finset I) :
    (indices w (s.map e)).Perm (indices v s) := by
  induction s using Finset.induction_on with
  | empty => simp [indices]
  | @insert i s hi ih =>
    rw [Finset.map_insert]
    have ht:e i∉s.map e:=by simpa using hi
    refine ((Finset.toList_insert ht).map w).trans (List.Perm.trans ?_
      ((Finset.toList_insert hi).map v).symm)
    simp only [List.map_cons,h]
    exact ih.cons (v i)

theorem Panel.face_map (p:Panel o π ιc M m d δ D R P U τ Δ B y)
    (hv:AdmissibleSet m U τ r N B q a v)
    (e:I↪J) (h:∀i,w (e i)=v i) (s:Finset I) :
    faceRow o π ιc M m d D R y w (s.map e) = faceRow o π ιc M m d D R y v s := by
  funext i
  have he:facePoint o π ιc M m d D R y w i (s.map e)=
      facePoint o π ιc M m d D R y v i s:=by
    simp only [facePoint,splitSource,code,Finset.prod_map,h]
  unfold faceRow derived
  rw [he]
  exact ((p.cubes hv i).abel s).permute (indices_preserved e h s)

theorem AdmissibleSet.nil (m:ℚ) (U:Axes (Geom m)) (χ:Quad ℚ)
    (τ:Γ ℚ) (r N B q a:ℕ) :
    AdmissibleSet m U τ r N B q a (fun i:Empty=>(Empty.elim i : Derivative.Place χ)) :=
  ⟨fun i=>i.elim,fun i=>i.elim,fun {i}=>i.elim,fun i=>i.elim⟩

def past (v:I→Derivative.Place χ) (z:Derivative.Place χ) : Option I→Derivative.Place χ :=
  fun i=>i.elim z v

theorem AdmissibleSet.extend (hv:AdmissibleSet m U τ r N B q a v)
    {z:Derivative.Place χ} (hz:Active m r N B z) (hp:Pool N z.q q)
    (hi:∀i,(v i).q<z.q) (hc:∃b,Counted U χ τ r a b z.q z.frob) :
    AdmissibleSet m U τ r N B q a (past v z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact hz
    exact hv.1 i
  · rintro (_|i)
    · exact hp
    exact hv.2.1 i
  · rintro (_|i) (_|j) h
    · rfl
    · exact ((hi j).ne' h).elim
    · exact ((hi i).ne h).elim
    exact congrArg some (hv.2.2.1 h)
  rintro (_|i)
  · exact hc
  exact hv.2.2.2 i

theorem AdmissibleSet.plug [Fintype I] (hv:AdmissibleSet m U τ r N B q a v)
    {L:ℕ} {ε:ℚ} (s:Sample L ε m) (hr:RealBase m U χ τ)
    (hr₀:0<r) (hχ:Cuts (-(r:ℚ)) χ) (hQ₂:2<q) (hQN:¬q∣N) (ha:2≤a) :
    ∃ b,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a b ℓ g →
      ∃σ:cutGroup χ,AdmissibleSet m U τ r N B q a (past v ⟨ℓ,σ,g⟩) := by
  obtain ⟨b,hb⟩:=probe_budget (B:=B) s hr hr₀ hχ Fact.out hQ₂ hQN v ha
  refine ⟨b,?_⟩
  intro ℓ g hg
  obtain ⟨σ,hz,hp,hi,hc⟩:=hb hg
  exact ⟨σ,hv.extend hz hp hi hc⟩

theorem past_univ [Fintype I] :
    (Finset.univ:Finset (Option I))=insert none (Finset.univ.map Function.Embedding.some) := by
  ext j
  cases j <;> simp

theorem Panel.past_face [Fintype I] (p:Panel o π ιc M m d δ D R P U τ Δ B y)
    (hv:AdmissibleSet m U τ r N B q a v) (z:Derivative.Place χ) :
    faceRow o π ιc M m d D R y (past v z) (Finset.univ.map Function.Embedding.some) =
      faceRow o π ιc M m d D R y v Finset.univ :=
  p.face_map hv _ (fun _=>rfl) _

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! A single inert residue map is chosen before ranging over the labels.
The second entry is the old product of derivatives on the enlarged CM
face; applying the one new derivative recovers that enlarged row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.DescentCohomology.Braid
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] {r n N q:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {χ:Quad ℚ}
  {τ:Γ ℚ} {U:Axes (Geom m)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact q.Prime]
  {δ:DyadicAt r π} {D:Fibre δ.e o (n+1)} {R:Reps A N q} {P:Split A q}
  {K:Type} [CommGroup K] {Δ:Distribution χ K} {I:Type} {v:I→Derivative.Place χ}

local notation "Labels₀" => Disk A (n+1)×(ZMod q)ˣ

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}


def beforeRow (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (m:ℚ) (d:ℤ) {e:A→+*ℤ_[2]} (D:Fibre e o (n+1)) (R:Reps A N q)
    (y:Labels₀→A) (v:I→Derivative.Place χ) (s:Finset I) (i:I) (l:Labels₀) :=
  Derivative.product (indices v s) (facePoint o π ιc M m d D R y v l (insert i s))

namespace Panel
variable (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p

theorem differentiated (hv:AdmissibleSet m U τ r N B q a v)
    (s:Finset I) (i:I) (hi:i∉s) :
    faceRow o π ιc M m d D R y v (insert i s) =
      fun l=>diffPoint (v i).inertia ((v i).q+1) (beforeRow o π ιc M m d D R y v s i l) := by
  funext l
  exact derived_insert ((p.cubes hv l).abel _) hi

theorem single_edge (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hU:Uniform o ιc M m d (n+1) B₀) (hB:B₀≤B)
    (hv:AdmissibleSet m U τ r N B q a v)
    (s:Finset I) (i:I) (hi:i∉s)
    {k:Type} [Field k] [Fact (v i).q.Prime] [CharP k (v i).q] [IsAlgClosed k]
    {ρ:ZI→+*k} {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m (v i).q k} {σ:inertiaOver χ ρ}
    (hσ:σ.val=(v i).inertia) (hu:Universal (v i).q ((v i).q+1) σ)
    (hd:(E (muBar m (v i).q)).Δ≠0) (red:Reduction m (v i).q ρ (v i).frob f)
    (l:Labels₀) :
    move m (v i).inertia (faceRow o π ιc M m d D R y v s l) =
      faceRow o π ιc M m d D R y v s l ∧
    Coupled (v i).q f (v i).inertia (faceRow o π ιc M m d D R y v s l)
      (beforeRow o π ιc M m d D R y v s i l) := by
  obtain ⟨t,ht,hH⟩:=disk_index D R l.1
  have h:=hv.1 i
  have hk:=Nat.mul_pos (code_pos hv.1 s) (Fact.out:q.Prime).pos
  have hp:Pool N (v i).q (code v s*q):=
    (code_pool hv.1 hv.2.2.1 hi).append_split (hv.2.1 i)
  obtain ⟨hfix,hc⟩:=(p.transit l.1).coupled hH ht δ ho hχ h.odd h.large h.cop h.inert
    hu hk hp (p.prim l _) hU (hB.trans_lt h.large) hd red
  rw [hσ] at hfix hc
  have he:move m (v i).inertia (facePoint o π ιc M m d D R y v l s)=
      facePoint o π ιc M m d D R y v l s:=hfix
  have hpair:Coupled (v i).q f (v i).inertia (facePoint o π ιc M m d D R y v l s)
      (facePoint o π ιc M m d D R y v l (insert i s)) := by
    unfold facePoint splitSource
    rw [code_add v hi,mul_assoc]
    exact hc
  refine ⟨?_,hpair.product (indices v s)⟩
  unfold faceRow derived
  rw [((p.cubes hv l).abel s).product_move,he]

theorem same_residue (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hU:Uniform o ιc M m d (n+1) B₀) (hB:B₀≤B)
    (hv:AdmissibleSet m U τ r N B q a v)
    (s:Finset I) (i:I) (hi:i∉s) [Fact (v i).q.Prime] :
    ∃ (k:Type) (_:Field k) (_:CharP k (v i).q) (_:IsAlgClosed k)
      (ρ:ZI→+*k) (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m (v i).q k),
      Reduction m (v i).q ρ (v i).frob f ∧ Inertia ρ (v i).inertia.val ∧
      ∀l:Labels₀,move m (v i).inertia (faceRow o π ιc M m d D R y v s l) =
        faceRow o π ιc M m d D R y v s l ∧
        Coupled (v i).q f (v i).inertia (faceRow o π ιc M m d D R y v s l)
          (beforeRow o π ιc M m d D R y v s i l) := by
  obtain ⟨k,hk,hc,ha,ρ,f,σ,hσ,hu,hd,red⟩:=(hv.1 i).datum
  refine ⟨k,hk,hc,ha,ρ,f,red,?_,p.single_edge ho hχ hU hB hv s i hi hσ hu hd red⟩
  rw [←hσ]
  exact σ.property

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! Keep the chosen prime, reduction map and Frobenius. Only invert the
tame element. Frobenius congruence is needed on all translates. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid.TwistedDescent
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Evaluation Matrix
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Classical
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m ε:ℚ} {a p L K ℓ:ℕ} {b:Γ ℚ→I}
  {U:Axes (Geom m)} {τ γ:Γ ℚ} {σ:cutGroup χ}
  {X Y Q Z:I→Geom m} {zOld zNew:Γ ℚ→I→Geom m}
  {k:Type} [Field k] [Fact ℓ.Prime] [CharP k ℓ] [IsAlgClosed k]
  {ρ:ZI→+*k} {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m ℓ k}


variable {t:Γ ℚ} {P R:Geom m}

theorem Reversed.power (h:Reversed χ P) (ht:χ t= -1) (w:cutGroup χ) (l:ℕ) :
    move m (w⁻¹^l) (act m t P) = act m t (move m (w^l) P) := by
  rw [h.reverse ht,inv_pow,inv_inv]

theorem Reversed.mirror_trace (h:Reversed χ P) (ht:χ t= -1) (w:cutGroup χ) (l:ℕ) :
    orbitTrace w⁻¹ l (act m t P) = actHom m t (orbitTrace w l P) := by
  rw [orbitTrace,orbitTrace,map_sum]
  exact Finset.sum_congr rfl fun j _=>h.power ht w j

theorem Reversed.mirror_diff (h:Reversed χ P) (ht:χ t= -1) (w:cutGroup χ) (l:ℕ) :
    diffPoint w⁻¹ l (act m t P) = actHom m t (diffPoint w l P) := by
  rw [diffPoint,diffPoint,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_nsmul,h.power ht]; rfl

theorem Reversed.mirror_coupled (h:Reversed χ R) (ht:χ t= -1)
    (hγ:χ γ= -1) (red:Reduction m ℓ ρ γ f) (hr:Coupled ℓ f σ P R) :
    Coupled ℓ f σ⁻¹ (act m t P) (act m t R) := by
  refine ⟨pull_abel hr.old t,pull_abel hr.new t,?_,?_,?_⟩
  · rw [h.power ht,hr.period]
  · rw [h.mirror_trace ht,hr.norm,map_zsmul]; rfl
  intro g
  let e:cutGroup χ:=⟨γ⁻¹*g.val*t,by
    change χ (γ⁻¹*g.val*t)=1
    rw [map_mul,map_mul,map_inv,hγ,show χ g.val=1 from g.property,ht,mul_one,inv_mul_cancel]⟩
  have he (V:Geom m) : f (move m g (act m t V))=frob k (muBar m ℓ) (f (move m e V)) := by
    rw [←red.frobenius]
    change f (act m g.val (act m t V))=f (act m γ (act m (γ⁻¹*g.val*t) V))
    rw [←act_mul,←act_mul,show γ*(γ⁻¹*g.val*t)=g.val*t by group]
  rw [he,he,hr.reduction e]

theorem Reversed.fixed_square (h:Reversed χ P) (ht:χ t= -1) (hγ:χ γ= -1) :
    move m (squareAt χ γ) (act m t P)=act m t P := by
  rw [h.reverse ht]
  have hi:=congrArg (move m (squareAt χ γ)⁻¹) (h γ hγ)
  rw [←move_mul,inv_mul_cancel,move_one] at hi
  rw [←hi]

variable {J:Type} [Fintype J] {c:J→I} {V W:J→Geom m}
  {a₀ b₀:Γ ℚ}

theorem pile_coupled (c:J→I) (hh:∀i,Coupled ℓ f σ (V i) (W i)) (j:I) :
    Coupled ℓ f σ (Integral.pile c V j) (Integral.pile c W j) := by
  unfold Integral.pile
  refine Coupled.sum _ _ _ fun l _=>?_
  split_ifs
  · exact hh l
  exact Coupled.zero _ _ _

theorem mirror_row (hs:χ b₀≠χ a₀) (c:J→I)
    (h:∀i,Reversed χ (W i)) (l:ℕ) :
    orient m a₀ b₀ (Integral.pile c (fun i=>diffPoint σ l (W i))) =
      fun j=>diffPoint σ⁻¹ l (orient m a₀ b₀ (Integral.pile c W) j) := by
  funext j
  let t:=a₀⁻¹*b₀
  change actHom m t (Integral.pile c (fun i=>diffPoint σ l (W i)) (-j)) =
    diffPoint σ⁻¹ l (act m t (Integral.pile c W (-j)))
  rw [(pile_reversed c h (-j)).mirror_diff (negative hs)]
  apply congrArg (actHom m t)
  change Integral.pile _ _ _ = diffMap σ l m _
  unfold Integral.pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · rfl
  exact (map_zero _).symm

end ReciprocalSums.DescentCohomology.Braid.TwistedDescent
end
