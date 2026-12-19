import ReciprocalSums.CMForms.CMActualEdges

/-! Infinite strictly increasing sequences of genuine
Counted places and the elementary squarefree product bookkeeping. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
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

open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {B a K:ℕ} {ε:ℚ} {γ τ:Γ ℚ} {U:Axes (Geom m)}
  {B':ℕ} {v:Derivative.Place χ} {I:Type*} [DecidableEq I]

theorem Active.below (h:Active m r N B v) (hb:B'≤B) : Active m r N B' v :=
  ⟨h.prime,hb.trans_lt h.large,h.odd,h.cop,h.inert,h.datum⟩

theorem harvest_one [NeZero N] (s:Sample K ε m) (hr:RealBase m U χ τ)
    (hp:0<r) (hχ:Cuts (-(r:ℚ)) χ) (a B:ℕ) :
    ∃v:Derivative.Place χ, Active m r N B v ∧
      ∃b,Counted U χ τ r (a+1) b v.q v.frob := by
  let b := max (max N B) m.den
  obtain ⟨L,hL⟩ := hr.real.count_bound s a b
  obtain ⟨ℓ,g,_,hu,_⟩ := hr.auxiliary hp hχ (η:=1) (map_one _)
    (by rw [Subgroup.coe_one,map_one]) (a+1) L (Q:=fun _=>True)
    (Eventually.of_forall fun _=>trivial)
  have hc := hL hu
  obtain ⟨hb,_⟩ := max_lt_iff.mp hc.fresh
  have hn : ¬ℓ∣N := Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (max_lt_iff.mp hb).1
  obtain ⟨σ,hv⟩ := activate s hc hp hχ hn (le_max_right _ _)
  exact ⟨⟨ℓ,σ,g⟩,hv.below ((le_max_right _ _).trans (le_max_left _ _)),b,hc⟩

theorem harvest [NeZero N] (s:Sample K ε m) (hr:RealBase m U χ τ)
    (hp:0<r) (hχ:Cuts (-(r:ℚ)) χ) (a B:ℕ) :
    ∃v:ℕ→Derivative.Place χ, StrictMono (fun i=>(v i).q) ∧
      (∀i,Active m r N B (v i)) ∧ ∀i,∃b,Counted U χ τ r (a+1) b (v i).q (v i).frob := by
  choose v hv using fun j:ℕ=>harvest_one (N:=N) s hr hp hχ a (max B j)
  let u : ℕ→ℕ := Nat.rec 0 (fun _ j=>(v j).q)
  refine ⟨fun i=>v (u i),strictMono_nat_of_lt_succ ?_,
    fun i=>(hv (u i)).1.below (le_max_left _ _),fun i=>(hv (u i)).2⟩
  intro i
  exact (le_max_right _ _).trans_lt (hv (u (i+1))).1.large

def code (v:I→Derivative.Place χ) (s:Finset I) : ℕ := ∏i∈s,(v i).q

omit [DecidableEq I] in
theorem code_empty (v:I→Derivative.Place χ) : code v ∅=1 := Finset.prod_empty

theorem code_add (v:I→Derivative.Place χ) {s:Finset I} {i:I} (hi:i∉s) :
    code v (insert i s)=(v i).q*code v s := Finset.prod_insert hi

omit [DecidableEq I] in
theorem code_pos {v:I→Derivative.Place χ} (h:∀i,Active m r N B (v i))
    (s:Finset I) : 0<code v s := by
  exact Finset.prod_pos fun i _=>(h i).prime.pos

omit [DecidableEq I] in
theorem code_pool {v:I→Derivative.Place χ} (h:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) {s:Finset I} {i:I} (hi:i∉s) :
    Pool N (v i).q (code v s) := by
  intro p hp hd
  obtain ⟨j,hj,hd'⟩ := (hp.prime.dvd_finsetProd_iff (fun i=>(v i).q)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (h j).prime).mp hd'
  subst p
  refine ⟨(h j).odd,(h j).cop,fun hdiv=>hi ?_⟩
  have hij := hs ((Nat.prime_dvd_prime_iff_eq (h i).prime (h j).prime).mp hdiv)
  rwa [hij]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! A word in the actual inertia elements of a face
corrects any old-field element on its terminal two-headed lattice.
This is the geometric generation clause of Cube, not a separate
class-field assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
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

def source (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (m:ℚ) (d:ℤ) (H:AddSubgroup A) (y:A)
    (v:I→Derivative.Place χ) (s:Finset I) : Geom m :=
  readAt M m d ιc π o (ladder H y (code v s))

theorem Transit.word (h:Transit o π ιc χ n B' H)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    {g:cutGroup χ} (hg:g.val.toRingHom ∘ liftJ ιc (point π o H) =
      liftJ ιc (point π o H)) (s:Finset I) :
    ∃w∈Subgroup.closure {u | ∃i∈s,(v i).inertia=u},
       (w⁻¹*g).val.toRingHom ∘ liftJ ιc (point π o (ladder H y (code v s))) =
         liftJ ιc (point π o (ladder H y (code v s))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,Subgroup.one_mem _,?_⟩
    rw [code_empty,ladder.base (hy 1).1,inv_one,one_mul]
    exact hg
  | @insert i s hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨a,_,ht⟩ := (ha i).repair h hB (code_pos ha s) (code_pool ha hs hi)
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
    rw [code_add v hi,mul_inv_rev,mul_assoc]
    exact ht

theorem Transit.generate (h:Transit o π ιc χ n B' H)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o H) =
      liftJ ιc (point π o H)) (M:Model) (d:ℤ) (s:Finset I) :
    Δ.π.ker ≤ Subgroup.closure {g |
      move m g (source o π ιc M m d H y v s)=source o π ιc M m d H y v s ∨
      ∃i∈s,(v i).inertia=g} := by
  intro g hg'
  obtain ⟨w,hw,he⟩ := h.word hB ha hs hy (hg g hg') s
  let P : Subgroup (cutGroup χ) := Subgroup.closure {u |
      move m u (source o π ιc M m d H y v s)=source o π ιc M m d H y v s ∨
      ∃i∈s,(v i).inertia=u}
  have hw' : w∈P := Subgroup.closure_mono (fun _ hh=>Or.inr hh) hw
  have h₀ : w⁻¹*g∈P := by
    apply Subgroup.subset_closure
    left
    unfold source readAt
    rw [map_zsmul]
    exact congrArg (fun Z:Geom m=>d • Z) (move_value M m he)
  have he' := P.mul_mem hw' h₀
  rwa [mul_inv_cancel_left] at he'

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! The same actual geometric points on all faces yield
Cube in its original definition, including all-translates congruence,
relative generation and actual inertia on the old face. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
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

theorem Transit.cube (h:Transit o π ιc χ n B' H)
    (hB:B'≤B) (ha:∀i,Active m r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) (hy:∀k,Primitive H y k)
    (hH:Contains H t) (ht:0<t) (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hg:∀g∈Δ.π.ker,g.val.toRingHom ∘ liftJ ιc (point π o H) =
      liftJ ιc (point π o H))
    (hc:∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob)
    (hq:∀i,Quiet Δ (v i).q)
    {B₀:ℕ} (hU:Uniform o ιc M m d n B₀) (hb₀:B₀≤B) :
    Cube U τ r a Δ v (source o π ιc M m d H y v) := by
  refine ⟨?_,?_,h.generate hB ha hs hy hg M d,hc,hq,?_⟩
  · intro s
    exact (hH.ladder y _).abelian (Nat.mul_pos (code_pos ha s) ht) o δ ho hχ M m d ιc
  · intro s g hγ
    exact (hH.ladder y _).reversed (Nat.mul_pos (code_pos ha s) ht) o δ ho hχ M m d ιc hγ
  intro s i hi
  unfold source
  rw [code_add v hi]
  exact (ha i).adjacent h hB hH ht δ ho hχ (code_pos ha s) (code_pool ha hs hi) (hy _)
    hU hb₀

omit [Fact r.Prime] [IsDedekindDomain A] [CharZero A] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] in
theorem source_empty (h:y∈H) (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (m:ℚ) (d:ℤ) (v:I→Derivative.Place χ) :
    source o π ιc M m d H y v ∅=d • AxisPair.read ιc M m (point π o H) := by
  rw [source,code_empty,ladder.base h,readAt]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Finite open, genuinely abelian deck quotient.
Take the joint stabilizer of every actual j pair on this finite disk.
This requires neither a ring-class-field isomorphism nor transitivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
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

open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.OnePlace
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {I:Type} [Finite I] {Z:I→Fin 2→AA}

def joint (χ:Quad ℚ) (Z:I→Fin 2→AA) : Subgroup (cutGroup χ) where
  carrier := {g | ∀ i:I,g.val.toRingHom ∘ Z i=Z i}
  one_mem' := by intro i; rfl
  mul_mem' {g h} hg hh := by
    intro i
    change g.val.toRingHom ∘ (h.val.toRingHom ∘ Z i) = _
    rw [hh i,hg i]
  inv_mem' {g} hg := by
    intro i
    funext j
    change g.val.symm (Z i j)=Z i j
    exact g.val.symm_apply_eq.mpr (congrFun (hg i) j).symm

theorem joint_open (χ:Quad ℚ) (Z:I→Fin 2→AA) :
    IsOpen (joint χ Z:Set (cutGroup χ)) := by
  let V (i:I) (j:Fin 2) : Set (cutGroup χ) :=
    Subtype.val ⁻¹' (MulAction.stabilizer (Γ ℚ) (Z i j) : Set (Γ ℚ))
  have h : (joint χ Z : Set (cutGroup χ)) = ⋂i,⋂j,V i j := by
    ext g
    simp only [Set.mem_iInter]
    exact ⟨fun hg i j=>congrFun (hg i) j,fun hg i=>funext (hg i)⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
    (stabilizer_isOpen_of_isIntegral (K:=ℚ) (Z i j)).preimage continuous_subtype_val

theorem deck (χ:Quad ℚ) (Z:I→Fin 2→AA)
    (h:∀ i:I,∀g∈(commutator (cutGroup χ)).topologicalClosure,
      g.val.toRingHom ∘ Z i=Z i) :
    ∃(J:Type) (_:CommGroup J) (_:Fintype J) (Δ:Distribution χ J),
      Δ.π.ker=joint χ Z := by
  let V := joint χ Z
  have hw (x y:cutGroup χ) : TateImage.word x y∈V :=
    fun i=> h i _ ((commutator (cutGroup χ)).le_topologicalClosure (word_mem x y))
  let _ : V.Normal := by
    constructor
    intro a ha g
    have ht := V.mul_mem (hw g a) ha
    rw [show TateImage.word g a*a=g*a*g⁻¹ by unfold TateImage.word;group] at ht
    exact ht
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  let _ : Finite ((cutGroup χ) ⧸ V) := V.quotient_finite_of_isOpen (joint_open χ Z)
  let φ := QuotientGroup.mk' V
  have hs : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hk : φ.ker=V := QuotientGroup.ker_mk' _
  have hc (x y:(cutGroup χ) ⧸ V) : x*y=y*x := by
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    have ht := hw a b
    rw [←hk,MonoidHom.mem_ker,TateImage.word,map_mul,map_inv,map_mul,map_mul] at ht
    exact mul_inv_eq_one.mp ht
  let _ : CommGroup ((cutGroup χ) ⧸ V) :=
    { (inferInstance : Group ((cutGroup χ) ⧸ V)) with mul_comm:=hc }
  have hop : IsOpen (φ.ker:Set (cutGroup χ)) := by rw [hk]; exact joint_open χ Z
  refine ⟨(cutGroup χ) ⧸ V,inferInstance,Fintype.ofFinite _,
    ⟨φ,Function.surjInv hs,Function.rightInverse_surjInv hs,hop⟩,hk⟩

theorem inertia_residue [Fact q.Prime] {g:GI} (hg:AtInertia q g) :
    ∃ (k:Type) (_:Field k) (_:CharP k q) (ρ:ZI→+*k),Inertia ρ g := by
  obtain ⟨Q,hQ,hc,he⟩ := hg
  let k := FractionRing (ZI ⧸ Q)
  let r := algebraMap (ZI ⧸ Q) k
  have ir : Function.Injective r := IsFractionRing.injective _ _
  let _ : CharP k q := by
    constructor
    intro z
    rw [←map_natCast r,map_eq_zero_iff r ir,CharP.cast_eq_zero_iff _ q]
  exact ⟨k,inferInstance,inferInstance,r.comp (Ideal.Quotient.mk Q),fun u=>congrArg r (he u)⟩

variable {K:Type} [CommGroup K] {Δ:Distribution χ K} {B:ℕ}
  [NeZero N] [Fact q.Prime]

omit [Finite I] in
theorem deck_quiet (H:I→AddSubgroup A)
    (hker:Δ.π.ker=joint χ (fun i=>liftJ ιc (point π o (H i))))
    (h:∀i,Initial o π ιc n B (H i)) (hb:B<q) (hn:¬q∣N) :
    Quiet Δ q := by
  intro g hg
  obtain ⟨k,hk,hc,ρ,hi⟩ := inertia_residue hg
  rw [←MonoidHom.mem_ker,hker]
  exact fun i=>(h i q hb hn k ρ).fixes hi

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
