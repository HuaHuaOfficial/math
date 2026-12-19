import ReciprocalSums.LocalEstimates.Routes

/-! inline. -/
/-! Resolve every previous-square condition on the actual top face.
For each chosen place we erase exactly that index.  The resulting row
is the true predecessor for the comparison, not the initial row. -/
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


open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Evaluation
namespace Panel

/-- The actual roll has these two properties: odd unramified away from
the moving prime, and trivial on squares in the negative coset. -/
structure Quiet (χ:Quad ℚ) (q:ℕ) (b:Γ ℚ→Z) : Prop where
  square : ∀g,χ g= -1 → b (g^2)=0
  inertia : ∀l:ℕ,∀[Fact l.Prime],2<l → l≠q →
    ∀w:cutGroup χ,AtInertia l w.val → b w.val=0

theorem Quiet.at_place (h:Quiet χ q b) (hv:AdmissibleSet m U τ r N B q a v)
    (i:I) :
    b ((v i).frob^2)=0 ∧ b ((v i).inertia⁻¹).val=0 := by
  obtain ⟨L,aux⟩:=hv.2.2.2 i
  refine ⟨h.square _ aux.sign,?_⟩
  letI : Fact (v i).q.Prime:=⟨aux.prime⟩
  have hq:(v i).q≠q:=by
    intro he
    exact (hv.2.1 i q Fact.out dvd_rfl).2.2 (dvd_of_eq he)
  apply h.inertia _ aux.odd hq
  obtain ⟨k,hk,hc,ha,ρ,f,σ,hσ,_,_,_⟩:=(hv.1 i).datum
  have hp : (RingHom.ker ρ).IsPrime:=RingHom.ker_isPrime ρ
  have ht : CharP (ZI ⧸ RingHom.ker ρ) (v i).q := ⟨fun t=>by
    rw [←map_natCast (Ideal.Quotient.mk (RingHom.ker ρ)),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ (v i).q]⟩
  refine ⟨RingHom.ker ρ,hp,ht,fun x=>?_⟩
  rw [←hσ,Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero]
  have hh:Inertia ρ (σ.val⁻¹).val:=(σ⁻¹).property
  exact hh x

def Link (U:Axes (Geom m)) (a:ℕ) (x:Derivative.Place χ)
    (z z':Γ ℚ→Z→Geom m) : Prop :=
  ∃ (_:Fact x.q.Prime) (k:Type) (_:Field k) (_:CharP k x.q) (_:IsAlgClosed k)
    (ρ:ZI→+*k) (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m x.q k),
    Reduction m x.q ρ x.frob f ∧ Inertia ρ (x.inertia⁻¹).val ∧
    ∃ G H:ReciprocalSums.EllipticCurves.Evaluation.M ℤ,∀j,
      z (x.inertia⁻¹).val j=0 ∧ z' (x.frob^2) j=0 ∧
      ∀u w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U a u=z (x.frob^2) j →
        ipoint U a w=z' (x.inertia⁻¹).val j → Reads U a G H u w

theorem Link.zero {x:Derivative.Place χ} {z z':Γ ℚ→Z→Geom m}
    (h:Link U a x z z') (j:Z) : z' (x.frob^2) j=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩:=h
  exact (t j).2.1

structure Input (_p:Panel o π ιc M m d δ D R P U τ Δ B y)
    (a₀ b₀:Γ ℚ) (c:Labels₀→Z) (b:Γ ℚ→Z) : Prop where
  base : RealBase m U χ τ
  sign : χ b₀≠χ a₀
  residue : r%8=7
  cut : Cuts (-(r:ℚ)) χ
  bound : ∃B₀:ℕ,Uniform o ιc M m d (n+1) B₀ ∧ B₀≤B
  motion : Motion (cutGroup χ) (-b)
  quiet : Quiet χ q (-b)
  shape : ∀g:cutGroup χ,∃σ:Equiv.Perm Labels₀,∀i, c (σ i)=c i+b g.val ∧
    g.val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P i))=
      liftJ ιc (point π o (Angle.deep D R P (σ i)))

structure History (_p:Panel o π ιc M m d δ D R P U τ Δ B y)
    (a₀ b₀:Γ ℚ) (c:Labels₀→Z) (b:Γ ℚ→Z) (a:ℕ)
    {J:Type} [Fintype J] (v:J→Derivative.Place χ) (z:Γ ℚ→Z→Geom m) : Prop where
  valid : AdmissibleSet m U τ r N B q a v
  source : ∃Q:Z→Geom m,TwistedDescent χ (-b) a
    (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v Finset.univ))) Q z
  squares : ∀i j,z ((v i).frob^2) j=0

variable {p:Panel o π ιc M m d δ D R P U τ Δ B y}
  {k₀:ℕ} {ε:ℚ} {z z':Γ ℚ→Z→Geom m}

theorem Input.face (h:Input p a₀ b₀ c b) (sm:Sample k₀ ε m)
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I) :
    ∃ (Q:Z→Geom m) (z:Γ ℚ→Z→Geom m),TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))) Q z := by
  choose Q hQ using fun j=>divide_point sm
    (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s)) j) a
  exact ⟨Q,p.row_negative hv h.shape s h.sign h.base.toBase h.motion Q hQ⟩

theorem Input.edge (h:Input p a₀ b₀ c b) (sm:Sample k₀ ε m)
    (hv:AdmissibleSet m U τ r N B q a v) (ha:2≤a)
    (s:Finset I) (i:I) (hi:i∉s) {Q Q':Z→Geom m}
    (hc:TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))) Q z)
    (hn:TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v (insert i s)))) Q' z') :
    Link U a (v i) z z' := by
  obtain ⟨L,hy,hB⟩:=h.bound
  obtain ⟨hf,hs⟩:=h.quiet.at_place hv i
  letI : Fact (v i).q.Prime:=⟨(hv.1 i).prime⟩
  exact ⟨inferInstance,p.compare_step sm h.base h.residue h.cut hy hB hv ha
    s i hi h.sign h.motion hf hs hc hn⟩

variable [Fintype I]

theorem Input.history (h:Input p a₀ b₀ c b) (sm:Sample k₀ ε m)
    (hv:AdmissibleSet m U τ r N B q a v) (ha:2≤a) {Q:Z→Geom m}
    (hn:TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v Finset.univ))) Q z) :
    History p a₀ b₀ c b a v z := by
  refine ⟨hv,⟨Q,hn⟩,?_⟩
  intro i
  obtain ⟨Q₀,z₀,h₀⟩:=h.face sm hv (Finset.univ.erase i)
  have hlink:Link U a (v i) z₀ z :=
    h.edge sm hv ha _ i (Finset.notMem_erase i _) h₀ (by
      rw [Finset.insert_erase (Finset.mem_univ i)]
      exact hn)
  exact hlink.zero

theorem History.next (hh:History p a₀ b₀ c b a v z) (h:Input p a₀ b₀ c b)
    (sm:Sample k₀ ε m) (ha:2≤a) (x:Derivative.Place χ)
    (hx:AdmissibleSet m U τ r N B q a (past v x)) :
    ∃z':Γ ℚ→Z→Geom m, History p a₀ b₀ c b a (past v x) z' ∧ Link U a x z z' := by
  obtain ⟨Q,hQ⟩:=hh.source
  obtain ⟨Q',z',hQ'⟩:=h.face sm hx Finset.univ
  refine ⟨z',h.history sm hx ha hQ',?_⟩
  let J:Finset (Option I):=Finset.univ.map Function.Embedding.some
  have hj:none∉J:=by simp [J]
  have hold:TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y (past v x) J))) Q z := by
    rw [p.past_face hh.valid x]
    exact hQ
  have ht:∀ T:Finset (Option I), (∀j,j∈T) →
      TwistedDescent χ (-b) a (orient m a₀ b₀
        (Integral.pile c (faceRow o π ιc M m d D R y (past v x) T))) Q' z' := by
    intro T he
    have hh:T=Finset.univ:=by ext j; exact iff_of_true (he j) (Finset.mem_univ j)
    rw [hh]
    exact hQ'
  refine h.edge sm hx ha J none hj hold (ht _ ?_)
  intro t
  cases t <;> simp [J]

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! The base row and a genuine step for any permitted probe.  Both
the Frobenius and inertia statements use the very same prime ideal. -/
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


open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Evaluation
namespace Panel

theorem Link.at_prime {x:Derivative.Place χ} {z z':Γ ℚ→Z→Geom m}
    (h:Link U a x z z') :
    ∃ (Q:Ideal ZI) (_:Q.IsPrime) (_:CharP (ZI ⧸ Q) x.q),
      (∀u:ZI,Ideal.Quotient.mk Q (x.frob • u)=(Ideal.Quotient.mk Q u)^x.q) ∧
      (∀u:ZI,Ideal.Quotient.mk Q ((x.inertia⁻¹).val • u)=Ideal.Quotient.mk Q u) ∧
      ∃ G H:ReciprocalSums.EllipticCurves.Evaluation.M ℤ,∀j,
        z (x.inertia⁻¹).val j=0 ∧ z' (x.frob^2) j=0 ∧
        ∀u w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U a u=z (x.frob^2) j →
          ipoint U a w=z' (x.inertia⁻¹).val j → Reads U a G H u w := by
  obtain ⟨hq,k,hk,hc,ha,ρ,f,red,hi,mat⟩:=h
  have ht : CharP (ZI ⧸ RingHom.ker ρ) x.q := ⟨fun t=>by
    rw [←map_natCast (Ideal.Quotient.mk (RingHom.ker ρ)),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ x.q]⟩
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime ρ,ht,fun u=>?_,fun u=>?_,mat⟩
  · rw [←map_pow,Ideal.Quotient.eq,RingHom.mem_ker,map_sub,map_pow,red.residue u,sub_self]
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,hi u,sub_self]

variable {p:Panel o π ιc M m d δ D R P U τ Δ B y}
  {k₀:ℕ} {ε:ℚ} {z:Γ ℚ→Z→Geom m}

theorem Input.first (h:Input p a₀ b₀ c b) {Q:Z→Geom m}
    (hq:∀j,(2:ℕ)^a • Q j=Integral.pile c (Angle.raised ιc M m 1 o π R P D) j)
    (hp:∀g:cutGroup χ,∀j,move m g (Integral.pile c (Angle.raised ιc M m 1 o π R P D) j)=
      Integral.pile c (Angle.raised ιc M m 1 o π R P D) (j+b g.val)) :
    History p a₀ b₀ c b a (fun i:Empty=>(Empty.elim i:Derivative.Place χ))
      (fun g j=>(4:ℕ) • d • shiftedPair m (-b) (orient m a₀ b₀ Q) g j) := by
  have hv:=AdmissibleSet.nil m U χ τ r N B q a
  refine ⟨hv,⟨fun j=>d • orient m a₀ b₀ Q j,?_⟩,fun i=>i.elim⟩
  rw [show (Finset.univ:Finset Empty)=∅ by ext i;exact i.elim]
  exact p.origin hv h.sign h.base.toBase h.motion hq hp

variable [Fintype I]

theorem History.probe (hh:History p a₀ b₀ c b a v z) (h:Input p a₀ b₀ c b)
    (sm:Sample k₀ ε m) (ha:2≤a) (hQ:2<q) (hQN:¬q∣N) :
    ∃L:ℕ,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a L ℓ g →
      ∃(σ:cutGroup χ) (z':Γ ℚ→Z→Geom m),
        History p a₀ b₀ c b a (past v ⟨ℓ,σ,g⟩) z' ∧ Link U a ⟨ℓ,σ,g⟩ z z' := by
  obtain ⟨L,hL⟩:=hh.valid.plug sm h.base (Fact.out:r.Prime).pos h.cut hQ hQN ha
  refine ⟨L,?_⟩
  intro ℓ g hg
  obtain ⟨σ,hσ⟩:=hL hg
  exact ⟨σ,hh.next h sm ha _ hσ⟩

theorem History.ordinary (hh:History p a₀ b₀ c b a v z) (h:Input p a₀ b₀ c b)
    (hd:2∣N) (hodd:Odd (Fintype.card (ClassGroup A))) :
    let T:=orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v Finset.univ))
    ∃Q:Z→Geom m,TwistedDescent χ (-b) a T Q z ∧
      ∀l:ℕ,∀[Fact l.Prime],l≠2 → l≠q → l∉Finset.univ.image (fun i=>(v i).q) →
        ∀g:cutGroup χ,AtInertia l g.val → ∀j,∃k:ℕ,Odd k ∧ move m (g^k) (T j)=T j := by
  obtain ⟨Q,hQ⟩:=hh.source
  exact ⟨Q,hQ,p.off_support h.residue h.cut hd hodd hh.valid Finset.univ h.sign c⟩

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
