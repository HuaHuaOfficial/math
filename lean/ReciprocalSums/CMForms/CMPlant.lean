import ReciprocalSums.CMForms.CMTracePeak
import ReciprocalSums.CMForms.CMReversal
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! One real label, one primitive axis, one finite quotient,
one fixed old point and all arbitrarily high prime-precision choices at
a given conductor. The stalk is selected *before* the auxiliary primes. -/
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

open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open NumberField
variable {τ:Γ ℚ} {U:Axes (Geom m)} {d:ℤ}
  {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
  [IsDedekindDomain A] {e:A→+*ℤ_[2]} {P:Reps A N q}

structure Row (U:Axes (Geom m)) (τ:Γ ℚ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (o:Oriented A F) (e:A→+*ℤ_[2]) (π:A→+*ZMod N) (P:Reps A N q)
    (ιc:AA→+*ℂ) (M:Model) (d:ℤ) (k n:ℕ) where
  D : Fibre e o (n+1)
  K : Type
  [comm : CommGroup K]
  [finite : Fintype K]
  Δ : Distribution χ K
  kernel : Δ.π.ker=joint χ (fun i=>liftJ ιc (D.genuine π P i))
  anti : ∀g:cutGroup χ,Δ.π g * Δ.π (reflect χ τ g)=1
  w : K →* Cyc (n+1)
  eval : ∀g:cutGroup χ,(w (Δ.π g)).toAdd=red (n+1) (2^k*(ψ g).toAdd)
  j : Disk A (n+1)
  y : A
  base : y∈D.orbit (P.rep j.1).val j.2
  B : ℕ
  planes : ∀{ι:Type} {a:ℕ} (v:ι→Derivative.Place χ),
    (∀i,Active m r N B (v i)) → Function.Injective (fun i=>(v i).q) →
    (∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob) →
    Cube U τ r a Δ v (source o π ιc M m d (D.orbit (P.rep j.1).val j.2) y v)
  s : ZMod (2^(n+1))
  witness :
    let Y := d • AxisPair.read ιc M m (D.genuine π P j)
    let X := chunk Δ w Y s
    (∀g∈(project ψ (n+1-k)).ker,move m g X=X) ∧
    (∀g:cutGroup χ,(ψ g).toAdd=2^(n-k) → ¬IsOfFinAddOrder (X-move m g X)) ∧
    ¬IsOfFinAddOrder X ∧
    ∀(R:Type)[Field R][CharZero R](ξ:AddChar (ZMod (2^(n+1))) R),
      ξ.IsPrimitive → normPoint Δ w ξ Y≠0

attribute [local instance] Row.comm Row.finite

theorem produce [CharZero A] [Fact r.Prime] [NeZero N]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]
    (δ:DyadicAt r π) (ho:r%8=7) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hf:Fans π) (D:Fibre δ.e o (n+1)) (P:Reps A N q)
    (hχ:Cuts (-(r:ℚ)) χ) (hr:RealBase m U χ τ)
    {B:ℕ} (hU:Uniform o ιc M m d (n+1) B) (hd':d≠0)
    {a:ClassGroup A→ℤ_[2]} (ha:Labels (e:=δ.e) (o:=o) P a)
    (hk:k≤n) (hp:Function.Surjective ψ)
    (hl:∀g,Ray.Law ιc o δ.e π P a g (2^k*(ψ g).toAdd))
    (hw:∀(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+1))) F),
      θ.IsPrimitive →
      let v := Ray.sum θ (coord a) (AxisPair.read ιc M m ∘ D.genuine π P)
      v≠0 ∧ ∀g:cutGroup χ,Ray.onTensor F m g v=θ (-(red (n+1) (2^k*(ψ g).toAdd))) • v) :
    Nonempty (Row U τ ψ o δ.e π P ιc M d k n) := by
  have hτ := hr.real.outside (Fact.out:r.Prime).pos hχ
  obtain ⟨K,hK,hFK,Δ,hker,hanti,B',hB⟩ :=
    plate o δ ho hχ hτ hr.real.order U hd hf D P hU
  let b := fun g:cutGroup χ=>(2:ℤ_[2])^k*(ψ g).toAdd
  obtain ⟨w,he⟩ := deck_character δ ho hd hu D P hker ha (b:=b) hl
  have ht := ZMod.isPrimitive_stdAddChar (2^(n+1))
  obtain ⟨hv,heig⟩ := hw ℂ _ ht
  obtain ⟨j,hj⟩ := single Δ w ZMod.stdAddChar (coord a)
    (AxisPair.read ιc M m ∘ D.genuine π P) (b:=b) he hv heig hd'
  have hfix (g:cutGroup χ) (hg:g∈Δ.π.ker) :
      move m g (d • AxisPair.read ιc M m (D.genuine π P j)) =
        d • AxisPair.read ιc M m (D.genuine π P j) := by
    rw [hker] at hg
    rw [map_zsmul]
    exact congrArg (fun v:Geom m=>d • v) (move_value M m (hg j))
  obtain ⟨s,hs⟩ := peak (ψ:=ψ) hfix he hk hp ht hj
  obtain ⟨y,hy,hcube⟩ := hB j
  exact ⟨⟨D,K,Δ,hker,hanti,w,he,j,y,hy,B',hcube,s,hs⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Matching the same anti-invariant quotient, the same
CM orientation and the same elliptic chart at every large conductor.
The assumptions are a genuine regular-tailed rational period chart and
the proven arithmetic input Across for that chart. They are discharged
from a modularity source separately, not postulated as axioms. -/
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

open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter QSeries UpperHalfPlane
open ReciprocalSums.QuadraticOrders NumberField
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {τ:Γ ℚ} {U:Axes (Geom m)} {d:ℤ}
  {W:Type} [Field W] [NumberField W]
  {hN:1<N} {b:ℕ→ℤ} {V:ℂ→+Points (m:ℂ)} {K:ℕ} {ε:ℚ}

theorem rows [Fact r.Prime] [Fact q.Prime] [NeZero N]
    [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    (X:WithEis W r N q) (ho:r%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hχ:Cuts (-(r:ℚ)) χ) (hr:RealBase m U χ τ)
    (h:Ray.Realized χ m M X ιc)
    (he:Param M m hN b V c) (hb:Allow N b) (hd:(E (ι ℚ m)).Δ≠0)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃d:ℤ,d≠0 ∧ ∃k:ℕ,∃ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic,
      ReciprocalSums.OnePlace.Reversed ψ ∧ Function.Surjective ψ ∧
      ∃H:ℕ,∀n≥H,Nonempty (Row U τ ψ X.o X.S.e X.πN X.R ιc M d k (n+1)) := by
  obtain ⟨a,ha,k,t,ht,hp,hl,K₀,hD⟩ := h
  obtain ⟨d,hd',hdU⟩ := uniform (A:=𝓞 W) he hb hd hhigh
  obtain ⟨B,hT⟩ := hdU ιc
  obtain ⟨K₁,hF⟩ := hT X.o
  have hf : Fans X.πN := by
    obtain ⟨v,hv⟩ := X.marked hu
    intro z hz
    obtain ⟨h,P,hP,_⟩ := hv z hz
    exact ⟨h,P,hP⟩
  refine ⟨d,hd',k,t,ht,hp,max (max K₀ K₁) k,?_⟩
  intro n hn
  obtain ⟨D,_,hw⟩ := hD n (by omega)
  exact produce X.S ho X.even hu hf D X.R hχ hr (hF (n+2) (by omega)).2 hd' ha
    (by omega) hp hl hw

theorem from_elliptic [NeZero N] (s:Sample K ε m)
    (he:Param M m hN b V c) (hb:Allow N b)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0)
    (hall:QSeries.Quay.Across m N M) :
    ∃(U:Axes (Geom m)) (τ:Γ ℚ) (ιc:AA→+*ℂ),
    ∀(T q:ℕ) [Fact q.Prime], q≠2→q.Coprime N→
      ∃(r:ℕ) (_:Fact r.Prime) (χ:Quad ℚ) (h:CompanionData T m r χ),
        letI := cut_number_field h.2.2.2.2.1
        RealBase m U χ τ ∧ ∃X:WithEis (cutField χ) r N q,
        ∃d:ℤ,d≠0 ∧ ∃k:ℕ,∃ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic,
        ReciprocalSums.OnePlace.Reversed ψ ∧ Function.Surjective ψ ∧
        ∃H:ℕ,∀n≥H,Nonempty (Row U τ ψ X.o X.S.e X.πN X.R ιc M d k (n+1)) := by
  obtain ⟨τ,hτ⟩ := real_exists
  obtain ⟨U,hu,tr⟩ := hτ.axes s
  obtain ⟨T₀,hT⟩ := overCut_pure s hu
  obtain ⟨ιc,ha⟩ := Ray.realized_all hall
  refine ⟨U,τ,ιc,?_⟩
  intro T q hq hq' hn
  obtain ⟨r,hr,χ,h,X,_,hX⟩ := ha (T+T₀) q hq' hn
  have hχ := h.2.2.2.2.1
  have hp := h.1
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  have hc : CompanionData T m r χ := ⟨by omega,h.2.1,h.2.2.1,
    fun z hz hz' => h.2.2.2.1 z (by omega),h.2.2.2.2⟩
  obtain ⟨hl,hf⟩ := hT r (by omega) hr.out χ hχ
  have hb' : RealBase m U χ τ :=
    ⟨⟨hτ.order,hτ.outside hr.out.pos hχ,hl,hf⟩,hτ,tr⟩
  have ho : r%8=7 := by have := h.2.1; omega
  have hu' := (cut_arithmetic hr.out (by have := h.2.1; omega) hχ).2
  have hd : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  exact ⟨r,hr,χ,hc,hb',X,rows X ho hu' hχ hb' hX he hb hd hhigh⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
