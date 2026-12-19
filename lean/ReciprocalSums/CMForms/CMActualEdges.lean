import ReciprocalSums.CMForms.CMPrep

/-! At each prescribed inert prime, every earlier vertex
of the same primitive ladder, and every Galois translate of it, is a
protected vertex. A transported edge then gives simultaneous correction
on the exact two coordinates, not just their special fibres. -/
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

open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
variable {p B:ℕ} {K:Type} [Field K] {ρ:ZI→+*K} {y w:A}
  {H' J':AddSubgroup A} [Fact q.Prime] [CharP K q]

def Pool (N q k:ℕ) : Prop :=
  ∀p:ℕ,p.Prime→p∣k→2<p ∧ ¬p∣N ∧ ¬q∣p

omit [Fact q.Prime] in
theorem Pool.smaller (h:Pool N q k) {j:ℕ} (hd:j∣k) : Pool N q j :=
  fun p hp hpd=>h p hp (dvd_trans hpd hd)

theorem Well.grow [Fact p.Prime] (h:Well o π ιc n q ρ H) (hq:2<q)
    (hp:2<p) (hn:¬p∣N) (hc:¬q∣p) (d:Branch p H J) :
    Well o π ιc n q ρ J := by
  obtain ⟨hh,T,c,h,ht,ho⟩ := h
  obtain ⟨l,hl⟩ := h.direction hp hn d
  exact ⟨d.complete hn hh,_,_,hl,ht.raise hp hn l,ho.step hq hp hn hc l⟩

theorem Well.along (h:Well o π ιc n q ρ H) (hq:2<q)
    (hk:0<k) (hp:Pool N q k) (hy:Primitive H y k) :
    Well o π ιc n q ρ (ladder H y k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he:k=1
    · rw [he,ladder.base hy.1]
      exact h
    obtain ⟨p,hp',j,rfl⟩ := Nat.exists_prime_and_dvd he
    have hj : 0<j := Nat.pos_of_ne_zero (fun h₀=>by rw [h₀,mul_zero] at hk;omega)
    have hd : j∣p*j := dvd_mul_left _ _
    obtain ⟨hp₂,hn,hc⟩ := hp p hp' (dvd_mul_right _ _)
    let _ : Fact p.Prime := ⟨hp'⟩
    have hw := ih j (lt_mul_of_one_lt_left hj hp'.one_lt) hj (hp.smaller hd)
      (hy.restrict hd)
    exact hw.grow hq hp₂ hn hc (hy.step hp')

variable [NeZero N] [IsAlgClosed K] {σ:inertiaOver χ ρ}

theorem Well.correct (h:Well o π ιc n q ρ H) (h':Well o π ιc n q ρ H')
    (d:Branch q H J) (d':Branch q H' J') (hq:2<q) (hn:¬q∣N)
    (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (he:liftJ ιc (point π o H) 0=liftJ ιc (point π o H') 0) :
    ∃ a:ℕ, a<q+1 ∧
      (σ.val^a).val.toRingHom ∘ liftJ ιc (point π o J)=liftJ ιc (point π o J') := by
  obtain ⟨hh,T,c,h,_,ho⟩ := h
  obtain ⟨hj,S,u,h',_,_⟩ := h'
  rw [h.pin,h'.pin] at he
  exact h.correct h' hh hj d d' he hq hn
    (j_pair (f:=F) hq hn hi hσ ho.top ho.bot ho.src ho.tgt).1

theorem Tracks.repair {g:cutGroup χ}
    (h:Well o π ιc n q ρ H) (h':Well o π ιc n q ρ H')
    (hq:2<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hk:0<k) (hp:Pool N q k) (hy:Primitive H y (q*k)) (hw:Primitive H' w (q*k))
    (ht:Tracks ιc o π g.val H H' y w (q*k))
    (he:g.val (liftJ ιc (point π o (ladder H y k)) 0)=
      liftJ ιc (point π o (ladder H y k)) 0) :
    ∃a:ℕ,a<q+1 ∧ ((σ.val^a)⁻¹*g).val.toRingHom ∘
      liftJ ιc (point π o (ladder H y (q*k))) =
      liftJ ιc (point π o (ladder H y (q*k))) := by
  have hd : k∣q*k := dvd_mul_left _ _
  have h₀ := h.along hq hk hp (hy.restrict hd)
  have h₁ := h'.along hq hk hp (hw.restrict hd)
  obtain ⟨a,ha,hs⟩ := h₀.correct h₁ (hy.step Fact.out) (hw.step Fact.out)
    hq hn hi hσ (he.symm.trans (congrFun (ht k hd) 0))
  refine ⟨a,ha,?_⟩
  funext i
  change (σ.val^a).val.symm (g.val _) = _
  exact (σ.val^a).val.symm_apply_eq.mpr
    ((congrFun (ht _ dvd_rfl) i).trans (congrFun hs i).symm)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! A single old bound is fixed before the (arbitrary)
auxiliary primes.  At every old vertex it protects all true conjugates
of the same two-headed isogeny, even after any subproduct of the primes. -/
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

open Filter ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
variable {B B' t:ℕ} {K:Type} [Field K] {ρ:ZI→+*K} {y w:A} {d:ℤ}

structure Transit (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (χ:Quad ℚ)
    (n B:ℕ) (H:AddSubgroup A) : Prop where
  base : Initial o π ιc n B H
  all : ∀(g:cutGroup χ) {y:A} {t:ℕ},0<t→Primitive H y t→
    ∃(J:AddSubgroup A) (z:A),Initial o π ιc n B J ∧ Primitive J z t ∧
        Tracks ιc o π g.val H J y z t

theorem transits [Fact r.Prime] [IsDedekindDomain A] [CharZero A] [NeZero N]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N) (hf:Fans π) (ιc:AA→+*ℂ)
    (D:Fibre δ.e o (n+1)) (P:Reps A N q) :
    ∀ᶠ B:ℕ in atTop, ∀i:ClassGroup A,∀u:U (n+1),
      Transit o π ιc χ (n+1) B (D.orbit (P.rep i).val u) := by
  filter_upwards [ready_family o δ ho hd hf ιc D P] with B h
  intro i u
  refine ⟨(h i u).1,?_⟩
  intro g y t ht hy
  obtain ⟨j,w,y',hy',h'⟩ := sweep δ ho hχ hd D P i u ιc ht hy g
  exact ⟨_,_,(h i w).2 j,hy',h'⟩

def readAt (M:Model) (m:ℚ) (d:ℤ) (ιc:AA→+*ℂ) (π:A→+*ZMod N) (o:Oriented A F)
    (H:AddSubgroup A) : Geom m := d • AxisPair.read ιc M m (point π o H)

theorem Tracks.equiv {g:cutGroup χ} (h:Tracks ιc o π g.val H J y w t) (hk:k∣t)
    (M:Model) (m:ℚ) (d:ℤ) :
    move m g (readAt M m d ιc π o (ladder H y k)) =
      readAt M m d ιc π o (ladder J w k) := by
  unfold readAt
  rw [map_zsmul]
  exact congrArg (fun Z:Geom m=>d • Z) (move_value M m (h k hk))

variable [NeZero N] [Fact q.Prime] [CharP K q] [IsAlgClosed K] {σ:inertiaOver χ ρ}

theorem Transit.repair (h:Transit o π ιc χ n B H)
    (hq:2<q) (hb:B<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hk:0<k) (hp:Pool N q k) (hy:Primitive H y (q*k)) {g:cutGroup χ}
    (he:g.val (liftJ ιc (point π o (ladder H y k)) 0)=
      liftJ ιc (point π o (ladder H y k)) 0) :
    ∃a:ℕ,a<q+1 ∧ ((σ.val^a)⁻¹*g).val.toRingHom ∘
      liftJ ιc (point π o (ladder H y (q*k))) =
      liftJ ιc (point π o (ladder H y (q*k))) := by
  obtain ⟨J,w,hJ,hw,ht⟩ := h.all g (Nat.mul_pos (by omega) hk) hy
  exact ht.repair (h.base q hb hn K ρ) (hJ q hb hn K ρ) hq hn hi hσ hk hp hy hw he

omit [Fact q.Prime] [CharP K q] [IsAlgClosed K] in
theorem Well.fixes (h:Well o π ιc n q ρ H) {g:GI} (hg:Inertia ρ g) :
    g.toRingHom ∘ liftJ ιc (point π o H)=liftJ ιc (point π o H) := by
  obtain ⟨_,T,_,h,_,ho⟩ := h
  rw [h.pin]
  funext i
  fin_cases i
  · change g.toRingHom (jr T.top.μ)=jr T.top.μ
    rw [jr_map]
    exact congrArg jr (ho.top.2 g hg).choose
  · change g.toRingHom (jr T.bot.μ)=jr T.bot.μ
    rw [jr_map]
    exact congrArg jr (ho.bot.2 g hg).choose

variable {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q K} {γ:Γ ℚ}

theorem Well.local_relation (h:Well o π ιc n q ρ H)
    (d₀:Branch q H J) (hU:Uniform o ιc M m d n B') (hb:B'<q)
    (hq:2<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hd:(E (muBar m q)).Δ≠0) (red:Reduction m q ρ γ f) :
    move m (σ.val^(q+1)) (readAt M m d ιc π o J)=readAt M m d ιc π o J ∧
    orbitTrace σ.val (q+1) (readAt M m d ιc π o J)=
      pointTrace m q • (readAt M m d ιc π o H) ∧
    f (readAt M m d ιc π o J)=ReciprocalSums.EllipticCurves.Inert.frob K (muBar m q) (f (readAt M m d ιc π o H)) := by
  obtain ⟨_,T,_,h,ht,ho⟩ := h
  obtain ⟨S,⟨e⟩,h'⟩ := h.next hq hn d₀
  unfold readAt
  rw [h.actual,h'.actual]
  exact hU q hb hn hi K ρ γ f hd red σ hσ T S ht ho e

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Genuine Coupled and old inertia for all Galois
translates, in particular the 'forall t' in the reduction field.
Use the same model, scaling constant, chosen inertia and residue map. -/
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

open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
variable {B B' t:ℕ} {K:Type} [Field K] {ρ:ZI→+*K} {y w:A} {d:ℤ}
  [NeZero N] [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
  [Ring.HasFiniteQuotients A]

theorem Contains.abelian (h:Contains H t) (ht:0<t) (o:Oriented A F)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (M:Model) (m:ℚ) (d:ℤ) (ιc:AA→+*ℂ) :
    AbelianAt χ (readAt M m d ιc π o H) := by
  obtain ⟨L,a,b,hL,⟨D⟩⟩ := principal_frame o δ ho ιc
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  intro g hg
  unfold readAt
  rw [map_zsmul]
  apply congrArg (fun P:Geom m=>d • P)
  refine fixed_value M m ?_
  funext i
  fin_cases i
  · exact subgroup_j hL D hr hχ ht h g hg
  exact subgroup_j hL D hr hχ (Nat.mul_pos (NeZero.pos N) ht) (h.level π) g hg

theorem Contains.reversed (h:Contains H t) (ht:0<t) (o:Oriented A F)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (M:Model) (m:ℚ) (d:ℤ) (ιc:AA→+*ℂ) {γ:Γ ℚ} (hg:χ γ= -1) :
    move m (squareAt χ γ) (readAt M m d ιc π o H) = readAt M m d ιc π o H := by
  unfold readAt
  rw [map_zsmul]
  exact congrArg (fun P:Geom m=>d • P) (Ray.square_read o δ ho hχ ιc M m ht h hg)

variable [Fact q.Prime] [CharP K q] [IsAlgClosed K] {σ:inertiaOver χ ρ}
  {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q K} {γ:Γ ℚ}

theorem Transit.coupled (h:Transit o π ιc χ n B H) (hH:Contains H t)
    (ht:0<t) (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hq:2<q) (hb:B<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hk:0<k) (hp:Pool N q k) (hy:Primitive H y (q*k))
    (hU:Uniform o ιc M m d n B') (hb':B'<q)
    (hd:(E (muBar m q)).Δ≠0) (red:Reduction m q ρ γ f) :
    move m σ.val (readAt M m d ιc π o (ladder H y k)) =
        readAt M m d ιc π o (ladder H y k) ∧
    Coupled q f σ.val (readAt M m d ιc π o (ladder H y k))
      (readAt M m d ιc π o (ladder H y (q*k))) := by
  have hqk : 0<q*k := Nat.mul_pos (by omega) hk
  have hj : k∣q*k := dvd_mul_left _ _
  have hw := (h.base q hb hn K ρ).along hq hk hp (hy.restrict hj)
  have h₀ := hw.local_relation (hy.step Fact.out) hU hb' hq hn hi hσ hd red
  refine ⟨?_,(hH.ladder y k).abelian (Nat.mul_pos hk ht) o δ ho hχ M m d ιc,
    (hH.ladder y _).abelian (Nat.mul_pos hqk ht) o δ ho hχ M m d ιc,
    h₀.1,h₀.2.1,?_⟩
  · unfold readAt
    rw [map_zsmul]
    exact congrArg (fun P:Geom m=>d • P) (move_value M m (hw.fixes (g:=σ.val.val) σ.property))
  intro g
  obtain ⟨J,w,hJ,hz,hg⟩ := h.all g hqk hy
  have ha := (hJ q hb hn K ρ).along hq hk hp (hz.restrict hj)
  rw [hg.equiv (dvd_refl (q*k)),hg.equiv hj]
  exact (ha.local_relation (hz.step Fact.out) hU hb' hq hn hi hσ hd red).2.2

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Counted gives both the actual reduction morphism
and a single universal inertia generator for this auxiliary prime.
There is no additional Frobenius or Galois transitivity assumption. -/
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
variable {B B' a b K:ℕ} {ε:ℚ} {γ τ:Γ ℚ} {U:Axes (Geom m)}
  {v:Derivative.Place χ} {y:A} {d:ℤ}

structure Active (m:ℚ) (r N B:ℕ) (v:Derivative.Place χ) : Prop where
  prime : v.q.Prime
  large : B<v.q
  odd : 2<v.q
  cop : ¬v.q∣N
  inert : ¬IsSquare (-(r:ZMod v.q))
  datum : letI : Fact v.q.Prime := ⟨prime⟩
          ∃ (k:Type) (_:Field k) (_:CharP k v.q) (_:IsAlgClosed k)
            (ρ:ZI→+*k) (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m v.q k) (σ:inertiaOver χ ρ),
            σ.val=v.inertia ∧ Universal v.q (v.q+1) σ ∧ (E (muBar m v.q)).Δ≠0 ∧
              Reduction m v.q ρ v.frob f

theorem activate (s:Sample K ε m) (aux:Counted U χ τ r a b q γ)
    (hp:0<r) (hχ:Cuts (-(r:ℚ)) χ) (hn:¬q∣N) (hm:m.den≤b) :
    ∃ σ:cutGroup χ, Active m r N b ⟨q,σ,γ⟩ := by
  let _ : Fact q.Prime := ⟨aux.prime⟩
  obtain ⟨k,hk,hc,ha,ρ,f,red⟩ := residual_choice s aux hm
  have hd : ¬q∣q+1 := by
    intro h
    exact aux.prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
  obtain ⟨σ,hs⟩ := choose_universal ρ hp aux.odd aux.past hχ (Nat.succ_pos q) hd
  exact ⟨σ.val,aux.prime,aux.fresh,aux.odd,hn,aux.inert,k,hk,hc,ha,ρ,f,σ,rfl,hs,aux.good,red⟩

theorem Active.repair [NeZero N] (hv:Active m r N B v)
    (h:Transit o π ιc χ n B' H) (hb:B'≤B)
    (hk:0<k) (hp:Pool N v.q k) (hy:Primitive H y (v.q*k)) {g:cutGroup χ}
    (he:g.val (liftJ ιc (point π o (ladder H y k)) 0)=
      liftJ ιc (point π o (ladder H y k)) 0) :
    ∃a:ℕ,a<v.q+1 ∧ ((v.inertia^a)⁻¹*g).val.toRingHom ∘
      liftJ ιc (point π o (ladder H y (v.q*k))) =
      liftJ ιc (point π o (ladder H y (v.q*k))) := by
  let _ : Fact v.q.Prime := ⟨hv.prime⟩
  obtain ⟨k',hk',hc,ha,ρ,f,σ,hσ,hu,_,_⟩ := hv.datum
  rw [←hσ]
  exact h.repair hv.odd (hb.trans_lt hv.large) hv.cop hv.inert hu hk hp hy he

theorem Active.adjacent [NeZero N] [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] (hv:Active m r N B v)
    (h:Transit o π ιc χ n B' H) (hb:B'≤B) {t:ℕ} (hH:Contains H t) (ht:0<t)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hk:0<k) (hp:Pool N v.q k) (hy:Primitive H y (v.q*k))
    {B₀:ℕ} (hU:Uniform o ιc M m d n B₀) (hb₀:B₀≤B) :
    ReciprocalSums.EllipticCurves.Derivative.Adjacent v (readAt M m d ιc π o (ladder H y k))
      (readAt M m d ιc π o (ladder H y (v.q*k))) := by
  let _ : Fact v.q.Prime := ⟨hv.prime⟩
  obtain ⟨k',hk',hc,ha,ρ,f,σ,hσ,hu,hd,red⟩ := hv.datum
  obtain ⟨h₀,h₁⟩ := h.coupled hH ht δ ho hχ hv.odd (hb.trans_lt hv.large)
    hv.cop hv.inert hu hk hp hy hU (hb₀.trans_lt hv.large) hd red
  refine ⟨?_,inferInstance,k',hk',hc,ha,ρ,f,red,?_,?_⟩
  · rwa [hσ] at h₀
  · rw [←hσ]
    exact σ.property
  rwa [hσ] at h₁

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
