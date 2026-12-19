import ReciprocalSums.PrimeSelection.CrossPTracks
import ReciprocalSums.Cohomology.CrossMCoupled

/-! Simultaneous local relations for all conjugate CM rungs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1260000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented DyadicAt)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (principal_frame subgroup_j)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (Contains Transit ladder Pool Primitive)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar squareAt)
open scoped Classical
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
    {o:Oriented A F} {π:A→+*ZMod N} {H:AddSubgroup A}
    {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
    {B B' t:ℕ} {K:Type} [Field K] {ρ:ZI→+*K} {y:A} {d:ℤ}
    [NeZero N] [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A]

theorem contains_abelian (h:Contains H t) (ht:0<t) (o:Oriented A F)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (M:Model) (α β:ℚ) (d:ℤ) (ιc:AA→+*ℂ) :
    AbelianAt χ (readAt M α β d ιc π o H) := by
  obtain ⟨L,a,b,hL,⟨D⟩⟩ := principal_frame o δ ho ιc
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  intro g hg
  unfold readAt
  rw [map_zsmul]
  apply congrArg (fun P:Geom α β=>d • P)
  refine fixed_value M α β ?_
  funext i
  fin_cases i
  · exact subgroup_j hL D hr hχ ht h g hg
  exact subgroup_j hL D hr hχ (Nat.mul_pos (NeZero.pos N) ht) (h.level π) g hg

theorem contains_reversed (h:Contains H t) (ht:0<t) (o:Oriented A F)
    (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (M:Model) (α β:ℚ) (d:ℤ) (ιc:AA→+*ℂ) {γ:Γ ℚ} (hg:χ γ= -1) :
    move α β (squareAt χ γ) (readAt M α β d ιc π o H) = readAt M α β d ιc π o H := by
  unfold readAt
  rw [map_zsmul]
  exact congrArg (fun P:Geom α β=>d • P) (square_read o δ ho hχ ιc M α β ht h hg)

variable [Fact q.Prime] [CharP K q] [IsAlgClosed K] {σ:inertiaOver χ ρ}
  {f:Geom α β→+fiber α β q K} {γ:Γ ℚ}

theorem transit_coupled (h:Transit o π ιc χ n B H) (hH:Contains H t)
    (ht:0<t) (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hq:2<q) (hb:B<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hk:0<k) (hp:Pool N q k) (hy:Primitive H y (q*k))
    (hU:Uniform o ιc M α β d n B') (hb':B'<q)
    (hd:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f) :
    move α β σ.val (readAt M α β d ιc π o (ladder H y k)) =
        readAt M α β d ιc π o (ladder H y k) ∧
    Coupled q f σ.val (readAt M α β d ιc π o (ladder H y k))
      (readAt M α β d ιc π o (ladder H y (q*k))) := by
  have hqk : 0<q*k := Nat.mul_pos (by omega) hk
  have hj : k∣q*k := dvd_mul_left _ _
  have hw := (h.base q hb hn K ρ).along hq hk hp (hy.restrict hj)
  have h₀ := local_relation hw (hy.step Fact.out) hU hb' hq hn hi hσ hd red
  refine ⟨?_,contains_abelian (hH.ladder y k) (Nat.mul_pos hk ht) o δ ho hχ M α β d ιc,
    contains_abelian (hH.ladder y _) (Nat.mul_pos hqk ht) o δ ho hχ M α β d ιc,
    h₀.1,h₀.2.1,?_⟩
  · unfold readAt
    rw [map_zsmul]
    exact congrArg (fun P:Geom α β=>d • P) (move_value M α β (hw.fixes (g:=σ.val.val) σ.property))
  intro g
  obtain ⟨J,w,hJ,hz,hg⟩ := h.all g hqk hy
  have ha := (hJ q hb hn K ρ).along hq hk hp (hz.restrict hj)
  rw [tracks_equiv (g:=g) hg (dvd_refl (q*k)),tracks_equiv (g:=g) hg hj]
  exact (local_relation ha (hz.step Fact.out) hU hb' hq hn hi hσ hd red).2.2


end ReciprocalSums.CrossPrime.Triad
