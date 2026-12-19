import ReciprocalSums.PrimeSelection.CrossPShift
import ReciprocalSums.PrimeSelection.CrossPUniform
import ReciprocalSums.CMForms.CMActualEdges

/-! The same two j-coordinates feed the Galois move, Hecke trace,
and reduction of every rung of a marked ladder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (Native ladder Well Tracks Branch)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
    {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
    {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {T:Tables ιc N} {c:ℂ} {χ:Quad ℚ}
    {B' t:ℕ} {K:Type} [Field K] {ρ:ZI→+*K} {y w:A} {d:ℤ}

def readAt (M:Model) (α β:ℚ) (d:ℤ) (ιc:AA→+*ℂ) (π:A→+*ZMod N) (o:Oriented A F)
    (H:AddSubgroup A) : Geom α β := d • read ιc M α β (point π o H)

theorem tracks_equiv {g:cutGroup χ} (h:Tracks ιc o π g.val H J y w t) (hk:k∣t)
    (M:Model) (α β:ℚ) (d:ℤ) :
    move α β g (readAt M α β d ιc π o (ladder H y k)) =
      readAt M α β d ιc π o (ladder J w k) := by
  unfold readAt
  rw [map_zsmul]
  exact congrArg (fun Z:Geom α β=>d • Z) (move_value M α β (h k hk))

theorem read_image [NeZero N] (h:Native o π T c H) (M:Model) (α β:ℚ) :
    read ιc M α β (point π o H)=image M α β T := by
  rw [read,h.pin,image]

variable [NeZero N] [Fact q.Prime] [CharP K q] [IsAlgClosed K] {σ:inertiaOver χ ρ}
    {f:Geom α β→+fiber α β q K} {γ:Γ ℚ}

theorem local_relation (h:Well o π ιc n q ρ H)
    (d₀:Branch q H J) (hU:Uniform o ιc M α β d n B') (hb:B'<q)
    (hq:2<q) (hn:¬q∣N) (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hd:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f) :
    move α β (σ.val^(q+1)) (readAt M α β d ιc π o J)=readAt M α β d ιc π o J ∧
    orbitTrace σ.val (q+1) (readAt M α β d ιc π o J)=
      Series.pointTrace (E α β) q • (readAt M α β d ιc π o H) ∧
    f (readAt M α β d ιc π o J)=Series.power K (muBar α q) (muBar β q)
      (f (readAt M α β d ιc π o H)) := by
  obtain ⟨_,T,_,h,ht,ho⟩ := h
  obtain ⟨S,⟨e⟩,h'⟩ := h.next hq hn d₀
  unfold readAt
  rw [read_image h,read_image h']
  exact hU q hb hn hi K ρ γ f hd red σ hσ T S ht ho e

end ReciprocalSums.CrossPrime.Triad
