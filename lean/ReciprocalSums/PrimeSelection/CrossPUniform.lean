import ReciprocalSums.PrimeSelection.CrossPDepth
import ReciprocalSums.PrimeSelection.CrossPDetour

/-! A single nonzero loss works for every fresh prime, both actual
CM neighbours, and every sufficiently deep initial level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Quad)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (j_pair)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (Edge Original Depth shield)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open UpperHalfPlane Filter
open scoped Classical
variable {A:Type} [CommRing A] {N r:ℕ} {F:Form r N} {M:Model}
    {α β:ℚ} {D:ComplexFrame α β} {b:ℕ→ℤ} {c:ℂ} {hN:1<N}

def Uniform (o:Oriented A F) (ιc:AA→+*ℂ) (M:Model) (α β:ℚ)
    (d:ℤ) (n B:ℕ) : Prop :=
  ∀q:ℕ, [Fact q.Prime] → B<q → ¬q∣N → ¬IsSquare (-(r:ZMod q)) →
    ∀(k:Type) [Field k] [IsAlgClosed k] [CharP k q]
      (ρ:ZI→+*k) (γ:Γ ℚ) (f:Geom α β→+fiber α β q k),
    (E (muBar α q) (muBar β q)).Δ≠0 → Reduction α β q ρ γ f →
    ∀{χ:Quad ℚ} (σ:inertiaOver χ ρ), Universal q (q+1) σ →
      ∀T S:Tables ιc N,Depth o n T.src → Original q ρ F.w T → Edge q T S →
        move α β (σ.val^(q+1)) (d • image M α β S)=d • image M α β S ∧
        orbitTrace σ.val (q+1) (d • image M α β S)=Series.pointTrace (E α β) q • (d • image M α β T) ∧
        f (d • image M α β S)=Series.power k (muBar α q) (muBar β q) (f (d • image M α β T))

theorem uniform [NeZero N] (he:D.Param M hN b c) (hb:Allow N b) (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃d:ℤ,d≠0 ∧ ∀ιc:AA→+*ℂ,∃B:ℕ,∀{r:ℕ} {F:Form r N} (o:Oriented A F),∃K:ℕ,
      ∀n≥K,Fully o n M α β ιc ∧ Uniform o ιc M α β d n B := by
  obtain ⟨p,hp,hp₃,hnp,hp₂,hs⟩ := shield M hN hhigh
  letI : Fact p.Prime := ⟨hp⟩
  have hp' : 2<p := by omega
  refine ⟨loss α β p,loss_ne α β hp₃,fun ιc=>?_⟩
  obtain ⟨B,hB⟩ := hs ιc
  refine ⟨max (max B p) (max α.den β.den),?_⟩
  intro r F o
  obtain ⟨K,hK⟩ := regular_tail o ιc he hd hhigh
  refine ⟨K,fun n hn=>⟨hK n hn,?_⟩⟩
  intro q hq' hqB hnq hi k _ _ _ ρ γ f hf red χ σ hσ T S ht ho H
  have hq : 2<q := by omega
  have hc : ¬p∣q := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq hp hq'.out).mp e
    omega
  have hj := (j_pair (f:=F) hq hnq hi hσ ho.top ho.bot ho.src ho.tgt).1
  obtain ⟨hv,ht'⟩ := edge_trace H ht (hK n hn) hq hnq hj he hb (loss α β p)
  refine ⟨hv,ht',original_detour ho H hi hσ hp' hnp hc hq hnq he hb hd (by omega)
    hf red hB (by omega) ?_ ?_⟩
  · exact (hK n hn).window ht hp' hnp
  · exact (hK n hn).window (ht.edge hq H) hp' hnp


end ReciprocalSums.CrossPrime.Triad
