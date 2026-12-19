import ReciprocalSums.Cohomology.CrossMTwisted
import ReciprocalSums.GaloisActions.CrossGLink

/-! One pair of integral comparison matrices simultaneously reads all
addresses of a coupled edge.  Restriction uses the kernel of the actual
motion, independently of the degree of a geometric deck. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.TwistedDescent
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.TateModule ReciprocalSums.Frobenius
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Inert (Reads)
open ReciprocalSums.EllipticCurves.Good (Inertia)
open ReciprocalSums.EllipticCurves.TateImage (muBar squareAt)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open ReciprocalSums.EllipticCurves.Evaluation Matrix
open scoped Classical
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {α β:ℚ} {a p L ℓ:ℕ} {b:Γ ℚ→I}
  {U:Axes (Geom α β)} {τ γ:Γ ℚ} {σ:cutGroup χ}
  {X Y Q Z:I→Geom α β} {zOld zNew:Γ ℚ→I→Geom α β}
  {k:Type} [Field k] [Fact ℓ.Prime] [CharP k ℓ] [IsAlgClosed k]
  {ρ:ZI→+*k} {f:Geom α β→+fiber α β ℓ k}

theorem reads_at (s:RadicalFrame α β) (d:RealBase α β U χ τ)
    (aux:Counted U χ τ p a L ℓ γ) (ha:2≤a) (red:Reduction α β ℓ ρ γ f)
    (hσ:Inertia ρ σ.val) (hb:Motion (cutGroup χ) b)
    (hγb:b (γ^2)=0) (hσb:b σ.val=0)
    (hc:TwistedDescent χ b a X Q zOld)
    (hn:TwistedDescent χ b a (fun j=>diffPoint σ (ℓ+1) (Y j)) Z zNew)
    (h:∀j,Coupled ℓ f σ (X j) (Y j))
    (hX:∀j,move α β (squareAt χ γ) (X j)=X j)
    (hY:∀j,move α β (squareAt χ γ) (Y j)=Y j)
    (ho:∀j,move α β σ (X j)=X j) :
    ∃ A B:M ℤ,∀j,zOld σ.val j=0 ∧ zNew (γ^2) j=0 ∧
      ∀v w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ReciprocalSums.EllipticCurves.Inert.ipoint U a v=zOld (γ^2) j → ReciprocalSums.EllipticCurves.Inert.ipoint U a w=zNew σ.val j →
        Reads U a A B v w := by
  let κ:cutGroup χ→*Multiplicative I :=
    {toFun:=fun g=>Multiplicative.ofAdd (b g.val)
     map_one':=congrArg Multiplicative.ofAdd hb.id
     map_mul':=fun g t=>congrArg Multiplicative.ofAdd (hb.plus _ g.property _ t.property)}
  have hk:∀g∈κ.ker,b g.val=0:=fun g hg=>congrArg Multiplicative.toAdd
    (show κ g=1 from hg)
  let w:κ.ker:=⟨σ,congrArg Multiplicative.ofAdd hσb⟩
  let t:κ.ker:=⟨squareAt χ γ,congrArg Multiplicative.ofAdd hγb⟩
  have hd:(2:ℕ)^a ∣ ℓ+1:=dvd_trans (pow_dvd_pow 2 (Nat.le_succ a)) aux.minus
  obtain ⟨r,hr⟩:=(show (2:ℤ)^a ∣ (ℓ:ℤ)+1 by exact_mod_cast hd)
  obtain ⟨u,hu⟩:=aux.traceDvd
  have hA:=red.analysis s aux d.real ha hr hu
  obtain ⟨A,B,hM⟩:=hA.matrices red.special U
  refine ⟨A,B,?_⟩
  intro j
  have hc':=hc.restricted κ.ker hk j
  have hn':=hn.restricted κ.ker hk j
  have hy:move α β t.val (diffPoint w.val (ℓ+1) (Y j))=diffPoint w.val (ℓ+1) (Y j):=by
    rw [(h j).new.comm_diff,show move α β t.val (Y j)=Y j from hY j]
  refine ⟨?_,Triad.transverse (g:=t) (σ:=w) red rfl hσ aux.minus hA.identity (hY j) hy hn',?_⟩
  · apply red.special.inj_tors a
    · exact hc'.torsion w
    have hh:=hc'.upstairs (a:=w) (ho j)
    change zOld σ.val j = move α β σ ((4:ℕ) • Q j)-(4:ℕ) • Q j at hh
    rw [hh,map_sub,sub_eq_zero]
    exact red.inertia _ hσ _
  intro v z hv hz
  apply hM
  rw [hv,hz]
  have hred:f (Y j)=Series.power k (muBar α ℓ) (muBar β ℓ) (f (X j)):=by
    simpa only [move_one] using (h j).reduction 1
  exact Triad.compare (g:=t) (σ:=w) red rfl hσ hc' hn' (h j).old (h j).new
    (hX j) (h j).period (h j).norm hred hr hu

end ReciprocalSums.CrossPrime.Triad.TwistedDescent
end
