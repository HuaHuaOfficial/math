import ReciprocalSums.DescentConditions.CrossDRam
import ReciprocalSums.DescentCohomology.CTSlice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open CM CM.AxisPair CM.Tate.Wire CM.Dyadic ReciprocalSums.DescentCohomology.Ink
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

variable {j n h:ℕ} {m:ℚ} {χ:Quad ℚ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {ζ:A₂}
    {b:cutGroup χ→*Multiplicative O} {c:Oˣ} {ψ:cutGroup χ→*Digit h}

theorem node_marked_frame (hs:Splits χ) (a:GI)
    (he:∀z:ZI,ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (s:Depth (m:C₂) j)
    {Y:I (n+1)×I h→Geom (m:k₂)}
    (hy:Shift (branchMap hs a (Angle.both (n+1) b ψ)) Y)
    (ht:∀g∈inertia,localShift hs a ψ g=1) :
    HalfLine m ζ (framed m Y) := by
  have hs' := shifted_frame hy
  have move (g:G₂) (hg:g∈inertia) (i:I (n+1)×I h) :
      act (m:k₂) g (framed m Y i)=
        framed m Y (i+(red (n+1) (localShift hs a b g).toAdd,0)) := by
    rw [hs']
    change framed m Y (i+(red (n+1) (localShift hs a b g).toAdd,(localShift hs a ψ g).toAdd))=_
    rw [ht g hg]
    rfl
  have fixed (i:I (n+1)×I h) (g:G₂) (hg:g∈inertia) (hx:g ζ=ζ) :
      act (m:k₂) g (framed m Y i)=framed m Y i := by
    rw [move g hg,(axis_shift hs a he hb hζ hg).1 hx]
    exact congrArg (framed m Y) (add_zero i)
  have flip (i:I (n+1)×I h) (g:G₂) (hg:g∈inertia) (hx:g ζ= -ζ) :
      act (m:k₂) g (framed m Y i)= -framed m Y i := by
    rw [move g hg,(axis_shift hs a he hb hζ hg).2.1 hx]
    exact frame_flip _ _
  refine ⟨?_,fixed,flip,?_⟩
  · intro i
    have step (g:G₂) (hg:g∈inertia) :
        act (m:k₂) g (oddRow m Y i)=
          oddRow m Y (i+(red (n+1) (localShift hs a b g).toAdd,0)) := by
      change actHom (m:k₂) g (Y i-Y (i+halfAddress n h))=_
      rw [map_sub]
      change act (m:k₂) g (Y i)-act (m:k₂) g (Y (i+halfAddress n h))=_
      rw [hy,hy,add_right_comm i (halfAddress n h)]
      change oddRow m Y (i+(red (n+1) (localShift hs a b g).toAdd,(localShift hs a ψ g).toAdd))=_
      rw [ht g hg]
      rfl
    change thin m ((2:ℕ)^(n+1+2) • oddRow m Y i)
    apply node_ram_thin s hζ
    · intro g hg hx
      rw [step g hg,(axis_shift hs a he hb hζ hg).1 hx]
      exact congrArg (oddRow m Y) (add_zero i)
    intro g hg hx
    rw [step g hg,(axis_shift hs a he hb hζ hg).2.1 hx]
    change oddRow m Y (i+halfAddress n h)=_
    unfold oddRow
    rw [add_assoc i (halfAddress n h) (halfAddress n h),half_twice,add_zero,neg_sub]
  intro i g hg hx
  rw [move g hg,(axis_shift hs a he hb hζ hg).2.2 hx]
  exact congrArg (framed m Y) (add_zero i)

end ReciprocalSums.CrossDyad.Node
end
