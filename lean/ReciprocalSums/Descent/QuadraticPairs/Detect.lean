import ReciprocalSums.Descent.QuadraticPairs.Rebuild
import ReciprocalSums.Descent.QuadraticPairs.Ticket
import ReciprocalSums.Descent.QuadraticPairs.Gauge

/-! Exactness on the original high address implies divisibility in a
single fixed quotient.  Only the calculation of the price is transported
to the lower tame address; X and the ordinary section are not changed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {e n h K:ℕ}
  {J I B:Type} [Fintype J] [AddCommGroup I] [AddCommGroup B]
  {s:G→I} {t:G→B} {a:I→V} {b:B→V} {r:I} {R:B}
  {m ε:ℚ} {Z:Points (m:C)→+C} {f:G} {x:L} {g:ZMod (2^n)→G} {ζ:A}
  {u:ZMod (2^n)→Tate.U n} {q:ZMod (2^n)→+B} {d:B}

namespace Dial
variable (M:Dial J V) (hm:(m:k)≠0) (hl:(m:k)≠1)

lemma spin_level (π:I→+B) (ht:∀σ,π (s σ)=t σ) (hc:∀i,(2:V)^e∣a i-b (π i))
    (v:Tangent V (m:k) e) (g:G) :
    spin a s (m:k) e g v=spin b t (m:k) e g v:=by
  apply AddMonoidHom.ext
  intro w
  rw [spin_at,spin_at,←ht g]
  exact congrArg (vectors (m:k) e g) (residue v (by rw [←sub_mul];exact dvd_mul_of_dvd_left (hc _) _))

lemma extend_exact (π:I→+B) (ht:∀σ,π (s σ)=t σ)
    (hc:∀i,(2:V)^e∣a i-b (π i))
    (ha:Wave e a) (hb:Wave e b) (hs:Hand s) (ht':Hand t)
    {W:G→Tangent V (m:k) e} (hW:Exact (rotor hm hl ha hs) W) (l:ℕ) :
    Exact (rotor hm hl hb ht') (l • W):=by
  obtain ⟨y,hy⟩:=hW
  refine ⟨l • y,fun σ=>?_⟩
  rw [Pi.smul_apply,hy]
  change l • (spin a s (m:k) e σ y-y)=spin b t (m:k) e σ (l • y)- l • y
  rw [spin_level π ht hc,smul_sub,map_nsmul]

variable [Fintype I] [Fintype B]
theorem detect (sample:Sample K ε m)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (π:I→+B) (ht:∀σ,π (s σ)=t σ) (hc:∀i,(2:V)^e∣a i-b (π i))
    (ha:Wave e a) (hb:Wave e b) (hs:Hand s) (ht':Axis t R ζ)
    (hr:r+r=0) (hR:R+R=0) (h₁:∀i,a (i+r)= -a i) (h₂:∀i,b (i+R)= -b i)
    (hy:q (Dyadic.digit n (Tate.flip n))=R)
    {p:B→O} {P:B→Geom (m:k)}
    (hp:Rebuilt m Z P g ζ q f x h d p)
    (D:Board (m:k) s e)
    (hp':LocalDiff e (Tr π _ ((2:ℕ)^n • ((2:ℕ)^(n+2) •
      (fun i=>(2:ℕ)^e • D.val i-(2:ℕ)^e • D.val (i+r))))) P t)
    (z:V) (hz:(2:V)^e∣(∑i,p i • b i)-z) :
    M.Detected hm hl ha hs n D z:=by
  obtain ⟨Y,hY,w,hticket⟩:=Shell.same M π ht hc D r R hr hR h₁ h₂ hp hp'
  refine ⟨_,hz,fun c H=>?_⟩
  have eY:Exact (rotor hm hl hb ht'.toHand) (M.source b c Y):=by
    rw [hticket]
    exact extend_exact hm hl π ht hc ha hb hs ht'.toHand H _
  have hmid:b R= -1:=by simpa only [zero_add,hb.origin] using h₂ 0
  have hh:=M.source_signal hm hl hb ht'.toHand c Y mark hζ hx w sample hZ R hmid hY
    ht'.fixed ht'.anti eY
  rw [Shell.spectrum q p R hy hR h₂] at hh
  convert hh using 1
  ring

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
