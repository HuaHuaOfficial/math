import ReciprocalSums.CMForms.CMPlant
import ReciprocalSums.Diophantine.Retain

/-! Every selected geometric label gives coherent finite
descent on arbitrarily many places, with unrestricted precision,
and the same non-torsion old fibre over every such choice of places. -/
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
open ReciprocalSums.EllipticCurves.Horizontal
variable {τ:Γ ℚ} {U:Axes (Geom m)} {d:ℤ}
  {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
  [IsDedekindDomain A] {e:A→+*ℤ_[2]} {P:Reps A N q}
  {I J₁ J₂:Type} {K:ℕ} {ε:ℚ}
attribute [local instance] Row.comm Row.finite

namespace Row
variable (x : Row U τ ψ o e π P ιc M d k n)
def body : Geom m := d • AxisPair.read ιc M m (x.D.genuine π P x.j)
def face (v:I→Derivative.Place χ) : Finset I→Geom m :=
  source o π ιc M m d (x.D.orbit (P.rep x.j.1).val x.j.2) x.y v

theorem face_empty (v:I→Derivative.Place χ) :
    x.face v ∅=x.body := source_empty x.base o π ιc M m d v

theorem face_map (u:J₁→Derivative.Place χ) (v:J₂→Derivative.Place χ)
    (i:J₁↪J₂) (h:∀t,v (i t)=u t) (s:Finset J₁) : x.face v (s.map i)=x.face u s := by
  unfold face source code
  simp only [Finset.prod_map,h]

theorem old (v:I→Derivative.Place χ)
    {R:Type} [Field R] [CharZero R] (θ:AddChar (ZMod (2^(n+1))) R)
    (hθ:θ.IsPrimitive) : normPoint x.Δ x.w θ (x.face v ∅)≠0 := by
  rw [x.face_empty v]
  exact x.witness.2.2.2 R θ hθ

theorem high (hp:Function.Surjective ψ) (hk:k≤n) :
    ∃ j:x.K,(x.w j).toAdd.val=2^k := by
  obtain ⟨g,hg⟩ := hp (Multiplicative.ofAdd 1)
  refine ⟨x.Δ.π g,?_⟩
  rw [x.eval,hg]
  change (red (n+1) ((2:ℤ_[2])^k*1)).val=2^k
  rw [mul_one,←show ((↑(2^k:ℕ)):ℤ_[2])=(2:ℤ_[2])^k by push_cast <;> rfl]
  rw [map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hk)

end Row
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Direct, simultaneous production of honest local linked
cochains at all depths. The same primitive row remains in force when
the list of places is enlarged. All geometric cells are rebuilt from
the actual CM lattice, not hypothesized independently. -/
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
open ReciprocalSums.EllipticCurves.Horizontal
variable {τ:Γ ℚ} {U:Axes (Geom m)} {d:ℤ}
  {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
  [IsDedekindDomain A] {e:A→+*ℤ_[2]} {P:Reps A N q}
  {I J₁ J₂:Type} {K:ℕ} {ε:ℚ}
attribute [local instance] Row.comm Row.finite

variable {a l:I→ℕ}
  (R:∀i:I,Row U τ ψ o e π P ιc M d k (l i))
  {v:I→J₁→Derivative.Place χ} {w:I→J₂→Derivative.Place χ}

def Tilled (a:I→ℕ) (v:I→J₁→Derivative.Place χ) : Prop :=
  ∀ i, (∀t,Active m r N (R i).B (v i t)) ∧ Function.Injective (fun t=>(v i t).q) ∧
       ∀t,∃b,Counted U χ τ r (a i) b (v i t).q (v i t).frob

theorem true_cubes (hv:Tilled R a v) (i:I) :
    Cube U τ r (a i) (R i).Δ (v i) ((R i).face (v i)) :=
  (R i).planes _ (hv i).1 (hv i).2.1 (hv i).2.2

theorem make_packet (s:Sample K ε m) (hr:RealBase m U χ τ)
    (ha:∀i,2≤a i) (hv:Tilled R a v) :
    Nonempty (Packet U a (fun i=>(R i).Δ) v (fun i=>(R i).face (v i))) :=
  packet_exists s hr ha (fun i=>(R i).anti) (true_cubes R hv)

theorem keep_packet (s:Sample K ε m) (hr:RealBase m U χ τ)
    (ha:∀i,2≤a i)
    (x:Packet U a (fun i=>(R i).Δ) v (fun i=>(R i).face (v i)))
    (j:J₁↪J₂) (he:∀i t,w i (j t)=v i t) (hw:Tilled R a w) :
    ∃y:Packet U a (fun i=>(R i).Δ) w (fun i=>(R i).face (w i)), y.Retains j x := by
  refine Packet.extend s hr ha (fun i=>(R i).anti) x ?_ (true_cubes R hw)
  exact ⟨he,fun i=>(R i).face_map (v i) (w i) j (he i)⟩

theorem tilled_exists [NeZero N] (s:Sample K ε m) (hr:RealBase m U χ τ)
    (hp:0<r) (hχ:Cuts (-(r:ℚ)) χ) (ha:∀i,2≤a i) :
    ∃v:I→ℕ→Derivative.Place χ, (∀i,StrictMono (fun t=>(v i t).q)) ∧
      Tilled R a v ∧ Nonempty (Packet U a (fun i=>(R i).Δ) v
        (fun i=>(R i).face (v i))) := by
  choose v hi hu hc using fun i:I=>harvest (N:=N) s hr hp hχ (a i - 1) (R i).B
  have hv : Tilled R a v := by
    intro i
    have hh := hc i
    rw [Nat.sub_add_cancel (show 1≤a i by have := ha i; omega)] at hh
    exact ⟨hu i,(hi i).injective,hh⟩
  exact ⟨v,hi,hv,make_packet R s hr ha hv⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
