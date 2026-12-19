import ReciprocalSums.DescentConditions.CrossDSection
import ReciprocalSums.DescentCohomology.CTRowLog

/-! Fix a point-independent odd multiplier once for each parameter.
The actual marked points and their logarithms carry this multiplier.
The integral characteristic gate below does not. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m:ℚ} {g:G} {J:ℕ}

def grade (m:ℚ) : ℕ :=
  if h : ∃ i:ℕ, Depth (m:C) i then Classical.choose h else 0

theorem Depth.fixed (s:Depth (m:C) J) : Depth (m:C) (grade m) := by
  have h : ∃ i:ℕ, Depth (m:C) i := ⟨J,s⟩
  rw [grade,dif_pos h]
  exact Classical.choose_spec h

def markP (g:G) (P:Geom (m:k)) : Geom (m:k) := strike (grade m) g P

theorem small_markP (s:Depth (m:C) J) (hg:cyclo 2 g)
    {P:Geom (m:k)} (hp:∀σ∈inertia,act (m:k) σ P=P) :
    thin m (markP g P) :=
  s.fixed.small_strike hg hp

variable {Z:Points (m:C)→+C}
variable {B D:Type} [AddCommGroup B] [AddCommGroup D]
variable {t:G→*Multiplicative B} {V:B→Geom (m:k)}


theorem shift_markP (g:G) (hv:Shift t V) : Shift t (markP g ∘ V) :=
  shift_strike (grade m) g hv

def SplitBill (g:G) (x:L) (n:ℕ) (t:G→*Multiplicative B)
    (Z:Points (m:C)→+C) (V:B→Geom (m:k)) (c:B→k) : Prop :=
  Encodes (m:=m) g x n t Z (markP g ∘ V) c

theorem node_billboard (s:Depth (m:C) J) (hg:cyclo 2 g) (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n•(t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (hv:Shift t V) :
    ∃!c:B→k,SplitBill (m:=m) g x n t Z V c := by
  refine decode hg n hx hi hd hZ (shift_markP g hv) ?_
  intro i
  apply small_markP s hg
  intro σ hσ
  simpa only [hi σ hσ,toAdd_one,add_zero] using hv σ i

theorem SplitBill.digits (s:Depth (m:C) J) (hg:cyclo 2 g) {n:ℕ} {x:L}
    (hx:Normal g (2^n) x) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hv:Shift t V) {c:B→k} (e:SplitBill (m:=m) g x n t Z V c) (a:ℕ) :
    let Good:=∀i,‖c i‖≤(1/2:ℝ)^a*(1/2)
    (Divided t V a → Good) ∧ (Good → Divided t (markP g ∘ V) a) := by
  intro Good
  have he:=Encodes.precision hx (show Encodes (m:=m) g x n t Z (markP g ∘ V) c from e)
    (r:=(1/2:ℝ)^a*(1/2)) (by positivity)
  have hh:=divided_strike (n:=a) s.fixed hZ hg hv hi
  exact ⟨fun h=>he.mp (hh.1 h),fun h=>hh.2 (he.mpr h)⟩

def node_plant (m:ℚ) (g:G) : Geom (m:k) →+ Geom (m:k) where
  toFun := markP g

  map_zero' := by
    have h:act (m:k) g 0=0:=map_zero (actHom (m:k) g)
    simp only [markP,strike,h,zero_add,sub_zero,smul_zero]
  map_add' P Q := by simp only [markP,strike,act_add,smul_add,smul_sub]; abel

def node_scan (m:ℚ) (Z:Points (m:C)→+C) (g:G) : Geom (m:k)→+C :=
  (Z.comp (local_view m)).comp (node_plant m g)

variable [Fintype B]
theorem SplitBill.down {v:ℕ→L} (hv:Compatible g v) {b n:ℕ} (hn:b≤n)
    (π:B→+D) (t':G→*Multiplicative D) (hd:(2:ℕ)^b•(t' g).toAdd=0)
    (ht:π (t g).toAdd=(t' g).toAdd) {c:B→k} (e:SplitBill (m:=m) g (v n) n t Z V c) :
    SplitBill (m:=m) g (v b) b t' Z (Integral.pile π V) (Integral.pile π c) := by
  intro j
  change toC (weave g (v b) (2^b) (t' g).toAdd (Integral.pile π c) j) =
    node_scan m Z g (Integral.pile π V j)
  rw [←ht,←pile_down hv hn π _ (by rw [ht];exact hd)]
  have he (i:B) : toC (weave g (v n) (2^n) (t g).toAdd c i)=node_scan m Z g (V i) := e i
  simp only [Integral.pile,map_sum,apply_ite toC,apply_ite (node_scan m Z g),map_zero,he]

theorem SplitBill.total {v:ℕ→L} (hv:Compatible g v) {n:ℕ}
    (hs:Shift t V) {c:B→k} (e:SplitBill (m:=m) g (v n) n t Z V c) :
    toC (algebraMap k L (∑i,c i)) = (16 * (price (grade m):C)) * Z (local_view m (∑i,V i)) := by
  have h (σ:G) : act (m:k) σ (∑i,V i)=∑i,V i := by
    change actHom (m:k) σ _=_
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _=>hs σ i)).trans
      (Equiv.sum_comp (Equiv.addRight (t σ).toAdd) V)
  have he (i:B) : toC (weave g (v n) (2^n) (t g).toAdd c i)=node_scan m Z g (V i) := e i
  rw [←weave_total hv n (t g).toAdd c,map_sum]
  simp only [he]
  rw [←map_sum]
  change Z (local_view m (markP g (∑i,V i)))=_

  rw [markP,strike,h,add_sub_cancel_right,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_ofNat]

end ReciprocalSums.CrossDyad.Node
