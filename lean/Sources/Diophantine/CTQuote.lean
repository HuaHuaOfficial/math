import DotsCTRowLog
import DotsCTLocalPrice
import ReceiverSplitResident
import ReceiverSplitShorten

/-!
# Ordinary and strict local comparison at a prescribed quotient

Use the same address map, Frobenius generator and logarithm. A small
coefficient error gives an *actual* equivariant divisible difference.
In the ordinary case the comparison row is kept; only a zero row
produces a strict boundary. No such vanishing is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer CM.AxisPair CM.AxisPair.Solving
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {m ε:ℚ} {K:ℕ}
variable {B D:Type} [AddCommGroup B] [AddCommGroup D] {x:L} {n b:ℕ}
variable {Z:Points (m:C)→+C} {t:G→*Multiplicative B} {V W:B→Geom (m:k)} {c d:B→k}

theorem Encodes.sub (hc:Encodes (m:=m) g x n t Z V c)
    (hd:Encodes (m:=m) g x n t Z W d) :
    Encodes (m:=m) g x n t Z (V-W) (c-d) := by
  intro i
  rw [Pi.sub_apply,map_sub,map_sub,←hc,←hd]
  simp only [weave,cluster,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem transfer (s:Sample K ε m) (hg:cyclo 2 g) (hx:Normal g (2^n) x)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hv:Shift t V) (hc:Billed (m:=m) g x n t Z V c)
    (hw:Shift t W) (hp:∀i,thin m (W i)) (hd:Encodes (m:=m) g x n t Z W d)
    (a:ℕ) (he:∀i,‖c i-d i‖≤(1/2:ℝ)^a*(1/2)) :
    LocalDiff a (mark g ∘ V) W (fun σ=>(t σ).toAdd) := by
  let U:=(mark g ∘ V)-W
  have hU:Shift t U:=by
    intro σ i
    change actHom (m:k) σ (mark g (V i)-W i)=_
    rw [map_sub]
    exact congrArg₂ (·-·) (shifted_mark g hv σ i) (hw σ i)
  have hu (i:B):thin m (U i):=by
    change Tube.ball (1/2) (local_view m (mark g (V i)-W i))
    rw [map_sub]
    refine diff_small s ?_ (hp i)
    apply small_mark s hg
    intro σ hσ
    simpa only [hi σ hσ,toAdd_one,add_zero] using hv σ i
  have e:Encodes (m:=m) g x n t Z U (c-d):=Encodes.sub hc hd
  exact divided_of_small (n:=a) s hZ hU hu ((e.precision hx (by positivity)).mpr he)

variable [Fintype B] [Fintype D]
theorem table_down (p:B→+D) (d:B) :
    Tr p ℤ (table d)=table (p d) := by
  funext j
  change Integral.pile p (table d) j=table (p d) j
  have aux (t:B) (b:ℤ) :
      (∑i:B,if p i=j then (if i=t then b else 0) else 0)=
        (if p t=j then b else 0) := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have add (a b:ℤ) (q:Prop) [Decidable q] :
      (if q then a+b else 0)=(if q then a else 0)+(if q then b else 0) := by split <;> simp
  simp only [Integral.pile,table,add,Finset.sum_add_distrib,aux,map_zero,map_add,map_neg]
  <;> simp only [eq_comm]

def project (p:B→+D) (t:G→*Multiplicative B) : G→*Multiplicative D where
  toFun σ := Multiplicative.ofAdd (p (t σ).toAdd)
  map_one' := by simp
  map_mul' σ τ := by simp

theorem projected (p:B→+D) (hV:Shift t V) :
    Shift (project p t) (Tr p _ V) := by
  intro σ i
  change actHom (m:k) σ (Tr p _ V i)=Tr p _ V (i+p (t σ).toAdd)
  rw [Tr_map]
  let z:= -(t σ).toAdd
  have he:(fun j=>actHom (m:k) σ (V j))=(fun j=>V (j-z)) := by
    funext j
    rw [show j-z=j+(t σ).toAdd by simp [z]]
    exact hV σ j
  rw [he,Tr_move]
  simp [z]

theorem converted (p:B→+D) (hV:Shift t V) :
    charge (Tr p ℤ (table (t g).toAdd)) (Tr p _ V)=mark g ∘ (Tr p _ V) := by
  rw [table_down]
  have hw:=projected p hV
  funext i
  change (∑v:D,table (p (t g).toAdd) v • Tr p _ V (i-v))=mark g (Tr p _ V i)
  rw [table_apply,mark]
  simp only [hw g]
  <;> rfl

theorem projected_transfer (s:Sample K ε m) (hg:cyclo 2 g) {v:ℕ→L} (hv:Compatible g v)
    (p:B→+D) (hn:b≤n) (ht:(2:ℕ)^b•p (t g).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hV:Shift t V) (hc:Billed (m:=m) g (v n) n t Z V c)
    {Y:D→Geom (m:k)} {l:D→k}
    (hw:Shift (project p t) Y) (hp:∀i,thin m (Y i))
    (hd:Encodes (m:=m) g (v b) b (project p t) Z Y l)
    (a:ℕ) (he:∀i,‖Tr p k c i-l i‖≤(1/2:ℝ)^a*(1/2)) :
    LocalDiff a (charge (Tr p ℤ (table (t g).toAdd)) (Tr p _ V)) Y
      (fun σ=>p (t σ).toAdd) := by
  rw [converted p hV]
  have h':∀σ∈inertia,project p t σ=1 := by
    intro σ hσ
    change Multiplicative.ofAdd (p (t σ).toAdd)=1
    simp [hi σ hσ]
  exact transfer s hg (hv.2 b).1 h' hZ (projected p hV)
    (Billed.down hv hn p (project p t) ht rfl hc) hw hp hd a he

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.Encodes.sub
#print axioms DotsCT.LocalTwo.Unram.Generator.transfer
#print axioms DotsCT.LocalTwo.Unram.Generator.table_down
#print axioms DotsCT.LocalTwo.Unram.Generator.projected
#print axioms DotsCT.LocalTwo.Unram.Generator.converted
#print axioms DotsCT.LocalTwo.Unram.Generator.projected_transfer
end