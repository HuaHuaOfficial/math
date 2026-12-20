import ReciprocalSums.DescentConditions.CrossDBill
import ReciprocalSums.DescentCohomology.CTQuote

/-! Actual integral shifts, not rational coefficients acting on torsion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair CM.AxisPair.Solving
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m:ℚ} {g:G} {J:ℕ}

variable {B D:Type} [AddCommGroup B] [AddCommGroup D] {x:L} {n b:ℕ}
variable {Z:Points (m:C)→+C} {t:G→*Multiplicative B} {V W:B→Geom (m:k)} {c d:B→k}

def billTable (m:ℚ) (d i:B) : ℤ :=
  (if i=0 then 32*(price (grade m):ℤ) else 0) +
  (if i= -d then -(16*(price (grade m):ℤ)) else 0)

theorem bill_apply [Fintype B] {M:Type} [AddCommGroup M] (m:ℚ)
    (d:B) (T:B→M) (s:B) :
    ∑i,billTable m d i • T (s-i) =
      ((16:ℕ)*price (grade m)) • (T s+T s-T (s+d)) := by
  simp only [billTable,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_zero,sub_neg_eq_add]
  rw [show (32:ℤ)*price (grade m)=(((32:ℕ)*price (grade m):ℕ):ℤ) by simp,
      show (16:ℤ)*price (grade m)=(((16:ℕ)*price (grade m):ℕ):ℤ) by simp]
  rw [neg_smul,natCast_zsmul,natCast_zsmul,show (32:ℕ)*price (grade m)=
    16*price (grade m)+16*price (grade m) by ring,add_smul,smul_sub,smul_add,sub_eq_add_neg]

theorem node_transfer (s:Depth (m:C) J) (hg:cyclo 2 g) (hx:Normal g (2^n) x)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hv:Shift t V) (hc:SplitBill (m:=m) g x n t Z V c)
    (hw:Shift t W) (hp:∀i,thin m (W i)) (hd:Encodes (m:=m) g x n t Z W d)
    (a:ℕ) (he:∀i,‖c i-d i‖≤(1/2:ℝ)^a*(1/2)) :
    LocalDiff a (markP g ∘ V) W (fun σ=>(t σ).toAdd) := by
  let U:=(markP g ∘ V)-W
  have hU:Shift t U:=by
    intro σ i
    change actHom (m:k) σ (markP g (V i)-W i)=_
    rw [map_sub]
    exact congrArg₂ (·-·) (shift_markP g hv σ i) (hw σ i)
  have hu (i:B):thin m (U i):=by
    change Tube.ball (1/2) (local_view m (markP g (V i)-W i))
    rw [map_sub]
    refine node_diff_small s ?_ (hp i)
    apply small_markP s hg
    intro σ hσ
    simpa only [hi σ hσ,toAdd_one,add_zero] using hv σ i
  have e:Encodes (m:=m) g x n t Z U (c-d):=Encodes.sub hc hd
  exact node_divided_of_small (n:=a) s hZ hU hu ((e.precision hx (by positivity)).mpr he)

variable [Fintype B] [Fintype D]
theorem bill_down (m:ℚ) (p:B→+D) (d:B) :
    Tr p ℤ (billTable m d)=billTable m (p d) := by
  funext j
  change Integral.pile p (billTable m d) j=billTable m (p d) j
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
  simp only [Integral.pile,billTable,add,Finset.sum_add_distrib,aux,map_zero,map_add,map_neg]
  <;> simp only [eq_comm]

theorem node_converted (p:B→+D) (hV:Shift t V) :
    charge (Tr p ℤ (billTable m (t g).toAdd)) (Tr p _ V)=markP g ∘ (Tr p _ V) := by
  rw [bill_down]
  have hw:=projected p hV
  funext i
  change (∑v:D,billTable m (p (t g).toAdd) v • Tr p _ V (i-v))=markP g (Tr p _ V i)
  rw [bill_apply,markP,strike]
  simp only [hw g]
  <;> rfl

theorem node_projected_transfer (s:Depth (m:C) J) (hg:cyclo 2 g) {v:ℕ→L} (hv:Compatible g v)
    (p:B→+D) (hn:b≤n) (ht:(2:ℕ)^b•p (t g).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hV:Shift t V) (hc:SplitBill (m:=m) g (v n) n t Z V c)
    {Y:D→Geom (m:k)} {l:D→k}
    (hw:Shift (project p t) Y) (hp:∀i,thin m (Y i))
    (hd:Encodes (m:=m) g (v b) b (project p t) Z Y l)
    (a:ℕ) (he:∀i,‖Tr p k c i-l i‖≤(1/2:ℝ)^a*(1/2)) :
    LocalDiff a (charge (Tr p ℤ (billTable m (t g).toAdd)) (Tr p _ V)) Y
      (fun σ=>p (t σ).toAdd) := by
  rw [node_converted p hV]
  have h':∀σ∈inertia,project p t σ=1 := by
    intro σ hσ
    change Multiplicative.ofAdd (p (t σ).toAdd)=1
    simp [hi σ hσ]
  exact node_transfer s hg (hv.2 b).1 h' hZ (projected p hV)
    (SplitBill.down hv hn p (project p t) ht rfl hc) hw hp hd a he

end ReciprocalSums.CrossDyad.Node
