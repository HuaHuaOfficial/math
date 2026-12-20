import ReciprocalSums.DescentConditions.CrossDGate

/-! One and the same dyadic root normalises each finite level. -/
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
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.Frobenius Finset
local notation "O" => ℤ_[2]
variable {v:ℕ→L} {r:ℕ→ℕ→k} {h:ℕ} {δ:ℚ}
variable {Z:Points (m:C)→+C} {u:O}
variable {t:G→*Multiplicative (I h)} {V:I h→Geom (m:k)} {Y:I h→C}

def countNum (m δ:ℚ) (u:O) : O := (price (grade m):O)*u*(δ.num:O)

theorem count_clear (m δ:ℚ) (u:O) :
    CM.Tate.incl (δ.den:O)*((price (grade m):C)*CM.Tate.incl u*(δ:C))=
    CM.Tate.incl (countNum m δ u) := by
  rw [countNum,map_mul,map_mul,←clear_rat δ]
  simp only [map_natCast]
  ring

theorem charged (s:Depth (m:C) J) (hg:cyclo 2 g)
    (hv:Compatible g v) (hr:Corrects g v r) (hZ:NormalLog (m:=m) Z)
    (hV:Shift t V) (hi:∀σ∈inertia,t σ=1)
    (hcmp:∀i,Z (local_view m (V i))=CM.Tate.incl u*(δ:C)*Y i)
    {wave:I h→O} (hw:∀η,hear CM.Tate.incl η wave=weighted η id Y*weighted η⁻¹ id Y) :
    let d:=(t g).toAdd
    ∃c:I h→O, (∀i,‖c i‖≤1/2) ∧
      SplitBill (m:=m) g (v h) h t Z V (fun i=>(c i:k)) ∧
      FinitePair (δ.den:O) (countNum m δ u) (hr.adjust d) (gate d) c wave := by
  intro d
  have hd:(2:ℕ)^h•d=0:=by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨c,he,_⟩:=node_billboard s hg h (hv.2 h).1 hi hd hZ hV
  have hc (i:I h) : ‖c i‖≤1/2 := by
    refine Encodes.small (hv.2 h).1 (show Encodes (m:=m) g (v h) h t Z
      (markP g ∘ V) c from he) hZ ?_ i
    intro j
    apply small_markP s hg
    intro σ hσ
    simpa only [hi σ hσ,toAdd_one,add_zero] using hV σ j
  let f:I h→O:=fun i=>⟨c i,(hc i).trans (by norm_num)⟩
  have hs (η:AddChar (I h) C) : hear CM.Tate.incl η f=weighted η id (pulse c) := by
    simp only [hear,weighted,id_eq,incl_scalar,pulse]
    rfl
  refine ⟨f,fun i=>(PadicInt.norm_coe (f i)).symm.le.trans (hc i),he,?_⟩
  refine obtain_pair _ (fun η=>phase g (v h) (2^h) (η d))
    (fun η=>weighted η id Y) (count_clear m δ u)
    (hr.adjust_top d) (gate_total d) (hr.adjust_spec d) ?_ hw
  intro η
  rw [hs]
  exact weighted_charge hV hcmp he η

end ReciprocalSums.CrossDyad.Node
end
