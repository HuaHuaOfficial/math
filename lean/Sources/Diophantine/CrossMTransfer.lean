import DotsCrossDSection
import DotsCTStrait

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsLift.CrossDyad.Node
variable {g₀:ℕ}
section
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer CM.AxisPair.Solving
open Filter WeierstrassCurve
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {ε m:ℚ} {K:ℕ} {Z:Points (m:C)→+C}
  {ι:Type} {U:Filter ι} [U.NeBot] {B:Type} [AddCommGroup B]
theorem node_log_exp (s:Depth (m:ℂ_[2]) g₀) (hZ:NormalLog (m:=m) Z)
    {x:A} (hx:‖evaluate2 x‖≤1/2) :
    ∃!P:Geom (m:k),thin m P ∧ Z (local_view m P)=evaluate2 x := by
  let S:=IntermediateField.adjoin k ({x}:Set A)
  let x':S:=⟨x,IntermediateField.subset_adjoin k _ (by simp)⟩
  have hS:FiniteDimensional k S:=by unfold S;infer_instance
  obtain ⟨Q,⟨hQ,e⟩,_⟩:=node_exp_full s hZ (field_closed S) (map_ratCast _ m)
    (show evaluate2 x∈inside (evaluate2.comp S.val.toRingHom) (1/2) from ⟨⟨x',rfl⟩,hx⟩)
  have hQ':thin m (hold S m Q):=by unfold thin;rw [hold_eq];exact hQ
  have e':Z (local_view m (hold S m Q))=evaluate2 x:=by rw [hold_eq];exact e
  exact ⟨hold S m Q,⟨hQ',e'⟩,fun _ h=>node_thin_unique s hZ h.1 hQ' (h.2.trans e'.symm)⟩
theorem node_fixed_transfer [Fintype B] (s:Depth (m:ℂ_[2]) g₀) (hZ:NormalLog (m:=m) Z)
    {t:G→*Multiplicative B} {V:ι→B→Geom (m:k)}
    (he:∀ᶠ i in U,Shift t (V i) ∧ ∀j,thin m (V i j))
    {x:B→A}
    (hx:∀j,Tendsto (fun i=>Z (local_view m (V i j))) U (𝓝 (evaluate2 (x j)))) :
    ∃P:B→Geom (m:k), Shift t P ∧
      (∀j,thin m (P j) ∧ Z (local_view m (P j))=evaluate2 (x j)) ∧
      ∀a:ℕ,∀ᶠ i in U,LocalDiff a (V i) P (fun σ=>(t σ).toAdd) := by
  have hb (j:B) : ‖evaluate2 (x j)‖≤1/2 := by
    apply le_of_tendsto (hx j).norm
    filter_upwards [he] with i hi
    exact (small_isometry hZ (hi.2 j)).1.le.trans (hi.2 j).2
  choose P hP using fun j=>(node_log_exp s hZ (hb j)).exists
  have hp : Shift t P := by
    intro σ j
    have hh:=hx j
    rw [←(hP j).2] at hh
    have hm:=converge_action (U:=U) (P:=fun i=>V i j) hZ
      (he.mono fun _ hi=>hi.2 j) (hP j).1 hh σ
    have hq:=hx (j+(t σ).toAdd)
    rw [←(hP _).2] at hq
    apply node_thin_unique s hZ (thin_move _ (hP _).1) (hP _).1
    refine tendsto_nhds_unique ?_ hq
    apply hm.congr'
    filter_upwards [he] with i hi
    rw [hi.1 σ j]
  refine ⟨P,hp,hP,?_⟩
  intro a
  have hd:∀ᶠ i in U,∀j,‖Z (local_view m (V i j))-evaluate2 (x j)‖<(1/2:ℝ)^a*(1/2) := by
    rw [eventually_all]
    intro j
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp (hx j) ((1/2:ℝ)^a*(1/2)) (by positivity)
  filter_upwards [he,hd] with i hi hi'
  have hs:Shift t (V i-P) := by
    intro σ j
    change actHom (m:k) σ (V i j-P j)=_
    rw [map_sub]
    exact congrArg₂ (·-·) (hi.1 σ j) (hp σ j)
  refine node_divided_of_small (n:=a) s hZ hs ?_ ?_
  · intro j
    unfold thin
    rw [map_sub]
    exact node_diff_small s (hi.2 j) (hP j).1
  intro j
  rw [map_sub,map_sub,(hP j).2]
  exact (hi' j).le


end
section
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer CM.AxisPair G5.AstraFrob Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}
open Filter CM.AxisPair.Solving
open scoped Topology
variable {D:Type} [AddCommGroup D] [Fintype D] {K:ℕ} {ε:ℚ} {b:ℕ}
    {ι:Type} {U:Filter ι} [U.NeBot]
theorem node_thin_trace (s:Depth (m:ℂ_[2]) g₀) (π:B→+D)
    (hV:∀i,thin m (V i)) (j:D) : thin m (Tr π _ V j) := by
  let Y := fun i:B=>if π i=j then V i else 0
  have hz : thin m 0 := by
    unfold thin
    rw [map_zero]
    exact Tube.zero_in (by norm_num)
  have hy (i:B) : thin m (Y i) := by
    dsimp [Y]
    split
    · exact hV i
    · exact hz
  change thin m (∑i,Y i)
  generalize (Finset.univ:Finset B)=S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert i S h ih =>
    rw [Finset.sum_insert h]
    unfold thin
    rw [map_add]
    exact (Tube.sum (node_sample_bound s.mark) (by norm_num) (hy i) ih).1

theorem node_fixed_row (s:Depth (m:ℂ_[2]) g₀) (hZ:NormalLog (m:=m) Z)
    {q:ZMod (2^n)→+B} {t:G→*Multiplicative B}
    {Y:ι→B→Geom (m:k)} {c:ι→B→O} {p:B→O}
    (hY:∀ᶠ i in U,Shift t (Y i) ∧ (∀j,thin m (Y i j)) ∧
      Rebuilt m Z (Y i) g ζ q f x h d (c i))
    (hc:Tendsto c U (𝓝 p)) :
    ∃P:B→Geom (m:k), Shift t P ∧ (∀j,thin m (P j)) ∧
      Rebuilt m Z P g ζ q f x h d p ∧
      ∀a:ℕ,∀ᶠ i in U,LocalDiff a (Y i) P (fun σ=>(t σ).toAdd) := by
  choose y hy using reborn g ζ q f x h d p
  have he:∀j,Tendsto (fun i=>Z (local_view m (Y i j))) U (𝓝 (evaluate2 (y j))) := by
    intro j
    rw [hy]
    refine (((rebuilt_cont g ζ q f x h d j).tendsto p).comp hc).congr' ?_
    exact hY.mono fun _ hi=>hi.2.2 j
  obtain ⟨P,hP,hlog,hR⟩:=node_fixed_transfer s hZ
    (hY.mono fun _ hi=>⟨hi.1,hi.2.1⟩) he
  exact ⟨P,hP,fun i=>(hlog i).1,fun j=>(hy j).symm.trans (hlog j).2.symm,hR⟩


end

end DotsCT.LocalTwo.Unram.Generator

#print axioms DotsCT.LocalTwo.Unram.Generator.node_log_exp
#print axioms DotsCT.LocalTwo.Unram.Generator.node_fixed_transfer
#print axioms DotsCT.LocalTwo.Unram.Generator.node_thin_trace
#print axioms DotsCT.LocalTwo.Unram.Generator.node_fixed_row
