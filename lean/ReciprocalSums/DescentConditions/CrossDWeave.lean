import ReciprocalSums.DescentConditions.CrossDSection
import ReciprocalSums.DescentCohomology.CTOrdLift

/-! The one fixed odd cost survives arbitrary coefficient precision and
closed-subfield transfer; no degree-dependent choice of the cost. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open ReciprocalSums.Frobenius WeierstrassCurve CM.AxisPair CM.AxisPair.Solving
open Finset Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]

local notation "O" => ℤ_[2]
variable {m:ℚ} {J:ℕ} {Z:Points (m:C)→+C}
section
variable {g:G}
theorem node_log_exp (s:Depth (m:C) J) (hZ:NormalLog (m:=m) Z)
    {x:A} (hx:‖evaluate2 x‖≤1/2) :
    ∃!P:Geom (m:k),thin m P ∧ Z (local_view m P)=evaluate2 x := by
  let S:=IntermediateField.adjoin k ({x}:Set A)
  let x':S:=⟨x,IntermediateField.subset_adjoin k _ (by simp)⟩
  have hS:FiniteDimensional k S:=by unfold S;infer_instance
  obtain ⟨Q,⟨hQ,e⟩,_⟩:=node_exp_full s hZ (field_closed S) (map_ratCast _ m)
    (show evaluate2 x∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside (evaluate2.comp S.val.toRingHom) (1/2) from ⟨⟨x',rfl⟩,hx⟩)
  have hQ':thin m (hold S m Q):=by unfold thin;rw [hold_eq];exact hQ
  have e':Z (local_view m (hold S m Q))=evaluate2 x:=by rw [hold_eq];exact e
  exact ⟨hold S m Q,⟨hQ',e'⟩,fun _ h=>node_thin_unique s hZ h.1 hQ' (h.2.trans e'.symm)⟩
variable {B:Type} [AddCommGroup B]
variable {t:G→*Multiplicative B} {V:B→Geom (m:k)}

theorem node_encode (s:Depth (m:C) J) (hg:cyclo 2 g) (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n•(t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (c:B→k) (hc:∀i,‖c i‖≤1/2) :
    ∃!V:B→Geom (m:k),Shift t V ∧ (∀i,thin m (V i)) ∧ Encodes (m:=m) g x n t Z V c := by
  let X:=weave g x (2^n) (t g).toAdd c
  have eq:∀σ:G,∀i,run σ (X i)=X (i+(t σ).toAdd):=
    weave_law hg (by positivity) hx.fixed t ht hi hd c
  have hx':∀i,‖toC (X i)‖≤1/2:=(weave_norm n hx _ _ (by norm_num)).mpr hc
  choose V hp he using fun i=>(node_log_exp s hZ (x:=(X i).val) (hx' i)).exists
  have hV:Shift t V := by
    intro σ i
    refine node_thin_unique s hZ (thin_move σ (hp i)) (hp _) ?_
    have u:=log_action hZ (hp i) (x:=(X i).val) (he i).symm σ
    rw [←u,he]
    exact congrArg toC (eq σ i)
  refine ⟨V,⟨hV,hp,fun i=>(he i).symm⟩,?_⟩
  rintro Y ⟨_,hy,ey⟩
  exact funext fun i=>node_thin_unique s hZ (hy i) (hp i) ((ey i).symm.trans (he i).symm)


end
section
variable {ι:Type} {U:Filter ι} [U.NeBot] {B:Type} [AddCommGroup B]
theorem node_fixed_transfer [Fintype B] (s:Depth (m:C) J) (hZ:NormalLog (m:=m) Z)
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
variable {n h:ℕ}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}
open Filter CM.AxisPair.Solving
open scoped Topology
variable {D:Type} [AddCommGroup D] [Fintype D]  {b:ℕ}
    {ι:Type} {U:Filter ι} [U.NeBot]

theorem node_thin_trace (s:Depth (m:C) J) (π:B→+D)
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

theorem node_thin_power (s:Depth (m:C) J) {t:G→*Multiplicative B} (e:Shift t V)
    (hV:∀i,thin m (V i)) (n:ℕ) :
    Shift t ((2:ℕ)^n • V) ∧ ∀i,thin m (((2:ℕ)^n • V) i) := by
  refine ⟨?_,fun i=>node_thin_mul s (hV i) n⟩
  intro σ i
  change actHom (m:k) σ ((2:ℕ)^n • V i)=(2:ℕ)^n • V _
  rw [map_nsmul]
  exact congrArg ((2:ℕ)^n • ·) (e σ i)

theorem node_fixed_row (s:Depth (m:C) J) (hZ:NormalLog (m:=m) Z)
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
section
variable {g:G}
variable {B:Type} [AddCommGroup B] [Fintype B] {t:G→*Multiplicative B}

theorem node_thin_total (s:Depth (m:C) J) {V:B→Geom (m:k)} (hV:∀i,thin m (V i)) :
    thin m (∑i,V i) := by
  simpa [Tr,Integral.pile] using node_thin_trace s (0:B→+B) hV 0

theorem node_rational_log (s:Depth (m:C) J) (hg:cyclo 2 g)
    (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) :
    thin m (((16:ℕ)*price J) • base (m:k) P) ∧
    ∃z:k, ‖z‖≤1/2 ∧ toC (algebraMap k L z)=Z (local_view m (((16:ℕ)*price J) • base (m:k) P)) := by
  let Q:Geom (m:k):=((16:ℕ)*price J) • base (m:k) P

  have he:strike J g (base (m:k) P)=Q := strike_base J g P
  have hQ:thin m Q:=he ▸ s.small_strike hg (P:=base (m:k) P) (fun σ _=>act_base σ P)
  have hf:∀σ:G,act (m:k) σ Q=Q := by
    intro σ
    change actHom (m:k) σ (((16:ℕ)*price J) • base (m:k) P)=_
    rw [map_nsmul]
    exact congrArg (fun x:Geom (m:k)=>((16:ℕ)*price J) • x) (act_base σ P)
  have hv:Shift (1:G→*Multiplicative (ZMod 1)) (fun _=>Q) := fun σ _=>hf σ
  obtain ⟨X,hX,ha⟩:=log_field (t:=1) hZ hv (fun _=>hQ) (fun _ _=>rfl)
  obtain ⟨z,hz⟩:=descend hg (x:=X 0) (by simpa using ha g 0)
  refine ⟨hQ,z,?_,by rw [hz]; exact hX 0⟩
  rw [←input_norm z,hz,hX,(small_isometry hZ hQ).1]
  exact hQ.2

theorem node_ordinary_lift (s:Depth (m:C) J) (hg:cyclo 2 g) (n:ℕ)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n • (t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) :
    ∃V:B→Geom (m:k),Shift t V ∧ (∀i,thin m (V i)) ∧
      ∑i,V i=((16:ℕ)*price J) • base (m:k) P := by
  obtain ⟨hp,z,hz,he⟩:=node_rational_log s hg hZ P
  obtain ⟨v,hv⟩:=tower hg
  let c:B→k:=fun i=>if i=0 then z else 0
  have hc (i:B):‖c i‖≤1/2:=by
    dsimp [c]
    split
    · exact hz
    · norm_num
  obtain ⟨V,⟨hs,hV,e⟩,_⟩:=node_encode s hg n (hv.2 n).1 ht hi hd hZ c hc
  refine ⟨V,hs,hV,node_thin_unique s hZ (node_thin_total s hV) hp ?_⟩
  have hsum:∑i,c i=z:=by simp [c]
  rw [map_sum,map_sum,←he,←hsum,←weave_total hv n (t g).toAdd c,map_sum]
  exact Finset.sum_congr rfl (fun i _=>(e i).symm)


end

end ReciprocalSums.CrossDyad.Node
