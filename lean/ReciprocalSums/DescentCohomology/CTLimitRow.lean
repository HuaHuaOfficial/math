import ReciprocalSums.DescentCohomology.CTRowLog
import ReciprocalSums.Descent.SplitPrimes.Resident

/-!
# Ordinary Kummer transfer at a *fixed* finite quotient

No unramified hypothesis on the whole address. Recover the shifted
table from its limiting logarithms in the algebraic dyadic closure,
then construct equivariant division points for the actual differences.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer CM.AxisPair.Solving
open Filter WeierstrassCurve
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {ε m:ℚ} {K:ℕ} {Z:Points (m:C)→+C}
  {ι:Type} {U:Filter ι} [U.NeBot] {B:Type} [AddCommGroup B]

omit [U.NeBot] in
theorem converge_action (hZ:NormalLog (m:=m) Z)
    {P:ι→Geom (m:k)} {Q:Geom (m:k)}
    (hP:∀ᶠ i in U,thin m (P i)) (hQ:thin m Q)
    (h:Tendsto (fun i=>Z (local_view m (P i))) U (𝓝 (Z (local_view m Q))))
    (σ:G) :
    Tendsto (fun i=>Z (local_view m (act (m:k) σ (P i)))) U
      (𝓝 (Z (local_view m (act (m:k) σ Q)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr' ?_
  filter_upwards [hP] with i hi
  obtain ⟨x,hx⟩:=log_algebraic hZ hi
  obtain ⟨y,hy⟩:=log_algebraic hZ hQ
  have e:=gal_norm σ (x-y)
  simp only [map_sub] at e
  rw [log_action hZ hi hx σ,log_action hZ hQ hy σ,hx,hy] at e
  exact e.symm

theorem fixed_transfer [Fintype B] (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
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
  choose P hP using fun j=>(log_exp s hZ (hb j)).exists
  have hp : Shift t P := by
    intro σ j
    have hh:=hx j
    rw [←(hP j).2] at hh
    have hm:=converge_action (U:=U) (P:=fun i=>V i j) hZ
      (he.mono fun _ hi=>hi.2 j) (hP j).1 hh σ
    have hq:=hx (j+(t σ).toAdd)
    rw [←(hP _).2] at hq
    apply thin_unique s hZ (thin_move _ (hP _).1) (hP _).1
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
  refine divided_of_small (n:=a) s hZ hs ?_ ?_
  · intro j
    unfold thin
    rw [map_sub]
    exact diff_small s (hi.2 j) (hP j).1
  intro j
  rw [map_sub,map_sub,(hP j).2]
  exact (hi' j).le

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
