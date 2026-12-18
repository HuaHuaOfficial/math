import DotsCTBest

/-!
# The two residual orders survive on the full ideal of limiting relations

A separate limit of genuine rows is allowed in each row of a square
minor. The simultaneous character and the set of probes are fixed
before all row choices. This proves exactness on the determinant ideal;
the ideal is not assumed (or asserted) to be principal. Instead, a
specified element of this ideal dividing the attained minor is already
associated to it.
-/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace DotsCT.Station
open DotsCT.Stage DotsCT.Nine DotsCT.Glue DotsCT.Turn
open PowerSeries Filter Matrix IsLocalRing AstraTame
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology

variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Board (J : Type) := Matrix J J Sheet
abbrev Tape := PowerSeries ℤ_[2]

theorem edge_limit {ι : Type} {V : Filter ι} {r : ι → Sheet} {W : Sheet}
    (hr : Tendsto r V (𝓝 W)) :
    Tendsto (fun i => edge (r i)) V (𝓝 (edge W)) := by
  rw [tendsto_iff_coeff_tendsto]
  intro n
  simp only [edge,coeff_map]
  exact ((continuous_constantCoeff _).comp (continuous_coeff _ n)).tendsto W |>.comp hr

theorem keep {ι : Type} {V : Filter ι} [V.NeBot] {r : ι → Tape} {W : Tape}
    (hr : Tendsto r V (𝓝 W)) (n : ℕ) (v : ZMod 2)
    (hf : ∀ᶠ i in V, coeff n (under (r i))=v) :
    coeff n (under W)=v := by
  have ht := (continuous_coeff ℤ_[2] n).tendsto W |>.comp hr
  obtain ⟨i,hi,hi'⟩ := (hf.and (ht.eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)))).exists
  have hδ := hi'
  rw [dist_eq_norm,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
    ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero] at hδ
  rw [←hi,under,coeff_map,coeff_map]
  exact hδ.symm


variable {ι : Type} {V : Ultrafilter ι}
    {P : ι → (J → Sheet) → Prop} {d h : ℕ}

def Settle (V : Ultrafilter ι) (P : ι → (J → Sheet) → Prop)
    (x : J → Sheet) : Prop :=
  ∃ f : ι → (J → Sheet), Tendsto f V (𝓝 x) ∧ ∀ᶠ i in V, P i (f i)

def genuine (V : Ultrafilter ι) (P : ι → (J → Sheet) → Prop)
    (R : Board J) : Prop :=
  ∀ j, Settle V P (R j)

omit [DecidableEq J] in
theorem simultaneous {R : Board J} :
    genuine V P R ↔ ∃ r : ι → Board J, Tendsto r V (𝓝 R) ∧
      ∀ᶠ i in V, ∀ j, P i (r i j) := by
  constructor
  · intro hr
    unfold genuine Settle at hr
    choose f hf hp using hr
    refine ⟨fun i => Matrix.of (fun j => f j i),?_,eventually_all.mpr hp⟩
    change Tendsto (fun i j => f j i) V (𝓝 (fun j => R j))
    exact tendsto_pi_nhds.mpr hf
  rintro ⟨r,hr,hp⟩
  intro j
  change Tendsto (fun i j => r i j) V (𝓝 (fun j => R j)) at hr
  exact ⟨fun i => r i j, tendsto_pi_nhds.mp hr j, hp.mono fun i hi => hi j⟩

def minors (V : Ultrafilter ι) (P : ι → (J → Sheet) → Prop) : Ideal Sheet :=
  Ideal.span {w | ∃ R, genuine V P R ∧ w=Matrix.det R}

def Recorded (V : Ultrafilter ι) (P : ι → (J → Sheet) → Prop) (d h : ℕ) : Prop :=
  (∀ L ∈ minors V P, X^d ∣ under (edge L)) ∧
  ∃ R, genuine V P R ∧ coeff d (under (edge R.det))=1 ∧
    coeff h (Nine.residual R.det)=1 ∧
    PowerSeries.map (residue ℤ_[2]) (constantCoeff R.det)≠0

theorem minors_lower
    (hf : ∀ᶠ i in V, ∀ R : Board J, (∀ j, P i (R j)) → X^d ∣ under (edge R.det))
    (L : Sheet) (hL : L ∈ minors V P) :
    X^d ∣ under (edge L) := by
  have hsub : minors V P ≤ Ideal.comap (under.comp edge) (Ideal.span {X^d}) := by
    apply Ideal.span_le.mpr
    rintro w ⟨R,hr,rfl⟩
    change under (edge R.det) ∈ Ideal.span {X^d}
    rw [Ideal.mem_span_singleton]
    obtain ⟨r,ht,hp⟩ := simultaneous.mp hr
    have hd : Tendsto (fun i => (r i).det) V (𝓝 R.det) :=
      (continuous_id.matrix_det.tendsto R).comp ht
    apply X_pow_dvd_iff.mpr
    intro n hn
    exact keep (edge_limit hd) n 0 ((hf.and hp).mono
      fun i hi => X_pow_dvd_iff.mp (hi.1 _ hi.2) _ hn)
  have hx := hsub hL
  change under (edge L) ∈ Ideal.span {X^d} at hx
  exact Ideal.mem_span_singleton.mp hx

theorem record
    (hf : ∀ᶠ i in V, (∀ R : Board J, (∀ j, P i (R j)) → X^d ∣ under (edge R.det)) ∧
      ∃ R : Board J, (∀ j, P i (R j)) ∧ Tip.Start d (under (edge R.det)) ∧
        coeff h (Nine.residual R.det)=1) : Recorded V P d h := by
  refine ⟨minors_lower (hf.mono fun i hi => hi.1),?_⟩
  let good := fun i (R : Board J) => (∀ j, P i (R j)) ∧ Tip.Start d (under (edge R.det)) ∧
    coeff h (Nine.residual R.det)=1
  have he : ∀ i, ∃ R, (∃ x, good i x) → good i R := by
    intro i
    by_cases hy : ∃ x, good i x
    · obtain ⟨x,hx⟩ := hy
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose r hr using he
  have hz : ∀ᶠ i in V, good i (r i) := hf.mono fun i hi => hr i hi.2
  let : CompactSpace (Board J) := inferInstanceAs
    (CompactSpace (J → J → (Unit →₀ ℕ) → (Unit →₀ ℕ) → ℤ_[2]))
  let R := (V.map r).lim
  have hx : Tendsto r V (𝓝 R) := (V.map r).le_nhds_lim
  have hd : Tendsto (fun i => (r i).det) V (𝓝 R.det) :=
    (continuous_id.matrix_det.tendsto R).comp hx
  have ht : Tendsto (fun i => constantCoeff (r i).det) V (𝓝 (constantCoeff R.det)) :=
    (continuous_constantCoeff Tape).tendsto R.det |>.comp hd
  have hy : coeff h (Nine.residual R.det)=1 :=
    keep ht _ _ (hz.mono fun i hi => hi.2.2)
  exact ⟨R,simultaneous.mpr ⟨r,hx,hz.mono fun _ hi => hi.1⟩,
    keep (edge_limit hd) _ _ (hz.mono fun _ hi => hi.2.1.top),hy,Spread.edge_nonzero hy⟩

theorem unit_of_control {L B : Sheet}
    (hl : X^d ∣ under (edge L)) (hb : coeff d (under (edge (L*B)))=1) :
    IsUnit B := by
  obtain ⟨w,hw⟩ := hl
  rw [map_mul,map_mul,hw,mul_assoc] at hb
  have ht : coeff d (X^d*(w*under (edge B)))=constantCoeff (w*under (edge B)) := by
    simpa only [zero_add,coeff_zero_eq_constantCoeff] using
      coeff_X_pow_mul (w*under (edge B)) d 0
  rw [ht,map_mul] at hb
  have hu := right_ne_zero_of_mul_eq_one hb
  rw [←coeff_zero_eq_constantCoeff_apply,under,edge,coeff_map,coeff_map,
    coeff_zero_eq_constantCoeff_apply,ne_eq,←RingHom.mem_ker,
    PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not] at hu
  rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff]
  exact hu

theorem comparison (hrec : Recorded V P d h) :
    ∃ R, genuine V P R ∧ R.det ∈ minors V P ∧
      coeff d (under (edge R.det))=1 ∧ coeff h (Nine.residual R.det)=1 ∧
      ∀ L ∈ minors V P, ∀ B, R.det=L*B → IsUnit B := by
  obtain ⟨hL,R,hR,hd,ht,_⟩ := hrec
  refine ⟨R,hR,Ideal.subset_span (show R.det ∈ {w | ∃ A, genuine V P A ∧ w=A.det}
    from ⟨R,hR,rfl⟩),hd,ht,fun L h₀ B he => ?_⟩
  rw [he] at hd
  exact unit_of_control (hL L h₀) hd
end DotsCT.Station
#print axioms DotsCT.Station.simultaneous
#print axioms DotsCT.Station.minors_lower
#print axioms DotsCT.Station.record
#print axioms DotsCT.Station.unit_of_control
#print axioms DotsCT.Station.comparison
end