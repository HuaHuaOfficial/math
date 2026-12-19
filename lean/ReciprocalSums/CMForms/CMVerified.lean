import ReciprocalSums.CMForms.CMEnvelope

/-! Exact reduction to finite Tate levels. Only open
congruences of genuine integral actions are passed through the filter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}

def representative (b:ℕ) (z:ℤ_[2]) : ℤ :=
  (ReciprocalSums.TateModule.digits b z).val

theorem repr_val (b:ℕ) (z:ℤ_[2]) :
    ReciprocalSums.TateModule.digits b z=representative b z := by
  simp [representative]

def evalVec (U:Axes (Geom m)) (b:ℕ) (z:V ℤ_[2]) :=
  combine U b (representative b (z 0)) (representative b (z 1))

theorem use_digits (U:Axes (Geom m)) {b:ℕ} (z:V ℤ_[2]) {i j:ℤ}
    (hi:ReciprocalSums.TateModule.digits b (z 0)=i)
    (hj:ReciprocalSums.TateModule.digits b (z 1)=j) :
    evalVec U b z=combine U b i j := by
  symm
  apply (coordinates_iff U b).mpr
  rw [repr_val] at hi hj
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi hj
  simpa using And.intro hi hj

def slot (U:Axes (Geom m)) (b:ℕ) : V ℤ_[2] →+ Geom m where
  toFun := evalVec U b
  map_zero' := by simp [evalVec,representative,combine]
  map_add' z y := by
    have he (j:Fin 2) : ReciprocalSums.TateModule.digits b ((z+y) j)=
        (↑(representative b (z j)+representative b (y j)):ZMod (2^b)) := by
      rw [Pi.add_apply,map_add,Int.cast_add,←repr_val,←repr_val]
    exact (use_digits U (z+y) (he 0) (he 1)).trans (combine_add ..)

theorem slot_tors (U:Axes (Geom m)) (b:ℕ) (z:V ℤ_[2]) :
    (2^b:ℕ) • slot U b z=0 :=
  ipoint_tors U b (fun j=>representative b (z j))

theorem slot_int (U:Axes (Geom m)) (b:ℕ) (z:V ℤ) :
    slot U b (fun j=>(z j:ℤ_[2]))=ipoint U b z :=
  use_digits U (fun j=>(z j:ℤ_[2]))
    (map_intCast (ReciprocalSums.TateModule.digits b) (z 0))
    (map_intCast (ReciprocalSums.TateModule.digits b) (z 1))

theorem lower_point (U:Axes (Geom m)) {b c:ℕ} (hc:b≤c) (z:V ℤ) :
    (2^(c-b):ℕ) • ipoint U c z=ipoint U b z := by
  have hp (T:ReciprocalSums.TateModule.Tower (Geom m)) : (2^(c-b):ℤ) • T.point c=T.point b := by
    simpa only [Nat.add_sub_of_le hc] using ReciprocalSums.TateModule.reduce T (c-b) b
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat,ipoint,ipoint,
    combine,combine,smul_add,smul_comm (2^(c-b):ℤ) (z 0),
    smul_comm (2^(c-b):ℤ) (z 1),hp,hp]

theorem slot_step (U:Axes (Geom m)) {b c:ℕ} (hc:b≤c) {Q:Geom m}
    (hq:(2^c:ℕ) • Q=0) :
    slot U b (fun j=>(integral U c Q j:ℤ_[2])) = (2^(c-b):ℕ) • Q := by
  rw [slot_int,←lower_point U hc,integral_spec U hq]

theorem slot_move (U:Axes (Geom m)) (b:ℕ) (z:V ℤ_[2]) (g:cutGroup χ) :
    slot U b (overCut U χ g *ᵥ z)=move m g (slot U b z) := by
  have hr : Rep U (fun c=>slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hd : Describes U (move m g) (overCut U χ g) := matrix_spec U (rho m) g.val
  obtain ⟨i,j,hi,hj,he⟩ := rep_map U hd hr b
  refine Eq.trans (use_digits U (overCut U χ g *ᵥ z) (i:=i) (j:=j) ?_ ?_) he
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hi
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hj

theorem slot_event (U:Axes (Geom m)) (b:ℕ) {f:I→V ℤ_[2]} {z:V ℤ_[2]}
    (h:Tendsto f (u:Filter I) (𝓝 z)) :
    ∀ᶠ i in (u:Filter I),slot U b (f i)=slot U b z := by
  have hc (j:Fin 2) :
      ∀ᶠ i in (u:Filter I),ReciprocalSums.TateModule.digits b (f i j)=ReciprocalSums.TateModule.digits b (z j) := by
    have hh : Continuous (ReciprocalSums.TateModule.digits b) := ReciprocalSums.OnePlace.shave_cont b
    exact (hh.tendsto _ |>.comp ((continuous_apply j).tendsto _ |>.comp h)).eventually
      (show ∀ᶠ y in 𝓝 (ReciprocalSums.TateModule.digits b (z j)), y=ReciprocalSums.TateModule.digits b (z j)
        from (isOpen_discrete {ReciprocalSums.TateModule.digits b (z j)}).mem_nhds rfl)
  filter_upwards [hc 0,hc 1] with i h₀ h₁
  change evalVec U b (f i)=evalVec U b z
  simp only [evalVec,representative,h₀,h₁]

theorem slot_motion (U:Axes (Geom m)) (b:ℕ) (x:I→cutGroup χ) (z:V ℤ_[2]) :
    ∀ᶠ i in (u:Filter I),
      slot U b (TateImage.limit u (overCut U χ) x *ᵥ z) = move m (x i) (slot U b z) := by
  have hh : Continuous (fun y:T=>y *ᵥ z) := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct,Fin.sum_univ_two]
    fun_prop
  have ht : Tendsto (fun i=>overCut U χ (x i) *ᵥ z) (u:Filter I)
      (𝓝 (TateImage.limit u (overCut U χ) x *ᵥ z)) :=
    (hh.tendsto _).comp (ultra_tendsto u (fun i=>overCut U χ (x i)))
  filter_upwards [slot_event U b ht] with i hi
  exact (hi.symm.trans (slot_move U b z _))

end ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
end

/-! The actual fixed-height Fourier Kummer class is
not a coboundary, even after localization and even after passage
to the residue field there. This argument has a threshold b(n) at
each height and does not assert a uniform bound over n. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K:Type} {I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}

open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour

omit [Fintype K] in
theorem atom_event {X:Geom m} {Q:I→Geom m}
    (hc:∀i,Descent X (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (U:Axes (Geom m)) (b:ℕ) (x:I→cutGroup χ) (j:K) :
    ∀ᶠ i in (u:Filter I),
      slot U b (atom u Δ U a C x j)=(2^(a i-b):ℕ) • Δ.terms (C i) (x i) j := by
  have ht : Tendsto (fun i=>fun l=>(Δ.points U (a i) (C i) (x i) j l:ℤ_[2]))
      (u:Filter I) (𝓝 (atom u Δ U a C x j)) :=
    tendsto_pi_nhds.mpr fun l=>toU u _
  filter_upwards [ha.eventually (eventually_ge_atTop b),slot_event U b ht] with i hi he
  exact he.symm.trans (slot_step U hi (terms_tors (hc i) _ _))

theorem minus_formula (s:IndexAt n) (x:I→cutGroup χ) :
    minusVec s u Δ U a C w x =
      (∑j:K,if (w j).toAdd=s then atom u Δ U a C x j else 0)-
      (∑j:K,if (w j).toAdd=s+2^n then atom u Δ U a C x j else 0) := by
  funext l
  simp only [minusVec,signed_root,signed,Pi.sub_apply,Finset.sum_apply,ite_apply,Pi.zero_apply]

theorem minus_event {X:Geom m} {Q:I→Geom m}
    (hc:∀i,Descent X (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (U:Axes (Geom m)) (w:K→*Cyc (n+1)) (s:IndexAt n) (b:ℕ) (x:I→cutGroup χ) :
    ∀ᶠ i in (u:Filter I),
      slot U b (minusVec s u Δ U a C w x)=
      (2^(a i-b):ℕ) • twinPart Δ w (C i) s (x i) := by
  filter_upwards [eventually_all.mpr (atom_event hc ha U b x)] with i hi
  rw [minus_formula,map_sub,twinPart,smul_sub]
  have hh (t:IndexAt n) :
      slot U b (∑j:K,if (w j).toAdd=t then atom u Δ U a C x j else 0)=
        (2^(a i-b):ℕ) • readPart Δ w (C i) t (x i) := by
    rw [map_sum,readPart,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    split_ifs
    · exact hi j
    · rw [map_zero,smul_zero]
  rw [hh,hh]

theorem force {X:Geom m} {Q:I→Geom m}
    (hc:∀i,Descent X (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (r:Probes U χ) [Nontrivial R] (ξ:ArithmeticFiber n →+* R)
    (hh:¬ Essential u (fun _=>Δ) U a C (fun _=>weights w) ξ)
    (s:IndexAt n) (b:ℕ) :
    ∃ Z:Geom m,(2^b:ℕ) • Z=0 ∧ ∀x:I→Δ.π.ker,∀ᶠ i in (u:Filter I),
      (2^(a i-b)*4:ℕ) • twinPart Δ w (C i) s (x i).val =
        move m (x i).val Z-Z := by
  let z:=minusVec s u Δ U a C w
  let v:=offsets r z
  refine ⟨slot U b v,slot_tors ..,?_⟩
  intro x
  let y : I→cutGroup χ := fun i=>(x i).val
  have hp : (4:ℤ_[2]) • z y = TateImage.limit u (overCut U χ) y *ᵥ v-v :=
    projected s r ξ hh y (fun i=>(x i).property)
  have he : (4:ℕ) • z y=TateImage.limit u (overCut U χ) y *ᵥ v-v := by
    rw [←Nat.cast_smul_eq_nsmul ℤ_[2]]
    exact hp
  have hd := congrArg (slot U b) he
  rw [map_nsmul,map_sub] at hd
  filter_upwards [slot_motion (u:=u) U b y v,minus_event hc ha U w s b y] with i hi ht
  change slot U b (z y)=_ at ht
  rw [ht,hi] at hd
  rw [Nat.mul_comm,mul_smul]
  exact hd

theorem essential {X:Geom m} {Q:I→Geom m}
    (hc:∀i,Descent X (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (r:Probes U χ) [Nontrivial R] (ξ:ArithmeticFiber n →+* R)
    (hm:m≠0) (hl:m≠1) (hf:∀g∈Δ.π.ker,move m g X=X)
    {s:IndexAt n} (hu:¬IsOfFinAddOrder (twinPoint Δ w X s)) :
    Essential u (fun _=>Δ) U a C (fun _=>weights w) ξ := by
  intro hh
  obtain ⟨b,hb⟩ := stone hm hl hf hu (show 0<(4:ℕ) by decide)
  obtain ⟨Z,hz,hg⟩ := force (w:=w) hc ha r ξ (fun h=>h hh) s b
  have hi (i:I) : ∃g:Δ.π.ker,b≤a i →
      (2^(a i-b)*4:ℕ) • twinPart Δ w (C i) s g.val≠move m g.val Z-Z := by
    by_cases h:b≤a i
    · obtain ⟨g,hg⟩ := hb (a i) h _ _ (hc i) Z hz
      exact ⟨g,fun _=>hg⟩
    · exact ⟨1,fun e=>(h e).elim⟩
  choose g h using hi
  obtain ⟨i,hi,he⟩ := ((ha.eventually (eventually_ge_atTop b)).and (hg g)).exists
  exact h i hi he

end ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
end
