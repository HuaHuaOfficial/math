import ReciprocalSums.PrimeSelection.CrossPLanding
import ReciprocalSums.PrimeSelection.CrossPMod
import ReciprocalSums.CMForms.CMAtRoot
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open scoped Classical Topology
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I:Type*} {u:Ultrafilter I}
def evalVec (U:Axes (Geom m₀ m₁)) (b:ℕ) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]) :=
  combine U b (representative b (z 0)) (representative b (z 1))

theorem use_digits (U:Axes (Geom m₀ m₁)) {b:ℕ} (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]) {i j:ℤ}
    (hi:ReciprocalSums.TateModule.digits b (z 0)=i)
    (hj:ReciprocalSums.TateModule.digits b (z 1)=j) :
    evalVec U b z=combine U b i j := by
  symm
  apply (coordinates_iff U b).mpr
  rw [repr_val] at hi hj
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi hj
  simpa using And.intro hi hj

def slot (U:Axes (Geom m₀ m₁)) (b:ℕ) : ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2] →+ Geom m₀ m₁ where
  toFun := evalVec U b
  map_zero' := by simp [evalVec,ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed.representative,combine]
  map_add' z y := by
    have he (j:Fin 2) : ReciprocalSums.TateModule.digits b ((z+y) j)=
        (↑(representative b (z j)+representative b (y j)):ZMod (2^b)) := by
      rw [Pi.add_apply,map_add,Int.cast_add,←repr_val,←repr_val]
    exact (use_digits U (z+y) (he 0) (he 1)).trans (combine_add ..)

theorem slot_tors (U:Axes (Geom m₀ m₁)) (b:ℕ) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]) :
    (2^b:ℕ) • slot U b z=0 :=
  ipoint_tors U b (fun j=>representative b (z j))

theorem slot_int (U:Axes (Geom m₀ m₁)) (b:ℕ) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ) :
    slot U b (fun j=>(z j:ℤ_[2]))=ReciprocalSums.EllipticCurves.Inert.ipoint U b z :=
  use_digits U (fun j=>(z j:ℤ_[2]))
    (map_intCast (ReciprocalSums.TateModule.digits b) (z 0))
    (map_intCast (ReciprocalSums.TateModule.digits b) (z 1))

theorem lower_point (U:Axes (Geom m₀ m₁)) {b c:ℕ} (hc:b≤c) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ) :
    (2^(c-b):ℕ) • ReciprocalSums.EllipticCurves.Inert.ipoint U c z=ReciprocalSums.EllipticCurves.Inert.ipoint U b z := by
  have hp (T:ReciprocalSums.TateModule.Tower (Geom m₀ m₁)) : (2^(c-b):ℤ) • T.point c=T.point b := by
    simpa only [Nat.add_sub_of_le hc] using ReciprocalSums.TateModule.reduce T (c-b) b
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat,ReciprocalSums.EllipticCurves.Inert.ipoint,ReciprocalSums.EllipticCurves.Inert.ipoint,
    combine,combine,smul_add,smul_comm (2^(c-b):ℤ) (z 0),
    smul_comm (2^(c-b):ℤ) (z 1),hp,hp]

theorem slot_step (U:Axes (Geom m₀ m₁)) {b c:ℕ} (hc:b≤c) {Q:Geom m₀ m₁}
    (hq:(2^c:ℕ) • Q=0) :
    slot U b (fun j=>(ReciprocalSums.EllipticCurves.Inert.integral U c Q j:ℤ_[2])) = (2^(c-b):ℕ) • Q := by
  rw [slot_int,←lower_point U hc,integral_spec U hq]

theorem slot_move (U:Axes (Geom m₀ m₁)) (b:ℕ) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]) (g:cutGroup χ) :
    slot U b (overCut U χ g *ᵥ z)=move m₀ m₁ g (slot U b z) := by
  have hr : Rep U (fun c=>slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hd : Describes U (move m₀ m₁ g) (overCut U χ g) := matrix_spec U (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g.val
  obtain ⟨i,j,hi,hj,he⟩ := rep_map U hd hr b
  refine Eq.trans (use_digits U (overCut U χ g *ᵥ z) (i:=i) (j:=j) ?_ ?_) he
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hi
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hj

theorem slot_event (U:Axes (Geom m₀ m₁)) (b:ℕ) {f:I→ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]} {z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]}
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
  simp only [evalVec,ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed.representative,h₀,h₁]

theorem slot_motion (U:Axes (Geom m₀ m₁)) (b:ℕ) (x:I→cutGroup χ) (z:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]) :
    ∀ᶠ i in (u:Filter I),
      slot U b (TateImage.limit u (overCut U χ) x *ᵥ z) = move m₀ m₁ (x i) (slot U b z) := by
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
theorem slot_ext (U:Axes (Geom m₀ m₁)) {z y:ReciprocalSums.EllipticCurves.Evaluation.V ℤ_[2]} (h:∀b,slot U b z=slot U b y) :
    z=y := by
  have hr : Rep U (fun c=>slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hs : Rep U (fun c=>slot U c z) (y 0) (y 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,(h c).symm⟩
  have hd := rep_unique U hr hs
  funext j
  fin_cases j
  · exact hd.1
  · exact hd.2
end ReciprocalSums.CrossPrime.Triad.Shore
