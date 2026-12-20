import ReciprocalSums.Modularity.ContactC
import ReciprocalSums.Cohomology.CrossMSteady
import ReciprocalSums.Diophantine.WeightApprox

/-! The same two integral comparison matrices act on every address.
Finite precision costs 3 bits in one direction, 1 in the other. There
is no uniform bound on the number, size or scaling of the natural coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Shore.Compare (collapse)
variable {α β:ℚ} {I:Type} {J:I→Type} [∀i,Fintype (J i)] {a:I→ℕ} {U:Axes (Geom α β)}
    {u:Ultrafilter I} {X Y:∀i,J i→Geom α β}

def weighted (f:∀i,J i→ℕ) (X:∀i,J i→Geom α β) (i:I):Geom α β:=∑j,f i j • X i j

theorem weighted_cap (f:∀i,J i→ℕ)
    (hx:∀ᶠ i in (u:Filter I),∀j,(2:ℕ)^(a i) • X i j=0):
    BoundedAt u a (weighted f X):=by
  filter_upwards [hx] with i hi
  unfold weighted
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _=>by rw [smul_comm,hi,smul_zero]

lemma limiting (U:Axes (Geom α β)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,J i→ℕ) (d:ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃B:M ℤ,∀j,∀v w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ipoint U (a i) (B *ᵥ w)=(2:ℕ)^d • ipoint U (a i) v)
    (hz:residue U u a (weighted f Y)=0):
    residue U u a (weighted f X)=0:=by
  apply slot_ext U
  intro b
  have hx:=weighted_cap f (hh.mono (fun _ h=>h.1))
  have hy:=weighted_cap f (hh.mono (fun _ h=>h.2.1))
  obtain ⟨i,hi,he,hx',hy'⟩:=(hh.and ((ha.eventually (eventually_ge_atTop (b+d))).and
    ((residue_event U ha hx b).and (residue_event U ha hy (b+d))))).exists
  rw [hz,map_zero] at hy'
  rw [hx',map_zero,show a i-b=(a i-(b+d))+d by omega,pow_add]
  obtain ⟨A,hA⟩:=hi.2.2
  exact collapse U (a i) (f i) _ _ hi.1 hi.2.1 hA _ hy'.symm

theorem same_kernel (U:Axes (Geom α β)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,J i→ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃A B:M ℤ,∀j,∀v w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ReciprocalSums.EllipticCurves.Inert.Reads U (a i) A B v w):
    residue U u a (weighted f Y)=0 ↔ residue U u a (weighted f X)=0:=by
  constructor
  · refine limiting U ha f 3 ?_
    filter_upwards [hh] with i hi
    obtain ⟨hx,hy,A,B,hAB⟩:=hi
    exact ⟨hx,hy,B,fun j v w hv hw=>(hAB j v w hv hw).2⟩
  · refine limiting U ha f 1 ?_
    filter_upwards [hh] with i hi
    obtain ⟨hx,hy,A,B,hAB⟩:=hi
    exact ⟨hy,hx,A,fun j w v hw hv=>(hAB j v w hv hw).1⟩


section
variable {χ:Quad ℚ} {R:Type} [CommRing R] [Algebra O R]
    {L:I→cutGroup χ→R} {lam0:(I→cutGroup χ)→R}
    {g h:I→cutGroup χ} {z z':I→cutGroup χ→R→+Geom α β}

/-- If the clock and the action both reduce to the identity then the
coboundary vanishes *at this reading*, not at the other places. -/
theorem normalized_at (U:Axes (Geom α β)) (ha:Tendsto a (u:Filter I) atTop)
    (hz:Tracks u a L z) (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hh:lam0 h= -1) (hg:lam0 g=1)
    (hi:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (g i) y=y) (t:R):
    orientAt U u h (register U u a z) (g,t)=
      (TateImage.limit u (overCut U χ) h+1).det • register U u a z (g,t):=by
  have he (x:ReciprocalSums.EllipticCurves.Evaluation.V O):TateImage.limit u (overCut U χ) g *ᵥ x=x:=by
    apply slot_ext U
    intro b
    obtain ⟨i,hi',hi'',hi'''⟩:=(hi.and ((ha.eventually (eventually_ge_atTop b)).and
      (slot_motion (u:=u) U b g x))).exists
    refine hi'''.trans (hi' _ ?_)
    obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hi''
    rw [hc,add_comm b c,pow_add,mul_smul,slot_tors,smul_zero]
  rw [orientAt_value (hz.inside (U:=U) ha hl) h hh,hg,one_mul,he,sub_self,add_zero]

theorem raw_at (U:Axes (Geom α β)) (ha:Tendsto a (u:Filter I) atTop)
    (f:∀i,R→J i→ℕ)
    (hh:∀ᶠ i in (u:Filter I),
      (∀j,(2:ℕ)^(a i) • X i j=0) ∧
      (∀j,(2:ℕ)^(a i) • Y i j=0) ∧
      ∃A B:M ℤ,∀j,∀v w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U (a i) v=X i j→ipoint U (a i) w=Y i j→
        ReciprocalSums.EllipticCurves.Inert.Reads U (a i) A B v w)
    (hx:∀ᶠ i in (u:Filter I),∀t,z i (g i) t=∑j,f i t j • X i j)
    (hy:∀ᶠ i in (u:Filter I),∀t,z' i (h i) t=∑j,f i t j • Y i j)
    (t:R) :
    register U u a z' (h,t)=0 ↔ register U u a z (g,t)=0:=by
  let w:=fun i=>f i t
  have fx :register U u a z (g,t)=residue U u a (weighted w X):=by
    have hX:=weighted_cap w (hh.mono fun _ h=>h.1)
    have hZ:BoundedAt u a (fun i=>z i (g i) t):=by
      filter_upwards [hx,hX] with i hi ht
      rw [hi]
      exact ht
    apply (residue_iff U ha hZ hX).mpr
    intro e
    filter_upwards [hx] with i hi
    rw [hi]; rfl
  have fy :register U u a z' (h,t)=residue U u a (weighted w Y):=by
    have hY:=weighted_cap w (hh.mono fun _ h=>h.2.1)
    have hZ:BoundedAt u a (fun i=>z' i (h i) t):=by
      filter_upwards [hy,hY] with i hi ht
      rw [hi]
      exact ht
    apply (residue_iff U ha hZ hY).mpr
    intro e
    filter_upwards [hy] with i hi
    rw [hi]; rfl
  rw [fx,fy]
  exact same_kernel U ha w hh
end

end ReciprocalSums.CrossPrime.Triad.Shore.Compare
end
