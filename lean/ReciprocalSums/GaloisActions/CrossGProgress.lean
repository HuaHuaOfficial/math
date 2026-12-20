import ReciprocalSums.Cohomology.CrossMMirror
import ReciprocalSums.GaloisActions.CrossGContact
import ReciprocalSums.GaloisActions.CrossGSwitch
import ReciprocalSums.LevelStructures.CrossKJourney
import ReciprocalSums.LevelStructures.CrossKAStart

/-! The switch on an actual pair of measured, oriented rows.  The two
observations are made on distinct Galois elements, but using exactly
the same address and integer coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {α β:ℚ} {χ:Quad ℚ} {I:Type} {J:I→Type} [∀i,Fintype (J i)] {a:I→ℕ} {U:Axes (Geom α β)}
    {u:Ultrafilter I} {X Y:∀i,J i→Geom α β}
    {R:Type} [CommRing R] [Algebra O R]
    {L:I→cutGroup χ→R} {lam0:(I→cutGroup χ)→R}
    {g j h:I→cutGroup χ} {z z':I→cutGroup χ→R→+Geom α β}

theorem measured_zero (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ha:Tendsto a (u:Filter I) atTop)
    (hz:Tracks u a L z) (hlam:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hh:lam0 (h*h)= -1) (hg:lam0 g=1)
    (hi:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (g i) y=y) (v:R):
    orientAt U u (h*h) (register U u a z) (g,v)=0 ↔ register U u a z (g,v)=0:=by
  have hδ:(TateImage.limit u (overCut U χ) (h*h)+1).det≠0:=by
    intro hdet
    obtain ⟨w,hw,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he
    exact hw (square_kernel U hα hm hl h w (eq_neg_of_add_eq_zero_left he))
  rw [normalized_at U ha hz hlam hh hg hi v,smul_eq_zero,or_iff_right hδ]

theorem oriented (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ha:Tendsto a (u:Filter I) atTop)
    (hz:Tracks u a L z) (hz':Tracks u a L z')
    (hlam:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hh:lam0 (h*h)= -1) (hg:lam0 g=1) (hj:lam0 j=1)
    (hIg:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (g i) y=y)
    (hIj:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (j i) y=y)
    (f:∀i,R→J i→ℕ)
    (hsteps:∀ᶠ i in (u:Filter I),
      (∀k,(2:ℕ)^(a i) • X i k=0) ∧
      (∀k,(2:ℕ)^(a i) • Y i k=0) ∧
      ∃A B:M ℤ,∀k,∀v w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U (a i) v=X i k→ipoint U (a i) w=Y i k→
        ReciprocalSums.EllipticCurves.Inert.Reads U (a i) A B v w)
    (hx:∀ᶠ i in (u:Filter I),∀t,z i (g i) t=∑k,f i t k • X i k)
    (hy:∀ᶠ i in (u:Filter I),∀t,z' i (j i) t=∑k,f i t k • Y i k)
    (t:R):
    orientAt U u (h*h) (register U u a z') (j,t)=0 ↔
      orientAt U u (h*h) (register U u a z) (g,t)=0:=by
  exact (measured_zero U hα hm hl ha hz' hlam hh hj hIj t).trans
    ((raw_at U ha f hsteps hx hy t).trans
      (measured_zero U hα hm hl ha hz hlam hh hg hIg t).symm)

section Readings
variable {ι:Type} [Fintype ι] [∀i, AddCommGroup (J i)]
  {A:∀i,J i→R} {b:∀i,Γ ℚ→J i} {Z Z':∀i,Γ ℚ→J i→Geom α β}
  {x:I→Derivative.Place χ} (M₀:Dial ι R)

/-- We allow an arbitrary extension of the finite rows outside the filter. -/
def Entered (u:Ultrafilter I) (a:I→ℕ) (A:∀i,J i→R) (b:∀i,Γ ℚ→J i)
    (Z:∀i,Γ ℚ→J i→Geom α β) (z:I→cutGroup χ→R→+Geom α β) : Prop :=
  ∀ᶠ i in (u:Filter I), ∃ hz:Triad.Thread (cutGroup χ) (-(b i)) (a i) (Z i),
    z i=Triad.Braid.mirrorLedger M₀ (A i) hz 1

def clockAt (A:∀i,J i→R) (b:∀i,Γ ℚ→J i) (i:I) (g:cutGroup χ):R := A i (b i g.val)

theorem clock_one (B:Module.Basis ι O R)
    (ht:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀x:I→cutGroup χ,Near u (fun i=>clockAt A b i (x i)) (lam0 x))
    (hb:∀ᶠ i in (u:Filter I),b i (g i).val=0) : lam0 g=1:=by
  refine Near.unique B (hlam g) ?_
  intro e
  filter_upwards [ht,hb] with i hi h₀
  rw [clockAt,h₀,hi.origin,sub_self]
  exact dvd_zero _

theorem link_fixed (U:Axes (Geom α β))
    (hedge:∀ᶠ i in (u:Filter I), (g i).val=(x i).frob^2 ∧ j i=(x i).inertia⁻¹ ∧
      Triad.Panel.Link U (a i) (x i) (Z i) (Z' i)) :
    ∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (j i) y=y:=by
  filter_upwards [hedge] with i hi
  obtain ⟨_,he,_,_,_,_,_,_,_,red,hσ,_⟩:=hi
  intro y hy
  apply sub_eq_zero.mp
  apply red.special.inj_tors (a i)
  · change (2:ℕ)^(a i) • (Triad.move α β (j i) y-y)=0
    rw [nsmul_sub,←map_nsmul,hy,map_zero,sub_zero]
  rw [map_sub,sub_eq_zero,he]
  exact red.inertia _ hσ y


theorem entered_tracks (hz:Entered M₀ u a A b Z z)
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i)):
    Tracks u a (clockAt (χ:=χ) A b) z:=by
  constructor
  · filter_upwards [hz] with i hi
    obtain ⟨h,e⟩:=hi
    rw [e]
    exact Triad.Braid.mirrorLedger_near M₀ (A i) h 1
  · filter_upwards [hz] with i hi
    obtain ⟨h,e⟩:=hi
    rw [e]
    exact Triad.Braid.mirrorLedger_cap M₀ (A i) h 1
  filter_upwards [hz,hA] with i hi ht
  obtain ⟨h,e⟩:=hi
  rw [e]
  exact Triad.Braid.mirrorLedger_law M₀ (A i) h ht 1

theorem link_at (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Tendsto a (u:Filter I) atTop)
    (hz:Entered M₀ u a A b Z z) (hz':Entered M₀ u a A b Z' z')
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (lam0 y))
    (hh:lam0 (h*h)= -1) (hg:lam0 g=1) (hj:lam0 j=1)
    (hIg:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (g i) y=y)
    (hIj:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (j i) y=y)
    (hedge:∀ᶠ i in (u:Filter I), (g i).val=(x i).frob^2 ∧ j i=(x i).inertia⁻¹ ∧
      Triad.Panel.Link U (a i) (x i) (Z i) (Z' i)) :
    let w := orientAt U u (h*h) (register U u a z)
    let w' := orientAt U u (h*h) (register U u a z')
    (∀t:R, w' (j,t)=0 ↔ w (g,t)=0) ∧ (∀t:R, w' (g,t)=0) ∧ (∀t:R, w (j,t)=0):=by
  intro w w'
  have ht := entered_tracks M₀ hz hA
  have ht' := entered_tracks M₀ hz' hA
  let f : ∀i,R→J i→ℕ:=fun i t k=>(PadicInt.toZModPow (a i) (M₀.coeff (t*(1*A i k)))).val
  let X : ∀i,J i→Geom α β:=fun i=>Z i (g i).val
  let Y : ∀i,J i→Geom α β:=fun i=>Z' i (j i).val
  have hx:∀ᶠ i in (u:Filter I),∀t,z i (g i) t=∑k,f i t k • X i k:=by
    filter_upwards [hz] with i hi
    obtain ⟨hZ,he⟩:=hi
    rw [he]
    exact Triad.Braid.mirrorLedger_apply M₀ (A i) hZ 1 (g i)
  have hy:∀ᶠ i in (u:Filter I),∀t,z' i (j i) t=∑k,f i t k • Y i k:=by
    filter_upwards [hz'] with i hi
    obtain ⟨hZ,he⟩:=hi
    rw [he]
    exact Triad.Braid.mirrorLedger_apply M₀ (A i) hZ 1 (j i)
  refine ⟨oriented U hα hm hl ha ht ht' hlam hh hg hj hIg hIj f ?_ hx hy,?_,?_⟩
  · filter_upwards [hz,hz',hedge] with i hi hi' he
    obtain ⟨hX,_⟩:=hi
    obtain ⟨hY,_⟩:=hi'
    obtain ⟨h1,h2,_,_,_,_,_,_,_,_,_,D,E,h⟩:=he
    refine ⟨hX.apt _ (g i).property,hY.apt _ (j i).property,D,E,?_⟩
    intro k
    dsimp only [X,Y]
    rw [h1,h2]
    exact (h k).2.2
  · intro t
    apply (measured_zero U hα hm hl ha ht' hlam hh hg hIg t).mpr
    apply residue_zero U ha
    filter_upwards [hz',hedge] with i hi he
    obtain ⟨hZ,he'⟩:=hi
    rw [he',Triad.Braid.mirrorLedger_apply,he.1]
    exact Finset.sum_eq_zero fun k _=>by rw [he.2.2.zero,smul_zero]
  intro t
  apply (measured_zero U hα hm hl ha ht hlam hh hj hIj t).mpr
  apply residue_zero U ha
  filter_upwards [hz,hedge] with i hi he
  obtain ⟨hZ,he'⟩:=hi
  obtain ⟨_,h2,_,_,_,_,_,_,_,_,_,D,E,h⟩:=he
  rw [he',Triad.Braid.mirrorLedger_apply,h2]
  exact Finset.sum_eq_zero fun k _=>by rw [(h k).1,smul_zero]

end Readings
section WidthStep
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo
variable {n k r:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
  {q₀:Type} [Field q₀] [Algebra O q₀] {q:Q.space k →ₐ[O] q₀}
  {l:(I→cutGroup χ)→Q.space k} {N:Set (I→cutGroup χ)}
  {w w':World χ I (Q.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O} {H:Submodule O (World χ I (Q.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O)}

/-- Nonzero of the successor is obtained from the *old* probe and
the actual comparison. No next nonvanishing or width is assumed. -/
theorem band_at (hp:Prime π) (hi:Function.Injective (algebraMap O q₀)) (hQ:ReciprocalSums.DescentCohomology.Shore.SoleFibre q)
    (hd:0<2^n*Q.test.natDegree)
    (hH:Band U u l N (AdjoinRoot.mk (Q.raised k) Q.test) r (2^n*Q.test.natDegree) w H)
    (g j:I→cutGroup χ) (ht:w'∈envelope U u l N) (hs:w'∈staged χ (Q.space k) u)
    (hJ:∀ y∈H,∀v:Q.space k,y (j,v)=0)
    (hg:∀c:Q.space k,ReciprocalSums.DescentCohomology.Shore.readAt g (translates (hH.inside hH.line) c)=0→
      translates (hH.inside hH.line) c=0)
    (hcomp:∀v:Q.space k,w' (j,v)=0→w (g,v)=0) :
    let d:=2^n*Q.test.natDegree
    let t:=AdjoinRoot.mk (Q.raised k) Q.test
    let H':=replacement H g ht
    ∃s:ℕ,0 < s ∧ s ≤ k ∧ r ≤ s ∧ Band U u l N t s d w' H' ∧
      H ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt g) ≤ H' ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt j) ∧
      r*d ≤ Module.finrank O (LinearMap.range ((ReciprocalSums.DescentCohomology.Shore.readAt j).comp (translates ht))) ∧
      r*d ≤ Module.finrank O (H'.map (ReciprocalSums.DescentCohomology.Shore.readAt j)) ∧
      (∀a,translates ht a=0 ↔ t^s∣a) := by
  intro d t H'
  have hn:w'≠0:=by
    intro he
    have h1:translates (hH.inside hH.line) 1=w:=by
      funext x
      change w (x.1,1*x.2)=w x
      rw [one_mul]
    have hn₀:ReciprocalSums.DescentCohomology.Shore.readAt g w=0:=by
      funext v
      exact hcomp v (by rw [he] <;> rfl)
    exact hH.nonzero (h1.symm.trans (hg 1 (by rw [h1]; exact hn₀)))
  obtain ⟨s,hp₁,hp₂,hk,he,hw⟩:=true_width Q hp hi hQ ht hn
  obtain ⟨B⟩:=Q.register k
  obtain ⟨hrs,hh,hcore,hf,hs'⟩:=switched B hd hH g j ht hs hk hn hw hJ hg hcomp
  exact ⟨s,hp₁,hp₂,hrs,hh,hcore,hf,hs',he⟩
end WidthStep
section ExactStep
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo
variable {n k r:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
  {q₀:Type} [Field q₀] [Algebra O q₀] {q:Q.space k →ₐ[O] q₀}
  {l:(I→cutGroup χ)→Q.space k} {H:Submodule O (World χ I (Q.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O)}
  {ι:Type} [Fintype ι] [∀i, AddCommGroup (J i)]
  {A:∀i,J i→Q.space k} {b:∀i,Γ ℚ→J i} {Z Z':∀i,Γ ℚ→J i→Geom α β}
  {X₀ X₁:I→cutGroup χ→Q.space k→+Geom α β}
  {x:I→Derivative.Place χ} (M₀:Dial ι (Q.space k))

/-- No arithmetic assumption about the new line being nonzero,
having a particular width, or admitting a lift of any partial row. -/
theorem link_switch (hp:Prime π) (hi:Function.Injective (algebraMap O q₀)) (hQ:ReciprocalSums.DescentCohomology.Shore.SoleFibre q)
    (hd:0<2^n*Q.test.natDegree)
    (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Tendsto a (u:Filter I) atTop)
    (hz:Entered M₀ u a A b Z X₀) (hz':Entered M₀ u a A b Z' X₁)
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (l y))
    (hh:l (h*h)= -1)
    (hg₀:∀ᶠ i in (u:Filter I),b i (g i).val=0)
    (hj₀:∀ᶠ i in (u:Filter I),b i (j i).val=0)
    (hIg:∀ᶠ i in (u:Filter I),∀y:Geom α β,(2:ℕ)^(a i) • y=0→Triad.move α β (g i) y=y)
    (hedge:∀ᶠ i in (u:Filter I), (g i).val=(x i).frob^2 ∧ j i=(x i).inertia⁻¹ ∧
      Triad.Panel.Link U (a i) (x i) (Z i) (Z' i))
    (hJ:∀ y∈H,∀v:Q.space k,y (j,v)=0)
    (hH:Band U u l {h*h} (AdjoinRoot.mk (Q.raised k) Q.test) r (2^n*Q.test.natDegree)
      (orientAt U u (h*h) (register U u a X₀)) H)
    (hProbe:∀c:Q.space k,ReciprocalSums.DescentCohomology.Shore.readAt g (translates (hH.inside hH.line) c)=0→
      translates (hH.inside hH.line) c=0):
    let d:=2^n*Q.test.natDegree
    let t:=AdjoinRoot.mk (Q.raised k) Q.test
    let w:=orientAt U u (h*h) (register U u a X₀)
    let w':=orientAt U u (h*h) (register U u a X₁)
    (∀v, w' (j,v)=0 ↔ w (g,v)=0) ∧ (∀v,w' (g,v)=0) ∧
    ∃ ht:w'∈envelope U u l {h*h},
    let H':=replacement H g ht
    ∃s:ℕ,0 < s ∧ s ≤ k ∧ r ≤ s ∧ Band U u l {h*h} t s d w' H' ∧
      H ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt g) ≤ H' ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt j) ∧
      r*d ≤ Module.finrank O (LinearMap.range ((ReciprocalSums.DescentCohomology.Shore.readAt j).comp (translates ht))) ∧
      r*d ≤ Module.finrank O (H'.map (ReciprocalSums.DescentCohomology.Shore.readAt j)) ∧
      (∀c,translates ht c=0 ↔ t^s∣c):=by
  intro d t w w'
  have hg:=clock_one M₀.b hA hlam hg₀
  have hj:=clock_one M₀.b hA hlam hj₀
  have hIj:=link_fixed U hedge
  have hs:=entered_tracks M₀ hz' hA
  have hw:w'∈envelope U u l {h*h}:=orientAt_inside (hs.inside ha hlam) _ hh
  have hw':w'∈staged χ (Q.space k) u:=orientAt_staged hs.staged _
  obtain ⟨he,ho,_⟩:=link_at M₀ U hα hm hl ha hz hz' hA hlam hh hg hj hIg hIj hedge
  exact ⟨he,ho,hw,band_at Q hp hi hQ hd hH g j hw hw' hJ hProbe (fun v=>(he v).mp)⟩

end ExactStep
end ReciprocalSums.CrossPrime.Triad.Shore.Compare
end
