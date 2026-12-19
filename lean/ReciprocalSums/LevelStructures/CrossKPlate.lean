import ReciprocalSums.LevelStructures.CrossKSplit
import ReciprocalSums.LocalEstimates.Plate

/-! Select a single finite abelian deck of every true split label.
The use of the old plate is only its curve-independent line selection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
  {B B' a b:ℕ} {γ τ:Γ ℚ} {U:Axes (Geom α β)}
  {y:A} {d:ℤ}

open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Fibre Reps Split)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (Fans principal_frame subgroup_j)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray (square_pair)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (joint line_at transits deck inertia_residue disk_index)
open ReciprocalSums.EllipticCurves.TateImage (reflect square_ident)

variable {B₀:ℕ} [Fact q.Prime]
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

theorem split_plate (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hτ:χ τ= -1) (ht:τ^2=1) (U:Axes (Geom α β))
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (hq:2<q) (hU:Uniform o ιc M α β d (n+1) B₀) :
    ∃(K:Type) (_:CommGroup K) (_:Fintype K) (Δ:Distribution χ K),
      Δ.π.ker=joint χ (fun j=>liftJ ιc (point π o (deep D R P j))) ∧
      (∀x:cutGroup χ, Δ.π x * Δ.π (reflect χ τ x)=1) ∧
      ∃B:ℕ, (∀j:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1), Transit o π ιc χ (n+1) B (D.orbit (R.rep j.1).val j.2)) ∧
      ∀i:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1)×(ZMod q)ˣ, ∃y:A, let H := D.orbit (R.rep i.1.1).val i.1.2
        (∀ k,Primitive H y k) ∧ ladder H y q = deep D R P i ∧
        ∀{ι:Type} {a:ℕ} (v:ι→ReciprocalSums.EllipticCurves.Derivative.Place χ),
          (∀j,Active α β r N (max B B₀) (v j)) → (∀j,Pool N (v j).q q) →
          Function.Injective (fun j=>(v j).q) →
          (∀j,∃b,Counted U χ τ r a b (v j).q (v j).frob) →
          Cube U τ r a Δ v (splitSource q o π ιc M α β d H y v) := by
  have hq₀ : 0<q := by omega
  choose y hy using line_at δ ho hd hf D R P hq
  have hind (i:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1)×(ZMod q)ˣ) : ∃k:ℕ,0<k∧Contains (deep D R P i) k := by
    obtain ⟨k,hk,hH⟩ := disk_index D R i.1
    rw [←(hy i).2]
    exact ⟨q*k,Nat.mul_pos hq₀ hk,hH.ladder _ _⟩
  let Z := fun i=>liftJ ιc (point π o (deep D R P i))
  have hab : ∀i,∀g∈(commutator (cutGroup χ)).topologicalClosure,
      g.val.toRingHom ∘ Z i=Z i := by
    intro i g hg
    obtain ⟨k,hk,hH⟩ := hind i
    obtain ⟨L,u,w,hL,⟨d'⟩⟩ := principal_frame o δ ho ιc
    have hr : Odd r := Nat.odd_iff.mpr (by omega)
    funext l
    fin_cases l
    · exact subgroup_j hL d' hr hχ hk hH g hg
    exact subgroup_j hL d' hr hχ (Nat.mul_pos (NeZero.pos N) hk) (hH.level π) g hg
  obtain ⟨K,hK,hF,Δ,hker⟩ := deck χ Z hab
  obtain ⟨B,hT⟩ := (transits o δ ho hχ hd hf ιc D R).exists
  refine ⟨K,hK,hF,Δ,hker,?_,B,(fun i=>hT i.1 i.2),?_⟩
  · intro x
    rw [mul_comm,←map_mul,←square_ident ht,←MonoidHom.mem_ker,hker]
    intro i
    obtain ⟨k,hk,hH⟩ := hind i
    have hs : χ (τ*x.val)= -1 := by rw [map_mul,show χ x.val=1 from x.property,mul_one,hτ]
    exact square_pair o δ ho hχ ιc hk hH hs
  intro i
  refine ⟨y i,(hy i).1,(hy i).2,?_⟩
  intro ι a v hv hp hs hc
  obtain ⟨k,hk,hH⟩ := disk_index D R i.1
  have hquiet (j:ι) : Quiet Δ (v j).q := by
    let _ : Fact (v j).q.Prime := ⟨(hv j).prime⟩
    intro g hg
    obtain ⟨k,hk,hc,ρ,hi⟩ := inertia_residue hg
    rw [←MonoidHom.mem_ker,hker]
    intro l
    dsimp only [Z]
    rw [←(hy l).2]
    have hw := (hT l.1.1 l.1.2).base (v j).q ((le_max_left _ _).trans_lt (hv j).large)
      (hv j).cop k ρ
    exact (hw.along (hv j).odd hq₀ (hp j) ((hy l).1 q)).fixes hi
  refine split_cube (hT i.1.1 i.1.2) hq₀ hp (le_max_left _ _) hv hs (hy i).1 hH hk
    δ ho hχ ?_ hc hquiet hU (le_max_right _ _)
  intro g hg
  rw [hker] at hg
  rw [(hy i).2]
  exact hg i

end ReciprocalSums.CrossPrime.Triad
end
