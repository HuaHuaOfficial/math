import ReciprocalSums.Cohomology.CrossMCoupled
import ReciprocalSums.GaloisActions.CrossGCount

/-! The complete correction certificate uses the counted trace of this curve, including every edge of the same cube. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
open ReciprocalSums.EllipticCurves.Derivative (Place Distribution indices)
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
variable {α β : ℚ} {χ : Quad ℚ} {U : Axes (Geom α β)} {τ : Γ ℚ}
    {n : ℕ} {g h : cutGroup χ}

variable {X Y : Geom α β} {ℓ : ℕ}
theorem counted_correction {p L : ℕ} {γ : Γ ℚ}
    (aux : Counted U χ τ p n L ℓ γ) (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move α β (g^(ℓ+1)) Y=Y)
    (htrace : letI : Fact ℓ.Prime := ⟨aux.prime⟩
              orbitTrace g (ℓ+1) Y=Series.pointTrace (E α β) ℓ • X) :
    ∃ A, Corrects (diffPoint g (ℓ+1) Y) n g A := by
  let _ : Fact ℓ.Prime := ⟨aux.prime⟩
  have hd : (2^n:ℕ) ∣ ℓ+1 :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) aux.minus
  obtain ⟨r,hr⟩ := (show (2:ℤ)^n ∣ ((ℓ+1:ℕ):ℤ) by exact_mod_cast hd)
  obtain ⟨s,hs⟩ := aux.traceDvd
  exact ⟨_,point_correction hX hY hperiod htrace hr hs⟩

variable {p a : ℕ} {N J : Type*} [CommGroup J] {D : Distribution χ J}
    {v : N → Place χ} {P : Finset N → Geom α β}

structure Cube (U : Axes (Geom α β)) (τ : Γ ℚ) (p a : ℕ) (D : Distribution χ J)
    (v : N → Place χ) (P : Finset N → Geom α β) : Prop where
  abel : ∀ s, AbelianAt χ (P s)
  anti : ∀ s (g : Γ ℚ), χ g= -1 → move α β (squareAt χ g) (P s)=P s
  gen : ∀ s, D.π.ker ≤ Subgroup.closure {g | move α β g (P s)=P s ∨ ∃ i∈s, (v i).inertia=g}
  aux : ∀ i, ∃ b, Counted U χ τ p a b (v i).q (v i).frob
  quiet : ∀ i, Quiet D (v i).q
  edges : ∀ (s : Finset N) i, i ∉ s → Adjacent (v i) (P s) (P (insert i s))

namespace Cube
variable (c : Cube U τ p a D v P)
include c

theorem admits (s : Finset N) : D.π.ker ≤ correctable χ (derived v P s) a := by
  apply (c.gen s).trans
  rw [Subgroup.closure_le]
  rintro g (hg|⟨i,hi,rfl⟩)
  · exact ⟨0,corrects_of_fixed (((c.abel s).product_move (indices v s) g).trans
      (by rw [hg])) a⟩
  have he : s=insert i (s.erase i) := (Finset.insert_erase hi).symm
  have ha := c.edges (s.erase i) i (Finset.notMem_erase _ _)
  rw [←he] at ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hy⟩ := ha
  obtain ⟨b,hq⟩ := c.aux i
  obtain ⟨A,hA⟩ := counted_correction hq hy.old hy.new hy.period hy.norm
  have hj : v i ∈ indices v s := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
  obtain ⟨t,ht,-⟩ := move_to_front (c.abel s) hj
  unfold derived
  rw [ht]
  exact ⟨_,Corrects.product ((c.abel s).derivative _ _) hA t⟩

end Cube

end ReciprocalSums.CrossPrime.Triad
