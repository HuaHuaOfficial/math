import ReciprocalSums.Cohomology.CrossMThread
import ReciprocalSums.GaloisActions.CrossGBase
import ReciprocalSums.LocalOperators.Braid

/-! Twisted descent on the actual two-root representation. Motion is unchanged; the point-valued action and torsion bound are not borrowed from a Legendre curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Braid (Motion)
open ReciprocalSums.EllipticCurves.Tower (Loc)

section
variable {χ : Quad ℚ} {α β : ℚ} {U : Axes (Geom α β)} {τ : Γ ℚ}

theorem Base.torsion_exponent (d : Base α β U χ τ) {P : Geom α β}
    {n : ℕ} (hn : (2^n:ℕ) • P=0)
    (hfix : ∀ a ∈ (commutator (cutGroup χ)).topologicalClosure,
      G5.CTSk.act (stable α β) a.val P=P) : (4:ℕ) • P=0 := by
  obtain ⟨a,ha,hA⟩ := d.full _ upper_test.1 upper_test.2
  obtain ⟨b,hb,hB⟩ := d.full _ lower_test.1 lower_test.2
  have hP : Describes U (rho α β a.val) (overCut U χ a) := matrix_spec U (rho α β) a.val
  have hQ : Describes U (rho α β b.val) (overCut U χ b) := matrix_spec U (rho α β) b.val
  rw [hA] at hP
  rw [hB] at hQ
  exact shear_fixed hP hQ hn (hfix a ha) (hfix b hb)

end

variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {α β:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {P Q:I→Geom α β} {z:Γ ℚ→I→Geom α β} {U:Axes (Geom α β)} {τ:Γ ℚ}

namespace TwistedDescent

theorem descend_at (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (ha:∀j,AbelianAt χ (P j)) (hq:∀j,(2:ℕ)^e • Q j=P j)
    (hc:∀g:cutGroup χ,∀j,∃A, AbelianAt χ A ∧
      (2:ℕ)^e • A=move α β g (P (j+b g.val))-P j) :
    ∃z:Γ ℚ→I→Geom α β,TwistedDescent χ b e P Q z := by
  choose A hA using hc
  let Z (g:cutGroup χ) (j:I) :=
    (4:ℕ) • (move α β g (Q (j+b g.val))-Q j-A g j)
  let z (g:Γ ℚ) (j:I) := if hg:g∈cutGroup χ then Z ⟨g,hg⟩ j else 0
  have onCut (g:cutGroup χ) (j:I) : z g.val j=Z g j := by
    exact dite_eq_left g.property
  have formula (g:cutGroup χ) (j:I) (C:Geom α β) (hc₁:AbelianAt χ C)
      (hc₂:(2:ℕ)^e • C=move α β g (P (j+b g.val))-P j) :
      z g.val j=(4:ℕ) • (move α β g (Q (j+b g.val))-Q j-C) := by
    have he:(4:ℕ) • (A g j-C)=0:=by
      apply d.torsion_exponent (n:=e) _ ((hA g j).1.sub hc₁)
      rw [smul_sub,(hA g j).2,hc₂,sub_self]
    rw [smul_sub,sub_eq_zero] at he
    rw [onCut]
    dsimp only [Z]
    rw [smul_sub,he,←smul_sub]
  have coc (g f:cutGroup χ) (j:I) :
      z (g*f).val j=move α β g (z f.val (j+b g.val))+z g.val j := by
    have hsum:(2:ℕ)^e • (move α β g (A f (j+b g.val))+A g j)
        = move α β (g*f) (P (j+b (g*f).val))-P j := by
      rw [smul_add,←map_nsmul,(hA f (j+b g.val)).2,(hA g j).2,map_sub,move_mul,
        Subgroup.coe_mul,hb.plus _ g.property _ f.property,←add_assoc j (b g.val) (b f.val)]
      abel
    rw [formula (g*f) j _ (((hA f (j+b g.val)).1.transport g).add (hA g j).1) hsum,
      onCut f,onCut g,Subgroup.coe_mul,hb.plus _ g.property _ f.property,←add_assoc j (b g.val) (b f.val)]
    simp only [Z,move_mul,map_nsmul,map_sub,smul_sub,smul_add]
    abel
  refine ⟨z,⟨?_,?_,?_⟩,hq,ha,(fun g j=>⟨A g j,hA g j⟩),formula⟩
  · intro g hg j
    let t:cutGroup χ:=⟨g,hg⟩
    change (2:ℕ)^e • z t.val j=0
    rw [onCut]
    dsimp only [Z]
    rw [smul_comm,smul_sub (2^e:ℕ),smul_sub (2^e:ℕ),←map_nsmul,
      hq,hq,(hA t j).2,sub_self,smul_zero]
  · intro j g
    by_cases hg:g∈cutGroup χ
    · let t:cutGroup χ:=⟨g,hg⟩
      filter_upwards [(cut_open χ).mem_nhds hg,hb.near g,
        loc_move (P (j+b g)) g,
        loc_move (Q (j+b g)) g] with f hf hfg hp hy
      let u:cutGroup χ:=⟨f,hf⟩
      have had:(2:ℕ)^e • A t j=move α β u (P (j+b u.val))-P j := by
        change (2:ℕ)^e • A t j=G5.CTSk.act (stable α β) f (P (j+b f))-P j
        rw [hfg,hp]
        exact (hA t j).2
      change z u.val j=z t.val j
      rw [formula u j _ (hA t j).1 had,onCut t]
      dsimp only [Z]
      change (4:ℕ) • (G5.CTSk.act (stable α β) f (Q (j+b f))-Q j-A t j)=_
      rw [hfg]
      exact congrArg (fun x:Geom α β=>(4:ℕ) • (x-Q j-A t j)) hy
    · filter_upwards [((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isOpen_compl.mem_nhds hg]
        with f hf
      simp only [z,dite_eq_right (show f∉cutGroup χ from hf),dite_eq_right hg]
  · intro g hg f hf j
    exact coc ⟨g,hg⟩ ⟨f,hf⟩ j


end TwistedDescent

end ReciprocalSums.CrossPrime.Triad
