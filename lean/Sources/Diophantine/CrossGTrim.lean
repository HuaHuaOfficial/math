import DotsCrossGCrossLift
import DotsCrossGOddCost
import DotsG5SurveyC

/-! Cost of lowering a strict row to its true torsion precision.
A high-order inertia primitive is not a priori of low order. Its low
multiple is inertia-fixed and the Galois action on the inertia-fixed
part of the high torsion is a finite 2-group, uniformly in the level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsLift.CrossPrime.Triad.Weave
open AstraSelmer (Γ Ω Quad)
open DotsCurve DotsCurve.Tower DotsCT.Bank
open Triad.OddBound (Vect vectors vectors_mod_two finite_vectors)
open DotsCT.Weave (fixed_quotient)
open DotsWeil.FixedOdd DotsCT.Tame AstraRay G5.AstraFrob G5.AstraOnePlace
open scoped Classical Topology Pointwise
variable {q:ℕ} [Fact q.Prime] {α β:ℚ_[q]} {e E:ℕ}

theorem inertia_trim (ho:q≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∃k:ℕ,∀(d:GI)(Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) q]
      (i:AA→+*(PadicAlgCl q)),DotsWeil.FixedOdd.Branch q d Q i→
      ∀{e E:ℕ} (w:Geom α β),(2:ℕ)^E • w=0→
      (∀g:Γ ℚ_[q],InQ Q (atVertex q d g)→(2:ℕ)^e • (G5.CTSk.act (stable α β) g w-w)=0)→
      ∃t:Geom α β,(2:ℕ)^e • t=0 ∧ ∀g:Γ ℚ_[q],InQ Q (atVertex q d g)→
        G5.CTSk.act (stable α β) g t-t=(2:ℕ)^k • (G5.CTSk.act (stable α β) g w-w):=by
  obtain ⟨k,hk⟩:=Triad.Odd.inertia_cost ho hα hm hl
  refine ⟨k,?_⟩
  intro d Q hQ hq i hi e E w hw hlow
  let S:=fun g:Γ ℚ_[q]=>InQ Q (atVertex q d g)
  have hn : ∀g h,S h→S (g⁻¹*h*g) := by
    intro g h hh
    have h₀:=InQ.conj (show InQ Q (atVertex q d h) from hh) (atVertex q d g⁻¹)
    rw [MulAction.mem_stabilizer_iff.mp (hi.stable g⁻¹),map_inv,inv_inv] at h₀
    unfold S
    rw [map_mul,map_mul,map_inv]
    exact h₀
  letI:=finite_vectors hα hm hl E
  obtain ⟨B,hB,hB',j,r,hr,hr₀,hr₁⟩:=fixed_quotient (vectors α β E) S hn
    (vectors_mod_two hα hm hl) (E:=E) (stop (e:=E))
  apply hk d Q i hi r hr hr₀ e
  intro g hg
  let y:Vect α β E:=⟨(2:ℕ)^e • w,by
    change (2:ℕ)^E • ((2:ℕ)^e • w)=0
    rw [Braid.nat_comm,hw,Braid.nat_zero]⟩
  refine congrArg (fun y:Vect α β E=>y.val) (hr₁ g hg y ?_)
  intro h hh
  apply Subtype.ext
  change G5.CTSk.actHom (stable α β) h ((2:ℕ)^e • w)=(2:ℕ)^e • w
  rw [map_nsmul]
  exact sub_eq_zero.mp (by rw [←Braid.nat_sub]; exact hlow h hh)

#print axioms inertia_trim
end DotsLift.CrossPrime.Triad.Weave
end
