import DotsCrossHShift
import DotsCrossHTag
import ReceiverSplitRational

/-! Rational finite approximations on the original curve.
The odd part of the Legendre parameter, divided by the square-root
scale, descends before any limiting argument.  The separate expression
on the divisor is forced by totalized field division. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsLift.CrossPrime.Triad.Ray
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Center.Receiver
open CM.AxisPair.Ray (cross cross_map cross_rename cut_dyadic dyadic_closed)
open Filter G5.AstraFrob DotsCurve.Derivative IntermediateField
open AstraSelmer (ι Quad Cuts)
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

def oddCore {k:Type} [Field k] (a x y:k) : k :=
  if y^2=a*(x-a)^2 then -(x-a)/(4*y) else -(x-a)*y/(y^2-a*(x-a)^2)

theorem oddCore_map {k k':Type} [Field k] [Field k'] (f:k→+*k') (a x y:k) :
    f (oddCore a x y)=oddCore (f a) (f x) (f y) := by
  have he : (f y)^2=f a*(f x-f a)^2 ↔ y^2=a*(x-a)^2 := by
    rw [←map_sub,←map_pow,←map_pow,←map_mul,f.injective.eq_iff]
  by_cases hr : y^2=a*(x-a)^2
  · rw [oddCore,if_pos hr,oddCore,if_pos (he.mpr hr),map_div₀,map_neg,map_sub,map_mul,map_ofNat]
  rw [oddCore,if_neg hr,oddCore,if_neg (mt he.mp hr)]
  simp only [map_div₀,map_mul,map_sub,map_pow,map_neg]

def oddPoint {k:Type} [Field k] {a b:k} : Points a b → k
  | .zero => 0
  | .some x y _ => oddCore a x y

variable {α β:ℚ} {χ:Quad ℚ}

def fraction (k:ℕ) (δ:ℚ) (P:Geom α β) : AA :=
  oddPoint ((2^k:ℕ) • (P+P)) / (2:AA)^k / (2*(δ:AA))

theorem fraction_move (P:Geom α β) (k:ℕ) (δ:ℚ) (g:cutGroup χ) :
    g.val (fraction k δ P)=fraction k δ (move α β g P) := by
  unfold fraction
  rw [←map_add,←map_nsmul,map_div₀,map_div₀,map_pow,map_ofNat,map_mul,map_ofNat,map_ratCast]
  cases (2^k:ℕ) • (P+P) with
  | zero => exact congrArg (fun z:AA=>z/(2:AA)^k/(2*(δ:AA))) (map_zero g.val)
  | some x y h =>
    change g.val (oddCore (ι ℚ α) x y) / _ / _ =
      oddCore (ι ℚ α) (g.val x) (g.val y) / (2:AA)^k / (2*(δ:AA))
    have hh := oddCore_map g.val.toRingHom (ι ℚ α) x y
    change g.val (oddCore (ι ℚ α) x y) = oddCore (g.val (ι ℚ α)) (g.val x) (g.val y) at hh
    rw [hh,g.val.commutes α]

theorem oddPoint_place (ρ:AA→+*K₂) (P:Geom α β) :
    ρ (oddPoint P)=oddPoint (actualPlace ρ α β P) := by
  cases P with
  | zero => exact map_zero ρ
  | some x y h =>
    change ρ (oddCore (ι ℚ α) x y)=oddCore (α:K₂) (ρ x) (ρ y)
    rw [oddCore_map,show ρ (ι ℚ α)=(α:K₂) from map_ratCast ρ α]

variable {J:Type} [Fintype J] {n p:ℕ} {ρ:AA→+*K₂}
    {Y:J→Geom α β} {i:J→ZMod (2^n)}

theorem cross_cut (h:∀g:cutGroup χ,∃s,Shift i Y g s) (k:ℕ) (δ:ℚ) (t:ZMod (2^n)) :
    cross i (fraction k δ ∘ Y) t ∈ cutField χ := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let γ:cutGroup χ := ⟨g,hg⟩
  obtain ⟨s,σ,hσ⟩ := h γ
  change g.toRingHom (cross i (fraction k δ ∘ Y) t)=_
  rw [cross_map]
  have he : g.toRingHom ∘ (fraction k δ ∘ Y) = (fraction k δ ∘ Y) ∘ σ := by
    funext j
    exact (fraction_move (Y j) k δ γ).trans (congrArg _ (hσ j).2)
  rw [he]
  exact cross_rename _ _ σ (u:=s) (fun j=>(hσ j).1)

theorem cross_rational (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {δ:ℚ} {G:Geom α β→K₂}
    (ht:∀j,Tendsto (fun k:ℕ=>ρ (fraction k δ (Y j))) atTop (𝓝 (G (Y j))))
    (t:ZMod (2^n)) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=cross i (G ∘ Y) t := by
  have hl : Tendsto (fun k:ℕ=>ρ (cross i (fraction k δ ∘ Y) t)) atTop
      (𝓝 (cross i (G ∘ Y) t)) := by
    simp only [cross,Function.comp_apply,map_sum,apply_ite,map_zero,map_mul]
    refine tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun l _=>?_))
    by_cases he : i j-i l=t
    · simp only [ite_eq_left he]
      exact (ht j).mul (ht l)
    simp only [ite_eq_right he]
    exact tendsto_const_nhds
  exact dyadic_closed.mem_of_tendsto hl
    (Eventually.of_forall fun k=>cut_dyadic hd hs (cross_cut h k δ t))

end DotsLift.CrossPrime.Triad.Ray
#print axioms DotsLift.CrossPrime.Triad.Ray.oddCore_map
#print axioms DotsLift.CrossPrime.Triad.Ray.fraction_move
#print axioms DotsLift.CrossPrime.Triad.Ray.oddPoint_place
#print axioms DotsLift.CrossPrime.Triad.Ray.cross_cut
#print axioms DotsLift.CrossPrime.Triad.Ray.cross_rational
